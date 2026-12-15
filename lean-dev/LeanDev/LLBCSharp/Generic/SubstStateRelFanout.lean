import LeanDev.LLBCSharp.Generic.SubstCoreFanout

/-!
# Multi-Region Fan-Out State Refinement & Join Lowering (`LLBCSharp.Generic.SubstStateRelFanout`)

Wave 3 Track 3B for **Stage 3b-3 (Option B Multi-Abstraction Fan-Out)**:
lowers generic state refinement (`StateRelGen`) and join (`JoinStateGen`) derivations
under `ValidTySubstMulti tps fnRegs θ` and `substGStateFanout` (`expandRefMut = false`)
to unmodified concrete `LLBCSharp.StateRelITree`:

1. **Section 1:** Core list/`ErasedAbsEmptyVals`/`PipePairsAdjacent` helpers,
   `holeOrFallbackReaderITree`, and `substGStateFanout` commutation lemmas
   (`substLoan`, `updateAbsProjs`, `substSymB`, `rewriteWaitsOnAll`, `mergeAbs*`).
2. **Section 2:** `ToAbsGen` & non-merge `StateRelGen` lowering
   (`toSymbolic`, `moveValue`, `reborrowMutBorrow`, `toAbs`, `toAbsSymB`,
    `substSymBAt`, `substLoan`, `absPerm`, `absPermProjs`, `absClearValue`, `absTaintNoPureShr`).
3. **Section 3:** Multi-slice fan-out lowering for `MergeAbs*` constructors
   (`mergeAbs`, `mergeAbsWaits`, `mergeParentChildWaits`).
4. **Section 4:** Computable `synthStateRelGenITreeFanout`, plain-`Prop`
   `StateRelGen.validFanout`, `stateRelGen_substFanout`, and `joinStateGen_substFanout`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree (Effect ITree BaseE)

/-! ## Section 1: Core Helpers, `ErasedAbsEmptyVals`, `PipePairsAdjacent`, & Commutation -/

theorem beq_false_of_ne_fan {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a == b) = false :=
  Bool.eq_false_iff.mpr (fun hb => h (beq_iff_eq.mp hb))

theorem list_filterMap_congr_fan {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x List.mem_cons_self]
    have htl := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases f x <;> simp [htl]

theorem list_map_eq_self_rel {α : Type} {f : α → α} {xs : List α}
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem list_flatMap_congr_left_rel {α β : Type} {f g : α → List β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem mem_uniqueAbsAt_eq_fan {Ω : GState} {aid : LLBCSharp.AbsId} {A C : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hC : C ∈ Ω.abs) (hCid : C.absId = aid) : C = A := by
  dsimp only [GState.lookupAbs?] at hA
  dsimp only [GState.UniqueAbsAt] at huniq
  have hAmem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hAid : A.absId = aid := beq_iff_eq.mp (List.find?_some (p := fun B : GRegionAbs => B.absId == aid) hA)
  generalize Ω.abs = xs at hA huniq hC hAmem
  induction xs with
  | nil => cases hC
  | cons B Bs ih =>
    simp only [List.find?_cons] at hA
    by_cases hB : B.absId = aid
    · have hBt : (B.absId == aid) = true := beq_iff_eq.mpr hB
      simp only [hBt, Option.some.injEq] at hA
      subst hA
      have hlen : ((B :: Bs).filter (fun X => X.absId == aid)).length ≤ 1 := huniq
      simp only [List.filter_cons, hBt, ↓reduceIte, List.length_cons] at hlen
      have hBs0 : (Bs.filter (fun X => X.absId == aid)).length = 0 := by omega
      rcases List.mem_cons.mp hC with rfl | hCBs
      · rfl
      · have hpos : 0 < (Bs.filter (fun X => X.absId == aid)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hCBs, beq_iff_eq.mpr hCid⟩)
        omega
    · have hBf : (B.absId == aid) = false := beq_false_of_ne_fan hB
      simp only [hBf] at hA
      have huniqBs : (Bs.filter (fun X => X.absId == aid)).length ≤ 1 := by
        simpa [List.filter_cons, hBf] using huniq
      rcases List.mem_cons.mp hC with rfl | hCBs
      · exact absurd hCid hB
      · rcases List.mem_cons.mp hAmem with rfl | hABs
        · exact absurd hAid hB
        · exact ih hA huniqBs hCBs hABs

private theorem mem_zipIdx_fan {α : Type} :
    ∀ (xs : List α) (k : Nat) (x : α) (i : Nat),
      (x, i) ∈ xs.zipIdx k → k ≤ i ∧ i < k + xs.length ∧ xs[i - k]? = some x
  | [], _, _, _, h => by cases h
  | y :: ys, k, x, i, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hmem
    · exact ⟨Nat.le_refl _, by simp, by simp⟩
    · have ⟨h1, h2, h3⟩ := mem_zipIdx_fan ys (k + 1) x i hmem
      refine ⟨by omega, by simp; omega, ?_⟩
      have hpos : i - k = (i - (k + 1)) + 1 := by omega
      rw [hpos]
      simpa using h3

theorem state_findAbs?_eq_some_of_mem_fan {Ω : LLBCSharp.State} {aid : LLBCSharp.AbsId}
    {B : LLBCSharp.RegionAbs} (huniq : Ω.UniqueAbsAt aid) (hmem : B ∈ Ω.abs) (hid : B.absId = aid) :
    Ω.findAbs? aid = some B := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.findAbs?] at huniq ⊢
  generalize Ω.abs = xs at huniq hmem
  induction xs with
  | nil => cases hmem
  | cons C Cs ih =>
    simp only [List.countP_cons, List.find?_cons] at huniq ⊢
    rcases List.mem_cons.mp hmem with rfl | hmem_cs
    · simp [hid]
    · cases hc : C.absId == aid
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at huniq
        exact ih huniq hmem_cs
      · simp only [hc, ↓reduceIte] at huniq
        have hpos : 0 < Cs.countP (fun D : LLBCSharp.RegionAbs => D.absId == aid) :=
          List.countP_pos_iff.mpr ⟨B, hmem_cs, beq_iff_eq.mpr hid⟩
        omega

theorem state_uniqueAbsAt_removeAbs_fan {Ω : LLBCSharp.State} {cid x : LLBCSharp.AbsId}
    (h : Ω.UniqueAbsAt x) : (Ω.removeAbs cid).UniqueAbsAt x := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.removeAbs] at *
  have hle : ∀ (p q : LLBCSharp.RegionAbs → Bool) (xs : List LLBCSharp.RegionAbs),
      (xs.filter q).countP p ≤ xs.countP p := by
    intro p q xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons a as ih =>
      cases hq : q a <;> cases hp : p a <;> simp [hq, hp] <;> omega
  exact Nat.le_trans (hle _ _ _) h

theorem state_uniqueAbsAt_pushAbs_fresh {Ω : LLBCSharp.State} {A : LLBCSharp.RegionAbs}
    {x : LLBCSharp.AbsId} (huniq : Ω.UniqueAbsAt x) (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).UniqueAbsAt x := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.pushAbs] at huniq ⊢
  rw [List.countP_append, List.countP_cons, List.countP_nil]
  by_cases hAx : A.absId = x
  · subst hAx
    have h0 : Ω.abs.countP (fun B : LLBCSharp.RegionAbs => B.absId == A.absId) = 0 := by
      rw [List.countP_eq_zero]
      intro B hB
      exact (beq_false_of_ne_fan (fun hEq => hfresh ⟨B, hB, hEq⟩)) ▸ id (by decide)
    simp [h0]
  · simp [beq_false_of_ne_fan hAx, huniq]

theorem state_uniqueAbsAt_rewriteWaitsOnAll_fan {Ω : LLBCSharp.State}
    {a_new a_old x : LLBCSharp.AbsId} (h : Ω.UniqueAbsAt x) :
    (Ω.rewriteWaitsOnAll a_new a_old).UniqueAbsAt x := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.rewriteWaitsOnAll] at *
  rw [List.countP_map]; exact h

private theorem state_uniqueAbsAt_updateAbsProjs_fan {Ω : LLBCSharp.State}
    {cid x : LLBCSharp.AbsId} {ps : List LLBCSharp.AbsProj} (h : Ω.UniqueAbsAt x) :
    (Ω.updateAbsProjs cid ps).UniqueAbsAt x := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.updateAbsProjs] at *
  rw [List.countP_map]
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  congr 1; funext B
  dsimp only [Function.comp_def]
  by_cases hbc : B.absId == cid <;> simp [hbc]

private theorem state_uniqueAbsAt_updateAbsNoPureShr_fan {Ω : LLBCSharp.State}
    {cid x : LLBCSharp.AbsId} {b : Bool} (h : Ω.UniqueAbsAt x) :
    (Ω.updateAbsNoPureShr cid b).UniqueAbsAt x := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.updateAbsNoPureShr] at *
  rw [List.countP_map]
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  congr 1; funext B
  dsimp only [Function.comp_def]
  by_cases hbc : B.absId == cid <;> simp [hbc]

theorem state_freshAbsId_removeAbs_fan {Ω : LLBCSharp.State} {cid aid : LLBCSharp.AbsId}
    (h : Ω.FreshAbsId aid) : (Ω.removeAbs cid).FreshAbsId aid := by
  intro ⟨B, hB, hEq⟩
  dsimp only [LLBCSharp.State.removeAbs] at hB
  exact h ⟨B, (List.mem_filter.mp hB).1, hEq⟩

theorem state_freshAbsId_rewriteWaitsOnAll_fan {Ω : LLBCSharp.State}
    {a_new a_old aid : LLBCSharp.AbsId} (h : Ω.FreshAbsId aid) :
    (Ω.rewriteWaitsOnAll a_new a_old).FreshAbsId aid := by
  intro ⟨B, hB, hEq⟩
  dsimp only [LLBCSharp.State.rewriteWaitsOnAll] at hB
  rw [List.mem_map] at hB
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  exact h ⟨B₀, hB₀, hEq⟩

theorem gState_uniqueAbsAt_removeAbs {Ω : GState} (cid aid : LLBCSharp.AbsId)
    (h : Ω.UniqueAbsAt aid) : (Ω.removeAbs cid).UniqueAbsAt aid := by
  dsimp only [GState.UniqueAbsAt, GState.removeAbs] at *
  have hle : ∀ (p q : GRegionAbs → Bool) (xs : List GRegionAbs),
      ((xs.filter q).filter p).length ≤ (xs.filter p).length := by
    intro p q xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons a as ih =>
      rw [List.filter_cons]
      by_cases hq : q a
      · simp only [hq, ↓reduceIte, List.filter_cons]
        by_cases hp : p a
        · simp only [hp, ↓reduceIte, List.length_cons]; omega
        · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_cons]
        by_cases hp : p a
        · simp only [hp, ↓reduceIte, List.length_cons]; omega
        · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]; exact ih
  exact Nat.le_trans (hle _ _ _) h

theorem gState_lookupAbs?_removeAbs_ne {Ω : GState} {cid aid : LLBCSharp.AbsId}
    {A : GRegionAbs} (hA : Ω.lookupAbs? aid = some A) (hne : aid ≠ cid) :
    (Ω.removeAbs cid).lookupAbs? aid = some A := by
  dsimp only [GState.lookupAbs?, GState.removeAbs] at hA ⊢
  generalize Ω.abs = xs at hA
  induction xs with
  | nil => cases hA
  | cons B Bs ih =>
    rw [List.find?_cons] at hA
    cases hb : B.absId == aid
    · rw [hb] at hA
      rw [List.filter_cons]
      cases hne_B : B.absId != cid
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hA
      · simp only [↓reduceIte, List.find?_cons, hb]; exact ih hA
    · have hBeq : B.absId = aid := beq_iff_eq.mp hb
      have hne_B : (B.absId != cid) = true := bne_iff_ne.mpr (hBeq ▸ hne)
      rw [hb] at hA
      simp only [List.filter_cons, hne_B, ↓reduceIte, List.find?_cons, hb]
      exact hA

/-! ### `holeOrFallbackReaderITree` & `Val` Helpers -/

/-- Computable `SemEnv E` reader for a concrete `Hole` in state `Ω` with `.bot` fallback. -/
def holeOrFallbackReaderITreeFan {E : Effect} (Ω : LLBCSharp.State) (h : LLBCSharp.Hole)
    (v : LLBCSharp.Val) : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal :=
  match LLBCSharp.holeToITreeState Ω h with
  | some f => f
  | none =>
    match v with
    | .bot τ => fun _ => .ret (LLBCSharp.defaultDataVal τ)
    | _ => fun _ => ITree.ub

private theorem holeToITreeState_eq_none_of_lookup_notInAbs_fan {E : Effect} {Ω : LLBCSharp.State}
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

theorem holeOrValITree_holeOrFallback_fan {E : Effect} {Ω : LLBCSharp.State}
    {h : LLBCSharp.Hole} {v : LLBCSharp.Val}
    (hlook : Ω.lookup h = some v) (hna : h.insideAbs = false) (hno : v.hasOuterLoan = false) :
    LLBCSharp.HoleOrValITree (E := E) Ω h v (holeOrFallbackReaderITreeFan Ω h v) := by
  dsimp only [holeOrFallbackReaderITreeFan]
  cases hs : LLBCSharp.holeToITreeState (E := E) Ω h with
  | some f => exact .someHole hs
  | none =>
    obtain ⟨τ, rfl⟩ := holeToITreeState_eq_none_of_lookup_notInAbs_fan hlook hna hno hs
    exact .noneHole hs (.bot τ)

private theorem substGValWith_hasOuterLoan_false_fan (θ : TySubst) {v : GVal}
    (h : v.hasOuterLoan = false) :
    (substGValWith false (fun _ => 0) θ v).hasOuterLoan = false := by
  rw [substGValWith_hasOuterLoan false (fun _ => 0) θ v, h]

private theorem stateValTy_eqUpToRegions_fan {Ω : LLBCSharp.State} {v : GVal} {τ : GTy}
    (θ : TySubst) (hty : v.ty.eqUpToRegions τ = true) :
    LLBCSharp.EqUpToRegions (LLBCSharp.stateValTy Ω (substGValWith false (fun _ => 0) θ v))
      (substGTySym θ τ) := by
  simpa [LLBCSharp.eqUpToRegions_eraseRegions_left_iff] using
    LLBCSharp.EqUpToRegions.trans (substGValWith_ty false (fun _ => 0) θ v)
      (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ)

private theorem substGVal_ty_of_isPlain_fan (θ : TySubst) {tps : List TyParamDecl} :
    ∀ (v : GVal), v.isPlain tps = true →
      (substGValWith false (fun _ => 0) θ v).ty = substGTySym θ v.ty
  | .lit l, _ => by cases l <;> rfl
  | .unit, _ | .sym _ _, _ => rfl
  | .left v _, h => by
    dsimp only [GVal.isPlain] at h
    simp [substGValWith, LLBCSharp.Val.ty, GVal.ty, substGTySym_sum,
      substGVal_ty_of_isPlain_fan θ v h]
  | .right _ v, h => by
    dsimp only [GVal.isPlain] at h
    simp [substGValWith, LLBCSharp.Val.ty, GVal.ty, substGTySym_sum,
      substGVal_ty_of_isPlain_fan θ v h]
  | .pair v₀ v₁, h => by
    simp only [GVal.isPlain, Bool.and_eq_true] at h
    simp [substGValWith, LLBCSharp.Val.ty, GVal.ty, substGTySym_pair,
      substGVal_ty_of_isPlain_fan θ v₀ h.1, substGVal_ty_of_isPlain_fan θ v₁ h.2]
  | .bot _, h | .ignored _, h | .symB _ _, h | .borrowMut _ _, h | .loanMut _ _, h
  | .borrowShr _ _, h | .loanShr _ _, h | .resBorrowMut _ _, h => by
    simp [GVal.isPlain] at h

private theorem holeToITreeState_ne_none_of_not_bot_not_loanMut_fan {E : Effect}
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

private theorem holeToITreeState_borrowMut_fan {E : Effect}
    (Ω_c : LLBCSharp.State) {h_c : LLBCSharp.Hole} {ℓ : LLBC.Loan} {v_c : LLBCSharp.Val}
    (hlook : Ω_c.lookup h_c = some (.borrowMut ℓ v_c)) (hna : h_c.insideAbs = false) :
    ∃ f, LLBCSharp.holeToITreeState (E := E) Ω_c h_c = some f := by
  refine holeToITreeState_ne_none_of_not_bot_not_loanMut_fan Ω_c hlook hna ?_ ?_
  · intro τ h; simp [LLBCSharp.Val.stripLoans] at h
  · intro ℓ' τ h; simp [LLBCSharp.Val.stripLoans] at h

/-! ### `ErasedAbsEmptyVals` Preservation Helpers -/

theorem erasedAbsEmptyVals_pushAbs_fan {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {A : GRegionAbs} (her : ErasedAbsEmptyVals tps θ Ω)
    (hA : A.isErased tps θ = true → A.vals = [] ∧ ∀ p ∈ A.projs, substGAbsProj? tps θ p = none) :
    ErasedAbsEmptyVals tps θ (Ω.pushAbs A) := by
  intro B hB hBer
  simp only [GState.pushAbs, List.mem_append, List.mem_singleton] at hB
  rcases hB with hB | rfl
  · exact her B hB hBer
  · exact hA hBer

theorem erasedAbsEmptyVals_pushAbsList_fan {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {As : List GRegionAbs} (her : ErasedAbsEmptyVals tps θ Ω)
    (hAs : ∀ A ∈ As, A.isErased tps θ = true →
      A.vals = [] ∧ ∀ p ∈ A.projs, substGAbsProj? tps θ p = none) :
    ErasedAbsEmptyVals tps θ (Ω.pushAbsList As) := by
  intro B hB hBer
  simp only [GState.pushAbsList, List.mem_append] at hB
  rcases hB with hB | hB
  · exact her B hB hBer
  · exact hAs B hB hBer

theorem erasedAbsEmptyVals_removeAbs_fan {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} (aid : LLBCSharp.AbsId) (her : ErasedAbsEmptyVals tps θ Ω) :
    ErasedAbsEmptyVals tps θ (Ω.removeAbs aid) := fun B hB hBer =>
  her B (List.mem_filter.mp hB).1 hBer

theorem erasedAbsEmptyVals_substSymB_fan {tps : List TyParamDecl} {θ : TySubst}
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

theorem erasedAbsEmptyVals_substLoan_fan {tps : List TyParamDecl} {θ : TySubst}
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

theorem erasedAbsEmptyVals_updateAbsProjs_fan {tps : List TyParamDecl} {θ : TySubst}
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
    have hCA := mem_uniqueAbsAt_eq_fan hA huniq hC (beq_iff_eq.mp h)
    subst hCA
    obtain ⟨hv, hp⟩ := her C hC hCer
    exact ⟨hv, fun p hp_mem => hp p (hperm.symm.subset hp_mem)⟩
  · have hf : (C.absId == A.absId) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
    exact her C hC hBer

theorem erasedAbsEmptyVals_updateAbsNoPureShr_fan {tps : List TyParamDecl} {θ : TySubst}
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

theorem erasedAbsEmptyVals_rewriteWaitsOnAll_fan {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} (a_new a_old : LLBCSharp.AbsId) (her : ErasedAbsEmptyVals tps θ Ω) :
    ErasedAbsEmptyVals tps θ (Ω.rewriteWaitsOnAll a_new a_old) := by
  intro B hB hBer
  simp only [GState.rewriteWaitsOnAll, List.mem_map] at hB
  rcases hB with ⟨A, hA, rfl⟩
  have hAer : A.isErased tps θ = true := by simpa [GRegionAbs.isErased] using hBer
  simpa using her A hA hAer

theorem erasedAbsEmptyVals_updateAbsVals_perm_fan {tps : List TyParamDecl} {θ : TySubst}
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
    have hCA := mem_uniqueAbsAt_eq_fan hA huniq hC (beq_iff_eq.mp h)
    subst hCA
    obtain ⟨hv, hp⟩ := her C hC hCer
    rw [hv] at hperm
    exact ⟨hperm.nil_eq.symm, hp⟩
  · have hf : (C.absId == A.absId) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
    exact her C hC hBer

/-! ### `PipePairsAdjacent` Preservation Helpers -/

theorem pipePairsAdjacent_append_right {xs ys : List GRegionAbs}
    (hxs : PipePairsAdjacent xs) (hys : PipePairsAdjacent ys)
    (hcross : ∀ B ∈ xs, ∀ A ∈ ys, isFanoutPipeMainPair B A = false) :
    PipePairsAdjacent (xs ++ ys) := by
  intro i j hij B₁ B₃ h1 h3
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at h1
    by_cases hj : j < xs.length
    · rw [List.getElem?_append_left hj] at h3
      exact hxs i j hij B₁ B₃ h1 h3
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at h3
      exact hcross B₁ (List.mem_of_getElem? h1) B₃ (List.mem_of_getElem? h3)
  · have hij_ge : xs.length ≤ j := by omega
    rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h1
    rw [List.getElem?_append_right hij_ge] at h3
    exact hys (i - xs.length) (j - xs.length) (by omega) B₁ B₃ h1 h3

theorem pipePairsAdjacent_pushAbs {xs : List GRegionAbs} (hxs : PipePairsAdjacent xs)
    {A : GRegionAbs} (hno : ∀ B ∈ xs, isFanoutPipeMainPair B A = false) :
    PipePairsAdjacent (xs ++ [A]) :=
  pipePairsAdjacent_append_right hxs
    (fun i j hij _ _ h1 h3 => by
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => omega
          | succ _ => simp at h3
      | succ i' => simp at h1)
    (fun B hB C hC => by simp at hC; subst hC; exact hno B hB)

private theorem getElem?_filter_le {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {m : Nat} {b : α},
      (xs.filter p)[m]? = some b → ∃ k, m ≤ k ∧ k < xs.length ∧ xs[k]? = some b
  | [], _, _, h => by simp at h
  | x :: xs, m, b, h => by
    rw [List.filter_cons] at h
    cases hp : p x
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨k, hmk, hk, hget⟩ := getElem?_filter_le p xs h
      exact ⟨k + 1, by omega, by simp; omega, by simpa using hget⟩
    · simp only [hp, ↓reduceIte] at h
      cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨0, Nat.le_refl 0, by simp, rfl⟩
      | succ m' =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨k, hmk, hk, hget⟩ := getElem?_filter_le p xs h
        exact ⟨k + 1, by omega, by simp; omega, by simpa using hget⟩

theorem pipePairsAdjacent_filter_fan {xs : List GRegionAbs} (p : GRegionAbs → Bool)
    (hxs : PipePairsAdjacent xs) : PipePairsAdjacent (xs.filter p) := by
  intro i j hij B₁ B₃ h1 h3
  induction xs generalizing i j with
  | nil => simp at h1
  | cons y ys ih =>
    have htail : PipePairsAdjacent ys :=
      fun a b hab X Y hX hY => hxs (a + 1) (b + 1) (by omega) X Y hX hY
    rw [List.filter_cons] at h1 h3
    cases hp : p y
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h1 h3
      exact ih htail i j hij h1 h3
    · simp only [hp, ↓reduceIte] at h1 h3
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => omega
          | succ j'' =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
            subst h1
            simp only [List.getElem?_cons_succ] at h3
            obtain ⟨k, hjk, hk, hget⟩ := getElem?_filter_le p ys h3
            exact hxs 0 (k + 1) (by omega) y B₃ rfl (by simpa using hget)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem?_cons_succ] at h1 h3
          exact ih htail i' j' (by omega) h1 h3

theorem pipePairsAdjacent_map {xs : List GRegionAbs} (f : GRegionAbs → GRegionAbs)
    (hf : ∀ A B, isFanoutPipeMainPair (f A) (f B) = isFanoutPipeMainPair A B)
    (hxs : PipePairsAdjacent xs) : PipePairsAdjacent (xs.map f) := by
  intro i j hij B₁ B₃ h1 h3
  rw [List.getElem?_map, Option.map_eq_some_iff] at h1 h3
  obtain ⟨A₁, hA₁, rfl⟩ := h1
  obtain ⟨A₃, hA₃, rfl⟩ := h3
  rw [hf]
  exact hxs i j hij A₁ A₃ hA₁ hA₃

/-! ### `substGStateFanout` Map & Commutation Lemmas -/

theorem mkFanoutMeta_map_eq_self_rel (tps : List TyParamDecl) (θ : TySubst)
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
    · exact congrArg (_ :: ·) (mkFanoutMeta_map_eq_self_rel tps θ f hmeta Bs)
    · exact mkFanoutMeta_map_eq_self_rel tps θ f hmeta Bs

private theorem interleavePairs_map_rel {α β : Type} (g : α → β) :
    ∀ (xs ys : List α), (interleavePairs xs ys).map g = interleavePairs (xs.map g) (ys.map g)
  | [], ys => by simp [interleavePairs]
  | x :: xs, [] => by simp [interleavePairs]
  | x :: xs, y :: ys => by
    simp only [interleavePairs, List.map_cons, interleavePairs_map_rel g xs ys]

theorem substGAbsListFanoutAux_map_rel (expandRefMut : Bool)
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
    · rw [List.map_append, interleavePairs_map_rel,
        hsub B₁ List.mem_cons_self, hsub B₂ (List.mem_cons_of_mem _ List.mem_cons_self),
        substGAbsListFanoutAux_map_rel expandRefMut loanOf tps θ metaList f g rest
          (fun C hC => hsub C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)))
          (fun C₁ hC₁ C₂ hC₂ => hpair C₁ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₁))
            C₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₂)))]
    · rw [List.map_append, hsub B₁ List.mem_cons_self]
      exact congrArg (_ ++ ·)
        (substGAbsListFanoutAux_map_rel expandRefMut loanOf tps θ metaList f g (B₂ :: rest)
          (fun C hC => hsub C (List.mem_cons_of_mem _ hC))
          (fun C₁ hC₁ C₂ hC₂ => hpair C₁ (List.mem_cons_of_mem _ hC₁) C₂ (List.mem_cons_of_mem _ hC₂)))
termination_by xs => xs.length

theorem substGStateFanout_substLoan (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (ℓ_new ℓ_old : LLBC.Loan) :
    substGStateFanout tps θ (Ω.substLoan ℓ_new ℓ_old) =
      (substGStateFanout tps θ Ω).substLoan ℓ_new ℓ_old := by
  let f : GRegionAbs → GRegionAbs := fun B => B.substLoan ℓ_new ℓ_old
  let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun C => C.substLoan ℓ_new ℓ_old
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧
      (f B).isFannedOut = B.isFannedOut ∧ (f B).regions = B.regions ∧
      (f B).isErased tps θ = B.isErased tps θ ∧ (f B).fanoutCount tps θ = B.fanoutCount tps θ :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  apply LLBCSharp.State.ext
  · intro id
    dsimp only [substGStateFanout]
    rw [substGStateFanoutWith_lookupIdent?, LLBCSharp.State.substLoan_apply,
      substGStateFanoutWith_lookupIdent?]
    dsimp only [GState.substLoan, GState.lookupIdent?]
    have hlook_map : (Ω.env.map fun p => (p.1, p.2.substLoan ℓ_new ℓ_old)).lookup id =
        (Ω.env.lookup id).map (GVal.substLoan ℓ_new ℓ_old) := by
      induction Ω.env with
      | nil => rfl
      | cons p ps ih =>
        cases p with
        | mk pk pv =>
          dsimp only [List.map_cons, List.lookup]
          by_cases hEq : id = pk
          · subst hEq; simp
          · have hne_pk : (id == pk) = false := beq_false_of_ne_fan hEq
            simp [List.lookup, hne_pk, ih]
    rw [hlook_map]
    cases h : Ω.env.lookup id with
    | none => rfl
    | some v =>
      simp only [Option.map_some]
      exact congrArg some (substGValWith_substLoan false (fun _ => 0) θ ℓ_new ℓ_old
        (fun h _ => by cases h) v)
  · dsimp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout, GState.substLoan,
      LLBCSharp.State.substLoan]
    rw [mkFanoutMeta_map_eq_self_rel tps θ f hmeta Ω.abs]
    apply substGAbsListFanoutAux_map_rel false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
    · intro B _
      dsimp only [substGRegionAbsFanout?]
      have her : (f B).isErased tps θ = B.isErased tps θ := rfl
      have hfan : (f B).isFannedOut = B.isFannedOut := rfl
      have hreg : (f B).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
      rw [her]
      cases B.isErased tps θ
      · simp only [Bool.false_eq_true, ↓reduceIte, hfan, hreg]
        cases B.isFannedOut
        · simp only [Bool.false_eq_true, ↓reduceIte, List.map_singleton, List.singleton_inj]
          dsimp only [substGRegionAbsOne, g, f, LLBCSharp.RegionAbs.substLoan, GRegionAbs.substLoan]
          simp only [fanoutExtraVals, fanoutMappedProjs, Bool.false_eq_true, ↓reduceIte]
          congr 1
          · simp only [List.map_map, List.append_nil]
            split
            · rw [List.map_map]
              exact List.map_congr_left fun v _ =>
                substGValWith_substLoan false (fun _ => 0) θ ℓ_new ℓ_old
                  (fun h _ => by cases h) v
            · rfl
          · congr 1
            rw [List.filterMap_map, List.map_filterMap]
            exact list_filterMap_congr_fan B.projs _ _ fun p _ =>
              substGAbsProjDedup?_substLoan tps θ ℓ_new ℓ_old p
        · simp only [↓reduceIte, List.map_map]
          apply List.map_congr_left
          rintro ⟨c, idx⟩ _
          dsimp only [substGRegionAbsOne, g, f, Function.comp_def,
            LLBCSharp.RegionAbs.substLoan, GRegionAbs.substLoan]
          simp only [fanoutExtraVals, fanoutMappedProjs, Bool.false_eq_true, ↓reduceIte]
          congr 1
          · simp only [List.map_map, List.append_nil]
            split
            · rw [List.map_map]
              exact List.map_congr_left fun v _ =>
                substGValWith_substLoan false (fun _ => 0) θ ℓ_new ℓ_old
                  (fun h _ => by cases h) v
            · rfl
          · congr 1
            rw [List.filterMap_map, List.map_filterMap]
            exact list_filterMap_congr_fan B.projs _ _ fun p _ => by
              simp only [Function.comp_def, substGAbsProjAt?_substLoan]
      · rfl
    · intro B₁ _ B₂ _; rfl

theorem substGStateFanout_updateAbsProjs_of_erased (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω.lookupAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (her : A.isErased tps θ = true) :
    substGStateFanout tps θ (Ω.updateAbsProjs A.absId projs') =
      substGStateFanout tps θ Ω := by
  have hAid : A.absId = A.absId := rfl
  let f : GRegionAbs → GRegionAbs := fun B => if B.absId == A.absId then { B with projs := projs' } else B
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧
      (f B).isFannedOut = B.isFannedOut ∧ (f B).regions = B.regions ∧
      (f B).isErased tps θ = B.isErased tps θ ∧ (f B).fanoutCount tps θ = B.fanoutCount tps θ := by
    intro B; dsimp only [f]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout, GState.updateAbsProjs]
    rw [mkFanoutMeta_map_eq_self_rel tps θ f hmeta Ω.abs]
    have hmap := substGAbsListFanoutAux_map_rel false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs)
      f id Ω.abs
      (fun B hB => by
        by_cases hEq : B.absId = A.absId
        · have hBA : B = A := mem_uniqueAbsAt_eq_fan hA huniq hB hEq
          subst hBA
          have hb : (B.absId == B.absId) = true := beq_self_eq_true _
          simp only [f, hb, ↓reduceIte, substGRegionAbsFanout?]
          have her' : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
          rw [her', her]; simp
        · dsimp only [f]
          simp only [beq_false_of_ne_fan hEq, Bool.false_eq_true, ↓reduceIte, List.map_id])
      (fun B₁ _ B₂ _ => by dsimp only [f]; split <;> split <;> rfl)
    simpa [f] using hmap

private theorem nodup_zipIdx_snd {α : Type} (xs : List α) (k₀ : Nat) :
    ((xs.zipIdx k₀).map Prod.snd).Nodup := by
  induction xs generalizing k₀ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (k₀ + 1)⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨⟨a, i⟩, hi, hpi⟩ := hm
    dsimp only at hpi
    have hge := (mem_zipIdx_fan xs (k₀ + 1) a i hi).1
    rw [hpi] at hge
    omega

theorem substGStateFanout_updateAbsProjs_of_not_erased (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω.lookupAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hner : A.isErased tps θ = false) :
    substGStateFanout tps θ (Ω.updateAbsProjs A.absId projs') =
      if A.isFannedOut then
        ((A.fanoutRegions tps θ).zipIdx.foldl
          (fun S (c, idx) =>
            S.updateAbsProjs (fanoutAbsId A.absId idx)
              (projs'.filterMap (substGAbsProjAt? tps θ c)))
          (substGStateFanout tps θ Ω))
      else
        (substGStateFanout tps θ Ω).updateAbsProjs (fanoutAbsId A.absId 0)
          (projs'.filterMap (substGAbsProjDedup? tps θ)) := by
  let f : GRegionAbs → GRegionAbs := fun B => if B.absId == A.absId then { B with projs := projs' } else B
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧
      (f B).isFannedOut = B.isFannedOut ∧ (f B).regions = B.regions ∧
      (f B).isErased tps θ = B.isErased tps θ ∧ (f B).fanoutCount tps θ = B.fanoutCount tps θ := by
    intro B; dsimp only [f]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hpair : ∀ B₁ B₂ : GRegionAbs, isFanoutPipeMainPair (f B₁) (f B₂) = isFanoutPipeMainPair B₁ B₂ := by
    intro B₁ B₂; dsimp only [f]; split <;> split <;> rfl
  have hfold : ∀ (ps : List (LLBC.RegionVar × Nat)) (S : LLBCSharp.State),
      (ps.map Prod.snd).Nodup →
      ps.foldl (fun S (c, idx) =>
        S.updateAbsProjs (fanoutAbsId A.absId idx) (projs'.filterMap (substGAbsProjAt? tps θ c))) S =
      { S with abs := S.abs.map (fun Bc =>
          match ps.find? (fun p => fanoutAbsId A.absId p.2 == Bc.absId) with
          | some (c, _) => { Bc with projs := projs'.filterMap (substGAbsProjAt? tps θ c) }
          | none => Bc) } := by
    intro ps
    induction ps with
    | nil =>
      intro S _
      rcases S with ⟨env, abs⟩
      simp
    | cons p0 ps ih =>
      intro S hnd
      rcases p0 with ⟨c0, idx0⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [List.foldl_cons, ih _ hnd.2]
      rcases S with ⟨env, abs⟩
      dsimp only [LLBCSharp.State.updateAbsProjs]
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro Bc _
      simp only [Function.comp_def, List.find?_cons]
      by_cases h0 : Bc.absId = fanoutAbsId A.absId idx0
      · have h0t : (fanoutAbsId A.absId idx0 == Bc.absId) = true := beq_iff_eq.mpr h0.symm
        have hfind_none : ps.find? (fun p => fanoutAbsId A.absId p.2 == Bc.absId) = none := by
          rw [List.find?_eq_none]
          intro p hp
          simp only [beq_iff_eq]
          intro heq
          have hj := (fanoutAbsId_inj (heq.trans h0)).2
          exact hnd.1 (hj ▸ List.mem_map_of_mem hp)
        have hBct : (Bc.absId == fanoutAbsId A.absId idx0) = true := beq_iff_eq.mpr h0
        simp only [h0t, ↓reduceIte, hBct, hfind_none]
      · have h0f : (fanoutAbsId A.absId idx0 == Bc.absId) = false :=
          beq_false_of_ne_fan (Ne.symm h0)
        have hBc0 : (Bc.absId == fanoutAbsId A.absId idx0) = false := beq_false_of_ne_fan h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte, hBc0]
  cases hfan : A.isFannedOut
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun Bc =>
      if Bc.absId == fanoutAbsId A.absId 0 then
        { Bc with projs := projs'.filterMap (substGAbsProjDedup? tps θ) }
      else Bc
    apply LLBCSharp.State.ext
    · intro _; rfl
    · dsimp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout,
        GState.updateAbsProjs, LLBCSharp.State.updateAbsProjs]
      rw [mkFanoutMeta_map_eq_self_rel tps θ f hmeta Ω.abs]
      apply substGAbsListFanoutAux_map_rel false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
      · intro B hB
        by_cases hEq : B.absId = A.absId
        · have hBA : B = A := mem_uniqueAbsAt_eq_fan hA huniq hB hEq
          subst hBA
          have hb : (B.absId == B.absId) = true := beq_self_eq_true _
          have her' : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = false := hner
          have hfan' : ({ B with projs := projs' } : GRegionAbs).isFannedOut = false := hfan
          have hreg' : ({ B with projs := projs' } : GRegionAbs).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
          simp only [f, hb, ↓reduceIte]
          dsimp only [substGRegionAbsFanout?]
          have her' : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = false := hner
          have hfan' : ({ B with projs := projs' } : GRegionAbs).isFannedOut = false := hfan
          have hreg' : ({ B with projs := projs' } : GRegionAbs).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
          rw [her', hner, hfan', hfan, hreg']
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_singleton, List.singleton_inj]
          simp only [g, substGRegionAbsOne, beq_self_eq_true, ↓reduceIte, fanoutExtraVals,
            fanoutMappedProjs]
          have hfan_f : ({ B with projs := projs' } : GRegionAbs).isFannedOut = B.isFannedOut := rfl
          simp only [hfan_f]
          rfl
        · dsimp only [f]
          rw [beq_false_of_ne_fan hEq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          symm
          apply list_map_eq_self_rel
          intro Bc hBc
          obtain ⟨j, _, hBid⟩ := mem_substGRegionAbsFanout?_absId false (fun _ => 0) tps θ _ hBc
          have hne0 : (Bc.absId == fanoutAbsId A.absId 0) = false :=
            beq_false_of_ne_fan (hBid ▸ fanoutAbsId_ne_of_fst_ne hEq)
          dsimp only [g]; rw [hne0]; rfl
      · intro B₁ _ B₂ _; exact hpair B₁ B₂
  · simp only [↓reduceIte]
    rw [hfold (A.fanoutRegions tps θ).zipIdx (substGStateFanout tps θ Ω) (nodup_zipIdx_snd _ 0)]
    let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun Bc =>
      match (A.fanoutRegions tps θ).zipIdx.find? (fun p => fanoutAbsId A.absId p.2 == Bc.absId) with
      | some (c, _) => { Bc with projs := projs'.filterMap (substGAbsProjAt? tps θ c) }
      | none => Bc
    apply LLBCSharp.State.ext
    · intro _; rfl
    · dsimp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout, GState.updateAbsProjs]
      rw [mkFanoutMeta_map_eq_self_rel tps θ f hmeta Ω.abs]
      apply substGAbsListFanoutAux_map_rel false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
      · intro B hB
        by_cases hEq : B.absId = A.absId
        · have hBA : B = A := mem_uniqueAbsAt_eq_fan hA huniq hB hEq
          subst hBA
          have hb : (B.absId == B.absId) = true := beq_self_eq_true _
          have her' : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = false := hner
          have hfan' : ({ B with projs := projs' } : GRegionAbs).isFannedOut = true := hfan
          have hreg' : ({ B with projs := projs' } : GRegionAbs).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
          simp only [f, hb, ↓reduceIte]
          dsimp only [substGRegionAbsFanout?]
          have her' : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = false := hner
          have hfan' : ({ B with projs := projs' } : GRegionAbs).isFannedOut = true := hfan
          have hreg' : ({ B with projs := projs' } : GRegionAbs).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
          rw [her', hner, hfan', hfan, hreg']
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_map]
          apply List.map_congr_left
          rintro ⟨c, idx⟩ hp_mem
          have hfind : (B.fanoutRegions tps θ).zipIdx.find?
              (fun p => fanoutAbsId B.absId p.2 == fanoutAbsId B.absId idx) = some (c, idx) := by
            clear hpair hfold hmeta f g
            have hnd := nodup_zipIdx_snd (B.fanoutRegions tps θ) 0
            generalize (B.fanoutRegions tps θ).zipIdx = ps at hp_mem hnd
            induction ps with
            | nil => cases hp_mem
            | cons p0 ps ih =>
              rcases p0 with ⟨c0, idx0⟩
              simp only [List.map_cons, List.nodup_cons] at hnd
              rw [List.find?_cons]
              rcases List.mem_cons.mp hp_mem with h_eq | hp_tail
              · cases h_eq; simp
              · have hne0 : idx0 ≠ idx := fun h => hnd.1 (h ▸ List.mem_map_of_mem hp_tail)
                have hf0 : (fanoutAbsId B.absId idx0 == fanoutAbsId B.absId idx) = false :=
                  beq_false_of_ne_fan (fanoutAbsId_ne_of_snd_ne hne0)
                simp [hf0, ih hp_tail hnd.2]
          have hfan_f : ({ B with projs := projs' } : GRegionAbs).isFannedOut = B.isFannedOut := rfl
          simp only [Function.comp_def, g, substGRegionAbsOne, hfind, fanoutExtraVals, fanoutMappedProjs,
            Bool.false_eq_true, ↓reduceIte, hfan_f]
        · dsimp only [f]
          rw [beq_false_of_ne_fan hEq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          symm
          apply list_map_eq_self_rel
          intro Bc hBc
          obtain ⟨j, _, hBid⟩ := mem_substGRegionAbsFanout?_absId false (fun _ => 0) tps θ _ hBc
          have hnone : (A.fanoutRegions tps θ).zipIdx.find?
              (fun p => fanoutAbsId A.absId p.2 == Bc.absId) = none := by
            rw [List.find?_eq_none]
            intro p _
            simp only [beq_iff_eq]
            intro heq
            exact hEq (fanoutAbsId_inj (heq.trans hBid)).1.symm
          simp [g, hnone]
      · intro B₁ _ B₂ _; exact hpair B₁ B₂

/-! ### `substSymB` Helpers & Fan-Out Commutation -/

private theorem mem_of_lookup_eq_some_fan {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List (α × β)) {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by cases h
  | (k', v') :: rest, k, v, h => by
    simp only [List.lookup] at h
    by_cases hkk : k == k'
    · have heq : k = k' := beq_iff_eq.mp hkk
      subst heq
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have hkf : (k == k') = false := Bool.eq_false_iff.mpr hkk
      simp only [hkf] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some_fan rest h)

private theorem assocSet_lookup_fan {id id' : LLBCSharp.Ident} {v : GVal}
    (env : List (LLBCSharp.Ident × GVal)) :
    (assocSet id v env).lookup id' = if id' == id then some v else env.lookup id' := by
  induction env with
  | nil =>
    simp only [assocSet, List.lookup]
    cases (id' == id) <;> rfl
  | cons p ps ih =>
    rcases p with ⟨k, w⟩
    simp only [assocSet]
    by_cases hkid : (k == id) = true
    · have heq : k = id := beq_iff_eq.mp hkid
      subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.lookup]
      by_cases h' : (id' == k) = true
      · simp [h']
      · simp [Bool.eq_false_iff.mpr h']
    · have hkf : (k == id) = false := Bool.eq_false_iff.mpr hkid
      simp only [hkf, Bool.false_eq_true, ↓reduceIte, List.lookup]
      by_cases h' : (id' == k) = true
      · have heq : id' = k := beq_iff_eq.mp h'
        subst heq
        have hne : (id' == id) = false := hkf
        simp [hne]
      · have hf' : (id' == k) = false := Bool.eq_false_iff.mpr h'
        simp [hf', ih]

private theorem gVal_substSymB_of_noSymB_fan (σ_new σ_old : LLBCSharp.SymId) :
    ∀ (v : GVal), v.noSymB σ_old = true → v.substSymB σ_new σ_old = v
  | .lit _, _ | .unit, _ | .bot _, _ | .ignored _, _ | .sym _ _, _
  | .loanMut _ _, _ | .borrowShr _ _, _ | .resBorrowMut _ _, _ => rfl
  | .symB σ τ, hv => by
    simp only [GVal.noSymB, bne_iff_ne] at hv
    simp [GVal.substSymB, beq_false_of_ne_fan hv]
  | .borrowMut ℓ v, hv => congrArg (GVal.borrowMut ℓ) (gVal_substSymB_of_noSymB_fan σ_new σ_old v hv)
  | .loanShr ℓ v, hv => congrArg (GVal.loanShr ℓ) (gVal_substSymB_of_noSymB_fan σ_new σ_old v hv)
  | .pair v₀ v₁, hv => by
    simp only [GVal.noSymB, Bool.and_eq_true] at hv
    simp [GVal.substSymB, gVal_substSymB_of_noSymB_fan σ_new σ_old v₀ hv.1,
      gVal_substSymB_of_noSymB_fan σ_new σ_old v₁ hv.2]
  | .left v τ₁, hv => congrArg (fun w => GVal.left w τ₁) (gVal_substSymB_of_noSymB_fan σ_new σ_old v hv)
  | .right τ₀ v, hv => congrArg (GVal.right τ₀) (gVal_substSymB_of_noSymB_fan σ_new σ_old v hv)

private theorem gVal_noSymB_of_not_containsSym_fan (σ : LLBCSharp.SymId) :
    ∀ (v : GVal), v.containsSym σ = false → v.noSymB σ = true
  | .lit _, _ | .unit, _ | .bot _, _ | .ignored _, _
  | .loanMut _ _, _ | .borrowShr _ _, _ | .resBorrowMut _ _, _ => rfl
  | .sym _ _, _ => rfl
  | .symB σ' _, h => by
    simp only [GVal.containsSym] at h
    exact bne_iff_ne.mpr fun heq => by subst heq; simp at h
  | .borrowMut _ v, h | .loanShr _ v, h | .left v _, h | .right _ v, h =>
    gVal_noSymB_of_not_containsSym_fan σ v h
  | .pair v₀ v₁, h => by
    simp only [GVal.containsSym, Bool.or_eq_false_iff] at h
    simp [GVal.noSymB, gVal_noSymB_of_not_containsSym_fan σ v₀ h.1,
      gVal_noSymB_of_not_containsSym_fan σ v₁ h.2]

private theorem gVal_updateVal?_sym_of_substSymB_fan (θ : TySubst)
    (σ_new σ_old : LLBCSharp.SymId) (τ : GTy)
    (hb : (substGTySym θ τ).hasBorrows = false) :
    ∀ (vh : GHole) {v v_bot : GVal},
      GHole.lookupVal? v vh = some (.symB σ_old τ) →
      GHole.updateVal? v vh (.bot τ) = some v_bot →
      v_bot.containsSym σ_old = false →
      ∃ v_sym,
        GHole.updateVal? v vh (.sym σ_new τ) = some v_sym ∧
        substGValWith false (fun _ => 0) θ (v.substSymB σ_new σ_old) =
          substGValWith false (fun _ => 0) θ v_sym := by
  intro vh
  induction vh with
  | hole =>
    intro v _ hlook _ _
    simp only [GHole.lookupVal?, Option.some.injEq] at hlook
    subst hlook
    refine ⟨.sym σ_new τ, rfl, ?_⟩
    simp only [GVal.substSymB, beq_self_eq_true, ↓reduceIte, substGValWith, hb]
    rfl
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
        have hno₁ := gVal_substSymB_of_noSymB_fan σ_new σ_old v₁
          (gVal_noSymB_of_not_containsSym_fan σ_old v₁ hns.2)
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
        have hno₀ := gVal_substSymB_of_noSymB_fan σ_new σ_old v₀
          (gVal_noSymB_of_not_containsSym_fan σ_old v₀ hns.1)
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

theorem gState_unpack_substSymBAt_fan {Ω : GState}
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
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨v₀, hid, hvh⟩ := hlook
    cases hupd : Ω.updateHole? (.inVar id vh) (.bot τ) with
    | none => rw [hupd] at hunique; cases hunique
    | some Ω_bot =>
      rw [hupd] at hunique
      simp only [Option.map_some, Option.some.injEq] at hunique
      simp only [GState.updateHole?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
      obtain ⟨v₁, hid₁, v₀_bot, hvh_upd, rfl⟩ := hupd
      rw [hid] at hid₁; cases hid₁
      simp only [GState.hasNoEnvOrValsSym, Bool.and_eq_true, List.all_eq_true, Prod.forall] at hunique
      have hbot_mem : (id, v₀_bot) ∈ (Ω.setIdent id v₀_bot).env := by
        have hlk : (Ω.setIdent id v₀_bot).lookupIdent? id = some v₀_bot := by
          dsimp only [GState.setIdent, GState.lookupIdent?]
          rw [assocSet_lookup_fan]; simp
        exact mem_of_lookup_eq_some_fan _ hlk
      refine ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, hvh_upd, ?_, ?_, ?_⟩
      · have hno := hunique.1 id v₀_bot hbot_mem
        exact Bool.eq_false_iff.mpr fun h => by simp [h] at hno
      · intro id' w hne hid'
        have hnef : (id' == id) = false := beq_false_of_ne_fan hne
        have hlk' : (Ω.setIdent id v₀_bot).lookupIdent? id' = some w := by
          dsimp only [GState.setIdent, GState.lookupIdent?]
          rw [assocSet_lookup_fan, hnef]
          exact hid'
        have hno := hunique.1 id' w (mem_of_lookup_eq_some_fan _ hlk')
        exact Bool.eq_false_iff.mpr fun h => by simp [h] at hno
      · intro A hA v hv
        have hno := hunique.2 A hA v hv
        exact Bool.eq_false_iff.mpr fun h => by simp [h] at hno

private theorem symBorrowsValidFor_of_noSymB_fan (θ : TySubst) (σ_old : LLBCSharp.SymId) :
    ∀ (v : GVal), v.noSymB σ_old = true → v.symBorrowsValidFor false θ σ_old = true
  | .lit _, _ | .unit, _ | .bot _, _ | .ignored _, _ | .sym _ _, _
  | .loanMut _ _, _ | .borrowShr _ _, _ | .resBorrowMut _ _, _ => rfl
  | .symB σ τ, hv => by
    simp only [GVal.noSymB, bne_iff_ne] at hv
    simp [GVal.symBorrowsValidFor, beq_false_of_ne_fan hv]
  | .borrowMut _ v, hv | .loanShr _ v, hv | .left v _, hv | .right _ v, hv =>
    symBorrowsValidFor_of_noSymB_fan θ σ_old v hv
  | .pair v₀ v₁, hv => by
    simp only [GVal.noSymB, Bool.and_eq_true] at hv
    simp [GVal.symBorrowsValidFor,
      symBorrowsValidFor_of_noSymB_fan θ σ_old v₀ hv.1,
      symBorrowsValidFor_of_noSymB_fan θ σ_old v₁ hv.2]

private theorem symBorrowsValidFor_of_valHole_fan (θ : TySubst) (σ_old : LLBCSharp.SymId)
    (τ : GTy) (hnoExp : (substGTySym θ τ).hasBorrows = true) :
    ∀ (vh : GHole) {v v_bot : GVal},
      GHole.lookupVal? v vh = some (.symB σ_old τ) →
      GHole.updateVal? v vh (.bot τ) = some v_bot →
      v_bot.containsSym σ_old = false →
      v.symBorrowsValidFor false θ σ_old = true := by
  intro vh
  induction vh with
  | hole =>
    intro v _ hlook _ _
    simp only [GHole.lookupVal?, Option.some.injEq] at hlook
    subst hlook
    simp [GVal.symBorrowsValidFor, hnoExp]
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
        simp [GVal.symBorrowsValidFor, ih hlook hu hns.1,
          symBorrowsValidFor_of_noSymB_fan θ σ_old v₁ (gVal_noSymB_of_not_containsSym_fan σ_old v₁ hns.2)]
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
        simp [GVal.symBorrowsValidFor,
          symBorrowsValidFor_of_noSymB_fan θ σ_old v₀ (gVal_noSymB_of_not_containsSym_fan σ_old v₀ hns.1),
          ih hlook hu hns.2]
    | _ => simp [GHole.lookupVal?] at hlook
  | sumLeft vh _ ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | left w _ =>
      dsimp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? w vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some w_bot =>
        rw [hu] at hupd; cases hupd
        dsimp only [GVal.symBorrowsValidFor]
        exact ih hlook hu hns
    | _ => simp [GHole.lookupVal?] at hlook
  | sumRight _ vh ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | right _ w =>
      dsimp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? w vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some w_bot =>
        rw [hu] at hupd; cases hupd
        dsimp only [GVal.symBorrowsValidFor]
        exact ih hlook hu hns
    | _ => simp [GHole.lookupVal?] at hlook
  | borrowMut _ vh ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | borrowMut _ w =>
      dsimp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? w vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some w_bot =>
        rw [hu] at hupd; cases hupd
        dsimp only [GVal.symBorrowsValidFor]
        exact ih hlook hu hns
    | _ => simp [GHole.lookupVal?] at hlook
  | loanShr _ vh ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | loanShr _ w =>
      dsimp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? w vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some w_bot =>
        rw [hu] at hupd; cases hupd
        dsimp only [GVal.symBorrowsValidFor]
        exact ih hlook hu hns
    | _ => simp [GHole.lookupVal?] at hlook
  | inVar _ _ | inAbs _ _ _ =>
    intro _ _ hlook; simp [GHole.lookupVal?] at hlook

private theorem find?_implicitRegion_eq_self_fan {tps : List TyParamDecl}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp tp' : TyParamDecl} {r : LLBC.RegionVar}
    (htp : tp ∈ tps) (hr : tp.implicitRegion = some r)
    (hfind : tps.find? (fun x => x.implicitRegion == some r) = some tp') :
    tp'.id = tp.id := by
  have hmem := List.mem_of_find?_eq_some hfind
  have hbeq : (tp'.implicitRegion == some r) = true :=
    List.find?_some (p := fun x : TyParamDecl => x.implicitRegion == some r) hfind
  have hr' : tp'.implicitRegion = some r := beq_iff_eq.mp hbeq
  exact Classical.byContradiction fun hne =>
    himp_uniq tp htp tp' hmem hne (by simp [hr]) (hr'.trans hr.symm)

private theorem mapRegion_of_tp_fan {tps : List TyParamDecl} {θ : TySubst}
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
    have hid := find?_implicitRegion_eq_self_fan himp_uniq htp hr hf
    simp [substGTySym, substGTy, hid]

private theorem toSymbolicTy_hasBorrows_eq_fan (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).hasBorrows = τ.hasBorrows := by
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows, ih₀, ih₁]
  | unsafeCell _ ih =>
    simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows] using ih
  | adt _ => rfl

private theorem substGTySym_adt_hasBorrows_false_fan {s : GAdtSpec} {θ : TySubst}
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
private theorem llbc_hasNoRegions_eq_allRegions_nil_fan :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).hasNoRegions = true → τ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions, Bool.and_eq_true] at h
    simp [LLBC.Ty.allRegions, llbc_hasNoRegions_eq_allRegions_nil_fan τ₀ h.1,
      llbc_hasNoRegions_eq_allRegions_nil_fan τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions] at h
  | .rawPtr τ₀, h => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions] at h
    simp [LLBC.Ty.allRegions]
  | .unsafeCell τ₀, h => by
    simp [LLBC.Ty.allRegions, llbc_hasNoRegions_eq_allRegions_nil_fan τ₀ h]
  | .adt s, h => llbcAdt_hasNoRegions_eq_allRegions_nil_fan s h
private theorem llbcAdt_hasNoRegions_eq_allRegions_nil_fan :
    ∀ (s : LLBC.AdtSpec), (LLBCSharp.toSymbolicTy (.adt s)).hasNoRegions = true → s.allRegions = []
  | .mk nm args szm1 m fr rs bms, h => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions, LLBCSharp.llbcAdtHasNoRegions,
      Bool.and_eq_true, List.isEmpty_iff] at h
    simp only [LLBC.AdtSpec.allRegions, h.1, List.nil_append]
    exact llbcList_hasNoRegions_eq_allRegions_nil_fan2 args h.2
private theorem llbcList_hasNoRegions_eq_allRegions_nil_fan2 :
    ∀ (l : LLBC.TyList), LLBCSharp.llbcListHasNoRegions l = true → l.allRegions = []
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [LLBCSharp.llbcListHasNoRegions, Bool.and_eq_true] at h
    have hhd : (LLBCSharp.toSymbolicTy hd).hasNoRegions = true := by
      have : ∀ t : LLBC.Ty, (LLBCSharp.toSymbolicTy t).hasNoRegions = LLBCSharp.llbcHasNoRegions t := by
        intro t
        induction t with
        | bool | int | unit | ref _ _ | refMut _ _ => rfl
        | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
          simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions, LLBCSharp.llbcHasNoRegions, ih₀, ih₁]
        | rawPtr _ ih | unsafeCell _ ih =>
          simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions, LLBCSharp.llbcHasNoRegions] using ih
        | adt _ => rfl
      rw [this]; exact h.1
    simp [LLBC.TyList.allRegions, llbc_hasNoRegions_eq_allRegions_nil_fan hd hhd,
      llbcList_hasNoRegions_eq_allRegions_nil_fan2 tl h.2]
end

private theorem toSymbolicTy_allRegions_eq_fan :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).allRegions = τ.allRegions
  | .bool | .int | .unit | .adt _ => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      toSymbolicTy_allRegions_eq_fan τ₀, toSymbolicTy_allRegions_eq_fan τ₁]
  | .ref r τ₀ | .refMut r τ₀ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      toSymbolicTy_allRegions_eq_fan τ₀]
  | .rawPtr τ₀ | .unsafeCell τ₀ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      toSymbolicTy_allRegions_eq_fan τ₀]

mutual
private theorem allRegionsGen_list_mapRegion_empty_fan {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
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
      dsimp only [substGTySym]; rw [toSymbolicTy_hasBorrows_eq_fan]; exact hb.1
    rcases hr with hr₀ | hr₁
    · exact allRegionsGen_mapRegion_empty_fan hval himp_uniq τ hnr.1 hb₀ r hr₀
    · exact allRegionsGen_list_mapRegion_empty_fan hval himp_uniq τs hnr.2 hb.2 r hr₁

private theorem allRegionsGen_adt_mapRegion_empty_fan {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ (s : GAdtSpec), s.noRawPtrRegionsStrictGen tps = true →
      (substGTySym θ (.adt s)).hasBorrows = false →
      ∀ r ∈ s.allRegionsGen tps, mapRegion tps θ r = []
  | .mk nm args szm1 m fr se sy cp rs bms, hnr, hb, r, hr => by
    obtain ⟨hrs, hargs⟩ := substGTySym_adt_hasBorrows_false_fan hb
    dsimp only [GAdtSpec.noRawPtrRegionsStrictGen] at hnr
    simp only [GAdtSpec.allRegionsGen] at hr
    change r ∈ rs ++ args.allRegionsGen tps at hr
    have hrs' : rs = [] := hrs
    rw [hrs', List.nil_append] at hr
    exact allRegionsGen_list_mapRegion_empty_fan hval himp_uniq args hnr hargs r hr

private theorem allRegionsGen_mapRegion_empty_fan {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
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
    · exact allRegionsGen_mapRegion_empty_fan hval himp_uniq τ₀ hnr.1 hb.1 r hr₀
    · exact allRegionsGen_mapRegion_empty_fan hval himp_uniq τ₁ hnr.2 hb.2 r hr₁
  | .ref _ _, _, hb, _, _ => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] at hb
  | .refMut _ _, _, hb, _, _ => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] at hb
  | .unsafeCell τ₀, hnr, hb, r, hr =>
    allRegionsGen_mapRegion_empty_fan hval himp_uniq τ₀ hnr hb r hr
  | .adt s, hnr, hb, r, hr =>
    allRegionsGen_adt_mapRegion_empty_fan hval himp_uniq s hnr hb r hr
  | .tvar α, _, hb, r, hr => by
    dsimp only [GTy.allRegionsGen] at hr
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at hr; cases hr
    | some tp =>
      rw [hf] at hr
      have htp : tp ∈ tps := List.mem_of_find?_eq_some hf
      have hid : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun x : TyParamDecl => x.id == α) hf)
      cases hnb : tp.noBorrows with
      | true => simp only [hnb, ↓reduceIte] at hr; cases hr
      | false =>
        cases him : tp.implicitRegion with
        | none => simp only [hnb, Bool.false_eq_true, ↓reduceIte, him] at hr; cases hr
        | some r_tp =>
          simp only [hnb, Bool.false_eq_true, ↓reduceIte, him, List.mem_singleton] at hr
          subst hr
          rw [mapRegion_of_tp_fan himp_uniq htp him]
          have hnr_c : (substGTySym θ (.tvar tp.id)).noRawPtrRegions = true := (hval tp htp).2.2.2.1
          have hb' : (substGTySym θ (.tvar tp.id)).hasBorrows = false := by simpa [hid] using hb
          have hnoreg := hasNoRegions_of_hasBorrows_false_of_noRawPtrRegions _ hb' hnr_c
          dsimp only [substGTySym, substGTy] at hnoreg ⊢
          rw [toSymbolicTy_allRegions_eq_fan]
          exact llbc_hasNoRegions_eq_allRegions_nil_fan (θ tp.id) hnoreg
end

private theorem gAbsProj_substSymB_of_not_containsSym_fan (σ_new σ_old : LLBCSharp.SymId) :
    ∀ (p : GAbsProj), p.containsSym σ_old = false → p.substSymB σ_new σ_old = p
  | .projBorrows σ τ R, h => by
    simp only [GAbsProj.containsSym] at h
    simp [GAbsProj.substSymB, beq_false_of_ne_fan (show σ ≠ σ_old from fun heq => by subst heq; simp at h)]
  | .projLoans σ τ R, h => by
    simp only [GAbsProj.containsSym] at h
    simp [GAbsProj.substSymB, beq_false_of_ne_fan (show σ ≠ σ_old from fun heq => by subst heq; simp at h)]
  | .pendingProjLoans _ _ _, _ | .pendingProjBorrows _ _ _, _ => rfl

theorem substGStateFanout_substSymB_regime1 {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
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
    (substGStateFanout tps θ Ω).update (substGHoleFanout h) (.sym σ_new (substGTySym θ τ)) =
      some (substGStateFanout tps θ (Ω.substSymB σ_new σ_old)) := by
  obtain ⟨rootId, vh, v₀, v₀_bot, rfl, hid, hvh, hvh_upd, hbot_ns, hother_ns, habs_ns⟩ :=
    gState_unpack_substSymBAt_fan hlook hnotInAbs hunique
  obtain ⟨v₀_sym, hv₀_upd, hv₀_eq⟩ :=
    gVal_updateVal?_sym_of_substSymB_fan θ σ_new σ_old τ hb vh hvh hvh_upd hbot_ns
  have hupd_g : Ω.updateHole? (.inVar rootId vh) (.sym σ_new τ) = some (Ω.setIdent rootId v₀_sym) := by
    simp [GState.updateHole?, hid, hv₀_upd]
  have hupd_c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her
    (GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs) hupd_g
  have hsym_c : substGValWith false (fun _ => 0) θ (.sym σ_new τ) = .sym σ_new (substGTySym θ τ) := rfl
  rw [hsym_c] at hupd_c
  dsimp only [substGStateFanout]
  rw [hupd_c]
  congr 1
  apply LLBCSharp.State.ext
  · intro id'
    rw [substGStateFanoutWith_lookupIdent?, substGStateFanoutWith_lookupIdent?]
    dsimp only [GState.substSymB, GState.setIdent, GState.lookupIdent?] at hid ⊢
    have hlook_map : (Ω.env.map fun p => (p.1, p.2.substSymB σ_new σ_old)).lookup id' =
        (Ω.env.lookup id').map (GVal.substSymB σ_new σ_old) := by
      induction Ω.env with
      | nil => rfl
      | cons p ps ih =>
        cases p with
        | mk pk pv =>
          dsimp only [List.map_cons, List.lookup]
          by_cases hEq : id' = pk
          · subst hEq; simp
          · have hne_pk : (id' == pk) = false := beq_false_of_ne_fan hEq
            simp [List.lookup, hne_pk, ih]
    rw [hlook_map, assocSet_lookup_fan]
    by_cases heq : id' = rootId
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, hid, Option.map_some]
      exact congrArg some hv₀_eq.symm
    · have hnef : (id' == rootId) = false := beq_false_of_ne_fan heq
      simp only [hnef, Bool.false_eq_true, ↓reduceIte]
      cases hl' : Ω.env.lookup id' with
      | none => rfl
      | some w =>
        have hns := hother_ns id' w heq hl'
        simp only [Option.map_some]
        rw [gVal_substSymB_of_noSymB_fan σ_new σ_old w (gVal_noSymB_of_not_containsSym_fan σ_old w hns)]
  · dsimp only [substGStateFanoutWith, substGAbsListFanout, GState.setIdent, GState.substSymB]
    let f : GRegionAbs → GRegionAbs := fun B => B.substSymB σ_new σ_old
    have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧
        (f B).isFannedOut = B.isFannedOut ∧ (f B).regions = B.regions ∧
        (f B).isErased tps θ = B.isErased tps θ ∧ (f B).fanoutCount tps θ = B.fanoutCount tps θ :=
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [mkFanoutMeta_map_eq_self_rel tps θ f hmeta Ω.abs]
    have hmap := substGAbsListFanoutAux_map_rel false (fun _ => 0) tps θ
      (mkFanoutMeta tps θ Ω.abs) f (fun x => x) Ω.abs
      (fun A hA => by
        dsimp only [substGRegionAbsFanout?]
        have herA : (f A).isErased tps θ = A.isErased tps θ := rfl
        have hfanA : (f A).isFannedOut = A.isFannedOut := rfl
        have hregA : (f A).fanoutRegions tps θ = A.fanoutRegions tps θ := rfl
        rw [herA]
        cases A.isErased tps θ
        · simp only [Bool.false_eq_true, ↓reduceIte, hfanA, hregA]
          have hvals_eq : A.vals.map (GVal.substSymB σ_new σ_old) = A.vals :=
            list_map_eq_self_rel fun v hv =>
              gVal_substSymB_of_noSymB_fan σ_new σ_old v
                (gVal_noSymB_of_not_containsSym_fan σ_old v (habs_ns A hA v hv))
          have hprojs_sub_eq : A.projs.filterMap (fun p => substGAbsProjDedup? tps θ (p.substSymB σ_new σ_old)) =
              A.projs.filterMap (substGAbsProjDedup? tps θ) := by
            exact list_filterMap_congr_fan A.projs _ _ fun p hp => by
              by_cases hc : p.containsSym σ_old
              · obtain ⟨_, _, hpregs⟩ := hprojsTy A hA p hp hc
                have hmap_emp : ∀ r ∈ p.regions, mapRegion tps θ r = [] := fun r hr =>
                  allRegionsGen_mapRegion_empty_fan hval himp_uniq τ hnr hb r (hpregs r hr)
                have hR_emp : ((p.regions.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = true := by
                  rw [flatMap_mapRegionDedup_eraseDups_isEmpty, List.isEmpty_iff, List.flatMap_eq_nil_iff]
                  exact hmap_emp
                cases p with
                | projBorrows _ _ R | projLoans _ _ R =>
                  dsimp only [GAbsProj.regions] at hR_emp
                  simp [GAbsProj.substSymB, substGAbsProjDedup?, hR_emp]
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                  simp [GAbsProj.containsSym] at hc
              · rw [gAbsProj_substSymB_of_not_containsSym_fan σ_new σ_old p (Bool.eq_false_iff.mpr hc)]
          have hprojsAt_eq : ∀ c, A.projs.filterMap (fun p => substGAbsProjAt? tps θ c (p.substSymB σ_new σ_old)) =
              A.projs.filterMap (substGAbsProjAt? tps θ c) := fun c => by
            exact list_filterMap_congr_fan A.projs _ _ fun p hp => by
              by_cases hc : p.containsSym σ_old
              · obtain ⟨_, _, hpregs⟩ := hprojsTy A hA p hp hc
                have hmap_emp : ∀ r ∈ p.regions, mapRegion tps θ r = [] := fun r hr =>
                  allRegionsGen_mapRegion_empty_fan hval himp_uniq τ hnr hb r (hpregs r hr)
                have hR_nil : p.regions.flatMap (mapRegion tps θ) = [] :=
                  List.flatMap_eq_nil_iff.mpr hmap_emp
                cases p with
                | projBorrows _ _ R | projLoans _ _ R =>
                  dsimp only [GAbsProj.regions] at hR_nil
                  simp [GAbsProj.substSymB, substGAbsProjAt?, hR_nil]
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                  simp [GAbsProj.containsSym] at hc
              · rw [gAbsProj_substSymB_of_not_containsSym_fan σ_new σ_old p (Bool.eq_false_iff.mpr hc)]
          cases A.isFannedOut
          · simp only [Bool.false_eq_true, ↓reduceIte, List.map_singleton, List.singleton_inj]
            dsimp only [substGRegionAbsOne, f, GRegionAbs.substSymB, fanoutExtraVals, fanoutMappedProjs]
            simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
            have hvm : List.map (substGValWith false (fun _ => 0) θ) (A.vals.map (GVal.substSymB σ_new σ_old)) =
                List.map (substGValWith false (fun _ => 0) θ) A.vals := by rw [hvals_eq]
            congr 1
            simpa [List.filterMap_map, Function.comp_def] using hprojs_sub_eq
          · simp only [↓reduceIte, List.map_map]
            apply List.map_congr_left
            rintro ⟨c, idx⟩ _
            dsimp only [substGRegionAbsOne, f, GRegionAbs.substSymB, fanoutExtraVals, fanoutMappedProjs]
            simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
            have hvm : List.map (substGValWith false (fun _ => 0) θ) (A.vals.map (GVal.substSymB σ_new σ_old)) =
                List.map (substGValWith false (fun _ => 0) θ) A.vals := by rw [hvals_eq]
            congr 1
            · split
              · exact hvm
              · rfl
            · rw [List.filterMap_map]
              exact hprojsAt_eq c
        · rfl)
      (fun B₁ _ B₂ _ => rfl)
    simpa [f] using hmap.symm

theorem substGStateFanout_substSymB_regime3 (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {h : GHole} (σ_new σ_old : LLBCSharp.SymId) {τ : GTy}
    (hlook : Ω.lookupHole? h = some (.symB σ_old τ)) (hnotInAbs : h.insideAbs = false)
    (hunique : (Ω.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true)
    (hhb : (substGTySym θ τ).hasBorrows = true) :
    substGStateFanout tps θ (Ω.substSymB σ_new σ_old) =
      (substGStateFanout tps θ Ω).substSymB σ_new σ_old := by
  obtain ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, hvh_upd, hbot_ns, hother_ns, habs_ns⟩ :=
    gState_unpack_substSymBAt_fan hlook hnotInAbs hunique
  let f : GRegionAbs → GRegionAbs := fun B => B.substSymB σ_new σ_old
  let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun C => C.substSymB σ_new σ_old
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧
      (f B).isFannedOut = B.isFannedOut ∧ (f B).regions = B.regions ∧
      (f B).isErased tps θ = B.isErased tps θ ∧ (f B).fanoutCount tps θ = B.fanoutCount tps θ :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  apply LLBCSharp.State.ext
  · intro id'
    dsimp only [substGStateFanout]
    rw [substGStateFanoutWith_lookupIdent?, LLBCSharp.State.substSymB_apply, substGStateFanoutWith_lookupIdent?]
    dsimp only [GState.substSymB, GState.lookupIdent?] at hid ⊢
    have hlook_map : (Ω.env.map fun p => (p.1, p.2.substSymB σ_new σ_old)).lookup id' =
        (Ω.env.lookup id').map (GVal.substSymB σ_new σ_old) := by
      induction Ω.env with
      | nil => rfl
      | cons p ps ih =>
        cases p with
        | mk pk pv =>
          dsimp only [List.map_cons, List.lookup]
          by_cases hEq : id' = pk
          · subst hEq; simp
          · have hne_pk : (id' == pk) = false := beq_false_of_ne_fan hEq
            simp [List.lookup, hne_pk, ih]
    rw [hlook_map]
    by_cases heq : id' = id
    · subst heq
      rw [hid, Option.map_some, Option.map_some, Option.map_some]
      exact congrArg some (substGValWith_substSymB false (fun _ => 0) θ σ_new σ_old
        (symBorrowsValidFor_of_valHole_fan θ σ_old τ hhb vh hvh hvh_upd hbot_ns))
    · cases hl' : Ω.env.lookup id' with
      | none => rfl
      | some w =>
        have hns := hother_ns id' w heq hl'
        have hno := gVal_noSymB_of_not_containsSym_fan σ_old w hns
        have hsb := symBorrowsValidFor_of_noSymB_fan θ σ_old w hno
        rw [Option.map_some, Option.map_some, Option.map_some]
        exact congrArg some (substGValWith_substSymB false (fun _ => 0) θ σ_new σ_old hsb)
  · dsimp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout,
      GState.substSymB, LLBCSharp.State.substSymB]
    rw [mkFanoutMeta_map_eq_self_rel tps θ f hmeta Ω.abs]
    apply substGAbsListFanoutAux_map_rel false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
    · intro A hA
      dsimp only [substGRegionAbsFanout?]
      have herA : (f A).isErased tps θ = A.isErased tps θ := rfl
      have hfanA : (f A).isFannedOut = A.isFannedOut := rfl
      have hregA : (f A).fanoutRegions tps θ = A.fanoutRegions tps θ := rfl
      rw [herA]
      cases A.isErased tps θ
      · simp only [Bool.false_eq_true, ↓reduceIte, hfanA, hregA]
        have hvals_sb : ∀ v ∈ A.vals,
            substGValWith false (fun _ => 0) θ (v.substSymB σ_new σ_old) =
              (substGValWith false (fun _ => 0) θ v).substSymB σ_new σ_old := fun v hv =>
          substGValWith_substSymB false (fun _ => 0) θ σ_new σ_old
            (symBorrowsValidFor_of_noSymB_fan θ σ_old v (gVal_noSymB_of_not_containsSym_fan σ_old v (habs_ns A hA v hv)))
        have hprojs_sub_sb : ∀ p : GAbsProj,
            substGAbsProjDedup? tps θ (p.substSymB σ_new σ_old) =
              (substGAbsProjDedup? tps θ p).map (LLBCSharp.AbsProj.substSymB σ_new σ_old) :=
          substGAbsProjDedup?_substSymB tps θ σ_new σ_old
        cases A.isFannedOut
        · simp only [Bool.false_eq_true, ↓reduceIte, List.map_singleton, List.singleton_inj]
          dsimp only [substGRegionAbsOne, f, g, GRegionAbs.substSymB, LLBCSharp.RegionAbs.substSymB,
            fanoutExtraVals, fanoutMappedProjs]
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil,
            List.map_map, List.filterMap_map, List.map_filterMap]
          congr 1
          · split
            · rw [List.map_map]
              exact List.map_congr_left fun v hv => hvals_sb v hv
            · rfl
          · exact list_filterMap_congr_fan A.projs _ _ fun p _ => by
              simp only [Function.comp_def, hprojs_sub_sb p]
        · simp only [↓reduceIte, List.map_map]
          apply List.map_congr_left
          rintro ⟨c, idx⟩ _
          dsimp only [substGRegionAbsOne, f, g, Function.comp_def, GRegionAbs.substSymB,
            LLBCSharp.RegionAbs.substSymB, fanoutExtraVals, fanoutMappedProjs]
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil,
            List.map_map, List.filterMap_map, List.map_filterMap]
          congr 1
          · split
            · rw [List.map_map]
              exact List.map_congr_left fun v hv => hvals_sb v hv
            · rfl
          · exact list_filterMap_congr_fan A.projs _ _ fun p _ => by
              simp only [Function.comp_def, substGAbsProjAt?_substSymB tps θ c σ_new σ_old p]
      · rfl
    · intro B₁ _ B₂ _; rfl

private theorem interleavePairs_perm_fan {α : Type} :
    ∀ (xs ys : List α), (interleavePairs xs ys).Perm (xs ++ ys)
  | [], ys => by simp [interleavePairs]
  | x :: xs, [] => by simp [interleavePairs]
  | x :: xs, y :: ys => by
    simp only [interleavePairs]
    have hcons : (x :: y :: interleavePairs xs ys).Perm (x :: (xs ++ y :: ys)) := by
      refine List.Perm.cons x ?_
      have ih := interleavePairs_perm_fan xs ys
      exact List.Perm.trans (List.Perm.cons y ih) List.perm_middle.symm
    exact hcons

private theorem substGAbsListFanoutAux_perm_flatMap_fan (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) :
    ∀ xs : List GRegionAbs,
      (substGAbsListFanoutAux false (fun _ => 0) tps θ metaList xs).Perm
        (xs.flatMap (substGRegionAbsFanout? false (fun _ => 0) tps θ metaList))
  | [] => .nil
  | [B] => by simp [substGAbsListFanoutAux]
  | B₁ :: B₂ :: rest => by
    simp only [substGAbsListFanoutAux, List.flatMap_cons]
    split
    · have ih := substGAbsListFanoutAux_perm_flatMap_fan tps θ metaList rest
      exact List.Perm.trans (List.Perm.append (interleavePairs_perm_fan _ _) ih) (by simp [List.Perm.refl])
    · have ih := substGAbsListFanoutAux_perm_flatMap_fan tps θ metaList (B₂ :: rest)
      simpa only [List.flatMap_cons] using List.Perm.append_left _ ih
termination_by xs => xs.length

private theorem find?_eq_of_perm_nodup_fan {α : Type} (p : α → Bool) :
    ∀ {xs ys : List α}, xs.Perm ys →
      (∀ a ∈ xs, ∀ b ∈ xs, p a = true → p b = true → a = b) →
      xs.find? p = ys.find? p := by
  intro xs ys hp hnd
  cases hf : xs.find? p with
  | none =>
    symm; rw [List.find?_eq_none]
    intro y hy hpy
    have hyx := hp.mem_iff.mpr hy
    have hnone := List.find?_eq_none.mp hf y hyx
    simp [hpy] at hnone
  | some a =>
    have ha_mem := List.mem_of_find?_eq_some hf
    have ha_p : p a = true := List.find?_some (p := p) hf
    symm
    cases hf' : ys.find? p with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf' a (hp.mem_iff.mp ha_mem)
      simp [ha_p] at hnone
    | some b =>
      have hb_mem := hp.mem_iff.mpr (List.mem_of_find?_eq_some hf')
      have hb_p : p b = true := List.find?_some (p := p) hf'
      exact congrArg some (hnd b hb_mem a ha_mem hb_p ha_p)

theorem uniqueAbsAt_all_eq_fan {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (B : GRegionAbs) (hB : B ∈ Ω.abs) (hEq : B.absId = aid) : B = A := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hAid : A.absId = aid :=
    beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
  dsimp only [GState.UniqueAbsAt] at huniq
  by_cases hBA : B = A
  · exact hBA
  · exfalso
    have h1 : A ∈ Ω.abs.filter (fun C => C.absId == aid) := List.mem_filter.mpr ⟨hmemA, beq_iff_eq.mpr hAid⟩
    have h2 : B ∈ Ω.abs.filter (fun C => C.absId == aid) := List.mem_filter.mpr ⟨hB, beq_iff_eq.mpr hEq⟩
    cases hfl : Ω.abs.filter (fun C => C.absId == aid) with
    | nil => rw [hfl] at h1; cases h1
    | cons x xs =>
      rw [hfl, List.length_cons] at huniq
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hxs; rw [hfl] at h1 h2
      simp only [List.mem_singleton] at h1 h2
      exact hBA (h2.trans h1.symm)

theorem substGStateFanout_absPerm (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {abs' : List GRegionAbs}
    (hperm : Ω.abs.Perm abs') (huniq : ∀ aid, Ω.UniqueAbsAt aid) :
    (substGStateFanout tps θ Ω).abs.Perm (substGStateFanout tps θ { Ω with abs := abs' }).abs := by
  dsimp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout]
  let meta₁ := mkFanoutMeta tps θ Ω.abs
  let meta₂ := mkFanoutMeta tps θ abs'
  have hmeta_perm : meta₁.Perm meta₂ := hperm.filterMap _
  have hmeta_eq : ∀ tid, meta₁.find? (fun e => e.1 == tid) = meta₂.find? (fun e => e.1 == tid) := by
    intro tid
    refine find?_eq_of_perm_nodup_fan _ hmeta_perm ?_
    intro e₁ he₁ e₂ he₂ hp₁ hp₂
    simp only [meta₁, mkFanoutMeta, List.mem_filterMap] at he₁ he₂
    obtain ⟨B₁, hB₁, hs₁⟩ := he₁
    obtain ⟨B₂, hB₂, hs₂⟩ := he₂
    split at hs₁ <;> cases hs₁
    split at hs₂ <;> cases hs₂
    have heq₁ : B₁.absId = tid := beq_iff_eq.mp hp₁
    have heq₂ : B₂.absId = tid := beq_iff_eq.mp hp₂
    have hA₁ : Ω.lookupAbs? tid = some B₁ := by
      cases hl : Ω.lookupAbs? tid with
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hl B₁ hB₁
        simp [heq₁] at hnone
      | some A =>
        have hBA := uniqueAbsAt_all_eq_fan hl (huniq tid) B₁ hB₁ heq₁
        subst hBA; rfl
    have hBA := uniqueAbsAt_all_eq_fan hA₁ (huniq tid) B₂ hB₂ heq₂
    subst hBA; rfl
  have hmt_eq : ∀ b r i,
      mapFanoutTargetIds meta₁ b r i = mapFanoutTargetIds meta₂ b r i := fun b r i => by
    funext tid
    simp only [mapFanoutTargetIds, hmeta_eq tid]
  have hsub_eq : ∀ B : GRegionAbs,
      substGRegionAbsFanout? false (fun _ => 0) tps θ meta₁ B =
      substGRegionAbsFanout? false (fun _ => 0) tps θ meta₂ B := by
    intro B
    dsimp only [substGRegionAbsFanout?]
    cases B.isErased tps θ
    · cases B.isFannedOut
      · simp only [Bool.false_eq_true, ↓reduceIte, substGRegionAbsOne, hmt_eq]
      · simp only [↓reduceIte]
        apply List.map_congr_left
        rintro ⟨c, idx⟩ _
        simp only [substGRegionAbsOne, hmt_eq]
    · rfl
  have hp₁ := substGAbsListFanoutAux_perm_flatMap_fan tps θ meta₁ Ω.abs
  have hp₂ := substGAbsListFanoutAux_perm_flatMap_fan tps θ meta₂ abs'
  have hfm : (Ω.abs.flatMap (substGRegionAbsFanout? false (fun _ => 0) tps θ meta₁)).Perm
      (abs'.flatMap (substGRegionAbsFanout? false (fun _ => 0) tps θ meta₂)) := by
    have hfm_eq : Ω.abs.flatMap (substGRegionAbsFanout? false (fun _ => 0) tps θ meta₁) =
        Ω.abs.flatMap (substGRegionAbsFanout? false (fun _ => 0) tps θ meta₂) := by
      clear hp₁ hp₂ hperm huniq hmeta_perm hmeta_eq hmt_eq
      induction Ω.abs with
      | nil => rfl
      | cons B Bs ih => simp only [List.flatMap_cons, hsub_eq B, ih]
    rw [hfm_eq]
    exact (hperm.map _).flatten
  exact (hp₁.trans hfm).trans hp₂.symm

theorem state_findAbs?_absId_fan {S : LLBCSharp.State} {aid : LLBCSharp.AbsId}
    {A : LLBCSharp.RegionAbs} (h : S.findAbs? aid = some A) : A.absId = aid :=
  beq_iff_eq.mp (List.find?_some (p := fun B : LLBCSharp.RegionAbs => B.absId == aid) h)

private theorem state_findAbs?_updateAbsProjs_ne_fan (S : LLBCSharp.State)
    {aid tid : LLBCSharp.AbsId} (hne : tid ≠ aid) (ps' : List LLBCSharp.AbsProj) :
    (S.updateAbsProjs aid ps').findAbs? tid = S.findAbs? tid := by
  dsimp only [LLBCSharp.State.findAbs?, LLBCSharp.State.updateAbsProjs]
  induction S.abs with
  | nil => rfl
  | cons Bc Bcs ih =>
    simp only [List.map_cons]
    by_cases hbc : (Bc.absId == aid) = true
    · have heq := beq_iff_eq.mp hbc
      have htf : (Bc.absId == tid) = false := beq_false_of_ne (heq ▸ Ne.symm hne)
      simp only [hbc, ↓reduceIte, List.find?_cons, htf]
      exact ih
    · have hbf := Bool.eq_false_iff.mpr hbc
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      cases Bc.absId == tid
      · exact ih
      · rfl

private theorem foldr_updateAbsProjs_k_congr_fan {E : Effect} {R : Type}
    (aid : LLBCSharp.AbsId) (newProjs : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (S₁ S : LLBCSharp.State) (k_r : ContITree E R) :
    ∀ ps : List (LLBC.RegionVar × Nat),
      (∀ p ∈ ps, S₁.findAbs? (fanoutAbsId aid p.2) = S.findAbs? (fanoutAbsId aid p.2)) →
      ps.foldr (fun p k =>
        match S₁.findAbs? (fanoutAbsId aid p.2) with
        | some A_c => LLBCSharp.synthesizeAbsPermProjsITree A_c (newProjs p.1) k
        | none => k) k_r =
      ps.foldr (fun p k =>
        match S.findAbs? (fanoutAbsId aid p.2) with
        | some A_c => LLBCSharp.synthesizeAbsPermProjsITree A_c (newProjs p.1) k
        | none => k) k_r
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.foldr_cons, h p List.mem_cons_self,
      foldr_updateAbsProjs_k_congr_fan aid newProjs S₁ S k_r ps (fun q hq => h q (List.mem_cons_of_mem p hq))]

private theorem foldl_updateAbsProjs_stateRel {E : Effect} {R : Type}
    (aid : LLBCSharp.AbsId) (newProjs : LLBC.RegionVar → List LLBCSharp.AbsProj) :
    ∀ (ps : List (LLBC.RegionVar × Nat)) (S : LLBCSharp.State) (k_r : ContITree E R),
      (ps.map Prod.snd).Nodup →
      (∀ p ∈ ps, ∃ A_c, S.findAbs? (fanoutAbsId aid p.2) = some A_c ∧
        A_c.projs.Perm (newProjs p.1) ∧
        A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup ∧
        S.UniqueAbsAt (fanoutAbsId aid p.2)) →
      LLBCSharp.StateRelITree S
        (ps.foldl (fun S p => S.updateAbsProjs (fanoutAbsId aid p.2) (newProjs p.1)) S)
        k_r
        (ps.foldr (fun p k =>
          match S.findAbs? (fanoutAbsId aid p.2) with
          | some A_c => LLBCSharp.synthesizeAbsPermProjsITree A_c (newProjs p.1) k
          | none => k) k_r) := by
  intro ps
  induction ps with
  | nil =>
    intro S k_r _ _
    exact .refl S k_r
  | cons p₀ ps ih =>
    intro S k_r hnd hps
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨A₀, hfind₀, hperm₀, hpend₀, hpb₀, huniq₀⟩ := hps p₀ List.mem_cons_self
    let S₁ := S.updateAbsProjs (fanoutAbsId aid p₀.2) (newProjs p₀.1)
    have hid₀ : A₀.absId = fanoutAbsId aid p₀.2 := state_findAbs?_absId_fan hfind₀
    have hfind₀' : S.findAbs? A₀.absId = some A₀ := hid₀ ▸ hfind₀
    have hstep0 := LLBCSharp.StateRelITree.absPermProjs hfind₀' hperm₀ ⟨hpend₀, hpb₀⟩ (hid₀ ▸ huniq₀)
      (k_r := ps.foldr (fun p k =>
        match S.findAbs? (fanoutAbsId aid p.2) with
        | some A_c => LLBCSharp.synthesizeAbsPermProjsITree A_c (newProjs p.1) k
        | none => k) k_r)
    rw [hid₀] at hstep0
    have hS₁_find : ∀ p ∈ ps, S₁.findAbs? (fanoutAbsId aid p.2) = S.findAbs? (fanoutAbsId aid p.2) := by
      intro p hp
      have hne : fanoutAbsId aid p.2 ≠ fanoutAbsId aid p₀.2 := fun heq =>
        hnd'.1 ((fanoutAbsId_inj heq).2 ▸ List.mem_map_of_mem hp)
      exact state_findAbs?_updateAbsProjs_ne_fan S hne (newProjs p₀.1)
    have hih_rec := ih S₁ k_r hnd'.2 (fun p hp => by
      obtain ⟨Ac, hfAc, hpAc, hpnAc, hpbAc, hunqAc⟩ := hps p (List.mem_cons_of_mem p₀ hp)
      exact ⟨Ac, (hS₁_find p hp).trans hfAc, hpAc, hpnAc, hpbAc,
        state_uniqueAbsAt_updateAbsProjs_fan hunqAc⟩)
    rw [foldr_updateAbsProjs_k_congr_fan aid newProjs S₁ S k_r ps hS₁_find] at hih_rec
    have hcomb := LLBCSharp.StateRelITree.trans hstep0 hih_rec
    simpa only [List.foldl_cons, List.foldr_cons, hfind₀] using hcomb

theorem stateRelGen_absPermProjs_substFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hperm : A.projs.Perm projs')
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hpendNodup_c : ∀ idx A_c, (substGStateFanout tps θ Ω_l).findAbs? (fanoutAbsId A.absId idx) = some A_c →
      A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup)
    (k_r : ContITree E R) :
    let Ω_c := substGStateFanout tps θ Ω_l
    let k_l :=
      if A.isErased tps θ then k_r
      else if A.isFannedOut then
        (A.fanoutRegions tps θ).zipIdx.foldr (fun p k =>
          match Ω_c.findAbs? (fanoutAbsId A.absId p.2) with
          | some A_c => LLBCSharp.synthesizeAbsPermProjsITree A_c (projs'.filterMap (substGAbsProjAt? tps θ p.1)) k
          | none => k) k_r
      else
        match Ω_c.findAbs? (fanoutAbsId A.absId 0) with
        | some A_c => LLBCSharp.synthesizeAbsPermProjsITree A_c (projs'.filterMap (substGAbsProjDedup? tps θ)) k_r
        | none => k_r
    LLBCSharp.StateRelITree Ω_c (substGStateFanout tps θ (Ω_l.updateAbsProjs A.absId projs')) k_r k_l := by
  intro Ω_c k_l
  cases hAer : A.isErased tps θ
  · have hupd := substGStateFanout_updateAbsProjs_of_not_erased (projs' := projs') tps θ hA huniq hAer
    rw [hupd]
    cases hfan : A.isFannedOut
    · have hkl : k_l = match Ω_c.findAbs? (fanoutAbsId A.absId 0) with
          | some A_c => LLBCSharp.synthesizeAbsPermProjsITree A_c (projs'.filterMap (substGAbsProjDedup? tps θ)) k_r
          | none => k_r := by simp [k_l, hAer, hfan]
      rw [hkl]
      have hfind := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hAer
        (idx := 0) (fanoutCount_pos_of_not_erased tps θ hAer)
      change Ω_c.findAbs? (fanoutAbsId A.absId 0) = _ at hfind
      have hsub : substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A =
          [substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A 0
            (A.fanoutRegions tps θ) none] := by
        simp [substGRegionAbsFanout?, hAer, hfan]
      rw [hsub] at hfind
      dsimp only [List.getElem?_cons_zero] at hfind
      let A_c := substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A 0
        (A.fanoutRegions tps θ) none
      have hfind_c : Ω_c.findAbs? (fanoutAbsId A.absId 0) = some A_c := hfind
      have hAc_projs : A_c.projs = A.projs.filterMap (substGAbsProjDedup? tps θ) := by
        simp [A_c, substGRegionAbsOne, fanoutMappedProjs, hfan]
      have hperm_c : A_c.projs.Perm (projs'.filterMap (substGAbsProjDedup? tps θ)) := by
        rw [hAc_projs]; exact hperm.filterMap _
      have huniq_c := substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq (idx := 0)
      have hstep := LLBCSharp.StateRelITree.absPermProjs hfind_c hperm_c
        (hpendNodup_c 0 A_c hfind_c) huniq_c (k_r := k_r)
      have hAc_id : A_c.absId = fanoutAbsId A.absId 0 := rfl
      rw [hfind_c]; dsimp only
      simpa [Ω_c, substGStateFanout, hfan, LLBCSharp.State.updateAbsProjs, hAc_id] using hstep
    · have hkl : k_l = (A.fanoutRegions tps θ).zipIdx.foldr (fun p k =>
            match Ω_c.findAbs? (fanoutAbsId A.absId p.2) with
            | some A_c => LLBCSharp.synthesizeAbsPermProjsITree A_c (projs'.filterMap (substGAbsProjAt? tps θ p.1)) k
            | none => k) k_r := by simp [k_l, hAer, hfan]
      rw [hkl]
      have hnd : (((A.fanoutRegions tps θ).zipIdx).map Prod.snd).Nodup := by
        have hmap : ((A.fanoutRegions tps θ).zipIdx.map Prod.snd) =
            List.range (A.fanoutRegions tps θ).length := by
          generalize A.fanoutRegions tps θ = rs
          suffices h : ∀ (k : Nat) (xs : List LLBC.RegionVar),
              ((xs.zipIdx k).map Prod.snd) = (List.range xs.length).map (· + k) by
            simpa using h 0 rs
          intro k xs
          induction xs generalizing k with
          | nil => rfl
          | cons x xs ih =>
            simp [List.zipIdx_cons, List.range_succ_eq_map, List.map_map, ih (k + 1),
              Function.comp_def, Nat.add_assoc, Nat.add_comm 1 k]
        rw [hmap]; exact List.nodup_range
      have hps : ∀ p ∈ (A.fanoutRegions tps θ).zipIdx, ∃ A_c,
          Ω_c.findAbs? (fanoutAbsId A.absId p.2) = some A_c ∧
          A_c.projs.Perm (projs'.filterMap (substGAbsProjAt? tps θ p.1)) ∧
          A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup ∧
          Ω_c.UniqueAbsAt (fanoutAbsId A.absId p.2) := by
        intro p hp
        have hmem_z := mem_zipIdx_fan (A.fanoutRegions tps θ) 0 p.1 p.2 hp
        have hlt : p.2 < (A.fanoutRegions tps θ).length := by omega
        have hcnt : p.2 < A.fanoutCount tps θ := by
          simpa [GRegionAbs.fanoutCount, hAer, hfan] using hlt
        have hfind := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hAer
          (idx := p.2) hcnt
        change Ω_c.findAbs? (fanoutAbsId A.absId p.2) = _ at hfind
        have hget_elem : (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A)[p.2]? =
            some (substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A p.2
              [p.1] (some p.1)) := by
          simp only [substGRegionAbsFanout?, hAer, Bool.false_eq_true, ↓reduceIte, hfan,
            List.getElem?_map, List.getElem?_zipIdx]
          have hp2 : p.2 - 0 = p.2 := Nat.sub_zero p.2
          rw [hp2] at hmem_z
          simp [hmem_z.2.2]
        rw [hget_elem] at hfind
        let A_c := substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A p.2
          [p.1] (some p.1)
        refine ⟨A_c, hfind, ?_, (hpendNodup_c p.2 A_c hfind).1, (hpendNodup_c p.2 A_c hfind).2,
          substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq (idx := p.2)⟩
        have hprojs : A_c.projs = A.projs.filterMap (substGAbsProjAt? tps θ p.1) := by
          simp [A_c, substGRegionAbsOne, fanoutMappedProjs, hfan]
        rw [hprojs]; exact hperm.filterMap _
      have hrel := foldl_updateAbsProjs_stateRel A.absId
        (fun c => projs'.filterMap (substGAbsProjAt? tps θ c))
        (A.fanoutRegions tps θ).zipIdx Ω_c k_r hnd hps
      simpa [Ω_c, substGStateFanout, hfan] using hrel
  · have hkl : k_l = k_r := by simp [k_l, hAer]
    rw [hkl, substGStateFanout_updateAbsProjs_of_erased tps θ hA huniq hAer]
    exact .refl Ω_c k_r

/-! ## Section 2: `ToAbsGen` & Non-Merge `StateRelGen` Lowering -/

theorem toAbsGen_erasedAbsEmptyVals_fan {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {v : GVal} {As : List GRegionAbs}, ToAbsGen tps v As →
      ∀ A ∈ As, A.isErased tps θ = true → A.vals = [] ∧ ∀ p ∈ A.projs, substGAbsProj? tps θ p = none
  | _, _, .empty _, _, hA, _ => by cases hA
  | _, _, .plain _ _ _ _, _, hA, hEr => by
    simp only [List.mem_singleton] at hA; subst hA; simp [GRegionAbs.isErased] at hEr
  | _, _, .sumLeft h, A, hA, hEr => toAbsGen_erasedAbsEmptyVals_fan h A hA hEr
  | _, _, .sumRight h, A, hA, hEr => toAbsGen_erasedAbsEmptyVals_fan h A hA hEr
  | _, _, .pair h₀ h₁ _, A, hA, hEr => by
    rw [List.mem_append] at hA
    rcases hA with hA | hA
    · exact toAbsGen_erasedAbsEmptyVals_fan h₀ A hA hEr
    · exact toAbsGen_erasedAbsEmptyVals_fan h₁ A hA hEr
  | _, _, .sharedBorrow _ _ _ _ _, A, hA, hEr => by
    simp only [List.mem_singleton] at hA; subst hA; simp [GRegionAbs.isErased] at hEr
  | _, _, .sharedLoan _ _ _ _ _, A, hA, hEr => by
    simp only [List.mem_singleton] at hA; subst hA; simp [GRegionAbs.isErased] at hEr
  | _, _, .mutLoan _ _ _ _ _, A, hA, hEr => by
    simp only [List.mem_singleton] at hA; subst hA; simp [GRegionAbs.isErased] at hEr
  | _, _, .mutBorrow _ _ _ _ _ _ _ _, A, hA, hEr => by
    simp only [List.mem_singleton] at hA; subst hA; simp [GRegionAbs.isErased] at hEr
  | _, _, .symB _ _ _ _ _ _ _ _ _ _, A, hA, hEr => by
    simp only [List.mem_singleton] at hA; subst hA
    refine ⟨rfl, ?_⟩
    intro p hp; simp only [List.mem_map] at hp; obtain ⟨r, hr, rfl⟩ := hp
    simp only [GRegionAbs.isErased, Bool.true_and, List.isEmpty_iff, List.flatMap_eq_nil_iff] at hEr
    have hremp : (mapRegion tps θ r).isEmpty = true := List.isEmpty_iff.mpr (hEr r hr)
    simp [substGAbsProj?, hremp]

private theorem toAbsGen_waits_edgeOut_nil_fan {tps : List TyParamDecl} :
    ∀ {v : GVal} {As : List GRegionAbs}, ToAbsGen tps v As →
      ∀ A ∈ As, (A.waitsOn = [] ∧ A.edgeOutIds = [] ∧ A.isImplicit = false) ∨
        (A.waitsOn = [] ∧ A.edgeOutIds = [] ∧ A.isImplicit = true)
  | _, _, .empty _, _, hA => by cases hA
  | _, _, .plain _ _ _ _, _, hA => by simp only [List.mem_singleton] at hA; subst hA; exact Or.inl ⟨rfl, rfl, rfl⟩
  | _, _, .sumLeft h, A, hA => toAbsGen_waits_edgeOut_nil_fan h A hA
  | _, _, .sumRight h, A, hA => toAbsGen_waits_edgeOut_nil_fan h A hA
  | _, _, .pair h₀ h₁ _, A, hA => by
    rw [List.mem_append] at hA
    rcases hA with hA | hA
    · exact toAbsGen_waits_edgeOut_nil_fan h₀ A hA
    · exact toAbsGen_waits_edgeOut_nil_fan h₁ A hA
  | _, _, .sharedBorrow _ _ _ _ _, _, hA => by simp only [List.mem_singleton] at hA; subst hA; exact Or.inl ⟨rfl, rfl, rfl⟩
  | _, _, .sharedLoan _ _ _ _ _, _, hA => by simp only [List.mem_singleton] at hA; subst hA; exact Or.inl ⟨rfl, rfl, rfl⟩
  | _, _, .mutLoan _ _ _ _ _, _, hA => by simp only [List.mem_singleton] at hA; subst hA; exact Or.inl ⟨rfl, rfl, rfl⟩
  | _, _, .mutBorrow _ _ _ _ _ _ _ _, _, hA => by simp only [List.mem_singleton] at hA; subst hA; exact Or.inl ⟨rfl, rfl, rfl⟩
  | _, _, .symB _ _ _ _ _ _ _ _ _ _, _, hA => by simp only [List.mem_singleton] at hA; subst hA; exact Or.inr ⟨rfl, rfl, rfl⟩

theorem toAbsGen_waits_edgeOut_eq_nil_fan {tps : List TyParamDecl} {v : GVal} {As : List GRegionAbs}
    (h : ToAbsGen tps v As) : ∀ A ∈ As, A.waitsOn = [] ∧ A.edgeOutIds = [] := fun A hA => by
  rcases toAbsGen_waits_edgeOut_nil_fan h A hA with ⟨hw, he, _⟩ | ⟨hw, he, _⟩ <;> exact ⟨hw, he⟩

private theorem toAbsGen_mutBorrow_projs_nil_fan {tps : List TyParamDecl} {v : GVal} {As : List GRegionAbs}
    (hb : v.hasNoBorrowsOrBotGen = true) (h : ToAbsGen tps v As) :
    ∀ A ∈ As, A.projs = [] ∧ A.isImplicit = false ∧ A.isFannedOut = false := by
  induction h with
  | empty _ => intro _ hA; cases hA
  | plain _ _ _ _ => intro _ hA; simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl, rfl⟩
  | sumLeft _ ih => exact ih hb
  | sumRight _ ih => exact ih hb
  | pair _ _ _ ih₀ ih₁ =>
    simp only [GVal.hasNoBorrowsOrBotGen, Bool.and_eq_true] at hb
    intro A hA
    rw [List.mem_append] at hA
    rcases hA with hA | hA
    · exact ih₀ hb.1 A hA
    · exact ih₁ hb.2 A hA
  | sharedBorrow _ _ _ _ _ => simp [GVal.hasNoBorrowsOrBotGen] at hb
  | sharedLoan _ _ _ _ _ => intro _ hA; simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl, rfl⟩
  | mutLoan _ _ _ _ _ => intro _ hA; simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl, rfl⟩
  | mutBorrow _ _ _ _ _ _ _ _ => simp [GVal.hasNoBorrowsOrBotGen] at hb
  | symB _ _ _ _ _ _ _ _ _ => simp [GVal.hasNoBorrowsOrBotGen] at hb

private theorem substGValWith_ty_of_hasNoBorrowsOrBotGen_fan (θ : TySubst) :
    ∀ (v : GVal), v.hasNoBorrowsOrBotGen = true →
      (substGValWith false (fun _ => 0) θ v).ty = substGTySym θ v.ty
  | .lit l, _ => by cases l <;> rfl
  | .unit, _ | .ignored _, _ | .sym _ _, _ => rfl
  | .bot _, h | .borrowShr _ _, h | .borrowMut _ _, h
  | .resBorrowMut _ _, h | .symB _ _, h => by simp [GVal.hasNoBorrowsOrBotGen] at h
  | .loanMut _ _, _ => rfl
  | .loanShr _ v, h => by
    simpa [GVal.hasNoBorrowsOrBotGen, substGValWith, GVal.ty, LLBCSharp.Val.ty] using
      substGValWith_ty_of_hasNoBorrowsOrBotGen_fan θ v h
  | .left v _, h => by
    simpa [GVal.hasNoBorrowsOrBotGen, substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_sum] using
      substGValWith_ty_of_hasNoBorrowsOrBotGen_fan θ v h
  | .right _ v, h => by
    simpa [GVal.hasNoBorrowsOrBotGen, substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_sum] using
      substGValWith_ty_of_hasNoBorrowsOrBotGen_fan θ v h
  | .pair v₀ v₁, h => by
    simp only [GVal.hasNoBorrowsOrBotGen, Bool.and_eq_true] at h
    simp [substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_pair,
      substGValWith_ty_of_hasNoBorrowsOrBotGen_fan θ v₀ h.1,
      substGValWith_ty_of_hasNoBorrowsOrBotGen_fan θ v₁ h.2]

private theorem substGValWith_isPlainVal_of_isPlain_fan {tps : List TyParamDecl} (θ : TySubst) :
    ∀ (v : GVal), v.isPlain tps = true → (substGValWith false (fun _ => 0) θ v).isPlainVal = true
  | .lit _, _ | .unit, _ | .sym _ _, _ => rfl
  | .pair v₀ v₁, h => by
    simp only [GVal.isPlain, Bool.and_eq_true] at h
    simp [substGValWith, LLBCSharp.Val.isPlainVal,
      substGValWith_isPlainVal_of_isPlain_fan θ v₀ h.1,
      substGValWith_isPlainVal_of_isPlain_fan θ v₁ h.2]
  | .left v _, h | .right _ v, h => by
    simpa [GVal.isPlain, substGValWith, LLBCSharp.Val.isPlainVal] using
      substGValWith_isPlainVal_of_isPlain_fan θ v h
  | .bot _, h | .ignored _, h | .loanMut _ _, h | .borrowMut _ _, h | .loanShr _ _, h
  | .borrowShr _ _, h | .resBorrowMut _ _, h | .symB _ _, h => by simp [GVal.isPlain] at h

theorem substGValWith_hasNoLoansOrBorrows_fan {tps : List TyParamDecl} (θ : TySubst) :
    ∀ (v : GVal), v.hasNoLoansOrBorrows tps = true →
      (substGValWith false (fun _ => 0) θ v).hasNoLoansOrBorrows = true
  | .lit _, _ | .unit, _ | .bot _, _ | .ignored _, _ | .sym _ _, _ => rfl
  | .pair v₀ v₁, h => by
    simp only [GVal.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    simp [substGValWith, LLBCSharp.Val.hasNoLoansOrBorrows,
      substGValWith_hasNoLoansOrBorrows_fan θ v₀ h.1,
      substGValWith_hasNoLoansOrBorrows_fan θ v₁ h.2]
  | .left v _, h | .right _ v, h => by
    simpa [GVal.hasNoLoansOrBorrows, substGValWith, LLBCSharp.Val.hasNoLoansOrBorrows] using
      substGValWith_hasNoLoansOrBorrows_fan θ v h
  | .loanMut _ _, h | .borrowMut _ _, h | .loanShr _ _, h | .borrowShr _ _, h
  | .resBorrowMut _ _, h | .symB _ _, h => by simp [GVal.hasNoLoansOrBorrows] at h

private theorem substGTyList_hasBorrows_false_multi_fan {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {l : GTyList}, l.hasBorrowsOf tps = false → (substGTyList θ l).hasBorrows = false
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have hhd := substGTySym_hasBorrows_false_multi hval h.1
    rw [substGTySym] at hhd
    have hhd' : (substGTy θ hd).hasBorrows = false := by
      have hsub : ∀ t : LLBC.Ty, (LLBCSharp.toSymbolicTy t).hasBorrows = t.hasBorrows := by
        intro t
        induction t with
        | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | adt _ => rfl
        | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
          simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows, ih₀, ih₁]
        | unsafeCell _ ih =>
          simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows] using ih
      rw [← hsub]; exact hhd
    simp [substGTyList, LLBC.TyList.hasBorrows, hhd',
      substGTyList_hasBorrows_false_multi_fan hval h.2]

private theorem gTy_flatMut_subst_fan {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {τ : GTy}, τ.flatMutGen tps = true → (substGTySym θ τ).flatMut = true := by
  intro τ hflat
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [GTy.flatMutGen, Bool.and_eq_true] at hflat
    simp [substGTySym_pair, substGTySym_sum, LLBCSharp.Ty.flatMut, ih₀ hflat.1, ih₁ hflat.2]
  | ref _ τ₀ ih =>
    simp only [GTy.flatMutGen] at hflat
    simp [substGTySym_ref, LLBCSharp.Ty.flatMut, ih hflat]
  | refMut _ τ₀ =>
    simp only [GTy.flatMutGen, Bool.not_eq_true'] at hflat
    have hb : (substGTySym θ τ₀).hasBorrows = false :=
      substGTySym_hasBorrows_false_multi hval hflat
    simp [substGTySym_refMut, LLBCSharp.Ty.flatMut, hb]
  | unsafeCell τ₀ =>
    simp only [GTy.flatMutGen, Bool.not_eq_true'] at hflat
    have hb : (substGTySym θ τ₀).hasBorrows = false :=
      substGTySym_hasBorrows_false_multi hval hflat
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.flatMut, hb]
  | tvar α =>
    dsimp only [GTy.flatMutGen] at hflat
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at hflat; cases hflat
    | some tp =>
      rw [hf] at hflat
      have hid := beq_iff_eq.mp (List.find?_some (p := fun x : TyParamDecl => x.id == α) hf)
      have htp := List.mem_of_find?_eq_some hf
      have hc := (hval tp htp).2.1
      rw [← hid]; exact hc
  | adt s =>
    cases s with
    | mk nm args szm1 m fr se sy cp rs bms =>
      simp only [GTy.flatMutGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at hflat
      have hargs := substGTyList_hasBorrows_false_multi_fan hval hflat
      simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.flatMut,
        substGAdtSpec, LLBC.AdtSpec.flatMut_eq, LLBC.AdtSpec.typeArgs]
      simp [hargs]

private theorem gTy_isFlatSymForget_subst_fan {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {τ : GTy}, τ.isFlatSymForgetGen tps = true → (substGTySym θ τ).isFlatSymForget = true := by
  intro τ hf
  induction τ with
  | bool | int | unit | rawPtr _ | refMut _ _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [GTy.isFlatSymForgetGen, Bool.and_eq_true] at hf
    simp [substGTySym_pair, substGTySym_sum, LLBCSharp.Ty.isFlatSymForget, ih₀ hf.1, ih₁ hf.2]
  | ref _ _ => rfl
  | unsafeCell _ => cases hf
  | tvar α =>
    dsimp only [GTy.isFlatSymForgetGen] at hf
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at hf; cases hf
    | some tp =>
      rw [hfind] at hf
      have hid := beq_iff_eq.mp (List.find?_some (p := fun x : TyParamDecl => x.id == α) hfind)
      have htp := List.mem_of_find?_eq_some hfind
      have hc := (hval tp htp).2.2.1
      rw [← hid]; exact hc
  | adt s =>
    cases s with
    | mk nm args szm1 m fr se sy cp rs bms =>
      simp only [GTy.isFlatSymForgetGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at hf
      have hargs := substGTyList_hasBorrows_false_multi_fan hval hf
      simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isFlatSymForget,
        substGAdtSpec, LLBC.AdtSpec.typeArgs]
      simp [hargs]

private theorem substGAbsListFanoutAux_eq_flatMap_of_noPair_fan (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) :
    ∀ xs : List GRegionAbs,
      (∀ B ∈ xs, B.edgeOutIds = []) →
      substGAbsListFanoutAux false (fun _ => 0) tps θ metaList xs =
        xs.flatMap (substGRegionAbsFanout? false (fun _ => 0) tps θ metaList)
  | [], _ => rfl
  | [B], _ => by simp [substGAbsListFanoutAux]
  | B₁ :: B₂ :: rest, h => by
    have h1 := h B₁ List.mem_cons_self
    have hnp : isFanoutPipeMainPair B₁ B₂ = false := by
      simp [isFanoutPipeMainPair, h1]
    have ih := substGAbsListFanoutAux_eq_flatMap_of_noPair_fan tps θ metaList (B₂ :: rest)
      (fun C hC => h C (List.mem_cons_of_mem B₁ hC))
    simp only [substGAbsListFanoutAux, hnp, Bool.false_eq_true, ↓reduceIte, ih, List.flatMap_cons]

private theorem substGRegionAbsFanout?_meta_irrel_of_waits_edge_nil_fan (tps : List TyParamDecl) (θ : TySubst)
    (m₁ m₂ : List FanoutMeta) {A : GRegionAbs} (hw : A.waitsOn = []) (he : A.edgeOutIds = []) :
    substGRegionAbsFanout? false (fun _ => 0) tps θ m₁ A =
      substGRegionAbsFanout? false (fun _ => 0) tps θ m₂ A := by
  dsimp only [substGRegionAbsFanout?]
  cases A.isErased tps θ
  · cases A.isFannedOut
    · simp [substGRegionAbsOne, hw, he]
    · simp only [↓reduceIte]
      apply List.map_congr_left
      rintro ⟨c, idx⟩ _
      simp [substGRegionAbsOne, hw, he]
  · rfl

private theorem substGAbsListFanout_append_of_edgeOut_waits_nil_fan (tps : List TyParamDecl) (θ : TySubst)
    (xs ys : List GRegionAbs) (hx : ∀ A ∈ xs, A.waitsOn = [] ∧ A.edgeOutIds = [])
    (hy : ∀ A ∈ ys, A.waitsOn = [] ∧ A.edgeOutIds = []) :
    substGAbsListFanout false (fun _ => 0) tps θ (xs ++ ys) =
      substGAbsListFanout false (fun _ => 0) tps θ xs ++
      substGAbsListFanout false (fun _ => 0) tps θ ys := by
  dsimp only [substGAbsListFanout]
  rw [substGAbsListFanoutAux_eq_flatMap_of_noPair_fan tps θ _ (xs ++ ys) (fun A hA => by
    rw [List.mem_append] at hA; rcases hA with h | h; exact (hx A h).2; exact (hy A h).2)]
  rw [substGAbsListFanoutAux_eq_flatMap_of_noPair_fan tps θ _ xs (fun A h => (hx A h).2)]
  rw [substGAbsListFanoutAux_eq_flatMap_of_noPair_fan tps θ _ ys (fun A h => (hy A h).2)]
  rw [List.flatMap_append]
  congr 1
  · clear hy
    suffices hfm : ∀ zs : List GRegionAbs,
        (∀ A ∈ zs, A.waitsOn = [] ∧ A.edgeOutIds = []) →
        zs.flatMap (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ (xs ++ ys))) =
          zs.flatMap (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ xs)) from
      hfm xs hx
    intro zs hzs
    induction zs with
    | nil => rfl
    | cons Z Zs ihz =>
      simp only [List.flatMap_cons,
        substGRegionAbsFanout?_meta_irrel_of_waits_edge_nil_fan tps θ
          (mkFanoutMeta tps θ (xs ++ ys)) (mkFanoutMeta tps θ xs)
          (hzs Z List.mem_cons_self).1 (hzs Z List.mem_cons_self).2,
        ihz (fun A hA => hzs A (List.mem_cons_of_mem Z hA))]
  · clear hx
    suffices hfm : ∀ zs : List GRegionAbs,
        (∀ A ∈ zs, A.waitsOn = [] ∧ A.edgeOutIds = []) →
        zs.flatMap (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ (xs ++ ys))) =
          zs.flatMap (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ ys)) from
      hfm ys hy
    intro zs hzs
    induction zs with
    | nil => rfl
    | cons Z Zs ihz =>
      simp only [List.flatMap_cons,
        substGRegionAbsFanout?_meta_irrel_of_waits_edge_nil_fan tps θ
          (mkFanoutMeta tps θ (xs ++ ys)) (mkFanoutMeta tps θ ys)
          (hzs Z List.mem_cons_self).1 (hzs Z List.mem_cons_self).2,
        ihz (fun A hA => hzs A (List.mem_cons_of_mem Z hA))]

private theorem filterMap_projBorrows_singleton_of_eq_fan (tps : List TyParamDecl) (θ : TySubst)
    (σ : LLBCSharp.SymId) (τ : GTy) (c : LLBC.RegionVar)
    (hcx : (substGTySym θ τ).containsRegion c = true) :
    ∀ (rs : List LLBC.RegionVar), rs.flatMap (mapRegion tps θ) = [c] →
      (rs.map (fun r => GAbsProj.projBorrows σ τ [r])).filterMap (substGAbsProjAt? tps θ c) =
        [.projBorrows σ (substGTySym θ τ) [c]]
  | [], h => by simp at h
  | r :: rs, h => by
    simp only [List.flatMap_cons] at h
    cases hm : mapRegion tps θ r with
    | nil =>
      rw [hm, List.nil_append] at h
      simp only [List.map_cons, List.filterMap_cons, substGAbsProjAt?, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, hm, List.contains_nil, Bool.false_and]
      exact filterMap_projBorrows_singleton_of_eq_fan tps θ σ τ c hcx rs h
    | cons x xs =>
      rw [hm, List.cons_append] at h
      injection h with hxc hrest
      subst hxc
      have hxs : xs = [] := by
        cases xs with
        | nil => rfl
        | cons _ _ => simp at hrest
      subst hxs
      have hrs_nil : rs.flatMap (mapRegion tps θ) = [] := by simpa using hrest
      have htail : (rs.map (fun r => GAbsProj.projBorrows σ τ [r])).filterMap (substGAbsProjAt? tps θ x) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro p hp
        rw [List.mem_map] at hp
        obtain ⟨r', hr', rfl⟩ := hp
        have hmr' : mapRegion tps θ r' = [] := List.flatMap_eq_nil_iff.mp hrs_nil r' hr'
        simp [substGAbsProjAt?, hmr']
      simp [substGAbsProjAt?, hm, hcx, htail]

private theorem dedupRegionsAux_spec_fan
    (f : List LLBC.RegionVar → List LLBC.RegionVar → List LLBC.RegionVar)
    (hf0 : ∀ seen, f seen [] = [])
    (hf1 : ∀ seen ρ rs, f seen (ρ :: rs) = if seen.contains ρ then f seen rs else ρ :: f (ρ :: seen) rs) :
    ∀ (rs seen : List LLBC.RegionVar),
      (∀ r ∈ f seen rs, r ∉ seen) ∧ (f seen rs).Nodup ∧ (∀ r ∈ f seen rs, r ∈ rs) := by
  intro rs
  induction rs with
  | nil => intro seen; simp [hf0]
  | cons ρ rs ih =>
    intro seen
    rw [hf1]
    by_cases hc : seen.contains ρ = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := ih seen
      exact ⟨h1, h2, fun r hr => List.mem_cons_of_mem ρ (h3 r hr)⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := ih (ρ :: seen)
      refine ⟨fun r hr => ?_, List.nodup_cons.mpr ⟨fun hr => h1 ρ hr (.head _), h2⟩, fun r hr => ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact fun hs => hc (List.contains_iff_mem.mpr hs)
        · exact fun hs => h1 r hr' (.tail _ hs)
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem ρ (h3 r hr')

private theorem ty_distinctRegions_nodup_fan (τ : LLBCSharp.Ty) : τ.distinctRegions.Nodup := by
  unfold LLBCSharp.Ty.distinctRegions
  exact (dedupRegionsAux_spec_fan _ (fun _ => rfl) (fun _ _ _ => rfl) τ.allRegions []).2.1

mutual
private theorem llbcTy_containsRegion_of_mem_allRegions_fan (c : LLBC.RegionVar) :
    ∀ τ : LLBC.Ty, c ∈ τ.allRegions → τ.containsRegion c = true
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by cases h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.allRegions, List.mem_append] at h
    rcases h with h₀ | h₁
    · simp [LLBC.Ty.containsRegion, llbcTy_containsRegion_of_mem_allRegions_fan c τ₀ h₀]
    · simp [LLBC.Ty.containsRegion, llbcTy_containsRegion_of_mem_allRegions_fan c τ₁ h₁]
  | .ref ρ' τ, h | .refMut ρ' τ, h => by
    simp only [LLBC.Ty.allRegions, List.mem_cons] at h
    rcases h with rfl | h₀
    · simp [LLBC.Ty.containsRegion]
    · simp [LLBC.Ty.containsRegion, llbcTy_containsRegion_of_mem_allRegions_fan c τ h₀]
  | .unsafeCell τ, h => by
    exact llbcTy_containsRegion_of_mem_allRegions_fan c τ h
  | .adt (.mk nm args szm1 m fr rs bms), h => by
    simp only [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions, List.mem_append] at h
    simp only [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq, LLBC.AdtSpec.regionArgs,
      LLBC.AdtSpec.typeArgs, Bool.or_eq_true]
    rcases h with hrs | hargs
    · exact Or.inl (List.contains_iff_mem.mpr hrs)
    · exact Or.inr (llbcTyList_containsRegion_of_mem_allRegions_fan c args hargs)

private theorem llbcTyList_containsRegion_of_mem_allRegions_fan (c : LLBC.RegionVar) :
    ∀ args : LLBC.TyList, c ∈ args.allRegions → args.containsRegion c = true
  | .nil, h => by cases h
  | .cons hd tl, h => by
    simp only [LLBC.TyList.allRegions, List.mem_append] at h
    rcases h with hhd | htl
    · simp [LLBC.TyList.containsRegion, llbcTy_containsRegion_of_mem_allRegions_fan c hd hhd]
    · simp [LLBC.TyList.containsRegion, llbcTyList_containsRegion_of_mem_allRegions_fan c tl htl]
end

private theorem llbc_toSymbolicTy_containsRegion_eq_fan (c : LLBC.RegionVar) :
    ∀ τ : LLBC.Ty, (LLBCSharp.toSymbolicTy τ).containsRegion c = τ.containsRegion c
  | .bool | .int | .unit | .rawPtr _ => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion, LLBC.Ty.containsRegion,
      llbc_toSymbolicTy_containsRegion_eq_fan c τ₀, llbc_toSymbolicTy_containsRegion_eq_fan c τ₁]
  | .ref ρ' τ | .refMut ρ' τ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion, LLBC.Ty.containsRegion,
      llbc_toSymbolicTy_containsRegion_eq_fan c τ]
  | .unsafeCell τ => by
    exact llbc_toSymbolicTy_containsRegion_eq_fan c τ
  | .adt _ => rfl

private theorem containsRegion_of_mem_distinctRegions_fan (τ : LLBCSharp.Ty) (c : LLBC.RegionVar)
    (h : c ∈ τ.distinctRegions) : τ.containsRegion c = true := by
  unfold LLBCSharp.Ty.distinctRegions at h
  have hm := (dedupRegionsAux_spec_fan _ (fun _ => rfl) (fun _ _ _ => rfl) τ.allRegions []).2.2 c h
  have hs := LLBCSharp.toSymbolicTy_ofSymbolicTy τ
  rw [← hs]
  rw [llbc_toSymbolicTy_containsRegion_eq_fan]
  apply llbcTy_containsRegion_of_mem_allRegions_fan
  rw [← toSymbolicTy_allRegions_eq_fan, hs]
  exact hm

private theorem filterMap_projBorrows_of_le_one_fan (tps : List TyParamDecl) (θ : TySubst)
    (σ : LLBCSharp.SymId) (τ : GTy) :
    ∀ rs : List LLBC.RegionVar, (∀ r ∈ rs, (mapRegionDedup tps θ r).length ≤ 1) →
      (rs.map (fun r => GAbsProj.projBorrows σ τ [r])).filterMap (substGAbsProjDedup? tps θ) =
        (rs.flatMap (mapRegionDedup tps θ)).map (fun r => LLBCSharp.AbsProj.projBorrows σ (substGTySym θ τ) [r])
  | [], _ => rfl
  | r :: rs, hlen => by
    rw [List.map_cons, List.filterMap_cons, List.flatMap_cons,
      filterMap_projBorrows_of_le_one_fan tps θ σ τ rs (fun x hx => hlen x (List.mem_cons_of_mem r hx))]
    have hr := hlen r List.mem_cons_self
    cases hm : mapRegionDedup tps θ r with
    | nil => simp [substGAbsProjDedup?, hm]
    | cons c cs =>
      rw [hm] at hr
      have hcs : cs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hr; omega)
      subst hcs
      have h1 : ([r].flatMap (mapRegionDedup tps θ)).eraseDups = [c] := by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hm]; rfl
      dsimp only [substGAbsProjDedup?]
      rw [h1]
      simp

private theorem mem_distinctRegions_of_mem_allRegions_fan_aux
    (f : List LLBC.RegionVar → List LLBC.RegionVar → List LLBC.RegionVar)
    (_hf0 : ∀ seen, f seen [] = [])
    (hf1 : ∀ seen ρ rs, f seen (ρ :: rs) = if seen.contains ρ then f seen rs else ρ :: f (ρ :: seen) rs) :
    ∀ (rs seen : List LLBC.RegionVar) (r : LLBC.RegionVar),
      r ∈ rs → r ∉ seen → r ∈ f seen rs := by
  intro rs
  induction rs with
  | nil => intro _ _ hr; cases hr
  | cons ρ rs ih =>
    intro seen r hr hns
    rw [hf1]
    rcases List.mem_cons.mp hr with rfl | hrt
    · have hcf : seen.contains r = false := Bool.eq_false_iff.mpr fun hc => hns (List.contains_iff_mem.mp hc)
      rw [hcf]
      simp
    · by_cases hcp : seen.contains ρ = true
      · simp only [hcp, ↓reduceIte]; exact ih seen r hrt hns
      · simp only [hcp, Bool.false_eq_true, ↓reduceIte]
        by_cases hrp : r = ρ
        · subst hrp; exact List.mem_cons_self
        · exact List.mem_cons_of_mem ρ (ih (ρ :: seen) r hrt (fun h => by
            rcases List.mem_cons.mp h with h1 | h2
            · exact hrp h1
            · exact hns h2))

private theorem mem_distinctRegions_of_mem_allRegions_fan (τ : LLBCSharp.Ty) (r : LLBC.RegionVar)
    (h : r ∈ τ.allRegions) : r ∈ τ.distinctRegions := by
  unfold LLBCSharp.Ty.distinctRegions
  exact mem_distinctRegions_of_mem_allRegions_fan_aux _ (fun _ => rfl) (fun _ _ _ => rfl)
    τ.allRegions [] r h (fun hm => by cases hm)

mutual
private theorem toSymbolicTy_hasBorrows_false_of_allRegions_nil_fan :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).allRegions = [] → (LLBCSharp.toSymbolicTy τ).hasBorrows = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, List.append_eq_nil_iff] at h
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows,
      toSymbolicTy_hasBorrows_false_of_allRegions_nil_fan τ₀ h.1,
      toSymbolicTy_hasBorrows_false_of_allRegions_nil_fan τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions] at h
  | .unsafeCell τ₀, h => by
    simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] using
      toSymbolicTy_hasBorrows_false_of_allRegions_nil_fan τ₀ h
  | .adt (.mk nm args szm1 m fr rs bms), h => by
    simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.AdtSpec.allRegions] at h
    have hrs : rs = [] := (List.append_eq_nil_iff.mp h).1
    have hargs : args.allRegions = [] := (List.append_eq_nil_iff.mp h).2
    have hargs_b := toSymbolicTyList_hasBorrows_false_of_allRegions_nil_fan args hargs
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, hrs, hargs_b]

private theorem toSymbolicTyList_hasBorrows_false_of_allRegions_nil_fan :
    ∀ (args : LLBC.TyList), args.allRegions = [] → args.hasBorrows = false
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [LLBC.TyList.allRegions, List.append_eq_nil_iff] at h
    have hhd_s : (LLBCSharp.toSymbolicTy hd).allRegions = [] := by
      rw [toSymbolicTy_allRegions_eq_fan]; exact h.1
    have hhd := toSymbolicTy_hasBorrows_false_of_allRegions_nil_fan hd hhd_s
    rw [toSymbolicTy_hasBorrows_eq_fan] at hhd
    simp [LLBC.TyList.hasBorrows, hhd, toSymbolicTyList_hasBorrows_false_of_allRegions_nil_fan tl h.2]
end

private theorem substGValWith_hasNoBorrowsOrBot_fan (θ : TySubst) :
    ∀ (v : GVal), v.hasNoBorrowsOrBotGen = true →
      (substGValWith false (fun _ => 0) θ v).hasNoBorrowsOrBot = true
  | .lit _, _ | .unit, _ | .sym _ _, _ | .loanMut _ _, _ => rfl
  | .bot _, h | .ignored _, h | .borrowShr _ _, h | .borrowMut _ _, h
  | .resBorrowMut _ _, h | .symB _ _, h => by simp [GVal.hasNoBorrowsOrBotGen] at h
  | .loanShr _ v, h => by
    simpa [GVal.hasNoBorrowsOrBotGen, substGValWith, LLBCSharp.Val.hasNoBorrowsOrBot] using
      substGValWith_hasNoBorrowsOrBot_fan θ v h
  | .left v _, h | .right _ v, h => by
    simpa [GVal.hasNoBorrowsOrBotGen, substGValWith, LLBCSharp.Val.hasNoBorrowsOrBot] using
      substGValWith_hasNoBorrowsOrBot_fan θ v h
  | .pair v₀ v₁, h => by
    simp only [GVal.hasNoBorrowsOrBotGen, Bool.and_eq_true] at h
    simp [substGValWith, LLBCSharp.Val.hasNoBorrowsOrBot,
      substGValWith_hasNoBorrowsOrBot_fan θ v₀ h.1,
      substGValWith_hasNoBorrowsOrBot_fan θ v₁ h.2]

/-- Computable continuation transformer lowering `ToAbsGen` in fanout mode (`expandRefMut = false`). -/
def synthToAbsGenITreeFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    (m_u : LLBCSharp.SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) LLBCSharp.DataVal) :
    {v : GVal} → {As : List GRegionAbs} → ToAbsGen tps v As → LLBCSharp.ContITree E R → LLBCSharp.ContITree E R
  | _, _, .empty _, k => k
  | _, _, .plain absId _ _ _, k => fun ρ => k (ρ.setBack (fanoutAbsId absId 0) (fun _ => .ret []))
  | _, _, .sumLeft h, k =>
    synthToAbsGenITreeFanout tps θ
      (fun ρ => ITree.bind (m_u ρ) (fun | .inl dv' => .ret dv' | _ => ITree.ub))
      h k
  | _, _, .sumRight h, k =>
    synthToAbsGenITreeFanout tps θ
      (fun ρ => ITree.bind (m_u ρ) (fun | .inr dv' => .ret dv' | _ => ITree.ub))
      h k
  | _, _, .pair h₀ h₁ _, k =>
    let k_r := synthToAbsGenITreeFanout tps θ
      (fun ρ => ITree.bind (m_u ρ) (fun | .pair _ dv_r => .ret dv_r | _ => ITree.ub))
      h₁ k
    synthToAbsGenITreeFanout tps θ
      (fun ρ => ITree.bind (m_u ρ) (fun | .pair dv_l _ => .ret dv_l | _ => ITree.ub))
      h₀ k_r
  | _, _, .sharedBorrow absId _ _ _ _, k => fun ρ => k (ρ.setBack (fanoutAbsId absId 0) (fun _ => .ret []))
  | _, _, .sharedLoan absId _ _ v_s _, k =>
    LLBCSharp.synthesizeToAbsSharedLoanITree m_u (substGValWith false (fun _ => 0) θ v_s)
      (fanoutAbsId absId 0) k
  | _, _, .mutLoan absId _ _ _ _, k => fun ρ => k (ρ.setBack (fanoutAbsId absId 0) (fun _ => .ret []))
  | _, _, .mutBorrow (v := v_in) (As := As_in) (absId := absId) .., k =>
    LLBCSharp.synthesizeToAbsMutBorrowITree m_u (substGValWith false (fun _ => 0) θ v_in)
      (substGAbsListFanout false (fun _ => 0) tps θ As_in)
      (fanoutAbsId absId 0) k
  | _, _, .symB absId _ _ τ _ _ _ _ _ _, k =>
    if (substGTySym θ τ).hasBorrows then
      LLBCSharp.synthesizeToAbsSymBITree m_u (substGTySym θ τ) (fanoutAbsId absId 0) k
    else k

/-- Lower `ToAbsGen` into `LLBCSharp.ToAbsITree` in fanout mode (`expandRefMut = false`).
    Note non-`symB` abstractions always have `isFannedOut = false`, and `symB` requires
    `A.regions ≠ []` and `A.fanoutCount tps θ ≤ 1` when `(substGTySym θ τ).hasBorrows = true`. -/
theorem toAbsGen_toITreeFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htoAbs : ∀ {v : GVal} {As : List GRegionAbs}, ToAbsGen tps v As →
      (∀ A ∈ As, A.isImplicit = false) →
      LLBCSharp.ToAbs (substGValWith false (fun _ => 0) θ v)
        (substGAbsListFanout false (fun _ => 0) tps θ As))
    (m_u : LLBCSharp.SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) LLBCSharp.DataVal)
    {v : GVal} {As : List GRegionAbs} (h : ToAbsGen tps v As)
    (hcnt1 : ∀ A ∈ As, A.isFannedOut = true → A.fanoutCount tps θ ≤ 1)
    (hreg_le1 : ∀ A ∈ As, A.isImplicit = true → A.isFannedOut = false →
      ∀ r ∈ A.regions, (mapRegionDedup tps θ r).length ≤ 1)
    (hnonemp : ∀ A ∈ As, A.isImplicit = true → A.regions ≠ [])
    (hdist : ∀ A ∈ As, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ A.projs →
      (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegionDedup tps θ))
    (hnr : ∀ A ∈ As, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ A.projs →
      τ.noRawPtrRegionsStrictGen tps = true)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.ToAbsITree m_u (substGValWith false (fun _ => 0) θ v)
      (substGAbsListFanout false (fun _ => 0) tps θ As)
      k (synthToAbsGenITreeFanout tps θ m_u h k) := by
  induction h generalizing m_u k with
  | empty hplain =>
    have hnil : substGAbsListFanout false (fun _ => 0) tps θ [] = [] := rfl
    rw [hnil]
    dsimp only [synthToAbsGenITreeFanout]
    exact .empty (substGValWith_hasNoLoansOrBorrows_fan θ _ hplain)
  | @plain absId regions v_p hplain hnoStaticReg =>
    have hsub : substGAbsListFanout false (fun _ => 0) tps θ
        [{ absId := absId, regions := regions, vals := [v_p] }] =
        [{ absId := fanoutAbsId absId 0, regions := (regions.flatMap (mapRegionDedup tps θ)).eraseDups,
           vals := [substGValWith false (fun _ => 0) θ v_p] }] := by
      simp [substGAbsListFanout, substGAbsListFanoutAux, substGRegionAbsFanout?,
        GRegionAbs.isErased, GRegionAbs.isFannedOut, GRegionAbs.fanoutRegions,
        substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs]
    rw [hsub]
    dsimp only [synthToAbsGenITreeFanout]
    exact .plain (fanoutAbsId absId 0) ((regions.flatMap (mapRegionDedup tps θ)).eraseDups)
      (substGValWith_isPlainVal_of_isPlain_fan θ _ hplain)
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regions })
        (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | sumLeft _ ih =>
    exact .sumLeft (ih _ hcnt1 hreg_le1 hnonemp hdist hnr k)
  | sumRight _ ih =>
    exact .sumRight (ih _ hcnt1 hreg_le1 hnonemp hdist hnr k)
  | @pair v₀ v₁ As₀ As₁ h₀ h₁ hdisj ih₀ ih₁ =>
    have hcnt1₀ : ∀ A ∈ As₀, A.isFannedOut = true → A.fanoutCount tps θ ≤ 1 :=
      fun A hA => hcnt1 A (List.mem_append.mpr (Or.inl hA))
    have hcnt1₁ : ∀ A ∈ As₁, A.isFannedOut = true → A.fanoutCount tps θ ≤ 1 :=
      fun A hA => hcnt1 A (List.mem_append.mpr (Or.inr hA))
    have hrl₀ : ∀ A ∈ As₀, A.isImplicit = true → A.isFannedOut = false →
        ∀ r ∈ A.regions, (mapRegionDedup tps θ r).length ≤ 1 :=
      fun A hA => hreg_le1 A (List.mem_append.mpr (Or.inl hA))
    have hrl₁ : ∀ A ∈ As₁, A.isImplicit = true → A.isFannedOut = false →
        ∀ r ∈ A.regions, (mapRegionDedup tps θ r).length ≤ 1 :=
      fun A hA => hreg_le1 A (List.mem_append.mpr (Or.inr hA))
    have hne₀ : ∀ A ∈ As₀, A.isImplicit = true → A.regions ≠ [] :=
      fun A hA => hnonemp A (List.mem_append.mpr (Or.inl hA))
    have hne₁ : ∀ A ∈ As₁, A.isImplicit = true → A.regions ≠ [] :=
      fun A hA => hnonemp A (List.mem_append.mpr (Or.inr hA))
    have hdist₀ : ∀ A ∈ As₀, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ A.projs →
        (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegionDedup tps θ) :=
      fun A hA => hdist A (List.mem_append.mpr (Or.inl hA))
    have hdist₁ : ∀ A ∈ As₁, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ A.projs →
        (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegionDedup tps θ) :=
      fun A hA => hdist A (List.mem_append.mpr (Or.inr hA))
    have hnr₀ : ∀ A ∈ As₀, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ A.projs →
        τ.noRawPtrRegionsStrictGen tps = true :=
      fun A hA => hnr A (List.mem_append.mpr (Or.inl hA))
    have hnr₁ : ∀ A ∈ As₁, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ A.projs →
        τ.noRawPtrRegionsStrictGen tps = true :=
      fun A hA => hnr A (List.mem_append.mpr (Or.inr hA))
    have hdisj_c : ∀ id ∈ (substGAbsListFanout false (fun _ => 0) tps θ As₀).map LLBCSharp.RegionAbs.absId,
        id ∉ (substGAbsListFanout false (fun _ => 0) tps θ As₁).map LLBCSharp.RegionAbs.absId := by
      intro id hm₀ hm₁
      rw [List.mem_map] at hm₀ hm₁
      obtain ⟨Ac₀, hAc₀, rfl⟩ := hm₀
      obtain ⟨Ac₁, hAc₁, hid₁⟩ := hm₁
      dsimp only [substGAbsListFanout] at hAc₀ hAc₁
      rw [mem_substGAbsListFanoutAux_iff] at hAc₀ hAc₁
      obtain ⟨A₀, hA₀, hs₀⟩ := hAc₀
      obtain ⟨A₁, hA₁, hs₁⟩ := hAc₁
      obtain ⟨_, _, _, rfl⟩ := mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ _ hs₀
      obtain ⟨_, _, _, rfl⟩ := mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ _ hs₁
      dsimp only [substGRegionAbsOne] at hid₁ ⊢
      have heq := (fanoutAbsId_inj hid₁).1
      exact hdisj A₀.absId (List.mem_map_of_mem hA₀) (heq ▸ List.mem_map_of_mem hA₁)
    rw [substGAbsListFanout_append_of_edgeOut_waits_nil_fan tps θ As₀ As₁
      (toAbsGen_waits_edgeOut_eq_nil_fan h₀) (toAbsGen_waits_edgeOut_eq_nil_fan h₁)]
    exact .pair (ih₀ _ hcnt1₀ hrl₀ hne₀ hdist₀ hnr₀ _) (ih₁ _ hcnt1₁ hrl₁ hne₁ hdist₁ hnr₁ k) hdisj_c
  | sharedBorrow absId regions ℓ τ hnoStaticReg =>
    have hsub : substGAbsListFanout false (fun _ => 0) tps θ
        [{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }] =
        [{ absId := fanoutAbsId absId 0, regions := (regions.flatMap (mapRegionDedup tps θ)).eraseDups,
           vals := [.borrowShr ℓ (substGTySym θ τ)] }] := by
      simp [substGAbsListFanout, substGAbsListFanoutAux, substGRegionAbsFanout?,
        GRegionAbs.isErased, GRegionAbs.isFannedOut, GRegionAbs.fanoutRegions,
        substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs, substGValWith]
    rw [hsub]
    dsimp only [synthToAbsGenITreeFanout]
    exact .sharedBorrow (fanoutAbsId absId 0) ((regions.flatMap (mapRegionDedup tps θ)).eraseDups) ℓ (substGTySym θ τ)
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regions })
        (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | sharedLoan absId regions ℓ v_s hnoStaticReg =>
    have hsub : substGAbsListFanout false (fun _ => 0) tps θ
        [{ absId := absId, regions := regions, vals := [.loanShr ℓ v_s] }] =
        [{ absId := fanoutAbsId absId 0, regions := (regions.flatMap (mapRegionDedup tps θ)).eraseDups,
           vals := [.loanShr ℓ (substGValWith false (fun _ => 0) θ v_s)] }] := by
      simp [substGAbsListFanout, substGAbsListFanoutAux, substGRegionAbsFanout?,
        GRegionAbs.isErased, GRegionAbs.isFannedOut, GRegionAbs.fanoutRegions,
        substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs, substGValWith]
    rw [hsub]
    dsimp only [synthToAbsGenITreeFanout]
    exact .sharedLoan (fanoutAbsId absId 0) ((regions.flatMap (mapRegionDedup tps θ)).eraseDups) ℓ
      (substGValWith false (fun _ => 0) θ v_s)
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regions })
        (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | mutLoan absId regions ℓ τ hnoStaticReg =>
    have hsub : substGAbsListFanout false (fun _ => 0) tps θ
        [{ absId := absId, regions := regions, vals := [.loanMut ℓ τ] }] =
        [{ absId := fanoutAbsId absId 0, regions := (regions.flatMap (mapRegionDedup tps θ)).eraseDups,
           vals := [.loanMut ℓ (substGTySym θ τ)] }] := by
      simp [substGAbsListFanout, substGAbsListFanoutAux, substGRegionAbsFanout?,
        GRegionAbs.isErased, GRegionAbs.isFannedOut, GRegionAbs.fanoutRegions,
        substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs, substGValWith]
    rw [hsub]
    dsimp only [synthToAbsGenITreeFanout]
    exact .mutLoan (fanoutAbsId absId 0) ((regions.flatMap (mapRegionDedup tps θ)).eraseDups) ℓ (substGTySym θ τ)
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regions })
        (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | @mutBorrow ℓ v_in As_in absId regions τ hnoBor hinner hnotMem hsize hty hnoStaticReg =>
    have hnil_projs := toAbsGen_mutBorrow_projs_nil_fan hnoBor hinner
    have hnoImp : ∀ A ∈ As_in, A.isImplicit = false := fun A hA => (hnil_projs A hA).2.1
    have hinner_c := htoAbs hinner hnoImp
    have hprojs_nil : As_in.flatMap GRegionAbs.projs = [] := by
      rw [List.flatMap_eq_nil_iff]; intro A hA; exact (hnil_projs A hA).1
    have hvals_flat : (As_in.flatMap GRegionAbs.vals).map (substGValWith false (fun _ => 0) θ) =
        (substGAbsListFanout false (fun _ => 0) tps θ As_in).flatMap LLBCSharp.RegionAbs.vals := by
      have hwe := toAbsGen_waits_edgeOut_eq_nil_fan hinner
      dsimp only [substGAbsListFanout]
      rw [substGAbsListFanoutAux_eq_flatMap_of_noPair_fan tps θ _ As_in (fun A hA => (hwe A hA).2)]
      suffices hfm : ∀ L : List GRegionAbs,
          (∀ A ∈ L, A.projs = [] ∧ A.isImplicit = false ∧ A.isFannedOut = false) →
          (L.flatMap GRegionAbs.vals).map (substGValWith false (fun _ => 0) θ) =
            (L.flatMap (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ As_in))).flatMap
              LLBCSharp.RegionAbs.vals from
        hfm As_in hnil_projs
      intro L hL
      induction L with
      | nil => rfl
      | cons B Bs ihB =>
        have hB := hL B List.mem_cons_self
        have hBs : ∀ A ∈ Bs, A.projs = [] ∧ A.isImplicit = false ∧ A.isFannedOut = false :=
          fun A hA => hL A (List.mem_cons_of_mem B hA)
        have hBer : B.isErased tps θ = false := by simp [GRegionAbs.isErased, hB.2.1]
        have hsubB : substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ As_in) B =
            [{ absId := fanoutAbsId B.absId 0,
               regions := (B.regions.flatMap (mapRegionDedup tps θ)).eraseDups,
               vals := B.vals.map (substGValWith false (fun _ => 0) θ),
               projs := [],
               waitsOn := (B.waitsOn.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ As_in) false B.regions 0)),
               edgeOutTys := (B.edgeOutIds.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ As_in) false B.regions 0)).map (·, []),
               noPureShr := B.noPureShr }] := by
          unfold substGRegionAbsFanout?
          simp [hBer, hB.2.2, GRegionAbs.fanoutRegions, substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs, hB.1]
        simp only [List.flatMap_cons, List.map_append, hsubB, List.singleton_append, ihB hBs]
    have hprojs_c : (substGAbsListFanout false (fun _ => 0) tps θ As_in).flatMap LLBCSharp.RegionAbs.projs = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro Bc hBc
      dsimp only [substGAbsListFanout] at hBc
      rw [mem_substGAbsListFanoutAux_iff] at hBc
      obtain ⟨B, hB, hs⟩ := hBc
      obtain ⟨_, _, _, rfl⟩ := mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ _ hs
      have hBp := (hnil_projs B hB).1
      simp only [substGRegionAbsOne, fanoutMappedProjs]
      split <;> simp [hBp]
    have hsub : substGAbsListFanout false (fun _ => 0) tps θ
        [{ absId := absId, regions := regions,
           vals := .borrowMut ℓ (.ignored τ) :: As_in.flatMap GRegionAbs.vals,
           projs := As_in.flatMap GRegionAbs.projs }] =
        [{ absId := fanoutAbsId absId 0, regions := (regions.flatMap (mapRegionDedup tps θ)).eraseDups,
           vals := .borrowMut ℓ (.ignored (substGTySym θ τ)) ::
             (substGAbsListFanout false (fun _ => 0) tps θ As_in).flatMap LLBCSharp.RegionAbs.vals,
           projs := (substGAbsListFanout false (fun _ => 0) tps θ As_in).flatMap LLBCSharp.RegionAbs.projs }] := by
      rw [← hvals_flat, hprojs_c]
      simp [substGAbsListFanout, substGAbsListFanoutAux, substGRegionAbsFanout?,
        GRegionAbs.isErased, GRegionAbs.isFannedOut, GRegionAbs.fanoutRegions,
        substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs, substGValWith, hprojs_nil]
    have hnotMem_c : fanoutAbsId absId 0 ∉
        (substGAbsListFanout false (fun _ => 0) tps θ As_in).map LLBCSharp.RegionAbs.absId := by
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨Bc, hBc, hid⟩ := hm
      dsimp only [substGAbsListFanout] at hBc
      rw [mem_substGAbsListFanoutAux_iff] at hBc
      obtain ⟨B, hB, hs⟩ := hBc
      obtain ⟨_, _, _, rfl⟩ := mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ _ hs
      dsimp only [substGRegionAbsOne] at hid
      exact hnotMem ((fanoutAbsId_inj hid).1 ▸ List.mem_map_of_mem hB)
    have hnoBor_c : (substGValWith false (fun _ => 0) θ v_in).hasNoBorrowsOrBot = true :=
      substGValWith_hasNoBorrowsOrBot_fan θ v_in hnoBor
    have hty_in : (substGValWith false (fun _ => 0) θ v_in).ty = substGTySym θ τ := by
      rw [substGValWith_ty_of_hasNoBorrowsOrBotGen_fan θ v_in hnoBor, hty]
    have hsize_c : (substGValWith false (fun _ => 0) θ v_in).sizeof = (substGTySym θ τ).sizeof := by
      rw [← LLBCSharp.Val.sizeof_ty, hty_in]
    rw [hsub]
    dsimp only [synthToAbsGenITreeFanout, substGValWith]
    exact .mutBorrow (fanoutAbsId absId 0) ((regions.flatMap (mapRegionDedup tps θ)).eraseDups)
      hnoBor_c hinner_c hnotMem_c hsize_c hty_in
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regions })
        (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | @symB absId regions σ τ _ hflat hforget hregs hnoStaticReg hnoStaticTy =>
    let A : GRegionAbs :=
      { absId := absId, regions := regions,
        projs := regions.map (fun r => .projBorrows σ τ [r]), isImplicit := true }
    have hnoStaticReg_c : (A.fanoutRegions tps θ).contains LLBCSharp.staticRegion = false :=
      fanoutRegions_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg
    have hnoStaticTy_c : (substGTySym θ τ).containsRegion LLBCSharp.staticRegion = false := by
      rcases hnoStaticTy with hnoStaticTy | ⟨tp, htp, rfl⟩
      · exact substGTySym_containsStatic_false_of_tp tps θ (fun tp htp => (hval tp htp).2.2.2.2.2.2.2.2.1)
          (fun _ htp _ => hval.not_containsStatic htp) τ hnoStaticTy
      · exact hval.not_containsStatic htp
    have hflat_c : (substGTySym θ τ).flatMut = true := gTy_flatMut_subst_fan hval hflat
    have hforget_c : (substGTySym θ τ).isFlatSymForget = true := gTy_isFlatSymForget_subst_fan hval hforget
    by_cases hbor : (substGTySym θ τ).hasBorrows = false
    · have hregs_nil : regions.flatMap (mapRegion tps θ) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro r hr
        rcases hregs with ⟨tp, htp, r_tp, _, hreg, rfl, rfl⟩ | ⟨_, hreg_eq⟩
        · simp only [List.mem_singleton] at hr; subst hr
          rw [mapRegion_of_tp_fan himp_uniq htp hreg]
          have hnr_c : (substGTySym θ (.tvar tp.id)).noRawPtrRegions = true := (hval tp htp).2.2.2.1
          have hnoreg := hasNoRegions_of_hasBorrows_false_of_noRawPtrRegions _ hbor hnr_c
          dsimp only [substGTySym, substGTy] at hnoreg ⊢
          rw [toSymbolicTy_allRegions_eq_fan]
          exact llbc_hasNoRegions_eq_allRegions_nil_fan (θ tp.id) hnoreg
        · have hregs_ne : regions ≠ [] := hnonemp A List.mem_cons_self rfl
          obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil regions hregs_ne
          have hp0 : GAbsProj.projBorrows σ τ [r₀] ∈ A.projs :=
            List.mem_map.mpr ⟨r₀, hr₀, rfl⟩
          rw [hreg_eq] at hr
          exact allRegionsGen_mapRegion_empty_fan hval himp_uniq τ
            (hnr A List.mem_cons_self σ τ [r₀] hp0) hbor r (List.mem_eraseDups.mp hr)
      have hAer : A.isErased tps θ = true := by
        simp [GRegionAbs.isErased, A, hregs_nil]
      have hsub : substGAbsListFanout false (fun _ => 0) tps θ [A] = [] := by
        simp [substGAbsListFanout, substGAbsListFanoutAux, substGRegionAbsFanout?, hAer]
      have hval_sb : substGValWith false (fun _ => 0) θ (.symB σ τ) = .sym σ (substGTySym θ τ) := by
        simp [substGValWith, hbor]
      change LLBCSharp.ToAbsITree m_u _ (substGAbsListFanout false (fun _ => 0) tps θ [A]) _ _
      rw [hsub, hval_sb]
      dsimp only [synthToAbsGenITreeFanout]
      simp only [hbor, Bool.false_eq_true, ↓reduceIte]
      exact .empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])
    · have hbor_true : (substGTySym θ τ).hasBorrows = true := (Bool.not_eq_false _).mp hbor
      have hregs_ne : regions ≠ [] := hnonemp A List.mem_cons_self rfl
      obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil regions hregs_ne
      have hp₀ : GAbsProj.projBorrows σ τ [r₀] ∈ A.projs := List.mem_map.mpr ⟨r₀, hr₀, rfl⟩
      have hdist_eq := hdist A List.mem_cons_self σ τ [r₀] hp₀
      have hne_regs : regions.flatMap (mapRegion tps θ) ≠ [] := by
        intro heq
        cases hall : (substGTySym θ τ).allRegions with
        | nil =>
          have hsym : (substGTySym θ τ).hasBorrows = false :=
            toSymbolicTy_hasBorrows_false_of_allRegions_nil_fan (substGTy θ τ) hall
          simp [hbor_true] at hsym
        | cons x xs =>
          have hm : x ∈ (substGTySym θ τ).distinctRegions :=
            mem_distinctRegions_of_mem_allRegions_fan (substGTySym θ τ) x (hall ▸ List.mem_cons_self)
          rw [hdist_eq, List.mem_flatMap] at hm
          obtain ⟨r, hr, hmx⟩ := hm
          have hmx' : x ∈ regions.flatMap (mapRegion tps θ) :=
            List.mem_flatMap.mpr ⟨r, hr, mem_mapRegionDedup_iff.mp hmx⟩
          rw [heq] at hmx'; cases hmx'
      have hAer : A.isErased tps θ = false := by
        simp [GRegionAbs.isErased, A, hne_regs]
      have hnd_fr : (regions.flatMap (mapRegionDedup tps θ)).Nodup := by
        rw [← hdist_eq]; exact ty_distinctRegions_nodup_fan _
      have hfr_eq : A.fanoutRegions tps θ = regions.flatMap (mapRegionDedup tps θ) := by
        dsimp only [GRegionAbs.fanoutRegions, A]
        exact eraseDups_eq_self_of_nodup hnd_fr
      have hval_sb : substGValWith false (fun _ => 0) θ (.symB σ τ) = .symB σ (substGTySym θ τ) := by
        simp [substGValWith, hbor_true]
      change LLBCSharp.ToAbsITree m_u _ (substGAbsListFanout false (fun _ => 0) tps θ [A]) _ _
      by_cases hfan : A.isFannedOut = true
      · have hcnt : A.fanoutCount tps θ ≤ 1 := hcnt1 A List.mem_cons_self hfan
        have hpos : 0 < A.fanoutCount tps θ := fanoutCount_pos_of_not_erased tps θ hAer
        have hlen1 : (A.fanoutRegions tps θ).length = 1 := by
          have : A.fanoutCount tps θ = (A.fanoutRegions tps θ).length := by
            simp [GRegionAbs.fanoutCount, hAer, hfan]
          omega
        cases hfr : A.fanoutRegions tps θ with
        | nil => rw [hfr] at hlen1; cases hlen1
        | cons c rest =>
          rw [hfr, List.length_cons] at hlen1
          have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hrest
          have hregs_dedup : regions.flatMap (mapRegionDedup tps θ) = [c] := hfr_eq.symm.trans hfr
          have hdist_c : (substGTySym θ τ).distinctRegions = [c] := hdist_eq.trans hregs_dedup
          have hcx : (substGTySym θ τ).containsRegion c = true :=
            containsRegion_of_mem_distinctRegions_fan (substGTySym θ τ) c (hdist_c ▸ List.mem_cons_self)
          have hregs_flat_mem : ∀ r ∈ regions, mapRegion tps θ r = [] ∨
              (c ∈ mapRegion tps θ r ∧ ∀ x ∈ mapRegion tps θ r, x = c) := by
            intro r hr
            cases hm : mapRegion tps θ r with
            | nil => exact Or.inl rfl
            | cons y ys =>
              right
              have hy : y ∈ mapRegionDedup tps θ r :=
                mem_mapRegionDedup_iff.mpr (by rw [hm]; exact List.mem_cons_self)
              have hy_in : y ∈ regions.flatMap (mapRegionDedup tps θ) := List.mem_flatMap.mpr ⟨r, hr, hy⟩
              rw [hregs_dedup, List.mem_singleton] at hy_in
              subst hy_in
              refine ⟨List.mem_cons_self, fun x hx => ?_⟩
              have hx' : x ∈ regions.flatMap (mapRegionDedup tps θ) :=
                List.mem_flatMap.mpr ⟨r, hr, mem_mapRegionDedup_iff.mpr (by rw [hm]; exact hx)⟩
              rw [hregs_dedup, List.mem_singleton] at hx'; exact hx'
          have hprojs_at : A.projs.filterMap (substGAbsProjAt? tps θ c) =
              [.projBorrows σ (substGTySym θ τ) [c]] := by
            have hregs_nonemp : ∃ r ∈ regions, c ∈ mapRegion tps θ r := by
              have hc' : c ∈ regions.flatMap (mapRegionDedup tps θ) := hregs_dedup ▸ List.mem_cons_self
              obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp hc'
              exact ⟨r, hr, mem_mapRegionDedup_iff.mp hcr⟩
            have hlen_rs : regions.length = 1 := by
              have hfan' : A.isFannedOut = true := hfan
              simpa [A, GRegionAbs.isFannedOut] using hfan'
            clear hfr hlen1 hpos hcnt hAer hdist_eq hregs_dedup hdist_c
            dsimp only [A]
            cases regions with
            | nil => obtain ⟨_, hr, _⟩ := hregs_nonemp; cases hr
            | cons r rs =>
              have hrs_nil : rs = [] := by simp at hlen_rs; exact hlen_rs
              subst hrs_nil
              simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil]
              rcases hregs_flat_mem r List.mem_cons_self with hnil | ⟨hcr, _⟩
              · obtain ⟨r', hr', hcr'⟩ := hregs_nonemp
                simp only [List.mem_singleton] at hr'; subst hr'
                rw [hnil] at hcr'; cases hcr'
              · dsimp only [substGAbsProjAt?]
                simp [hcx, hcr]
          have hsub : substGAbsListFanout false (fun _ => 0) tps θ [A] =
              [{ absId := fanoutAbsId absId 0, regions := [c], vals := [],
                 projs := (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) }] := by
            dsimp only [substGAbsListFanout, substGAbsListFanoutAux, substGRegionAbsFanout?]
            simp only [hAer, Bool.false_eq_true, ↓reduceIte, hfan, hfr, List.zipIdx_cons, List.zipIdx_nil,
              List.map_cons, List.map_nil, List.singleton_inj]
            dsimp only [substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs]
            simp [hprojs_at, hdist_c, A]
          rw [hsub, hval_sb]
          dsimp only [synthToAbsGenITreeFanout]
          simp only [hbor_true, ↓reduceIte]
          exact .symB (fanoutAbsId absId 0) [c] σ (substGTySym θ τ) hflat_c hforget_c
            (hfr ▸ hnoStaticReg_c) hnoStaticTy_c
      · have hfan_f : A.isFannedOut = false := Bool.eq_false_iff.mpr hfan
        have hlen_le1 : ∀ r ∈ regions, (mapRegionDedup tps θ r).length ≤ 1 :=
          hreg_le1 A List.mem_cons_self rfl hfan_f
        have hprojs_nf : A.projs.filterMap (substGAbsProjDedup? tps θ) =
            (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) := by
          dsimp only [A]
          rw [filterMap_projBorrows_of_le_one_fan tps θ σ τ regions hlen_le1, ← hdist_eq]
        have hsub : substGAbsListFanout false (fun _ => 0) tps θ [A] =
            [{ absId := fanoutAbsId absId 0, regions := A.fanoutRegions tps θ, vals := [],
               projs := (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) }] := by
          dsimp only [substGAbsListFanout, substGAbsListFanoutAux, substGRegionAbsFanout?]
          simp only [hAer, hfan_f, Bool.false_eq_true, ↓reduceIte, List.singleton_inj]
          dsimp only [substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs]
          simp [hprojs_nf, A]
        rw [hsub, hval_sb, hfr_eq]
        dsimp only [synthToAbsGenITreeFanout]
        simp only [hbor_true, ↓reduceIte]
        exact .symB (fanoutAbsId absId 0) (regions.flatMap (mapRegionDedup tps θ)) σ (substGTySym θ τ)
          hflat_c hforget_c (hfr_eq ▸ hnoStaticReg_c) hnoStaticTy_c

/-! ### Remaining Non-Merge `StateRelGen` Lowerings -/

private theorem gState_updateAbsVals_eq_self_fan {Ω : GState} {A : GRegionAbs}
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

private theorem substGRegionAbsFanout?_head_vals_fan (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) {A : GRegionAbs} {Ac : LLBCSharp.RegionAbs} {rest : List LLBCSharp.RegionAbs}
    (hsub : substGRegionAbsFanout? false (fun _ => 0) tps θ metaList A = Ac :: rest) :
    Ac.vals = A.vals.map (substGValWith false (fun _ => 0) θ) := by
  dsimp only [substGRegionAbsFanout?] at hsub
  split at hsub
  · cases hsub
  · split at hsub
    · cases hfr : A.fanoutRegions tps θ with
      | nil => rw [hfr] at hsub; simp at hsub
      | cons c cs =>
        rw [hfr, List.zipIdx_cons, List.map_cons, List.cons.injEq] at hsub
        rcases hsub with ⟨rfl, _⟩
        simp [substGRegionAbsOne, fanoutExtraVals]
    · simp only [List.cons.injEq] at hsub
      rcases hsub with ⟨rfl, _⟩
      simp [substGRegionAbsOne, fanoutExtraVals]

private theorem state_findAbs?_updateAbsNoPureShr_ne_fan (S : LLBCSharp.State)
    {aid cid : LLBCSharp.AbsId} (hne : cid ≠ aid) :
    (S.updateAbsNoPureShr aid true).findAbs? cid = S.findAbs? cid := by
  dsimp only [LLBCSharp.State.findAbs?, LLBCSharp.State.updateAbsNoPureShr]
  induction S.abs with
  | nil => rfl
  | cons B Bs ih =>
    rw [List.map_cons]
    by_cases hBa : B.absId = aid
    · subst hBa
      simp only [beq_self_eq_true, ↓reduceIte, List.find?_cons, beq_false_of_ne hne.symm, ih]
    · have hBaf : (B.absId == aid) = false := beq_false_of_ne hBa
      simp only [hBaf, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      cases B.absId == cid
      · exact ih
      · rfl

theorem mem_mapFanoutTargetIds_fst_fan (metaList : List FanoutMeta)
    (srcFanned : Bool) (srcRegs : List LLBC.RegionVar) (idx : Nat)
    (tid x : LLBCSharp.AbsId)
    (hx : x ∈ mapFanoutTargetIds metaList srcFanned srcRegs idx tid) :
    ∃ j : Nat, x = fanoutAbsId tid j := by
  dsimp only [mapFanoutTargetIds] at hx
  cases hfind : metaList.find? (fun e => e.1 == tid) with
  | none => rw [hfind] at hx; cases hx
  | some entry =>
    rcases entry with ⟨_, dstFanned, dstRegs, cnt⟩
    rw [hfind] at hx; dsimp only at hx
    split at hx
    · split at hx
      · split at hx
        · simp only [List.mem_singleton] at hx; exact ⟨idx, hx⟩
        · cases hx
      · simp only [List.mem_map] at hx; obtain ⟨j, _, rfl⟩ := hx; exact ⟨j, rfl⟩
    · split at hx
      · simp only [List.mem_singleton] at hx; exact ⟨0, hx⟩
      · cases hx

private theorem foldl_updateAbsNoPureShr_stateRel_fan {E : Effect} {R : Type}
    (cids : List LLBCSharp.AbsId) (S : LLBCSharp.State) (k_r : ContITree E R)
    (hnd : cids.Nodup)
    (hcond : ∀ cid ∈ cids, ∃ A_c, S.findAbs? cid = some A_c ∧ A_c.noPureShr = false ∧
      (∀ C_c ∈ S.abs, cid ∈ C_c.waitsOn → C_c.noPureShr = true) ∧ S.UniqueAbsAt cid ∧
      A_c.isStatic = false) :
    LLBCSharp.StateRelITree S (cids.foldl (fun S cid => S.updateAbsNoPureShr cid true) S) k_r k_r := by
  induction cids generalizing S with
  | nil => exact .refl S k_r
  | cons cid rest ih =>
    rw [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    obtain ⟨A_c, hfind, hfalse, hnoPure, huniq, hnst⟩ := hcond cid List.mem_cons_self
    have hAc_id : A_c.absId = cid := state_findAbs?_absId_fan hfind
    have hstep : LLBCSharp.StateRelITree S (S.updateAbsNoPureShr cid true) k_r k_r := by
      have hstep0 := LLBCSharp.StateRelITree.absTaintNoPureShr (E := E) (R := R) (k_r := k_r)
        (by rw [hAc_id]; exact hfind) hfalse (by rw [hAc_id]; exact huniq)
        (by rw [hAc_id]; exact hnoPure) hnst
      simpa [hAc_id] using hstep0
    have hrest : LLBCSharp.StateRelITree (S.updateAbsNoPureShr cid true)
        (rest.foldl (fun S cid => S.updateAbsNoPureShr cid true) (S.updateAbsNoPureShr cid true))
        k_r k_r := by
      refine ih (S.updateAbsNoPureShr cid true) hnd.2 ?_
      intro cid' hcid'
      have hne : cid' ≠ cid := fun heq => hnd.1 (heq ▸ hcid')
      obtain ⟨A', hf', hfl', hnp', hu', hnst'⟩ := hcond cid' (List.mem_cons_of_mem cid hcid')
      refine ⟨A', ?_, hfl', ?_, ?_, hnst'⟩
      · rw [state_findAbs?_updateAbsNoPureShr_ne_fan S hne]; exact hf'
      · intro C' hC' hw'
        dsimp only [LLBCSharp.State.updateAbsNoPureShr] at hC'
        rw [List.mem_map] at hC'
        obtain ⟨C, hC, rfl⟩ := hC'
        by_cases hCeq : (C.absId == cid) = true
        · simp [hCeq]
        · simp only [hCeq, Bool.false_eq_true, ↓reduceIte] at hw' ⊢
          exact hnp' C hC hw'
      · exact state_uniqueAbsAt_updateAbsNoPureShr_fan hu'
    exact .trans hstep hrest

theorem nodup_map_fanoutAbsId_fan (aid : LLBCSharp.AbsId) :
    ∀ xs : List Nat, xs.Nodup → (xs.map (fanoutAbsId aid)).Nodup
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_fanoutAbsId_fan aid xs h.2⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨y, hy, hyEq⟩ := hm
    exact h.1 ((fanoutAbsId_inj hyEq).2 ▸ hy)

theorem stateRelGen_absTaintNoPureShr_substFanout {E : Effect} {R : Type}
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
      (substGStateFanout tps θ Ω_l)
      (substGStateFanout tps θ (Ω_l.updateAbsNoPureShr A.absId true))
      k_r k_r := by
  have hfr_ns := fanoutRegions_containsStatic_false (A := A) hnc hnotStatic
  dsimp only [substGStateFanout]
  rw [substGStateFanoutWith_updateAbsNoPureShr false (fun _ => 0) tps θ hA huniq true]
  refine foldl_updateAbsNoPureShr_stateRel_fan (A.fanoutIds tps θ) _ k_r ?_ ?_
  · exact nodup_map_fanoutAbsId_fan A.absId _ List.nodup_range
  · intro cid hcid
    simp only [GRegionAbs.fanoutIds, List.mem_map, List.mem_range] at hcid
    obtain ⟨idx, hidx, rfl⟩ := hcid
    have hAer : A.isErased tps θ = false := by
      cases he : A.isErased tps θ
      · rfl
      · simp [GRegionAbs.fanoutCount, he] at hidx
    have hfind := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hAer hidx
    cases hget : (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A)[idx]? with
    | none =>
      have hlen : (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A).length =
          A.fanoutCount tps θ := substGRegionAbsFanout?_length false (fun _ => 0) tps θ _ A
      have : idx < (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A).length := by omega
      rw [List.getElem?_eq_none_iff] at hget; omega
    | some A_c =>
      rw [hget] at hfind
      have hmem : A_c ∈ substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A :=
        List.mem_of_getElem? hget
      obtain ⟨idx', regs', cOpt', hEq⟩ := mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ _ hmem
      have hAc_nst : A_c.isStatic = false := by
        dsimp only [substGRegionAbsFanout?] at hmem
        rw [hAer] at hmem
        simp only [Bool.false_eq_true, ↓reduceIte] at hmem
        dsimp only [LLBCSharp.RegionAbs.isStatic]
        rw [beq_eq_false_iff_ne]; intro heq
        split at hmem
        · obtain ⟨⟨c, j⟩, hcj, rfl⟩ := List.mem_map.mp hmem
          dsimp only [substGRegionAbsOne] at heq
          have hc_eq : c = LLBCSharp.staticRegion := List.singleton_inj.mp heq
          have hc_mem := List.mem_of_getElem? (mem_zipIdx_fan (A.fanoutRegions tps θ) 0 c j hcj).2.2
          rw [hc_eq] at hc_mem
          exact Bool.noConfusion ((List.contains_iff_mem.mpr hc_mem).symm.trans hfr_ns)
        · simp only [List.mem_singleton] at hmem; subst hmem
          dsimp only [substGRegionAbsOne] at heq
          rw [heq] at hfr_ns; simp at hfr_ns
      have hnp_c : A_c.noPureShr = false := by rw [hEq]; exact hfalse
      have huniq_c := substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq (idx := idx)
      refine ⟨A_c, hfind, hnp_c, ?_, huniq_c, hAc_nst⟩
      intro C_c hC_c hw
      dsimp only [substGStateFanoutWith, substGAbsListFanout] at hC_c
      rw [mem_substGAbsListFanoutAux_iff] at hC_c
      obtain ⟨C, hC, hsC⟩ := hC_c
      obtain ⟨_, _, _, hCEq⟩ := mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ _ hsC
      rw [hCEq] at hw ⊢
      dsimp only [substGRegionAbsOne] at hw ⊢
      obtain ⟨w, hwC, hwm⟩ := List.mem_flatMap.mp hw
      have ⟨j, hEqF⟩ := mem_mapFanoutTargetIds_fst_fan (mkFanoutMeta tps θ Ω_l.abs) C.isFannedOut C.regions _
        w (fanoutAbsId A.absId idx) hwm
      have hwa : w = A.absId := (fanoutAbsId_inj hEqF).1.symm
      exact hnoPureWaiter C hC (hwa ▸ hwC)

theorem stateRelGen_absClearValue_substFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A : GRegionAbs} {v : GVal} {pre suf : List GVal}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hclear : v.hasNoLoansOrBorrows tps = true)
    (hvals : A.vals = pre ++ [v] ++ suf)
    (huniq : Ω_l.UniqueAbsAt A.absId) (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateFanout tps θ Ω_l)
      (substGStateFanout tps θ (Ω_l.updateAbsVals A.absId (pre ++ suf)))
      k_r k_r := by
  have hAer : A.isErased tps θ = false := by
    cases h : A.isErased tps θ
    · rfl
    · exfalso
      have hnil := (her A (List.mem_of_find?_eq_some hA) h).1
      rw [hnil] at hvals; cases pre <;> cases hvals
  have hpos : 0 < A.fanoutCount tps θ := fanoutCount_pos_of_not_erased tps θ hAer
  have hfind := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hAer hpos
  obtain ⟨Ac, hsub_cons, hupd⟩ := substGStateFanoutWith_updateAbsVals false (fun _ => 0) tps θ hA huniq hAer (pre ++ suf)
  have hget0 : (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A)[0]? = some Ac := by
    rw [hsub_cons]; rfl
  rw [hget0] at hfind
  have hAc_id : Ac.absId = fanoutAbsId A.absId 0 := state_findAbs?_absId_fan hfind
  have hAc_vals : Ac.vals = A.vals.map (substGValWith false (fun _ => 0) θ) :=
    substGRegionAbsFanout?_head_vals_fan tps θ _ hsub_cons
  have hdrop : Ac.vals.drop (A.vals.map (substGValWith false (fun _ => 0) θ)).length = [] := by
    rw [hAc_vals]; exact List.drop_length
  have hvals_c : Ac.vals = pre.map (substGValWith false (fun _ => 0) θ) ++
      [substGValWith false (fun _ => 0) θ v] ++ suf.map (substGValWith false (fun _ => 0) θ) := by
    rw [hAc_vals, hvals]; simp [List.map_append]
  have hclear_c := substGValWith_hasNoLoansOrBorrows_fan θ v hclear
  have huniq_c := substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq (idx := 0)
  dsimp only [substGStateFanout]
  rw [hupd, hdrop, List.append_nil, List.map_append]
  have hstep := LLBCSharp.StateRelITree.absClearValue (E := E) (R := R) (k_r := k_r)
    (by rw [hAc_id]; exact hfind) hclear_c hvals_c (by rw [hAc_id]; exact huniq_c)
  simpa [hAc_id] using hstep

theorem stateRelGen_absPerm_substFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A : GRegionAbs} {vals' : List GVal}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hperm : A.vals.Perm vals')
    (huniq : Ω_l.UniqueAbsAt A.absId) (k_r : ContITree E R) :
    let Ω_c := substGStateFanout tps θ Ω_l
    LLBCSharp.StateRelITree Ω_c
      (substGStateFanout tps θ (Ω_l.updateAbsVals A.absId vals'))
      k_r
      (match Ω_c.findAbs? (fanoutAbsId A.absId 0) with
        | some A_c =>
          LLBCSharp.synthesizeAbsPermITree A_c (vals'.map (substGValWith false (fun _ => 0) θ)) k_r
        | none => k_r) := by
  intro Ω_c
  cases hAer : A.isErased tps θ
  · have hpos : 0 < A.fanoutCount tps θ := fanoutCount_pos_of_not_erased tps θ hAer
    have hfind := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hAer hpos
    obtain ⟨Ac, hsub_cons, hupd⟩ := substGStateFanoutWith_updateAbsVals false (fun _ => 0) tps θ hA huniq hAer vals'
    have hget0 : (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A)[0]? = some Ac := by
      rw [hsub_cons]; rfl
    rw [hget0] at hfind
    have hAc_vals : Ac.vals = A.vals.map (substGValWith false (fun _ => 0) θ) :=
      substGRegionAbsFanout?_head_vals_fan tps θ _ hsub_cons
    have hdrop : Ac.vals.drop (A.vals.map (substGValWith false (fun _ => 0) θ)).length = [] := by
      rw [hAc_vals]; exact List.drop_length
    have hperm_c : Ac.vals.Perm (vals'.map (substGValWith false (fun _ => 0) θ)) := by
      rw [hAc_vals]; exact hperm.map _
    have huniq_c := substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq (idx := 0)
    have hfind' : Ω_c.findAbs? (fanoutAbsId A.absId 0) = some Ac := hfind
    have hAc_id : Ac.absId = fanoutAbsId A.absId 0 := state_findAbs?_absId_fan hfind'
    rw [hfind']; dsimp only
    dsimp only [Ω_c, substGStateFanout] at hfind' huniq_c ⊢
    rw [hupd, hdrop, List.append_nil]
    have hfind_id : (substGStateFanoutWith false (fun _ => 0) tps θ Ω_l).findAbs? Ac.absId = some Ac := by
      rw [hAc_id]; exact hfind'
    have huniq_id : (substGStateFanoutWith false (fun _ => 0) tps θ Ω_l).UniqueAbsAt Ac.absId := by
      rw [hAc_id]; exact huniq_c
    simpa [hAc_id] using LLBCSharp.StateRelITree.absPerm hfind_id hperm_c huniq_id (k_r := k_r)
  · have hmemA : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    have hvals_nil : A.vals = [] := (her A hmemA hAer).1
    have hvals'_nil : vals' = [] := by rw [hvals_nil] at hperm; exact hperm.nil_eq.symm
    have hfind_c := substGStateFanoutWith_findAbs?_of_erased false (fun _ => 0) tps θ huniq hA hAer (idx := 0)
    have hupd_eq : substGStateFanout tps θ (Ω_l.updateAbsVals A.absId vals') = Ω_c := by
      rw [hvals'_nil, ← hvals_nil, gState_updateAbsVals_eq_self_fan hA huniq]
    dsimp only [Ω_c, substGStateFanout] at hupd_eq ⊢
    rw [hupd_eq, hfind_c]
    exact .refl _ k_r

theorem stateRelGen_toSymbolic_substFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l Ω_r : GState} {h : GHole} {v : GVal} {σ : LLBCSharp.SymId} {τ : GTy}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hlook : Ω_l.lookupHole? h = some v) (hnotInAbs : h.insideAbs = false)
    (hplain : v.isPlain tps = true) (hfresh : Ω_l.FreshSym σ)
    (hupd : Ω_l.updateHole? h (.sym σ τ) = some Ω_r)
    (hty : v.ty = τ) (hsize : sizeEqBool v.ty τ = true)
    (huniq : h.UniqueAbsIn Ω_l) (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateFanout tps θ Ω_l)
      (substGStateFanout tps θ Ω_r)
      k_r
      (fun ρ => ITree.bind (holeOrFallbackReaderITreeFan
        (substGStateFanout tps θ Ω_l) (substGHoleFanout h)
        (substGValWith false (fun _ => 0) θ v) ρ)
        (fun dv => k_r (ρ.setVar (.sym σ) dv))) := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have hna_c : (substGHoleFanout h).insideAbs = false := by
    simpa [substGHoleFanout_insideAbs hclean] using hnotInAbs
  have hlook_c := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq hlook
  have hplain_c := substGValWith_isPlainVal_of_isPlain_fan θ v hplain
  have hno_c : (substGValWith false (fun _ => 0) θ v).hasOuterLoan = false :=
    substGValWith_hasOuterLoan_false_fan θ (GVal.hasOuterLoan_false_of_canEndMutBor (by
      clear hlook hnotInAbs hfresh hupd huniq hclean hna_c hlook_c hplain_c hty hsize
      induction v with
      | lit _ | unit | sym _ _ => rfl
      | pair _ _ ih₀ ih₁ =>
        simp only [GVal.isPlain, Bool.and_eq_true] at hplain
        simp [GVal.canEndMutBor, ih₀ hplain.1, ih₁ hplain.2]
      | left _ _ ih | right _ _ ih => exact ih hplain
      | bot _ | ignored _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _
      | loanShr _ _ | resBorrowMut _ _ | symB _ _ => simp [GVal.isPlain] at hplain))
  have hfresh_c := substGStateFanoutWith_freshSym false (fun _ => 0) tps θ hfresh
  have hupd_c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq hupd
  have he := holeOrValITree_holeOrFallback_fan (E := E) hlook_c hna_c hno_c
  have hsz_c := substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsize)
  have hty_c : (substGValWith false (fun _ => 0) θ v).ty = substGTySym θ τ := by
    rw [substGVal_ty_of_isPlain_fan θ v hplain, hty]
  have huniq_c := substGStateFanoutWith_uniqueAbsIn false (fun _ => 0) tps θ hclean huniq
  exact .toSymbolic hlook_c hplain_c hfresh_c hupd_c he hsz_c hty_c huniq_c

theorem stateRelGen_moveValue_substFanout {E : Effect} {R : Type}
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
      (substGStateFanout tps θ Ω_l)
      (substGStateFanout tps θ (Ω₁.setIdent (.unnamed u) v))
      k_r
      (fun ρ => ITree.bind (holeOrFallbackReaderITreeFan
        (substGStateFanout tps θ Ω_l) (substGHoleFanout h)
        (substGValWith false (fun _ => 0) θ v) ρ)
        (fun dv => k_r (ρ.setVar (.anon u) dv))) := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω_l hnotInAbs
  have hna_c : (substGHoleFanout h).insideAbs = false := by
    simpa [substGHoleFanout_insideAbs hclean] using hnotInAbs
  have hnb_c : (substGHoleFanout h).insideBorrowedValue = false := by
    simpa [substGHoleFanout_insideBorrowedValue hclean] using hnotInBor
  have hlook_c := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq hlook
  have hno_c := substGValWith_hasOuterLoan_false_fan θ hnoOuter
  have hupd_c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq hupd
  have hfresh_c : (substGStateFanoutWith false (fun _ => 0) tps θ Ω₁) (.unnamed u) = none := by
    rw [substGStateFanoutWith_lookupIdent?]; simp [hfresh]
  have he := holeOrValITree_holeOrFallback_fan (E := E) hlook_c hna_c hno_c
  have hsz_c := substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsize)
  have hnbot_c : (substGValWith false (fun _ => 0) θ v).isBot = false := by
    rw [substGValWith_isBot]; exact hnotBot
  have hty_c := stateValTy_eqUpToRegions_fan (Ω := substGStateFanout tps θ Ω_l) θ hty
  dsimp only [substGStateFanout] at *
  rw [substGStateFanoutWith_setIdent]
  exact .moveValue hlook_c hno_c hnb_c hna_c hupd_c hfresh_c he hsz_c hnbot_c hty_c

theorem stateRelGen_reborrowMutBorrow_substFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l Ω₁ : GState} {h : GHole} {ℓ₀ ℓ₁ : LLBC.Loan} {v : GVal} {τ : GTy} {u : LLBCSharp.Unnamed}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hlook : Ω_l.lookupHole? h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.updateHole? h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁.lookupIdent? (.unnamed u) = none)
    (hsize : sizeEqBool v.ty τ = true) (hty : v.ty.eqUpToRegions τ = true)
    (huniq : h.UniqueAbsIn Ω_l) (hnotInShr : h.insideSharedValue = false)
    (hnotInAbs : h.insideAbs = false) (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateFanout tps θ Ω_l)
      (substGStateFanout tps θ (Ω₁.setIdent (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))))
      k_r
      (fun ρ => ITree.bind (holeOrFallbackReaderITreeFan
        (substGStateFanout tps θ Ω_l) (substGHoleFanout h)
        (.borrowMut ℓ₀ (substGValWith false (fun _ => 0) θ v)) ρ)
        (fun dv => k_r (ρ.setVar (.anon u) dv))) := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have hna_c : (substGHoleFanout h).insideAbs = false := by
    simpa [substGHoleFanout_insideAbs hclean] using hnotInAbs
  have hns_c : (substGHoleFanout h).insideSharedValue = false := by
    simpa [substGHoleFanout_insideSharedValue hclean] using hnotInShr
  have hlook_c := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq hlook
  dsimp only [substGValWith] at hlook_c
  have hfreshLoan_c := substGStateFanoutWith_freshLoan false (fun _ => 0) tps θ (fun h' => by cases h') hfreshLoan
  have hupd_c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq hupd
  dsimp only [substGValWith] at hupd_c
  have hfreshAnon_c : (substGStateFanoutWith false (fun _ => 0) tps θ Ω₁) (.unnamed u) = none := by
    rw [substGStateFanoutWith_lookupIdent?]; simp [hfreshAnon]
  obtain ⟨f_v, hf_v⟩ := holeToITreeState_borrowMut_fan (E := E) _ hlook_c hna_c
  have hf_v' : LLBCSharp.holeToITreeState (E := E) (substGStateFanout tps θ Ω_l) (substGHoleFanout h) = some f_v :=
    hf_v
  have he : LLBCSharp.HoleOrValITree (E := E)
      (substGStateFanout tps θ Ω_l) (substGHoleFanout h)
      (substGValWith false (fun _ => 0) θ v)
      (holeOrFallbackReaderITreeFan (substGStateFanout tps θ Ω_l) (substGHoleFanout h)
        (.borrowMut ℓ₀ (substGValWith false (fun _ => 0) θ v))) := by
    dsimp only [holeOrFallbackReaderITreeFan]; rw [hf_v']; exact .someHole hf_v'
  have hsz_c := substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsize)
  have huniq_c := substGStateFanoutWith_uniqueAbsIn false (fun _ => 0) tps θ hclean huniq
  have hty_c := stateValTy_eqUpToRegions_fan (Ω := substGStateFanout tps θ Ω_l) θ hty
  dsimp only [substGStateFanout] at *
  rw [substGStateFanoutWith_setIdent]
  exact .reborrowMutBorrow hlook_c hfreshLoan_c hupd_c hfreshAnon_c he hsz_c huniq_c hty_c hns_c hna_c

theorem stateRelGen_substLoan_substFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω_l.FreshLoan ℓ_new)
    (hvalid_c : (substGStateFanout tps θ Ω_l).ValidSubstLoan ℓ_old)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateFanout tps θ Ω_l)
      (substGStateFanout tps θ (Ω_l.substLoan ℓ_new ℓ_old))
      k_r k_r := by
  rw [substGStateFanout_substLoan]
  exact .substLoan (substGStateFanoutWith_freshLoan false (fun _ => 0) tps θ (fun h => by cases h) hfresh) hvalid_c

private theorem nodup_map_absId_substGAbsListFanout_of_noPair_fan (tps : List TyParamDecl) (θ : TySubst)
    (As : List GRegionAbs) (hnd : (As.map GRegionAbs.absId).Nodup)
    (hwe : ∀ A ∈ As, A.waitsOn = [] ∧ A.edgeOutIds = []) :
    ((substGAbsListFanout false (fun _ => 0) tps θ As).map LLBCSharp.RegionAbs.absId).Nodup := by
  dsimp only [substGAbsListFanout]
  rw [substGAbsListFanoutAux_eq_flatMap_of_noPair_fan tps θ _ As (fun A hA => (hwe A hA).2)]
  clear hwe
  generalize mkFanoutMeta tps θ As = metaList
  induction As with
  | nil => simp
  | cons A As ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hnd_rest := ih hnd.2
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨?_, hnd_rest, ?_⟩
    · rw [substGRegionAbsFanout?_map_absId]
      exact nodup_map_fanoutAbsId_fan A.absId _ List.nodup_range
    · intro x hx₁ y hx₂ heq
      subst heq
      rw [List.mem_map] at hx₁ hx₂
      obtain ⟨Ac₁, hAc₁, rfl⟩ := hx₁
      obtain ⟨Ac₂, hAc₂, hid₂⟩ := hx₂
      obtain ⟨_, _, _, hEq₁⟩ := mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ _ hAc₁
      rw [List.mem_flatMap] at hAc₂
      obtain ⟨B, hB, hBc⟩ := hAc₂
      obtain ⟨_, _, _, hEq₂⟩ := mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ _ hBc
      rw [hEq₁, hEq₂] at hid₂
      dsimp only [substGRegionAbsOne] at hid₂
      exact hnd.1 ⟨B, hB, (fanoutAbsId_inj hid₂).1⟩

theorem stateRelGen_toAbs_substFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω_l : GState} {u : LLBCSharp.Unnamed} {v : GVal} {As : List GRegionAbs}
    (hlook : Ω_l.lookupIdent? (.unnamed u) = some v)
    (htoAbs : ToAbsGen tps v As)
    (hnodup : (As.map GRegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
    (hnoWaiterChild : ∀ A ∈ As, ∀ B ∈ Ω_l.abs, A.absId ∉ B.waitsOn ∧ A.absId ∉ B.edgeOutIds)
    (htoAbs_cb : ∀ {v' As'}, ToAbsGen tps v' As' →
      (∀ A ∈ As', A.isImplicit = false) →
      LLBCSharp.ToAbs (substGValWith false (fun _ => 0) θ v')
        (substGAbsListFanout false (fun _ => 0) tps θ As'))
    (hcnt1 : ∀ A ∈ As, A.isFannedOut = true → A.fanoutCount tps θ ≤ 1)
    (hreg_le1 : ∀ A ∈ As, A.isImplicit = true → A.isFannedOut = false →
      ∀ r ∈ A.regions, (mapRegionDedup tps θ r).length ≤ 1)
    (hnonemp : ∀ A ∈ As, A.isImplicit = true → A.regions ≠ [])
    (hdist : ∀ A ∈ As, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ A.projs →
      (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegionDedup tps θ))
    (hnr : ∀ A ∈ As, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ A.projs →
      τ.noRawPtrRegionsStrictGen tps = true)
    (hnoNested : ∀ Ac ∈ substGAbsListFanout false (fun _ => 0) tps θ As,
      Ac.vals.all LLBCSharp.Val.noNestedMutSlots = true)
    (k_r : ContITree E R) :
    let m_u : SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal := fun ρ =>
      match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.ub
    LLBCSharp.StateRelITree
      (substGStateFanout tps θ Ω_l)
      (substGStateFanout tps θ ((Ω_l.eraseIdent (.unnamed u)).pushAbsList As))
      k_r (synthToAbsGenITreeFanout tps θ m_u htoAbs k_r) := by
  intro m_u
  have hlook_c : (substGStateFanout tps θ Ω_l) (.unnamed u) =
      some (substGValWith false (fun _ => 0) θ v) := by
    dsimp only [substGStateFanout]
    rw [substGStateFanoutWith_lookupIdent?, hlook]; rfl
  have htoAbs_itree := toAbsGen_toITreeFanout hval himp_uniq htoAbs_cb m_u htoAbs
    hcnt1 hreg_le1 hnonemp hdist hnr k_r
  have hwe := toAbsGen_waits_edgeOut_eq_nil_fan htoAbs
  have hnodup_c := nodup_map_absId_substGAbsListFanout_of_noPair_fan tps θ As hnodup hwe
  have hfresh_c : ∀ Ac ∈ substGAbsListFanout false (fun _ => 0) tps θ As,
      (substGStateFanout tps θ Ω_l).FreshAbsId Ac.absId := by
    intro Ac hAc
    dsimp only [substGAbsListFanout] at hAc
    rw [mem_substGAbsListFanoutAux_iff] at hAc
    obtain ⟨A, hA, hs⟩ := hAc
    obtain ⟨idx, _, _, hEq⟩ := mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ _ hs
    rw [hEq]
    exact substGStateFanoutWith_freshAbsId false (fun _ => 0) tps θ (hfresh A hA) idx
  have hpush_eq : substGStateFanout tps θ ((Ω_l.eraseIdent (.unnamed u)).pushAbsList As) =
      ((substGStateFanout tps θ Ω_l).erase (.unnamed u)).pushAbsList
        (substGAbsListFanout false (fun _ => 0) tps θ As) := by
    dsimp only [substGStateFanout]
    have hpush := substGStateFanoutWith_pushAbsList false (fun _ => 0) tps θ
      (Ω := Ω_l.eraseIdent (.unnamed u)) (As := As)
      (fun B hB A hA => (hnoWaiterChild A hA B hB).1)
      (fun B hB A hA => (hnoWaiterChild A hA B hB).2)
      (fun _ _ A hA hw => by rw [(hwe A hA).1] at hw; cases hw)
      (fun _ _ A hA he => by rw [(hwe A hA).2] at he; cases he)
      (fun B hB A hA => by
        simp [isFanoutPipeMainPair, (hnoWaiterChild A hA B hB).2])
    simpa [LLBCSharp.State.pushAbsList, substGStateFanoutWith_eraseIdent] using hpush
  rw [hpush_eq]
  exact .toAbs hlook_c htoAbs_itree hnodup_c hfresh_c hnoNested

theorem stateRelGen_toAbsSymB_substFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω_l : GState} {u : LLBCSharp.Unnamed} {σ : LLBCSharp.SymId} {τ : GTy}
    {absId : LLBCSharp.AbsId} {regions : List LLBC.RegionVar}
    (hlook : Ω_l.lookupIdent? (.unnamed u) = some (.symB σ τ))
    (hfresh : Ω_l.FreshAbsId absId)
    (hreg : regions ≠ [])
    (hflat : τ.flatMutGen tps = true)
    (hforget : τ.isFlatSymForgetGen tps = true)
    (hregs : (∃ tp ∈ tps, ∃ r_tp, tp.noBorrows = false ∧ tp.implicitRegion = some r_tp ∧
        τ = .tvar tp.id ∧ regions = [r_tp]) ∨
      (τ.hasBorrowsOf [] = true ∧ regions = (τ.allRegionsGen tps).eraseDups))
    (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false)
    (hnoStaticTy : τ.mayContainStaticOf tps = false ∨ ∃ tp ∈ tps, τ = .tvar tp.id)
    (hnoWaiterChild : ∀ B ∈ Ω_l.abs, absId ∉ B.waitsOn ∧ absId ∉ B.edgeOutIds)
    (hcnt1 : let A : GRegionAbs :=
        { absId := absId, regions := regions, isImplicit := true,
          projs := regions.map (fun r => .projBorrows σ τ [r]) }
      A.isFannedOut = true → A.fanoutCount tps θ ≤ 1)
    (hreg_le1 : regions.length ≠ 1 → ∀ r ∈ regions, (mapRegionDedup tps θ r).length ≤ 1)
    (hdist : (substGTySym θ τ).hasBorrows = true →
      (substGTySym θ τ).distinctRegions = regions.flatMap (mapRegionDedup tps θ))
    (hnr : τ.noRawPtrRegionsStrictGen tps = true)
    (k_r : ContITree E R) :
    let m_u : SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal := fun ρ =>
      match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.ub
    let hta : ToAbsGen tps (.symB σ τ)
        [{ absId := absId, regions := regions, isImplicit := true,
           projs := regions.map (fun r => .projBorrows σ τ [r]) }] :=
      .symB absId regions σ τ hreg hflat hforget hregs hnoStaticReg hnoStaticTy
    LLBCSharp.StateRelITree
      (substGStateFanout tps θ Ω_l)
      (substGStateFanout tps θ
        ((Ω_l.eraseIdent (.unnamed u)).pushAbs
          { absId := absId, regions := regions, isImplicit := true,
            projs := regions.map (fun r => .projBorrows σ τ [r]) }))
      k_r (synthToAbsGenITreeFanout tps θ m_u hta k_r) := by
  intro m_u hta
  let A : GRegionAbs :=
    { absId := absId, regions := regions, isImplicit := true,
      projs := regions.map (fun r => .projBorrows σ τ [r]) }
  have hnoStaticReg_c : (A.fanoutRegions tps θ).contains LLBCSharp.staticRegion = false :=
    fanoutRegions_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg
  have hnoStaticTy_c : (substGTySym θ τ).containsRegion LLBCSharp.staticRegion = false := by
    rcases hnoStaticTy with hnoStaticTy | ⟨tp, htp, rfl⟩
    · exact substGTySym_containsStatic_false_of_tp tps θ (fun tp htp => (hval tp htp).2.2.2.2.2.2.2.2.1)
        (fun _ htp _ => hval.not_containsStatic htp) τ hnoStaticTy
    · exact hval.not_containsStatic htp
  have hlook_c : (substGStateFanout tps θ Ω_l) (.unnamed u) =
      some (substGValWith false (fun _ => 0) θ (.symB σ τ)) := by
    dsimp only [substGStateFanout]
    rw [substGStateFanoutWith_lookupIdent?, hlook]; rfl
  have hflat_c : (substGTySym θ τ).flatMut = true := gTy_flatMut_subst_fan hval hflat
  have hforget_c : (substGTySym θ τ).isFlatSymForget = true := gTy_isFlatSymForget_subst_fan hval hforget
  have hpush_eq : substGStateFanout tps θ ((Ω_l.eraseIdent (.unnamed u)).pushAbs A) =
      ((substGStateFanout tps θ Ω_l).erase (.unnamed u)).pushAbsList
        (substGAbsListFanout false (fun _ => 0) tps θ [A]) := by
    dsimp only [substGStateFanout]
    have hpush := substGStateFanoutWith_pushAbsList false (fun _ => 0) tps θ
      (Ω := Ω_l.eraseIdent (.unnamed u)) (As := [A])
      (fun B hB C hC => by simp only [List.mem_singleton] at hC; subst hC; exact (hnoWaiterChild B hB).1)
      (fun B hB C hC => by simp only [List.mem_singleton] at hC; subst hC; exact (hnoWaiterChild B hB).2)
      (fun _ _ C hC hw => by simp only [List.mem_singleton] at hC; subst hC; cases hw)
      (fun _ _ C hC he => by simp only [List.mem_singleton] at hC; subst hC; cases he)
      (fun B hB C hC => by
        simp only [List.mem_singleton] at hC; subst hC
        simp [isFanoutPipeMainPair]; intro _ _ _ _ _; exact (hnoWaiterChild B hB).2)
    simpa [LLBCSharp.State.pushAbsList, substGStateFanoutWith_eraseIdent, GState.pushAbsList, GState.pushAbs] using hpush
  rw [hpush_eq]
  by_cases hbor : (substGTySym θ τ).hasBorrows = false
  · have hregs_nil : regions.flatMap (mapRegion tps θ) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro r hr
      rcases hregs with ⟨tp, htp, r_tp, _, hreg', rfl, rfl⟩ | ⟨_, hreg_eq⟩
      · simp only [List.mem_singleton] at hr; subst hr
        rw [mapRegion_of_tp_fan himp_uniq htp hreg']
        have hnr_c : (substGTySym θ (.tvar tp.id)).noRawPtrRegions = true := (hval tp htp).2.2.2.1
        have hnoreg := hasNoRegions_of_hasBorrows_false_of_noRawPtrRegions _ hbor hnr_c
        dsimp only [substGTySym, substGTy] at hnoreg ⊢
        rw [toSymbolicTy_allRegions_eq_fan]
        exact llbc_hasNoRegions_eq_allRegions_nil_fan (θ tp.id) hnoreg
      · rw [hreg_eq] at hr
        exact allRegionsGen_mapRegion_empty_fan hval himp_uniq τ hnr hbor r (List.mem_eraseDups.mp hr)
    have hAer : A.isErased tps θ = true := by simp [GRegionAbs.isErased, A, hregs_nil]
    have hsub : substGAbsListFanout false (fun _ => 0) tps θ [A] = [] := by
      simp [substGAbsListFanout, substGAbsListFanoutAux, substGRegionAbsFanout?, hAer]
    have hval_sb : substGValWith false (fun _ => 0) θ (.symB σ τ) = .sym σ (substGTySym θ τ) := by
      simp [substGValWith, hbor]
    rw [hsub]
    dsimp only [hta, synthToAbsGenITreeFanout]
    simp only [hbor, Bool.false_eq_true, ↓reduceIte]
    have hlook_sb : (substGStateFanout tps θ Ω_l) (.unnamed u) = some (.sym σ (substGTySym θ τ)) := by
      rw [hlook_c, hval_sb]
    exact .toAbs hlook_sb (.empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])) (by simp)
      (fun _ h => by cases h) (fun _ h => by cases h)
  · have hbor_true : (substGTySym θ τ).hasBorrows = true := (Bool.not_eq_false _).mp hbor
    have hdist_eq := hdist hbor_true
    have hne_regs : regions.flatMap (mapRegion tps θ) ≠ [] := by
      intro heq
      cases hall : (substGTySym θ τ).allRegions with
      | nil =>
        have hsym := toSymbolicTy_hasBorrows_false_of_allRegions_nil_fan (substGTy θ τ) hall
        change (substGTySym θ τ).hasBorrows = false at hsym
        rw [hsym] at hbor_true; cases hbor_true
      | cons x xs =>
        have hm := mem_distinctRegions_of_mem_allRegions_fan (substGTySym θ τ) x (hall ▸ List.mem_cons_self)
        rw [hdist_eq, List.mem_flatMap] at hm
        obtain ⟨r, hr, hmx⟩ := hm
        have hmx' : x ∈ regions.flatMap (mapRegion tps θ) :=
          List.mem_flatMap.mpr ⟨r, hr, mem_mapRegionDedup_iff.mp hmx⟩
        rw [heq] at hmx'; cases hmx'
    have hAer : A.isErased tps θ = false := by simp [GRegionAbs.isErased, A, hne_regs]
    have hnd_fr : (regions.flatMap (mapRegionDedup tps θ)).Nodup := by
      rw [← hdist_eq]; exact ty_distinctRegions_nodup_fan _
    have hfr_eq : A.fanoutRegions tps θ = regions.flatMap (mapRegionDedup tps θ) := by
      dsimp only [GRegionAbs.fanoutRegions, A]
      exact eraseDups_eq_self_of_nodup hnd_fr
    have hval_sb : substGValWith false (fun _ => 0) θ (.symB σ τ) = .symB σ (substGTySym θ τ) := by
      simp [substGValWith, hbor_true]
    have hlook_sb : (substGStateFanout tps θ Ω_l) (.unnamed u) = some (.symB σ (substGTySym θ τ)) := by
      rw [hlook_c, hval_sb]
    have hfresh_c : (substGStateFanout tps θ Ω_l).FreshAbsId (fanoutAbsId absId 0) :=
      substGStateFanoutWith_freshAbsId false (fun _ => 0) tps θ hfresh 0
    by_cases hfan : A.isFannedOut = true
    · have hcnt : A.fanoutCount tps θ ≤ 1 := hcnt1 hfan
      have hpos : 0 < A.fanoutCount tps θ := fanoutCount_pos_of_not_erased tps θ hAer
      have hlen1 : (A.fanoutRegions tps θ).length = 1 := by
        have : A.fanoutCount tps θ = (A.fanoutRegions tps θ).length := by
          simp [GRegionAbs.fanoutCount, hAer, hfan]
        omega
      cases hfr : A.fanoutRegions tps θ with
      | nil => rw [hfr] at hlen1; cases hlen1
      | cons c rest =>
        rw [hfr, List.length_cons] at hlen1
        have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrest
        have hregs_dedup : regions.flatMap (mapRegionDedup tps θ) = [c] := hfr_eq.symm.trans hfr
        have hdist_c : (substGTySym θ τ).distinctRegions = [c] := hdist_eq.trans hregs_dedup
        have hcx : (substGTySym θ τ).containsRegion c = true :=
          containsRegion_of_mem_distinctRegions_fan (substGTySym θ τ) c (hdist_c ▸ List.mem_cons_self)
        have hregs_flat_mem : ∀ r ∈ regions, mapRegion tps θ r = [] ∨
            (c ∈ mapRegion tps θ r ∧ ∀ x ∈ mapRegion tps θ r, x = c) := by
          intro r hr
          cases hm : mapRegion tps θ r with
          | nil => exact Or.inl rfl
          | cons y ys =>
            right
            have hy : y ∈ mapRegionDedup tps θ r :=
              mem_mapRegionDedup_iff.mpr (by rw [hm]; exact List.mem_cons_self)
            have hy_in : y ∈ regions.flatMap (mapRegionDedup tps θ) := List.mem_flatMap.mpr ⟨r, hr, hy⟩
            rw [hregs_dedup, List.mem_singleton] at hy_in
            subst hy_in
            refine ⟨List.mem_cons_self, fun x hx => ?_⟩
            have hx' : x ∈ regions.flatMap (mapRegionDedup tps θ) :=
              List.mem_flatMap.mpr ⟨r, hr, mem_mapRegionDedup_iff.mpr (by rw [hm]; exact hx)⟩
            rw [hregs_dedup, List.mem_singleton] at hx'; exact hx'
        have hprojs_at : A.projs.filterMap (substGAbsProjAt? tps θ c) =
            [.projBorrows σ (substGTySym θ τ) [c]] := by
          have hregs_nonemp : ∃ r ∈ regions, c ∈ mapRegion tps θ r := by
            have hc' : c ∈ regions.flatMap (mapRegionDedup tps θ) := hregs_dedup ▸ List.mem_cons_self
            obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp hc'
            exact ⟨r, hr, mem_mapRegionDedup_iff.mp hcr⟩
          have hlen_rs : regions.length = 1 := by
            have hfan' : A.isFannedOut = true := hfan
            simpa [A, GRegionAbs.isFannedOut] using hfan'
          clear hfr hlen1 hpos hcnt hAer hdist_eq hregs_dedup hdist_c
          dsimp only [A]
          cases regions with
          | nil => obtain ⟨_, hr, _⟩ := hregs_nonemp; cases hr
          | cons r rs =>
            have hrs_nil : rs = [] := by simp at hlen_rs; exact hlen_rs
            subst hrs_nil
            simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil]
            rcases hregs_flat_mem r List.mem_cons_self with hnil | ⟨hcr, _⟩
            · obtain ⟨r', hr', hcr'⟩ := hregs_nonemp
              simp only [List.mem_singleton] at hr'; subst hr'
              rw [hnil] at hcr'; cases hcr'
            · dsimp only [substGAbsProjAt?]
              simp [hcx, hcr]
        have hsub : substGAbsListFanout false (fun _ => 0) tps θ [A] =
            [{ absId := fanoutAbsId absId 0, regions := [c], vals := [],
               projs := (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) }] := by
          dsimp only [substGAbsListFanout, substGAbsListFanoutAux, substGRegionAbsFanout?]
          simp only [hAer, Bool.false_eq_true, ↓reduceIte, hfan, hfr, List.zipIdx_cons, List.zipIdx_nil,
            List.map_cons, List.map_nil, List.singleton_inj]
          dsimp only [substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs]
          simp [hprojs_at, hdist_c, A]
        rw [hsub]
        dsimp only [hta, synthToAbsGenITreeFanout]
        simp only [hbor_true, ↓reduceIte]
        exact .toAbs hlook_sb
          (.symB (fanoutAbsId absId 0) [c] σ (substGTySym θ τ) hflat_c hforget_c
            (hfr ▸ hnoStaticReg_c) hnoStaticTy_c)
          (by simp)
          (fun Bc hBc => by simp only [List.mem_singleton] at hBc; subst hBc; exact hfresh_c)
          (fun Bc hBc => by simp only [List.mem_singleton] at hBc; subst hBc; simp)
    · have hfan_f : A.isFannedOut = false := Bool.eq_false_iff.mpr hfan
      have hne1 : regions.length ≠ 1 := by
        intro heq; simp [A, GRegionAbs.isFannedOut, heq] at hfan_f
      have hprojs_nf : A.projs.filterMap (substGAbsProjDedup? tps θ) =
          (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) := by
        dsimp only [A]
        rw [filterMap_projBorrows_of_le_one_fan tps θ σ τ regions (hreg_le1 hne1), ← hdist_eq]
      have hsub : substGAbsListFanout false (fun _ => 0) tps θ [A] =
          [{ absId := fanoutAbsId absId 0, regions := A.fanoutRegions tps θ, vals := [],
             projs := (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) }] := by
        dsimp only [substGAbsListFanout, substGAbsListFanoutAux, substGRegionAbsFanout?]
        simp only [hAer, hfan_f, Bool.false_eq_true, ↓reduceIte, List.singleton_inj]
        dsimp only [substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs]
        simp [hprojs_nf, A]
      rw [hsub]
      dsimp only [hta, synthToAbsGenITreeFanout]
      simp only [hbor_true, ↓reduceIte]
      exact .toAbs hlook_sb
        (.symB (fanoutAbsId absId 0) (A.fanoutRegions tps θ) σ (substGTySym θ τ) hflat_c hforget_c
          hnoStaticReg_c hnoStaticTy_c)
        (by simp)
        (fun Bc hBc => by simp only [List.mem_singleton] at hBc; subst hBc; exact hfresh_c)
        (fun Bc hBc => by simp only [List.mem_singleton] at hBc; subst hBc; simp)

end LeanDev.LLBCSharp.Generic
