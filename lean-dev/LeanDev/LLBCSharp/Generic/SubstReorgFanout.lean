import LeanDev.LLBCSharp.Generic.SubstCoreFanout
import LeanDev.LLBCSharp.Generic.SubstReorg
import LeanDev.LLBCSharp.Generic.SubstStateRel

/-!
# Multi-Region Fan-Out Reorganization Lowering (`LLBCSharp.Generic.SubstReorgFanout`)

Wave 2 Track 2B for **Stage 3b-3 (Option B Multi-Abstraction Fan-Out)**:
lowers generic reorganization derivations `ReorgGen` under `ValidTySubstMulti` and
`substGStateFanout` (`expandRefMut = false`) into concrete `LLBCSharp.ReorgITree`:
1. **Section 1:** `taintFloorState` (`ReorgITreeM` transport under `noPureShr := true`),
   `ValidTySubstMulti` region/type helpers, `substGHoleFanout` preservation, and
   `substGStateFanoutWith_noPendingProjBorrows`.
2. **Section 2:** `ErasedAbsEmptyVals`, `PipePairsAdjacent`, `UniqueAbsAt`, and
   `substGStateFanoutWith` commutation lemmas (`updateAbsProjs`, `removeWaitsOnAll`,
   `removeAbs_removeWaitsOnAll`).
3. **Section 3:** Computable `bindShrReleasesITree?`, `lowerReleaseValsAuxFanout`,
   `lowerReleaseProjsAtAux`, `expandGSplitTargets`, and `lowerReorgGenContFanout`
   (zero `Classical.choose`).
4. **Section 4:** `ReorgGen.validFanout` (plain `Prop`) and
   `reorgGen_substFanout_itree_comp` parameterized by `(taintFloor : Bool := false)`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree (Effect ITree BaseE SumE)

/-! ## Section 1: `taintFloorState` Transport & Multi-Region Type/Hole Helpers -/

/-- Optionally taint `noPureShr := true` across all non-`'static` abstractions in `S` (matching
    `InitSym`/`FinalSym`'s `fd.hasNonStaticMutSignature || !fd.isPureShrCallee` floor and
    `SubstInitFinalDagFanout.taintAllNoPureShr`). -/
@[reducible] def taintFloorState (b : Bool) (S : LLBCSharp.State) : LLBCSharp.State :=
  if b then { S with abs := S.abs.map (fun A => { A with noPureShr := A.noPureShr || !A.regions.contains LLBCSharp.staticRegion }) } else S

private def taintAbs (A : LLBCSharp.RegionAbs) : LLBCSharp.RegionAbs :=
  { A with noPureShr := A.noPureShr || !A.regions.contains LLBCSharp.staticRegion }

theorem taintFloorState_false (S : LLBCSharp.State) :
    taintFloorState false S = S := rfl

theorem taintFloorState_true (S : LLBCSharp.State) :
    taintFloorState true S = { S with abs := S.abs.map taintAbs } := rfl

private theorem taintFloorState_apply (b : Bool) (S : LLBCSharp.State) (id : LLBCSharp.Ident) :
    (taintFloorState b S) id = S id := by
  cases b <;> rfl

private theorem taintFloorState_set (b : Bool) (S : LLBCSharp.State)
    (id : LLBCSharp.Ident) (v : LLBCSharp.Val) :
    taintFloorState b (S.set id v) = (taintFloorState b S).set id v := by
  cases b <;> rfl

private theorem taintFloorState_findAbs? (S : LLBCSharp.State) (aid : LLBCSharp.AbsId) :
    (taintFloorState true S).findAbs? aid = (S.findAbs? aid).map taintAbs := by
  rcases S with ⟨env, abs⟩
  dsimp only [taintFloorState_true, LLBCSharp.State.findAbs?]
  induction abs with
  | nil => rfl
  | cons B Bs ih =>
    have hid : (taintAbs B).absId = B.absId := rfl
    simp only [List.map_cons, List.find?_cons, hid]
    cases hB : B.absId == aid <;> simp [ih]

private theorem taintFloorState_uniqueAbsAt (S : LLBCSharp.State) (aid : LLBCSharp.AbsId) :
    (taintFloorState true S).UniqueAbsAt aid ↔ S.UniqueAbsAt aid := by
  rcases S with ⟨env, abs⟩
  dsimp only [taintFloorState_true, LLBCSharp.State.UniqueAbsAt]
  have hcnt : (abs.map taintAbs).countP (fun B => B.absId == aid) =
      abs.countP (fun B => B.absId == aid) := by
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have hid : (taintAbs B).absId = B.absId := rfl
      simp only [List.map_cons, List.countP_cons, hid, ih]
  rw [hcnt]

private theorem taintFloorState_lookup (S : LLBCSharp.State) (h : LLBCSharp.Hole) :
    (taintFloorState true S).lookup h = S.lookup h := by
  induction h with
  | id _ => rfl
  | abs aid idx =>
    simp only [LLBCSharp.State.lookup, taintFloorState_findAbs?]
    cases S.findAbs? aid <;> rfl
  | step h s ih =>
    cases s <;> simp only [LLBCSharp.State.lookup, ih]

private theorem taintFloorState_update_abs (S : LLBCSharp.State) (aid : LLBCSharp.AbsId)
    (idx : Nat) (w : LLBCSharp.Val) :
    (taintFloorState true S).update (.abs aid idx) w =
      (S.update (.abs aid idx) w).map (taintFloorState true) := by
  simp only [LLBCSharp.State.update, taintFloorState_findAbs?]
  cases hfind : S.findAbs? aid with
  | none => rfl
  | some A =>
    have hlen : (taintAbs A).vals.length = A.vals.length := rfl
    dsimp only [Option.map_some]
    rw [hlen]
    split
    · simp only [Option.map_some, taintFloorState_true, LLBCSharp.State.updateAbsVals]
      rcases S with ⟨env, abs⟩
      simp only [List.map_map, Function.comp_def]
      congr 2
      apply List.map_congr_left
      intro B _
      have hid : (taintAbs B).absId = B.absId := rfl
      rw [hid]
      by_cases hB : B.absId == aid <;> simp [hB, taintAbs]
    · rfl

theorem taintFloorState_update (S : LLBCSharp.State) (h : LLBCSharp.Hole)
    (w : LLBCSharp.Val) :
    (taintFloorState true S).update h w = (S.update h w).map (taintFloorState true) := by
  induction h generalizing w with
  | id id' => rfl
  | abs aid idx => exact taintFloorState_update_abs S aid idx w
  | step h' s ih =>
    cases s <;> simp only [LLBCSharp.State.update, taintFloorState_lookup] <;>
      cases S.lookup h' <;> simp [ih] <;> rename_i v <;> cases v <;> simp

private theorem taintFloorState_uniqueAbsIn (S : LLBCSharp.State) (h : LLBCSharp.Hole) :
    h.UniqueAbsIn (taintFloorState true S) ↔ h.UniqueAbsIn S := by
  dsimp only [LLBCSharp.Hole.UniqueAbsIn]
  cases h.absId? with
  | none => rfl
  | some aid => exact taintFloorState_uniqueAbsAt S aid

private theorem taintFloorState_freshSym (S : LLBCSharp.State) (σ : LLBCSharp.SymId) :
    (taintFloorState true S).FreshSym σ ↔ S.FreshSym σ := by
  have h1 : ∀ A : LLBCSharp.RegionAbs, (taintAbs A).containsSym σ = A.containsSym σ := fun A => by
    rcases A with ⟨_, _, _, _, _, _, _⟩
    rfl
  simp only [LLBCSharp.State.FreshSym, LLBCSharp.State.containsSym, taintFloorState_true]
  constructor <;> intro h hsym <;> apply h <;> rcases hsym with ⟨id, v, hv⟩ | ⟨A, hA, hsymA⟩
  · exact Or.inl ⟨id, v, hv⟩
  · exact Or.inr ⟨taintAbs A, List.mem_map.mpr ⟨A, hA, rfl⟩, (h1 A).symm ▸ hsymA⟩
  · exact Or.inl ⟨id, v, hv⟩
  · rw [List.mem_map] at hA
    rcases hA with ⟨A₀, hA₀, rfl⟩
    exact Or.inr ⟨A₀, hA₀, (h1 A₀) ▸ hsymA⟩

private theorem taintFloorState_freshLoan (S : LLBCSharp.State) (ℓ : LLBC.Loan) :
    (taintFloorState true S).FreshLoan ℓ ↔ S.FreshLoan ℓ := by
  have h1 : ∀ A : LLBCSharp.RegionAbs, (taintAbs A).containsLoan ℓ = A.containsLoan ℓ := fun A => by
    rcases A with ⟨_, _, _, _, _, _, _⟩
    rfl
  simp only [LLBCSharp.State.FreshLoan, LLBCSharp.State.containsLoan, taintFloorState_true]
  constructor <;> intro h hln <;> apply h <;> rcases hln with ⟨id, v, hv⟩ | ⟨A, hA, hlnA⟩
  · exact Or.inl ⟨id, v, hv⟩
  · exact Or.inr ⟨taintAbs A, List.mem_map.mpr ⟨A, hA, rfl⟩, (h1 A).symm ▸ hlnA⟩
  · exact Or.inl ⟨id, v, hv⟩
  · rw [List.mem_map] at hA
    rcases hA with ⟨A₀, hA₀, rfl⟩
    exact Or.inr ⟨A₀, hA₀, (h1 A₀) ▸ hlnA⟩

private theorem taintFloorState_containsBorrowShrRes (S : LLBCSharp.State) (ℓ : LLBC.Loan) :
    (taintFloorState true S).containsBorrowShrRes ℓ ↔ S.containsBorrowShrRes ℓ := by
  have h1 : ∀ A : LLBCSharp.RegionAbs,
      (taintAbs A).vals.any (LLBCSharp.Val.containsBorrowShrRes ℓ) =
        A.vals.any (LLBCSharp.Val.containsBorrowShrRes ℓ) := fun _ => rfl
  simp only [LLBCSharp.State.containsBorrowShrRes, taintFloorState_true]
  constructor <;> rintro (⟨id, v, hv, hb⟩ | ⟨A, hA, hb⟩)
  · exact Or.inl ⟨id, v, hv, hb⟩
  · rw [List.mem_map] at hA
    rcases hA with ⟨A₀, hA₀, rfl⟩
    exact Or.inr ⟨A₀, hA₀, hb⟩
  · exact Or.inl ⟨id, v, hv, hb⟩
  · exact Or.inr ⟨taintAbs A, List.mem_map.mpr ⟨A, hA, rfl⟩, hb⟩

private theorem taintFloorState_removeAbs (S : LLBCSharp.State) (aid : LLBCSharp.AbsId) :
    taintFloorState true (S.removeAbs aid) = (taintFloorState true S).removeAbs aid := by
  rcases S with ⟨env, abs⟩
  dsimp only [taintFloorState_true, LLBCSharp.State.removeAbs]
  simp only [LLBCSharp.State.mk.injEq, true_and]
  induction abs with
  | nil => rfl
  | cons B Bs ih =>
    have hid : (taintAbs B).absId = B.absId := rfl
    simp only [List.map_cons, List.filter_cons, hid]
    by_cases hB : B.absId != aid <;> simp [hB, ih]

private theorem taintFloorState_removeWaitsOnAll (S : LLBCSharp.State) (aid : LLBCSharp.AbsId) :
    taintFloorState true (S.removeWaitsOnAll aid) = (taintFloorState true S).removeWaitsOnAll aid := by
  rcases S with ⟨env, abs⟩
  dsimp only [taintFloorState_true, LLBCSharp.State.removeWaitsOnAll]
  simp only [LLBCSharp.State.mk.injEq, true_and, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro B _
  rfl

private theorem taintFloorState_resolvePendingLoanProjs (S : LLBCSharp.State)
    (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) :
    taintFloorState true (S.resolvePendingLoanProjs ℓ σ_new) =
      (taintFloorState true S).resolvePendingLoanProjs ℓ σ_new := by
  rcases S with ⟨env, abs⟩
  dsimp only [taintFloorState_true, LLBCSharp.State.resolvePendingLoanProjs]
  simp only [LLBCSharp.State.mk.injEq, true_and, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro B _
  rfl

private theorem taintFloorState_updateAbsProjs (S : LLBCSharp.State)
    (aid : LLBCSharp.AbsId) (projs' : List LLBCSharp.AbsProj) :
    taintFloorState true (S.updateAbsProjs aid projs') =
      (taintFloorState true S).updateAbsProjs aid projs' := by
  rcases S with ⟨env, abs⟩
  dsimp only [taintFloorState_true, LLBCSharp.State.updateAbsProjs]
  simp only [LLBCSharp.State.mk.injEq, true_and, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro B _
  have hid : (taintAbs B).absId = B.absId := rfl
  rw [hid]
  by_cases hB : B.absId == aid <;> simp [hB, taintAbs]

private theorem taintFloorState_updateAbs (S : LLBCSharp.State)
    (aid : LLBCSharp.AbsId) (vals' : List LLBCSharp.Val) (projs' : List LLBCSharp.AbsProj) :
    taintFloorState true (S.updateAbs aid vals' projs') =
      (taintFloorState true S).updateAbs aid vals' projs' := by
  rcases S with ⟨env, abs⟩
  dsimp only [taintFloorState_true, LLBCSharp.State.updateAbs]
  simp only [LLBCSharp.State.mk.injEq, true_and, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro B _
  have hid : (taintAbs B).absId = B.absId := rfl
  rw [hid]
  by_cases hB : B.absId == aid <;> simp [hB, taintAbs]

theorem taintFloorState_updateAbsListMulti (S : LLBCSharp.State)
    (targets : List LLBCSharp.SplitPendingTarget) (v_gb : LLBCSharp.Val) (τ_in : LLBCSharp.Ty) :
    taintFloorState true (LLBCSharp.updateAbsListMulti S targets v_gb τ_in) =
      LLBCSharp.updateAbsListMulti (taintFloorState true S) targets v_gb τ_in := by
  rcases S with ⟨env, abs⟩
  dsimp only [taintFloorState_true, LLBCSharp.updateAbsListMulti]
  simp only [LLBCSharp.State.mk.injEq, true_and, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro B _
  have hid : (taintAbs B).absId = B.absId := rfl
  rw [hid]
  cases targets.find? (fun t => t.pipeId == B.absId) with
  | none => rfl
  | some t =>
    dsimp only [taintAbs]
    congr 1
    cases B.noPureShr <;> cases !B.regions.contains LLBCSharp.staticRegion <;>
      cases !LLBCSharp.noShrPipeSymB t.R_reg v_gb <;> rfl

theorem taintFloorState_updateAbsListMultiKeepNoPureShr (b : Bool) (S : LLBCSharp.State)
    (targets : List LLBCSharp.SplitPendingTarget) (v_gb : LLBCSharp.Val) (τ_in : LLBCSharp.Ty) :
    taintFloorState b (updateAbsListMultiKeepNoPureShr S targets v_gb τ_in) =
      updateAbsListMultiKeepNoPureShr (taintFloorState b S) targets v_gb τ_in := by
  cases b
  · rfl
  · rcases S with ⟨env, abs⟩
    dsimp only [taintFloorState_true, updateAbsListMultiKeepNoPureShr]
    simp only [LLBCSharp.State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro B _
    have hid : (taintAbs B).absId = B.absId := rfl
    rw [hid]
    cases targets.find? (fun t => t.pipeId == B.absId) <;> simp [taintAbs]

private theorem taintFloorState_translateValITree {E : Effect} {Ω : LLBCSharp.State}
    {v : LLBCSharp.Val} {f : LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal}
    (h : LLBCSharp.TranslateValITree Ω v f) :
    LLBCSharp.TranslateValITree (taintFloorState true Ω) v f := by
  induction h with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | symB σ τ => exact .symB σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfind _ ih =>
    exact .borrowShr τ (by
      simp only [LLBCSharp.State.findSharedLoanVal?, taintFloorState_true,
        List.findSome?_map] at hfind ⊢
      exact hfind) ih
  | borrowRes τ hfind _ ih =>
    exact .borrowRes τ (by
      simp only [LLBCSharp.State.findSharedLoanVal?, taintFloorState_true,
        List.findSome?_map] at hfind ⊢
      exact hfind) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem taintFloorState_bindShrReleasesITree {E : Effect} {R : Type}
    {Ω : LLBCSharp.State} {shrPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty)}
    {k k_shr : LLBCSharp.ContITree E R}
    (h : LLBCSharp.BindShrReleasesITree Ω shrPairs k k_shr) :
    LLBCSharp.BindShrReleasesITree (taintFloorState true Ω) shrPairs k k_shr := by
  induction h with
  | nil k => exact .nil k
  | cons he _ ih => exact .cons (taintFloorState_translateValITree he) ih

private theorem taintFloorState_releaseAbsValsI {Ω Ω' : LLBCSharp.State}
    {vs : List LLBCSharp.Val} {pairs : List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty)}
    {shrPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty)}
    (h : LLBCSharp.ReleaseAbsValsI Ω vs Ω' pairs shrPairs) :
    LLBCSharp.ReleaseAbsValsI (taintFloorState true Ω) vs (taintFloorState true Ω') pairs shrPairs := by
  induction h with
  | nil _ => exact .nil _
  | plain hp _ ih => exact .plain hp ih
  | sharedBorrow hfresh _ ih =>
    rw [taintFloorState_set] at ih
    exact .sharedBorrow (by rwa [taintFloorState_apply]) ih
  | mutBorrow hfa hfs _ hs hty hv hnn ih =>
    rw [taintFloorState_set] at ih
    exact .mutBorrow (by rwa [taintFloorState_apply])
      ((taintFloorState_freshSym _ _).mpr hfs) ih hs hty hv hnn

private theorem taintFloorState_releaseAbsValsNestedI {projs : List LLBCSharp.AbsProj}
    {Ω Ω' : LLBCSharp.State} {vs : List LLBCSharp.Val}
    {pairs : List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty)}
    {nestedPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.SymId × LLBCSharp.Ty)}
    {shrPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty)}
    (h : LLBCSharp.ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs) :
    LLBCSharp.ReleaseAbsValsNestedI projs (taintFloorState true Ω) vs
      (taintFloorState true Ω') pairs nestedPairs shrPairs := by
  induction h with
  | nil _ => exact .nil _
  | plain hp _ ih => exact .plain hp ih
  | sharedBorrow hfresh _ ih =>
    rw [taintFloorState_set] at ih
    exact .sharedBorrow (by rwa [taintFloorState_apply]) ih
  | mutBorrow hfa hfs _ hs hty hv hnn ih =>
    rw [taintFloorState_set] at ih
    exact .mutBorrow (by rwa [taintFloorState_apply])
      ((taintFloorState_freshSym _ _).mpr hfs) ih hs hty hv hnn
  | mutBorrowPending hb hsh hfa hfs _ hnp hnr ih =>
    rw [taintFloorState_resolvePendingLoanProjs, taintFloorState_set] at ih
    exact .mutBorrowPending hb hsh (by rwa [taintFloorState_apply])
      ((taintFloorState_freshSym _ _).mpr hfs) ih hnp hnr

private theorem taintFloorState_releaseAbsProjsI {Ω Ω' : LLBCSharp.State}
    {ps : List LLBCSharp.AbsProj} {links : List LLBCSharp.ProjReleaseLink}
    (h : LLBCSharp.ReleaseAbsProjsI Ω ps Ω' links) :
    LLBCSharp.ReleaseAbsProjsI (taintFloorState true Ω) ps (taintFloorState true Ω') links := by
  induction h with
  | nil _ => exact .nil _
  | projBorrows hanc huniq hprojs hus hul hmask hnr hdc hda _ ih =>
    rw [taintFloorState_updateAbsProjs] at ih
    refine .projBorrows (A_anc := taintAbs _) (by rw [taintFloorState_findAbs?, hanc]; rfl)
      ((taintFloorState_uniqueAbsAt _ _).mpr huniq) hprojs hus ?_
      hmask hnr hdc hda ih
    intro B hB hBne p hp
    rw [taintFloorState_true, List.mem_map] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    exact hul B₀ hB₀ hBne p hp
  | projBorrowsEmpty hanc huniq hprojs hus hul hmask hnr hdc hda _ ih =>
    rw [taintFloorState_updateAbsProjs] at ih
    refine .projBorrowsEmpty (A_anc := taintAbs _) (by rw [taintFloorState_findAbs?, hanc]; rfl)
      ((taintFloorState_uniqueAbsAt _ _).mpr huniq) hprojs hus ?_
      hmask hnr hdc hda ih
    intro B hB hBne p hp
    rw [taintFloorState_true, List.mem_map] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    exact hul B₀ hB₀ hBne p hp

private theorem taintFloorState_holeToITreeState {E : Effect} (S : LLBCSharp.State)
    (h : LLBCSharp.Hole) :
    LLBCSharp.holeToITreeState (E := E) (taintFloorState true S) h =
      LLBCSharp.holeToITreeState (E := E) S h := by
  cases h with
  | id _ => simp [LLBCSharp.holeToITreeState, taintFloorState_lookup]
  | abs _ _ => simp [LLBCSharp.holeToITreeState, taintFloorState_lookup]
  | step h s => cases s <;> simp [LLBCSharp.holeToITreeState, taintFloorState_lookup]

private theorem taintFloorState_edgeChildTysOf (S : LLBCSharp.State) :
    (taintFloorState true S).edgeChildTysOf = S.edgeChildTysOf := by
  funext pid cid
  simp only [LLBCSharp.State.edgeChildTysOf, taintFloorState_findAbs?]
  cases S.findAbs? pid <;> rfl

private theorem taintAbs_inSlotData (A : LLBCSharp.RegionAbs) :
    (taintAbs A).inSlotData = A.inSlotData := rfl

private theorem taintAbs_allInSlotData (A : LLBCSharp.RegionAbs)
    (edgeChildTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBC.DataTy) :
    (taintAbs A).allInSlotData edgeChildTys = A.allInSlotData edgeChildTys := rfl

private theorem taintAbs_allOutSlotData (A : LLBCSharp.RegionAbs) :
    (taintAbs A).allOutSlotData = A.allOutSlotData := rfl

private theorem taintAbs_outSlotData (A : LLBCSharp.RegionAbs) :
    (taintAbs A).outSlotData = A.outSlotData := rfl

private theorem taintAbs_edgeOutTys (A : LLBCSharp.RegionAbs) :
    (taintAbs A).edgeOutTys = A.edgeOutTys := rfl

private theorem taintAbs_edgeOutTysFor (A : LLBCSharp.RegionAbs) (cid : LLBCSharp.AbsId) :
    (taintAbs A).edgeOutTysFor cid = A.edgeOutTysFor cid := rfl

private theorem applyAbsBackWrap?_map_taintAbs {E : Effect} (σ : LLBCSharp.SymId)
    (wrapA : LLBCSharp.RegionAbs → LLBCSharp.BackClosure E → LLBCSharp.BackClosure E)
    (hwrap : ∀ A b, wrapA (taintAbs A) b = wrapA A b) :
    ∀ (absList : List LLBCSharp.RegionAbs) (ρ : LLBCSharp.SemEnv E),
      LLBCSharp.applyAbsBackWrap? σ wrapA (absList.map taintAbs) ρ =
        LLBCSharp.applyAbsBackWrap? σ wrapA absList ρ
  | [], _ => rfl
  | A :: As, ρ => by
    have hprojs : (taintAbs A).projs = A.projs := rfl
    have hid : (taintAbs A).absId = A.absId := rfl
    simp only [List.map_cons, LLBCSharp.applyAbsBackWrap?, hprojs, hid]
    split
    · cases ρ.getBack A.absId with
      | none => rfl
      | some backA =>
        dsimp only
        rw [hwrap, applyAbsBackWrap?_map_taintAbs σ wrapA hwrap As]
    · exact applyAbsBackWrap?_map_taintAbs σ wrapA hwrap As ρ

private theorem applyReorgEndMutITree_taintFloor {E : Effect} {R : Type}
    (Ω : LLBCSharp.State) (h_loan h_borrow : LLBCSharp.Hole) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.applyReorgEndMutITree (taintFloorState true Ω) h_loan h_borrow k =
      LLBCSharp.applyReorgEndMutITree Ω h_loan h_borrow k := by
  dsimp only [LLBCSharp.applyReorgEndMutITree]
  rw [taintFloorState_holeToITreeState, taintFloorState_lookup, taintFloorState_lookup]
  cases LLBCSharp.holeToITreeState (E := E) Ω h_borrow with
  | none => rfl
  | some m_v =>
    cases h_loan.root with
    | id _ => rfl
    | abs absId _ =>
      dsimp only
      rw [taintFloorState_findAbs?]
      cases Ω.findAbs? absId with
      | none => rfl
      | some A =>
        dsimp only [Option.map_some]
        cases hloan_v : Ω.lookup h_loan with
        | none => rfl
        | some vloan =>
          cases vloan with
          | loanMut ℓ τ =>
            cases hbor_v : Ω.lookup h_borrow with
            | none => rfl
            | some vbor =>
              cases vbor with
              | borrowMut _ v =>
                dsimp only
                rw [taintFloorState_update]
                cases Ω.update h_borrow (.bot (.refMut 0 v.ty)) with
                | none => rfl
                | some Ω₁ =>
                  dsimp only [Option.map_some]
                  rw [taintFloorState_update]
                  cases Ω₁.update h_loan v with
                  | none => rfl
                  | some Ω' =>
                    dsimp only [Option.map_some]
                    rw [taintFloorState_findAbs?]
                    cases Ω'.findAbs? absId <;> rfl
              | _ => rfl
          | _ => rfl

private theorem applyReorgExpandPairITree_taintFloor {E : Effect} {R : Type}
    (Ω : LLBCSharp.State) (h : LLBCSharp.Hole) (σ₀ σ₁ : LLBCSharp.SymId)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyReorgExpandPairITree (taintFloorState true Ω) h σ₀ σ₁ k ρ =
      LLBCSharp.applyReorgExpandPairITree Ω h σ₀ σ₁ k ρ := by
  simp only [LLBCSharp.applyReorgExpandPairITree, taintFloorState_holeToITreeState]

private theorem applyReorgExpandSymPairITree_taintFloor {E : Effect} {R : Type}
    (Ω : LLBCSharp.State) (h : LLBCSharp.Hole) (σ σ₀ σ₁ : LLBCSharp.SymId)
    (τ₀ τ₁ : LLBCSharp.Ty) (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyReorgExpandSymPairITree (taintFloorState true Ω) h σ σ₀ σ₁ τ₀ τ₁ k ρ =
      LLBCSharp.applyReorgExpandSymPairITree Ω h σ σ₀ σ₁ τ₀ τ₁ k ρ := by
  dsimp only [LLBCSharp.applyReorgExpandSymPairITree]
  rw [taintFloorState_holeToITreeState]
  dsimp only [taintFloorState_true]
  congr 1
  funext dv
  cases dv <;> simp only [] <;> try rfl
  rw [applyAbsBackWrap?_map_taintAbs σ _ (fun _ _ => rfl)]

private theorem applyReorgExpandSymRefMutITree_taintFloor {E : Effect} {R_eff : Type}
    (Ω : LLBCSharp.State) (h : LLBCSharp.Hole) (ownerId : LLBCSharp.AbsId)
    (ℓ : LLBC.Loan) (σ σ₀ : LLBCSharp.SymId) (R_reg : List LLBC.RegionVar) (τ₀ : LLBCSharp.Ty)
    (k : LLBCSharp.ContITree E R_eff) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyReorgExpandSymRefMutITree (taintFloorState true Ω) h ownerId ℓ σ σ₀ R_reg τ₀ k ρ =
      LLBCSharp.applyReorgExpandSymRefMutITree Ω h ownerId ℓ σ σ₀ R_reg τ₀ k ρ := by
  dsimp only [LLBCSharp.applyReorgExpandSymRefMutITree]
  rw [taintFloorState_holeToITreeState]
  congr 1
  funext dv
  rw [taintFloorState_findAbs?]
  cases Ω.findAbs? ownerId with
  | none => rfl
  | some A_owner =>
    dsimp only [Option.map_some]
    cases ρ.getBack ownerId with
    | none => rfl
    | some backA =>
      dsimp only
      congr 2

private theorem allInSlotData_mk_noPureShr
    (edgeChildTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBC.DataTy)
    (aid : LLBCSharp.AbsId) (regs : List LLBC.RegionVar) (vals : List LLBCSharp.Val)
    (projs : List LLBCSharp.AbsProj) (waits : List LLBCSharp.AbsId)
    (edgeOut : List (LLBCSharp.AbsId × List LLBC.DataTy)) (b₁ b₂ : Bool) :
    (LLBCSharp.RegionAbs.mk aid regs vals projs waits edgeOut b₁).allInSlotData edgeChildTys =
      (LLBCSharp.RegionAbs.mk aid regs vals projs waits edgeOut b₂).allInSlotData edgeChildTys := rfl

private theorem allOutSlotData_mk_noPureShr
    (aid : LLBCSharp.AbsId) (regs : List LLBC.RegionVar) (vals : List LLBCSharp.Val)
    (projs : List LLBCSharp.AbsProj) (waits : List LLBCSharp.AbsId)
    (edgeOut : List (LLBCSharp.AbsId × List LLBC.DataTy)) (b₁ b₂ : Bool) :
    (LLBCSharp.RegionAbs.mk aid regs vals projs waits edgeOut b₁).allOutSlotData =
      (LLBCSharp.RegionAbs.mk aid regs vals projs waits edgeOut b₂).allOutSlotData := rfl

private theorem foldlM_option_congr {α β : Type} (f g : α → β → Option α)
    (hfg : ∀ a b, f a b = g a b) :
    ∀ (xs : List β) (a : α), xs.foldlM f a = xs.foldlM g a
  | [], _ => rfl
  | x :: xs, a => by
    simp only [List.foldlM_cons, hfg]
    cases g a x with
    | none => rfl
    | some a' => exact foldlM_option_congr f g hfg xs a'

private theorem applyReorgExpandSymRefMutNestedITree_taintFloor {E : Effect} {R_eff : Type}
    (Ω : LLBCSharp.State) (h : LLBCSharp.Hole) (ownerId : LLBCSharp.AbsId)
    (ℓ : LLBC.Loan) (σ σ₀ : LLBCSharp.SymId) (r : LLBC.RegionVar) (τ₀ : LLBCSharp.Ty)
    (k : LLBCSharp.ContITree E R_eff) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyReorgExpandSymRefMutNestedITree (taintFloorState true Ω) h ownerId ℓ σ σ₀ r τ₀ k ρ =
      LLBCSharp.applyReorgExpandSymRefMutNestedITree Ω h ownerId ℓ σ σ₀ r τ₀ k ρ := by
  dsimp only [LLBCSharp.applyReorgExpandSymRefMutNestedITree]
  rw [taintFloorState_holeToITreeState, taintFloorState_edgeChildTysOf]
  congr 1
  funext dv
  dsimp only [taintFloorState_true]
  rw [applyAbsBackWrap?_map_taintAbs]
  intro A b
  funext remVals
  dsimp only [LLBCSharp.wrapBackExpandRefMutNested, LLBCSharp.RegionAbs.expandSymRefMutNested]
  have hid : (taintAbs A).absId = A.absId := rfl
  rw [hid]
  cases A.absId == ownerId <;>
    simp only [Bool.false_eq_true, ↓reduceIte, allInSlotData_mk_noPureShr,
      taintAbs_allInSlotData] <;> rfl

private theorem applyReorgExpandSymRefITree_taintFloor {E : Effect} {R : Type}
    (Ω : LLBCSharp.State) (h : LLBCSharp.Hole) (σ σ₀ : LLBCSharp.SymId)
    (r : LLBC.RegionVar) (τ₀ : LLBCSharp.Ty) (k : LLBCSharp.ContITree E R)
    (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyReorgExpandSymRefITree (taintFloorState true Ω) h σ σ₀ r τ₀ k ρ =
      LLBCSharp.applyReorgExpandSymRefITree Ω h σ σ₀ r τ₀ k ρ := by
  dsimp only [LLBCSharp.applyReorgExpandSymRefITree]
  rw [taintFloorState_holeToITreeState]
  dsimp only [taintFloorState_true]
  congr 1
  funext dv
  rw [applyAbsBackWrap?_map_taintAbs σ _ (fun _ _ => rfl)]

private theorem applyPendingLoanWrapsITree_map_taintAbs {E : Effect}
    (edgeChildTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBC.DataTy)
    (nestedPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.SymId × LLBCSharp.Ty))
    (absList : List LLBCSharp.RegionAbs) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyPendingLoanWrapsITree edgeChildTys (absList.map taintAbs) nestedPairs ρ =
      LLBCSharp.applyPendingLoanWrapsITree edgeChildTys absList nestedPairs ρ := by
  induction nestedPairs generalizing absList ρ with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨_, ℓ, σ_new, _⟩
    dsimp only [LLBCSharp.applyPendingLoanWrapsITree]
    have hfold : ∀ acc₀ : LLBCSharp.SemEnv E, (absList.map taintAbs).foldl (fun acc B =>
        if B.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
          match acc.getBack B.absId with
          | some backB => acc.setBack B.absId (LLBCSharp.wrapBackResolvePendingLoan ℓ σ_new B edgeChildTys backB)
          | none => acc
        else acc) acc₀ =
        absList.foldl (fun acc B =>
        if B.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
          match acc.getBack B.absId with
          | some backB => acc.setBack B.absId (LLBCSharp.wrapBackResolvePendingLoan ℓ σ_new B edgeChildTys backB)
          | none => acc
        else acc) acc₀ := by
      induction absList with
      | nil => intro _; rfl
      | cons B Bs ihB =>
        intro acc₀
        have hp : (taintAbs B).projs = B.projs := rfl
        have hid : (taintAbs B).absId = B.absId := rfl
        have hw : ∀ backB : LLBCSharp.BackClosure E,
            LLBCSharp.wrapBackResolvePendingLoan ℓ σ_new (taintAbs B) edgeChildTys backB =
            LLBCSharp.wrapBackResolvePendingLoan ℓ σ_new B edgeChildTys backB := fun _ => rfl
        simp only [List.map_cons, List.foldl_cons, hp, hid]
        split
        · cases acc₀.getBack B.absId with
          | none => exact ihB _
          | some _ =>
            dsimp only
            rw [hw]
            exact ihB _
        · exact ihB acc₀
    have hmap : (absList.map taintAbs).map
          (fun B => { B with projs := B.projs.map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new) }) =
        (absList.map fun B => { B with projs := B.projs.map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new) }).map
          taintAbs := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro B _; rfl
    rw [hmap]
    exact congrArg (LLBCSharp.applyPendingLoanWrapsITree edgeChildTys _ rest) (hfold ρ) |>.trans (ih _ _)

private theorem find?_map_taintAbs (aid : LLBCSharp.AbsId) :
    ∀ absList : List LLBCSharp.RegionAbs,
      (absList.map taintAbs).find? (fun B => B.absId == aid) =
        (absList.find? (fun B => B.absId == aid)).map taintAbs
  | [] => rfl
  | B :: Bs => by
    have hid : (taintAbs B).absId = B.absId := rfl
    simp only [List.map_cons, List.find?_cons, hid]
    cases B.absId == aid
    · exact find?_map_taintAbs aid Bs
    · rfl

private theorem applyProjLinksNestedITree_map_taintAbs {E : Effect}
    (edgeChildTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBC.DataTy)
    (absList : List LLBCSharp.RegionAbs)
    (outTable : List ((LLBCSharp.SlotKey × LLBC.DataTy) × LLBCSharp.DataVal))
    (links : List LLBCSharp.ProjReleaseLink) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyProjLinksNestedITree edgeChildTys (absList.map taintAbs) outTable links ρ =
      LLBCSharp.applyProjLinksNestedITree edgeChildTys absList outTable links ρ := by
  induction links generalizing ρ with
  | nil => rfl
  | cons link rest ih =>
    dsimp only [LLBCSharp.applyProjLinksNestedITree]
    cases ρ.getBack link.ancId with
    | none => rfl
    | some backAnc =>
      rw [find?_map_taintAbs]
      cases absList.find? (fun B => B.absId == link.ancId) <;> dsimp only [Option.map_none, Option.map_some] <;>
        exact ih _

private theorem applyChildOutsITree_map_taintAbs {E : Effect}
    (prodId : LLBCSharp.AbsId) (edgeSlices : LLBCSharp.AbsId → List LLBCSharp.DataVal)
    (edgeChildTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBC.DataTy) :
    ∀ (absList : List LLBCSharp.RegionAbs) (ρ : LLBCSharp.SemEnv E),
      LLBCSharp.applyChildOutsITree prodId edgeSlices edgeChildTys (absList.map taintAbs) ρ =
        LLBCSharp.applyChildOutsITree prodId edgeSlices edgeChildTys absList ρ
  | [], _ => rfl
  | C :: Cs, ρ => by
    have h1 : (taintAbs C).waitsOn = C.waitsOn := rfl
    have h2 : (taintAbs C).absId = C.absId := rfl
    have h3 : (taintAbs C).removeWaitsOn prodId = taintAbs (C.removeWaitsOn prodId) := rfl
    have h4 : ∀ c', (taintAbs c').allInSlotData edgeChildTys = c'.allInSlotData edgeChildTys := fun _ => rfl
    rw [List.map_cons]
    unfold LLBCSharp.applyChildOutsITree
    rw [h1, h2, h3]
    split
    · cases ρ.getBack C.absId
      · exact applyChildOutsITree_map_taintAbs prodId edgeSlices edgeChildTys Cs ρ
      · dsimp only
        rw [h4, h4]
        exact applyChildOutsITree_map_taintAbs prodId edgeSlices edgeChildTys Cs _
    · exact applyChildOutsITree_map_taintAbs prodId edgeSlices edgeChildTys Cs ρ

theorem applyReorgEndAbsNestedITree_taintFloor {E : Effect} {R : Type}
    (A : LLBCSharp.RegionAbs) (absPreResolve : List LLBCSharp.RegionAbs)
    (Ω_rem_afterProjs : LLBCSharp.State) (links : List LLBCSharp.ProjReleaseLink)
    (pairs : List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty))
    (nestedPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.SymId × LLBCSharp.Ty))
    (k_shr : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyReorgEndAbsNestedITree (taintAbs A) (absPreResolve.map taintAbs)
        (taintFloorState true Ω_rem_afterProjs) links pairs nestedPairs k_shr ρ =
      LLBCSharp.applyReorgEndAbsNestedITree A absPreResolve Ω_rem_afterProjs links pairs
        nestedPairs k_shr ρ := by
  dsimp only [LLBCSharp.applyReorgEndAbsNestedITree]
  rw [taintFloorState_edgeChildTysOf]
  have hid : (taintAbs A).absId = A.absId := rfl
  rw [hid]
  cases ρ.getBack A.absId with
  | none => rfl
  | some backA =>
    have hedge : (fun pid cid => if pid == A.absId then (taintAbs A).edgeOutTysFor cid
          else Ω_rem_afterProjs.edgeChildTysOf pid cid) =
        (fun pid cid => if pid == A.absId then A.edgeOutTysFor cid
          else Ω_rem_afterProjs.edgeChildTysOf pid cid) := by
      funext pid cid; split <;> rfl
    dsimp only [taintFloorState_true]
    congr 1
    funext allOuts
    rw [hedge, taintAbs_allOutSlotData, taintAbs_edgeOutTys,
      applyPendingLoanWrapsITree_map_taintAbs, applyProjLinksNestedITree_map_taintAbs]
    split
    · rw [applyChildOutsITree_map_taintAbs]
    · rfl

private theorem applyReorgSplitPendingMutITree_taintFloor {E : Effect} {R_eff : Type}
    (Ω : LLBCSharp.State) (h_loan h_borrow : LLBCSharp.Hole) (pipeId : LLBCSharp.AbsId)
    (ℓ : LLBC.Loan) (τ_in : LLBCSharp.Ty) (R_reg : List LLBC.RegionVar)
    (pre_p suf_p : List LLBCSharp.AbsProj) (k : LLBCSharp.ContITree E R_eff) :
    LLBCSharp.applyReorgSplitPendingMutITree (taintFloorState true Ω) h_loan h_borrow pipeId
        ℓ τ_in R_reg pre_p suf_p k =
      LLBCSharp.applyReorgSplitPendingMutITree Ω h_loan h_borrow pipeId
        ℓ τ_in R_reg pre_p suf_p k := by
  dsimp only [LLBCSharp.applyReorgSplitPendingMutITree]
  rw [taintFloorState_edgeChildTysOf, taintFloorState_holeToITreeState,
    taintFloorState_lookup, taintFloorState_findAbs?]
  cases LLBCSharp.holeToITreeState (E := E) Ω h_borrow with
  | none => rfl
  | some m_v =>
    cases h_loan.root with
    | id _ => rfl
    | abs absId _ =>
      cases Ω.lookup h_borrow with
      | none => rfl
      | some val_b =>
        cases val_b with
        | borrowMut _ v_gb =>
          cases Ω.findAbs? pipeId with
          | none => rfl
          | some A_pipe =>
            dsimp only [Option.map_some]
            rw [taintFloorState_findAbs?, taintFloorState_update]
            cases Ω.findAbs? absId with
            | none => rfl
            | some A_outer =>
              cases Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) with
              | none => rfl
              | some Ω₁ =>
                dsimp only [Option.map_some]
                rw [taintFloorState_update]
                cases Ω₁.update h_loan (LLBCSharp.splitPendingByTy R_reg v_gb τ_in).1 with
                | none => rfl
                | some Ω₂ =>
                  dsimp only [Option.map_some]
                  rw [taintFloorState_findAbs?]
                  cases Ω₂.findAbs? absId <;> rfl
        | _ => rfl

theorem applyReorgSplitPendingMultiITree_taintFloor {E : Effect} {R_eff : Type}
    (Ω : LLBCSharp.State) (h_loan h_borrow : LLBCSharp.Hole) (ℓ : LLBC.Loan)
    (τ_in : LLBCSharp.Ty) (targets : List LLBCSharp.SplitPendingTarget)
    (k : LLBCSharp.ContITree E R_eff) :
    LLBCSharp.applyReorgSplitPendingMultiITree (taintFloorState true Ω) h_loan h_borrow ℓ τ_in
        targets k =
      LLBCSharp.applyReorgSplitPendingMultiITree Ω h_loan h_borrow ℓ τ_in targets k := by
  dsimp only [LLBCSharp.applyReorgSplitPendingMultiITree]
  rw [taintFloorState_edgeChildTysOf, taintFloorState_holeToITreeState,
    taintFloorState_lookup]
  cases LLBCSharp.holeToITreeState (E := E) Ω h_borrow with
  | none => rfl
  | some m_v =>
    cases h_loan.root with
    | id _ => rfl
    | abs absId _ =>
      cases Ω.lookup h_borrow with
      | none => rfl
      | some val_b =>
        cases val_b with
        | borrowMut _ v_gb =>
          dsimp only
          rw [taintFloorState_findAbs?, taintFloorState_update]
          cases Ω.findAbs? absId with
          | none => rfl
          | some A_outer =>
            cases Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) with
            | none => rfl
            | some Ω₁ =>
              dsimp only [Option.map_some]
              rw [taintFloorState_update]
              cases Ω₁.update h_loan (LLBCSharp.splitPendingByTyDag (targets.flatMap LLBCSharp.SplitPendingTarget.R_reg) v_gb τ_in).1 with
              | none => rfl
              | some Ω₂ =>
                dsimp only [Option.map_some]
                rw [taintFloorState_findAbs?]
                cases Ω₂.findAbs? absId with
                | none => rfl
                | some A_outer' =>
                  dsimp only [Option.map_some]
                  funext ρ
                  let f (st : LLBCSharp.State) (ρ_acc : LLBCSharp.SemEnv E)
                      (t : LLBCSharp.SplitPendingTarget) : Option (LLBCSharp.SemEnv E) :=
                    match st.findAbs? t.pipeId, ρ_acc.getBack t.pipeId with
                    | some A_pipe, some backPipe =>
                      let (_, pipe_vals, pipe_projs) := LLBCSharp.splitPendingByTyDag t.R_reg v_gb τ_in
                      let A_pipe' : LLBCSharp.RegionAbs :=
                        { A_pipe with
                          vals := A_pipe.vals ++ pipe_vals
                          projs := t.pre_p ++ t.suf_p ++ pipe_projs
                          noPureShr := A_pipe.noPureShr || !LLBCSharp.noShrPipeSymB t.R_reg v_gb }
                      let backPipe' : LLBCSharp.BackClosure E := fun pipeInVals =>
                        ITree.bind (backPipe pipeInVals) fun pipeOutVals =>
                          let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
                          let dv_pending := match LLBCSharp.giveBackDataTyDag? t.R_reg τ_in with
                            | some dty => LLBCSharp.lookupSlotDataVal oldOutTable (.pending ℓ t.R_reg, dty)
                            | none => .lit .unit
                          let extraOut := LLBCSharp.pipeResolvedOutTableDag t.R_reg dv_pending v_gb τ_in
                          .ret (A_pipe'.allOutSlotData.map (LLBCSharp.lookupSlotDataVal (extraOut ++ oldOutTable)) ++
                            pipeOutVals.drop A_pipe.allOutSlotData.length)
                      some (ρ_acc.setBack t.pipeId backPipe')
                    | _, _ => none
                  have hup_eq : targets.foldlM (f (taintFloorState true Ω₂)) ρ =
                      targets.foldlM (f Ω₂) ρ := by
                    apply foldlM_option_congr
                    intro ρ_acc t
                    dsimp only [f]
                    rw [taintFloorState_findAbs?]
                    cases Ω₂.findAbs? t.pipeId with
                    | none => rfl
                    | some A_pipe =>
                      dsimp only [Option.map_some]
                      cases ρ_acc.getBack t.pipeId with
                      | none => rfl
                      | some backPipe =>
                        dsimp only
                        simp only [allOutSlotData_mk_noPureShr, taintAbs_allOutSlotData]
                        rfl
                  change (match ρ.getBack absId, targets.foldlM (f (taintFloorState true Ω₂)) ρ with
                      | some backOuter, some ρ_pipes => _
                      | _, _ => ITree.ub) =
                    (match ρ.getBack absId, targets.foldlM (f Ω₂) ρ with
                      | some backOuter, some ρ_pipes => _
                      | _, _ => ITree.ub)
                  rw [hup_eq]
                  cases ρ.getBack absId <;> cases targets.foldlM (f Ω₂) ρ <;> rfl
        | _ => rfl

private theorem taintFloorState_insideStaticAbs (S : LLBCSharp.State) (h : LLBCSharp.Hole) :
    h.insideStaticAbs (taintFloorState true S) = h.insideStaticAbs S := by
  dsimp only [LLBCSharp.Hole.insideStaticAbs]
  cases h.absId? with
  | none => rfl
  | some aid =>
    dsimp only [Option.bind_some]
    rw [taintFloorState_findAbs?]
    cases S.findAbs? aid <;> rfl

private theorem taintFloorState_containsBorrowMut (S : LLBCSharp.State) (ℓ : LLBC.Loan) :
    (taintFloorState true S).containsBorrowMut ℓ ↔ S.containsBorrowMut ℓ := by
  simp only [LLBCSharp.State.containsBorrowMut, taintFloorState_true]
  constructor <;> rintro (⟨id, v, hv, hb⟩ | ⟨A, hA, hb⟩)
  · exact Or.inl ⟨id, v, hv, hb⟩
  · obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
    exact Or.inr ⟨A₀, hA₀, hb⟩
  · exact Or.inl ⟨id, v, hv, hb⟩
  · exact Or.inr ⟨taintAbs A, List.mem_map.mpr ⟨A, hA, rfl⟩, hb⟩

private theorem taintFloorState_containsBorrowRes (S : LLBCSharp.State) (ℓ : LLBC.Loan) :
    (taintFloorState true S).containsBorrowRes ℓ ↔ S.containsBorrowRes ℓ := by
  simp only [LLBCSharp.State.containsBorrowRes, taintFloorState_true]
  constructor <;> rintro (⟨id, v, hv, hb⟩ | ⟨A, hA, hb⟩)
  · exact Or.inl ⟨id, v, hv, hb⟩
  · obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
    exact Or.inr ⟨A₀, hA₀, hb⟩
  · exact Or.inl ⟨id, v, hv, hb⟩
  · exact Or.inr ⟨taintAbs A, List.mem_map.mpr ⟨A, hA, rfl⟩, hb⟩

private theorem taintFloorState_updateAbsVals (S : LLBCSharp.State)
    (aid : LLBCSharp.AbsId) (vals' : List LLBCSharp.Val) :
    taintFloorState true (S.updateAbsVals aid vals') =
      (taintFloorState true S).updateAbsVals aid vals' := by
  rcases S with ⟨env, abs⟩
  dsimp only [taintFloorState_true, LLBCSharp.State.updateAbsVals]
  simp only [LLBCSharp.State.mk.injEq, true_and, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro B _
  have hid : (taintAbs B).absId = B.absId := rfl
  rw [hid]
  by_cases hB : B.absId == aid <;> simp [hB, taintAbs]

private theorem eq_of_findAbs?_unique {Ω : LLBCSharp.State} {aid : LLBCSharp.AbsId}
    {A B : LLBCSharp.RegionAbs} (hfind : Ω.findAbs? aid = some A)
    (huniq : Ω.UniqueAbsAt aid) (hB : B ∈ Ω.abs) (hBid : B.absId = aid) :
    B = A := by
  rcases Ω with ⟨env, abs⟩
  dsimp only [LLBCSharp.State.findAbs?, LLBCSharp.State.UniqueAbsAt] at hfind huniq hB
  induction abs with
  | nil => cases hB
  | cons C Cs ih =>
    simp only [List.find?_cons, List.countP_cons] at hfind huniq
    rcases List.mem_cons.mp hB with rfl | hCs
    · simp [hBid] at hfind; exact hfind
    · by_cases hC : C.absId == aid
      · simp only [hC, ↓reduceIte] at huniq
        have hpos : 0 < Cs.countP (fun X => X.absId == aid) :=
          List.countP_pos_iff.mpr ⟨B, hCs, beq_iff_eq.mpr hBid⟩
        omega
      · simp only [hC, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hfind huniq
        exact ih hfind huniq hCs

theorem reorgITreeM_taintFloorState {E : Effect} {R : Type} {m : LLBCSharp.SymMode} :
    ∀ (b : Bool) {Ω Ω' : LLBCSharp.State} {k k_out : LLBCSharp.ContITree E R},
      LLBCSharp.ReorgITreeM m Ω Ω' k k_out →
      LLBCSharp.ReorgITreeM m (taintFloorState b Ω) (taintFloorState b Ω') k k_out
  | false, _, _, _, _, h => h
  | true, Ω, Ω', k, _, .endMutBorrow (Ω₁ := Ω₁) (h_loan := h_loan) (h_borrow := h_borrow)
      (ℓ := ℓ) (τ := τ) (v := v) hloan hbor hnb hna hv hu₁ hu₂ hs hp huniq hty hnp hnn hnst => by
    have hloan' : (taintFloorState true Ω).lookup h_loan = some (.loanMut ℓ τ) := by
      rw [taintFloorState_lookup]; exact hloan
    have hbor' : (taintFloorState true Ω).lookup h_borrow = some (.borrowMut ℓ v) := by
      rw [taintFloorState_lookup]; exact hbor
    have hu₁' : (taintFloorState true Ω).update h_borrow (.bot (.refMut 0 v.ty)) =
        some (taintFloorState true Ω₁) := by
      rw [taintFloorState_update, hu₁]; rfl
    have hu₂' : (taintFloorState true Ω₁).update h_loan v = some (taintFloorState true Ω') := by
      rw [taintFloorState_update, hu₂]; rfl
    have hnp' : ∀ B ∈ (taintFloorState true Ω).abs, ∀ p ∈ B.projs,
        ¬ (p.isPendingProjBorrows = true ∧ p.containsLoan ℓ = true) := by
      intro B hB p hp'
      rw [taintFloorState_true, List.mem_map] at hB
      rcases hB with ⟨B₀, hB₀, rfl⟩
      exact hnp B₀ hB₀ p hp'
    refine LLBCSharp.ReorgITreeM.congr
      (LLBCSharp.ReorgITreeM.endMutBorrow (k := k) hloan' hbor' hnb hna hv hu₁' hu₂' hs hp
        ((taintFloorState_uniqueAbsIn Ω h_loan).mpr huniq) hty hnp' hnn
        (by rwa [taintFloorState_insideStaticAbs])) ?_
    intro ρ
    exact (congrFun (applyReorgEndMutITree_taintFloor Ω h_loan h_borrow k) ρ).symm
  | true, _, _, _, _, .endSharedReservedBorrow hlook hv hnb hna hloan hu =>
    LLBCSharp.ReorgITreeM.endSharedReservedBorrow
      (by rwa [taintFloorState_lookup]) hv hnb hna (by rwa [taintFloorState_lookup])
      (by rw [taintFloorState_update, hu]; rfl)
  | true, _, _, _, _, .endSharedLoan hlook hnoBor hu hfres huniq hnoTop hnst =>
    LLBCSharp.ReorgITreeM.endSharedLoan
      (by rwa [taintFloorState_lookup])
      (fun hc => hnoBor ((taintFloorState_containsBorrowShrRes _ _).mp hc))
      (by rw [taintFloorState_update, hu]; rfl)
      (fun hAbs => (taintFloorState_freshLoan _ _).mpr (hfres hAbs))
      ((taintFloorState_uniqueAbsIn _ _).mpr huniq) hnoTop
      (by rwa [taintFloorState_insideStaticAbs])
  | true, _, _, _, _, .activateReserved hloan hbor hlna hbna hv hns hc₁ hc₂ hnoLoan hu₁ hu₂ hs hty =>
    LLBCSharp.ReorgITreeM.activateReserved
      (by rwa [taintFloorState_lookup]) (by rwa [taintFloorState_lookup])
      hlna hbna hv hns
      (by rw [taintFloorState_update, hc₁]; rfl)
      (by rw [taintFloorState_update, hc₂]; rfl)
      ((taintFloorState_freshLoan _ _).mpr hnoLoan)
      (by rw [taintFloorState_update, hu₁]; rfl)
      (by rw [taintFloorState_update, hu₂]; rfl) hs hty
  | true, _, _, _, _, .expandPair hm hlook hf₀ hf₁ hne hu huniq =>
    LLBCSharp.ReorgITreeM.congr
      (LLBCSharp.ReorgITreeM.expandPair hm (by rwa [taintFloorState_lookup])
        ((taintFloorState_freshSym _ _).mpr hf₀) ((taintFloorState_freshSym _ _).mpr hf₁) hne
        (by rw [taintFloorState_update, hu]; rfl) ((taintFloorState_uniqueAbsIn _ _).mpr huniq))
      (fun ρ => (applyReorgExpandPairITree_taintFloor _ _ _ _ _ ρ).symm)
  | true, Ω, _, _, _, .expandSymPair (Ω₁ := Ω₁) (h := h) (σ := σ) (σ₀ := σ₀) (σ₁ := σ₁) (τ₀ := τ₀) (τ₁ := τ₁)
      hm hlook hf₀ hf₁ hne hu huniq habs => by
    have heq : LLBCSharp.State.expandSymPairProjs (taintFloorState true Ω₁) σ σ₀ σ₁ τ₀ τ₁ =
        taintFloorState true (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) := by
      rcases Ω₁ with ⟨env, abs⟩
      simp only [taintFloorState_true, LLBCSharp.State.expandSymPairProjs,
        LLBCSharp.State.mk.injEq, true_and, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro B _; rfl
    rw [← heq]
    exact LLBCSharp.ReorgITreeM.congr
      (LLBCSharp.ReorgITreeM.expandSymPair hm (by rwa [taintFloorState_lookup])
        ((taintFloorState_freshSym _ _).mpr hf₀) ((taintFloorState_freshSym _ _).mpr hf₁) hne
        (by rw [taintFloorState_update, hu]; rfl) ((taintFloorState_uniqueAbsIn _ _).mpr huniq) habs)
      (fun ρ => (applyReorgExpandSymPairITree_taintFloor Ω h σ σ₀ σ₁ τ₀ τ₁ _ ρ).symm)
  | true, Ω, _, _, _, .expandSymRefMut (Ω₁ := Ω₁) (h := h) (ownerId := ownerId) (A_owner := A_owner)
      (ℓ := ℓ) (σ := σ) (σ₀ := σ₀) (R_reg := R_reg) (τ₀ := τ₀) (pre := pre) (suf := suf)
      hm hlook hnb hfl hf₀ hu huniq howner huo hprojs hmr hnoO hna => by
    have heq : (taintFloorState true Ω₁).updateAbs ownerId ((taintAbs A_owner).vals ++ [.loanMut ℓ τ₀]) (pre ++ suf) =
        taintFloorState true (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)) := by
      rw [← taintFloorState_updateAbs]; rfl
    rw [← heq]
    refine LLBCSharp.ReorgITreeM.congr
      (LLBCSharp.ReorgITreeM.expandSymRefMut hm (by rwa [taintFloorState_lookup]) hnb
        ((taintFloorState_freshLoan _ _).mpr hfl) ((taintFloorState_freshSym _ _).mpr hf₀)
        (by rw [taintFloorState_update, hu]; rfl) ((taintFloorState_uniqueAbsIn _ _).mpr huniq)
        (by rw [taintFloorState_findAbs?, howner]; rfl)
        ((taintFloorState_uniqueAbsAt _ _).mpr huo) hprojs hmr ?_ hna)
      (fun ρ => (applyReorgExpandSymRefMutITree_taintFloor Ω h ownerId ℓ σ σ₀ R_reg τ₀ _ ρ).symm)
    intro B hB p hp
    rw [taintFloorState_true, List.mem_map] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    exact hnoO B₀ hB₀ p hp
  | true, Ω, _, _, _, .expandSymRefMutNested (Ω₁ := Ω₁) (h := h) (ownerId := ownerId) (A_owner := A_owner)
      (ℓ := ℓ) (σ := σ) (σ₀ := σ₀) (r := r) (τ₀ := τ₀)
      hm hlook hb hs hns hnr hno hfl hf₀ hu huniq howner huo hprojs hmr hnoO hnoR hna => by
    have heq : (taintFloorState true Ω₁).expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀ =
        taintFloorState true (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀) := by
      rcases Ω₁ with ⟨env, abs⟩
      simp only [taintFloorState_true, LLBCSharp.State.expandSymRefMutNestedProjs,
        LLBCSharp.State.mk.injEq, true_and, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro B _
      have hid : (taintAbs B).absId = B.absId := rfl
      rw [hid]; split <;> rfl
    rw [← heq]
    refine LLBCSharp.ReorgITreeM.congr
      (LLBCSharp.ReorgITreeM.expandSymRefMutNested (A_owner := taintAbs A_owner)
        hm (by rwa [taintFloorState_lookup]) hb hs hns hnr hno
        ((taintFloorState_freshLoan _ _).mpr hfl) ((taintFloorState_freshSym _ _).mpr hf₀)
        (by rw [taintFloorState_update, hu]; rfl) ((taintFloorState_uniqueAbsIn _ _).mpr huniq)
        (by rw [taintFloorState_findAbs?, howner]; rfl)
        ((taintFloorState_uniqueAbsAt _ _).mpr huo) hprojs hmr hnoO ?_ hna)
      (fun ρ => (applyReorgExpandSymRefMutNestedITree_taintFloor Ω h ownerId ℓ σ σ₀ r τ₀ _ ρ).symm)
    intro B hB hne p hp hpl hsym
    rw [taintFloorState_true, List.mem_map] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    exact hnoR B₀ hB₀ hne p hp hpl hsym
  | true, Ω, _, _, _, .expandSymRef (Ω₁ := Ω₁) (h := h) (ownerId := ownerId) (A_owner := A_owner)
      (ℓ := ℓ) (σ := σ) (σ₀ := σ₀) (r := r) (τ₀ := τ₀)
      hm hlook hfl hnm hfln hf₀ hu huniq howner huo hho habs => by
    have heq : (taintFloorState true Ω₁).expandSymRefProjs ownerId ℓ σ σ₀ r τ₀ =
        taintFloorState true (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) := by
      rcases Ω₁ with ⟨env, abs⟩
      simp only [taintFloorState_true, LLBCSharp.State.expandSymRefProjs,
        LLBCSharp.State.mk.injEq, true_and, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro B _
      have hid : (taintAbs B).absId = B.absId := rfl
      rw [hid]; split <;> rfl
    rw [← heq]
    exact LLBCSharp.ReorgITreeM.congr
      (LLBCSharp.ReorgITreeM.expandSymRef (A_owner := taintAbs A_owner)
        hm (by rwa [taintFloorState_lookup]) hfl hnm
        ((taintFloorState_freshLoan _ _).mpr hfln) ((taintFloorState_freshSym _ _).mpr hf₀)
        (by rw [taintFloorState_update, hu]; rfl) ((taintFloorState_uniqueAbsIn _ _).mpr huniq)
        (by rw [taintFloorState_findAbs?, howner]; rfl)
        ((taintFloorState_uniqueAbsAt _ _).mpr huo) hho habs)
      (fun ρ => (applyReorgExpandSymRefITree_taintFloor Ω h σ σ₀ r τ₀ _ ρ).symm)
  | true, Ω, _, _, _, .endAbstraction (A := A) hm hA hnl hwaits hnw hrel hrelP hshr huniq hnst => by
    have hrel' := taintFloorState_releaseAbsValsI hrel
    rw [taintFloorState_removeAbs] at hrel'
    have hrelP' := taintFloorState_releaseAbsProjsI hrelP
    have hshr' := taintFloorState_bindShrReleasesITree hshr
    rw [taintFloorState_removeAbs] at hshr'
    have hA' : (taintFloorState true Ω).findAbs? (taintAbs A).absId = some (taintAbs A) := by
      have hid : (taintAbs A).absId = A.absId := rfl
      rw [hid, taintFloorState_findAbs?, hA]; rfl
    refine LLBCSharp.ReorgITreeM.congr
      (LLBCSharp.ReorgITreeM.endAbstraction (A := taintAbs A) hm hA' hnl hwaits
        (fun C hC => by
          rw [taintFloorState_true, List.mem_map] at hC
          rcases hC with ⟨C₀, hC₀, rfl⟩
          exact hnw C₀ hC₀)
        hrel' hrelP' hshr' ((taintFloorState_uniqueAbsAt _ _).mpr huniq) hnst) ?_
    intro ρ
    dsimp only [LLBCSharp.applyReorgEndAbsITree]
    have hid : (taintAbs A).absId = A.absId := rfl
    rw [hid]
    cases ρ.getBack A.absId <;> rfl
  | true, Ω, _, _, _, .endAbstractionNested (Ω_mid := Ω_mid) (Ω_p := Ω_p) (A := A)
      (pairs := pairs) (nestedPairs := nestedPairs) (shrPairs := shrPairs) (links := links) (k_shr := k_shr)
      hm hA hnl hwaits hrel hrelP hshr huniq hnst => by
    have hrel' := taintFloorState_releaseAbsValsNestedI hrel
    rw [taintFloorState_removeAbs] at hrel'
    have hrelP' := taintFloorState_releaseAbsProjsI hrelP
    have hshr' := taintFloorState_bindShrReleasesITree hshr
    rw [taintFloorState_removeAbs] at hshr'
    have hA' : (taintFloorState true Ω).findAbs? (taintAbs A).absId = some (taintAbs A) := by
      have hid : (taintAbs A).absId = A.absId := rfl
      rw [hid, taintFloorState_findAbs?, hA]; rfl
    rw [taintFloorState_removeWaitsOnAll]
    refine LLBCSharp.ReorgITreeM.congr
      (LLBCSharp.ReorgITreeM.endAbstractionNested (Ω_mid := taintFloorState true Ω_mid)
        (Ω_p := taintFloorState true Ω_p) (A := taintAbs A) hm hA' hnl hwaits hrel' hrelP' hshr'
        ((taintFloorState_uniqueAbsAt _ _).mpr huniq) hnst) ?_
    intro ρ
    have hid : (taintAbs A).absId = A.absId := rfl
    have hrem : ((taintFloorState true Ω).removeAbs (taintAbs A).absId).abs =
        (Ω.removeAbs A.absId).abs.map taintAbs := by
      rw [hid, ← taintFloorState_removeAbs]; rfl
    rw [hrem]
    exact (applyReorgEndAbsNestedITree_taintFloor A (Ω.removeAbs A.absId).abs Ω_p links pairs nestedPairs k_shr ρ).symm
  | true, Ω, _, k_in, _, .splitPendingMutBorrow (Ω₁ := Ω₁) (Ω₂ := Ω₂) (h_loan := h_loan) (h_borrow := h_borrow)
      (pipeId := pipeId) (A_pipe := A_pipe) (ℓ := ℓ) (τ_in := τ_in) (v_gb := v_gb) (R_reg := R_reg)
      (pre_p := pre_p) (suf_p := suf_p)
      hloan hla hbor hnb hna hbt hv hu₁ hu₂ hpipe hpend huniqL huniqP hsplitOK hnoOther hwaits => by
    have hu₁' : (taintFloorState true Ω).update h_borrow (.bot (.refMut 0 v_gb.ty)) =
        some (taintFloorState true Ω₁) := by
      rw [taintFloorState_update, hu₁]; rfl
    have hu₂' : (taintFloorState true Ω₁).update h_loan (LLBCSharp.splitPendingByTy R_reg v_gb τ_in).1 =
        some (taintFloorState true Ω₂) := by
      rw [taintFloorState_update, hu₂]; rfl
    have heq_post : taintFloorState true ((Ω₂.updateAbs pipeId
            (A_pipe.vals ++ (LLBCSharp.splitPendingByTy R_reg v_gb τ_in).2.1)
            (pre_p ++ suf_p ++ (LLBCSharp.splitPendingByTy R_reg v_gb τ_in).2.2)).updateAbsNoPureShr
          pipeId (A_pipe.noPureShr || !LLBCSharp.noShrPipeSymB R_reg v_gb)) =
        (((taintFloorState true Ω₂).updateAbs pipeId
            ((taintAbs A_pipe).vals ++ (LLBCSharp.splitPendingByTy R_reg v_gb τ_in).2.1)
            (pre_p ++ suf_p ++ (LLBCSharp.splitPendingByTy R_reg v_gb τ_in).2.2)).updateAbsNoPureShr
          pipeId ((taintAbs A_pipe).noPureShr || !LLBCSharp.noShrPipeSymB R_reg v_gb)) := by
      have hall_pipe : ∀ B ∈ Ω₂.abs, B.absId = pipeId → B = A_pipe :=
        fun B hB heq => eq_of_findAbs?_unique hpipe huniqP hB heq
      rcases Ω₂ with ⟨env, abs⟩
      simp only [taintFloorState_true, LLBCSharp.State.updateAbs,
        LLBCSharp.State.updateAbsNoPureShr, LLBCSharp.State.mk.injEq, true_and,
        List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro B hB
      have hid : (taintAbs B).absId = B.absId := rfl
      rw [hid]
      by_cases heq : B.absId = pipeId
      · have hBA := hall_pipe B hB heq
        subst hBA
        simp only [heq, beq_self_eq_true, ↓reduceIte, taintAbs]
        congr 1
        cases B.noPureShr <;> cases !B.regions.contains LLBCSharp.staticRegion <;>
          cases !LLBCSharp.noShrPipeSymB R_reg v_gb <;> rfl
      · simp [taintAbs, beq_false_of_ne heq]
    rw [heq_post]
    refine LLBCSharp.ReorgITreeM.congr
      (LLBCSharp.ReorgITreeM.splitPendingMutBorrow (Ω₁ := taintFloorState true Ω₁)
        (Ω₂ := taintFloorState true Ω₂) (A_pipe := taintAbs A_pipe)
        (by rwa [taintFloorState_lookup]) hla (by rwa [taintFloorState_lookup])
        hnb hna hbt hv hu₁' hu₂'
        (by rw [taintFloorState_findAbs?, hpipe]; rfl) hpend
        ((taintFloorState_uniqueAbsIn _ _).mpr huniqL)
        ((taintFloorState_uniqueAbsAt _ _).mpr huniqP) hsplitOK
        (fun B hB p hp => by
          rw [taintFloorState_true, List.mem_map] at hB
          rcases hB with ⟨B₀, hB₀, rfl⟩
          exact hnoOther B₀ hB₀ p hp)
        hwaits) ?_
    intro ρ
    exact (congrFun (applyReorgSplitPendingMutITree_taintFloor Ω h_loan h_borrow pipeId ℓ τ_in R_reg pre_p suf_p k_in) ρ).symm
  | true, Ω, _, k_in, _, .splitPendingMutBorrowMulti (Ω₁ := Ω₁) (Ω₂ := Ω₂) (h_loan := h_loan)
      (h_borrow := h_borrow) (ℓ := ℓ) (τ_in := τ_in) (v_gb := v_gb) (targets := targets)
      htne htnd htd hloan hla hbor hnb hna hbt hv hu₁ hu₂ hpipes huniqL hsplitOK hnoOther hnoOverlap hnoPend => by
    have hu₁' : (taintFloorState true Ω).update h_borrow (.bot (.refMut 0 v_gb.ty)) =
        some (taintFloorState true Ω₁) := by
      rw [taintFloorState_update, hu₁]; rfl
    have hu₂' : (taintFloorState true Ω₁).update h_loan
          (LLBCSharp.splitPendingByTyDag (targets.flatMap LLBCSharp.SplitPendingTarget.R_reg) v_gb τ_in).1 =
        some (taintFloorState true Ω₂) := by
      rw [taintFloorState_update, hu₂]; rfl
    rw [taintFloorState_updateAbsListMulti]
    refine LLBCSharp.ReorgITreeM.congr
      (LLBCSharp.ReorgITreeM.splitPendingMutBorrowMulti (Ω₁ := taintFloorState true Ω₁)
        (Ω₂ := taintFloorState true Ω₂) htne htnd htd
        (by rwa [taintFloorState_lookup]) hla (by rwa [taintFloorState_lookup])
        hnb hna hbt hv hu₁' hu₂'
        (fun t ht => by
          obtain ⟨A_p, hfp, huq, hpr, hwt⟩ := hpipes t ht
          exact ⟨taintAbs A_p, by rw [taintFloorState_findAbs?, hfp]; rfl,
            (taintFloorState_uniqueAbsAt _ _).mpr huq, hpr, hwt⟩)
        ((taintFloorState_uniqueAbsIn _ _).mpr huniqL) hsplitOK
        (fun B hB p hp => by
          rw [taintFloorState_true, List.mem_map] at hB
          rcases hB with ⟨B₀, hB₀, rfl⟩
          exact hnoOther B₀ hB₀ p hp)
        hnoOverlap
        (fun ℓ_m hℓm B hB p hp => by
          rw [taintFloorState_true, List.mem_map] at hB
          rcases hB with ⟨B₀, hB₀, rfl⟩
          exact hnoPend ℓ_m hℓm B₀ hB₀ p hp)) ?_
    intro ρ
    exact (congrFun (applyReorgSplitPendingMultiITree_taintFloor Ω h_loan h_borrow ℓ τ_in targets k_in) ρ).symm
  | true, _, _, _, _, .dropStaticMut (A := A) hlook hnb hna hp hA hst hloan hnoBor hnr hu =>
    LLBCSharp.ReorgITreeM.dropStaticMut (A := taintAbs A)
      (by rwa [taintFloorState_lookup]) hnb hna hp
      (List.mem_map.mpr ⟨A, hA, rfl⟩) hst hloan hnoBor hnr
      (by rw [taintFloorState_update, hu]; rfl)
  | true, Ω, _, _, _, .dropStaticLoanMut (A := A) (pre := pre) (suf := suf)
      hA hst hvals hnoBor hfresh huniq => by
    rw [taintFloorState_updateAbsVals]
    exact LLBCSharp.ReorgITreeM.dropStaticLoanMut (A := taintAbs A)
      (by have hid : (taintAbs A).absId = A.absId := rfl; rw [hid, taintFloorState_findAbs?, hA]; rfl)
      hst hvals
      (fun hc => hnoBor ((taintFloorState_containsBorrowMut _ _).mp hc))
      (by rw [← taintFloorState_updateAbsVals]; exact (taintFloorState_freshLoan _ _).mpr hfresh)
      ((taintFloorState_uniqueAbsAt _ _).mpr huniq)
  | true, Ω, _, _, _, .freezeStatic (Ω₁ := Ω₁) (A := A) (pre := pre) (suf := suf)
      hlook hnb hna hp hu hnoBorMut hA hst hvals hnoBor hnr huniq hfresh hnoBorRes => by
    rw [taintFloorState_updateAbsVals]
    exact LLBCSharp.ReorgITreeM.freezeStatic (Ω₁ := taintFloorState true Ω₁) (A := taintAbs A)
      (by rwa [taintFloorState_lookup]) hnb hna hp
      (by rw [taintFloorState_update, hu]; rfl)
      (fun hc => hnoBorMut ((taintFloorState_containsBorrowMut _ _).mp hc))
      (by have hid : (taintAbs A).absId = A.absId := rfl; rw [hid, taintFloorState_findAbs?, hA]; rfl)
      hst hvals hnoBor hnr
      ((taintFloorState_uniqueAbsAt _ _).mpr huniq)
      (by rw [← taintFloorState_updateAbsVals]; exact (taintFloorState_freshLoan _ _).mpr hfresh)
      (fun hc => hnoBorRes ((taintFloorState_containsBorrowRes _ _).mp hc))
  | true, Ω, _, _, _, .clearStaticAbs (A := A) hA hst hemp hw hnw huniq => by
    rw [taintFloorState_removeAbs]
    exact LLBCSharp.ReorgITreeM.clearStaticAbs (A := taintAbs A)
      (by have hid : (taintAbs A).absId = A.absId := rfl; rw [hid, taintFloorState_findAbs?, hA]; rfl)
      hst hemp hw
      (fun C hC => by
        rw [taintFloorState_true, List.mem_map] at hC
        rcases hC with ⟨C₀, hC₀, rfl⟩
        exact hnw C₀ hC₀)
      ((taintFloorState_uniqueAbsAt _ _).mpr huniq)
  | true, _, _, _, _, .seq h₁ h₂ =>
    LLBCSharp.ReorgITreeM.seq
      (reorgITreeM_taintFloorState true h₁) (reorgITreeM_taintFloorState true h₂)
  | true, _, _, _, _, .none => LLBCSharp.ReorgITreeM.none
  | true, _, _, _, _, .congr h heq =>
    LLBCSharp.ReorgITreeM.congr (reorgITreeM_taintFloorState true h) heq

/-! ## Section 1: Generic Type/Value/Hole/Fanout-Region Preservation Lemmas -/

theorem mapRegionDedup_nodup_reorg (tps : List TyParamDecl) (θ : TySubst) (r : LLBC.RegionVar) :
    (mapRegionDedup tps θ r).Nodup :=
  mapRegionDedup_nodup tps θ r

theorem fanoutRegions_nodup_of_isFannedOut {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (_hval : ValidTySubstMulti tps fnRegs θ)
    {A : GRegionAbs} (_hf : A.isFannedOut = true) :
    (A.fanoutRegions tps θ).Nodup :=
  A.fanoutRegions_nodup tps θ

theorem substGValWith_hasNoLoans_fanout (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ v : GVal, v.hasNoLoansGen = true →
      (substGValWith expandRefMut loanOf θ v).hasNoLoans = true
  | .lit l, _ => by cases l <;> rfl
  | .unit, _ | .bot _, _ | .ignored _, _ | .borrowShr _ _, _ | .resBorrowMut _ _, _ | .sym _ _, _ =>
    rfl
  | .loanMut _ _, h | .loanShr _ _, h => by cases h
  | .left v _, h | .right _ v, h | .borrowMut _ v, h => by
    simpa [substGValWith, LLBCSharp.Val.hasNoLoans, GVal.hasNoLoansGen] using
      substGValWith_hasNoLoans_fanout expandRefMut loanOf θ v h
  | .pair v₀ v₁, h => by
    simp only [GVal.hasNoLoansGen, Bool.and_eq_true] at h
    simp [substGValWith, LLBCSharp.Val.hasNoLoans,
      substGValWith_hasNoLoans_fanout expandRefMut loanOf θ v₀ h.1,
      substGValWith_hasNoLoans_fanout expandRefMut loanOf θ v₁ h.2]
  | .symB σ τ, _ => by
    dsimp only [substGValWith]
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (substGTySym θ τ).hasBorrows <;> rfl
    · simp only [↓reduceIte]
      cases substGTySym θ τ <;> dsimp only <;>
        first | rfl | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl)

theorem substGValWith_false_ty_eq_fanout (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ v : GVal, (substGValWith false loanOf θ v).ty = substGTySym θ v.ty
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ | .sym _ _ => rfl
  | .pair v₀ v₁ => by
    simp [substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_pair,
      substGValWith_false_ty_eq_fanout loanOf θ v₀,
      substGValWith_false_ty_eq_fanout loanOf θ v₁]
  | .left v _ => by
    simp [substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_sum,
      substGValWith_false_ty_eq_fanout loanOf θ v]
  | .right _ v => by
    simp [substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_sum,
      substGValWith_false_ty_eq_fanout loanOf θ v]
  | .borrowMut _ v => by
    simp [substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_refMut,
      substGValWith_false_ty_eq_fanout loanOf θ v]
  | .loanShr _ v => substGValWith_false_ty_eq_fanout loanOf θ v
  | .symB _ τ => by
    dsimp only [substGValWith, GVal.ty]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (substGTySym θ τ).hasBorrows <;> rfl

theorem substGVal_ty_eq_fanout (θ : TySubst) (v : GVal) :
    (substGVal θ v).ty = substGTySym θ v.ty :=
  substGValWith_false_ty_eq_fanout (fun _ => 0) θ v

theorem substGTySym_noRawPtrRegions_of_gen_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) (τ : GTy)
    (hg : τ.noRawPtrRegionsGen tps = true) (hb : τ.hasBorrowsOf tps = false) :
    (substGTySym θ τ).noRawPtrRegions = true :=
  substGTySym_noRawPtrRegions_multi hval τ (noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ hg hb)

theorem substGTySym_flatMut_of_gen_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) {τ : GTy}
    (h : τ.flatMutGen tps = true) : (substGTySym θ τ).flatMut = true := by
  rw [flatMutGen_eq_flatMutOf] at h
  exact substGTySym_flatMut_multi hval h

theorem substGTySym_noRefInRef_of_gen_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) {τ : GTy}
    (h : τ.noRefInRefGen tps = true) : (substGTySym θ τ).noRefInRef = true := by
  rw [noRefInRefGen_eq_noRefInRefOf] at h
  exact substGTySym_noRefInRef_multi hval h

theorem substGTySym_nestedMutShapeOk_of_gen_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {τ : GTy}, τ.nestedMutShapeOkGen tps = true → (substGTySym θ τ).nestedMutShapeOk = true
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .rawPtr _, _ => by simp [substGTySym_rawPtr, LLBCSharp.Ty.nestedMutShapeOk]
  | .pair τ₀ τ₁, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.nestedMutShapeOk,
      substGTySym_nestedMutShapeOk_of_gen_multi hval h.1,
      substGTySym_nestedMutShapeOk_of_gen_multi hval h.2]
  | .sum τ₀ τ₁, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.nestedMutShapeOk,
      substGTySym_nestedMutShapeOk_of_gen_multi hval h.1,
      substGTySym_nestedMutShapeOk_of_gen_multi hval h.2]
  | .ref _ τ, h => by
    simp only [GTy.nestedMutShapeOkGen] at h
    simpa [substGTySym_ref, LLBCSharp.Ty.nestedMutShapeOk] using
      substGTySym_flatMut_of_gen_multi hval h
  | .refMut _ τ, h => by
    simp only [GTy.nestedMutShapeOkGen] at h
    simpa [substGTySym_refMut, LLBCSharp.Ty.nestedMutShapeOk] using
      substGTySym_nestedMutShapeOk_of_gen_multi hval h
  | .unsafeCell τ, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at h
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.nestedMutShapeOk,
      substGTySym_hasBorrows_false_multi hval h]
  | .adt s, h => by
    have hflat : (GTy.adt s).flatMutGen tps = true := h
    exact LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk
      (substGTySym_flatMut_of_gen_multi hval hflat)
  | .tvar α, h => by
    dsimp only [GTy.nestedMutShapeOkGen, substGTySym, substGTy] at h ⊢
    cases hfind : tps.find? (fun tp => tp.id == α) with
    | none => simp [hfind] at h
    | some tp =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hid : tp.id = α :=
        beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
      rw [← hid]
      exact LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk (hval tp hmem).2.1

theorem substGTySym_noRawPtrRegions_of_strictGen_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) (τ : GTy)
    (hg : τ.noRawPtrRegionsStrictGen tps = true) :
    (substGTySym θ τ).noRawPtrRegions = true := by
  rw [noRawPtrRegionsStrictGen_eq_of] at hg
  exact substGTySym_noRawPtrRegions_multi hval τ hg

theorem substGAbsProjDedup?_noPendingProjBorrows {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (hsub : substGAbsProjDedup? tps θ p = some pc)
    (hp : pc.isPendingProjBorrows = true) (hl : pc.containsLoan ℓ = true) :
    p = .pendingProjBorrows ℓ p.ty p.regions := by
  cases p with
  | projLoans _ _ R | projBorrows _ _ R | pendingProjLoans _ _ R =>
    dsimp only [substGAbsProjDedup?] at hsub
    split at hsub
    · cases hsub
    · cases hsub; cases hp
  | pendingProjBorrows ℓ' τ R =>
    dsimp only [substGAbsProjDedup?] at hsub
    split at hsub
    · cases hsub
    · cases hsub
      simp only [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hl
      subst hl; rfl

theorem substGAbsProj?_eq_none_iff_dedup {tps : List TyParamDecl} {θ : TySubst} (p : GAbsProj) :
    substGAbsProjDedup? tps θ p = none ↔ substGAbsProj? tps θ p = none := by
  cases p <;> dsimp only [substGAbsProjDedup?, substGAbsProj?] <;>
    rw [← flatMap_mapRegionDedup_eraseDups_isEmpty] <;>
    split <;> simp_all

theorem substGAbsProj?_noPendingProjBorrows {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (hsub : substGAbsProj? tps θ p = some pc)
    (hp : pc.isPendingProjBorrows = true) (hl : pc.containsLoan ℓ = true) :
    p = .pendingProjBorrows ℓ p.ty p.regions := by
  cases p with
  | projLoans _ _ R | projBorrows _ _ R | pendingProjLoans _ _ R =>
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

theorem substGAbsProjAt?_noPendingProjBorrows {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {p : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (hsub : substGAbsProjAt? tps θ c p = some pc)
    (hp : pc.isPendingProjBorrows = true) (hl : pc.containsLoan ℓ = true) :
    p = .pendingProjBorrows ℓ p.ty p.regions := by
  cases p with
  | projLoans _ _ R | projBorrows _ _ R | pendingProjLoans _ _ R =>
    dsimp only [substGAbsProjAt?] at hsub
    split at hsub
    · cases hsub; cases hp
    · cases hsub
  | pendingProjBorrows ℓ' τ R =>
    dsimp only [substGAbsProjAt?] at hsub
    split at hsub
    · cases hsub
      simp only [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hl
      subst hl; rfl
    · cases hsub

theorem substGStateFanoutWith_noPendingProjBorrows (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan}
    (hno : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p = .pendingProjBorrows ℓ p.ty p.regions)) :
    ∀ Bc ∈ (substGStateFanoutWith expandRefMut loanOf tps θ Ω).abs,
      ∀ pc ∈ Bc.projs, ¬ (pc.isPendingProjBorrows = true ∧ pc.containsLoan ℓ = true) := by
  intro Bc hBc pc hpc ⟨hp, hl⟩
  have hperm := substGAbsListFanoutAux_perm_flatMap expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) Ω.abs
  have hmem : Bc ∈ Ω.abs.flatMap (substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs)) :=
    hperm.subset hBc
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨B, hB, hsubB⟩
  obtain ⟨idx, cOpt, regs, rfl⟩ := mem_substGRegionAbsFanout?_unpack expandRefMut loanOf tps θ _ hsubB
  dsimp only [substGRegionAbsOne, fanoutMappedProjs] at hpc
  cases expandRefMut with
  | false =>
    cases cOpt with
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap] at hpc
      rcases hpc with ⟨p, hpB, hsubp⟩
      exact hno B hB p hpB (substGAbsProjDedup?_noPendingProjBorrows hsubp hp hl)
    | some c =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap] at hpc
      rcases hpc with ⟨p, hpB, hsubp⟩
      exact hno B hB p hpB (substGAbsProjAt?_noPendingProjBorrows hsubp hp hl)
  | true =>
    cases cOpt with
    | none =>
      simp only [↓reduceIte, List.mem_filterMap] at hpc
      rcases hpc with ⟨p, hpB, hsubp⟩
      cases p with
      | projLoans _ _ _ | projBorrows _ _ _ =>
        dsimp only [] at hsubp
        split at hsubp
        · split at hsubp
          · cases hsubp
          · exact hno B hB _ hpB (substGAbsProjDedup?_noPendingProjBorrows hsubp hp hl)
        · exact hno B hB _ hpB (substGAbsProjDedup?_noPendingProjBorrows hsubp hp hl)
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        exact hno B hB _ hpB (substGAbsProjDedup?_noPendingProjBorrows hsubp hp hl)
    | some c =>
      simp only [↓reduceIte, List.mem_filterMap] at hpc
      rcases hpc with ⟨p, hpB, hsubp⟩
      cases p with
      | projLoans _ _ _ | projBorrows _ _ _ =>
        dsimp only [] at hsubp
        split at hsubp
        · split at hsubp
          · cases hsubp
          · exact hno B hB _ hpB (substGAbsProjAt?_noPendingProjBorrows hsubp hp hl)
        · exact hno B hB _ hpB (substGAbsProjAt?_noPendingProjBorrows hsubp hp hl)
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        exact hno B hB _ hpB (substGAbsProjAt?_noPendingProjBorrows hsubp hp hl)

/-! ## Section 2: `ErasedAbsEmptyVals`, `PipePairsAdjacent`, `UniqueAbsAt`, & Fanout Commutation -/

theorem erasedAbsEmptyVals_updateAbsProjs_fanout (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (aid : LLBCSharp.AbsId)
    (projs' : List GAbsProj)
    (hsub : ∀ B ∈ Ω.abs, B.absId = aid → B.isErased tps θ = true →
      ∀ p ∈ projs', substGAbsProj? tps θ p = none) :
    ErasedAbsEmptyVals tps θ (Ω.updateAbsProjs aid projs') := by
  intro B hB hEr
  rw [GState.updateAbsProjs, List.mem_map] at hB
  rcases hB with ⟨B₀, hB₀, rfl⟩
  by_cases hEq : B₀.absId == aid
  · simp only [hEq, ↓reduceIte] at hEr ⊢
    exact ⟨(her B₀ hB₀ hEr).1, hsub B₀ hB₀ (beq_iff_eq.mp hEq) hEr⟩
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hEr ⊢
    exact her B₀ hB₀ hEr

private theorem uniqueAbsAt_all_eq_reorg {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    ∀ B ∈ Ω.abs, B.absId = aid → B = A := by
  intro B hB hEq
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hAid : A.absId = aid :=
    beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
  dsimp only [GState.UniqueAbsAt] at huniq
  clear hA
  generalize hxs : Ω.abs = xs at huniq hmemA hB
  clear hxs
  induction xs with
  | nil => cases hmemA
  | cons C Cs ih =>
    simp only [List.mem_cons] at hmemA hB
    by_cases hCid : C.absId == aid
    · have hlen : (Cs.filter (fun X => X.absId == aid)).length = 0 := by
        simp only [List.filter_cons, hCid, ↓reduceIte, List.length_cons] at huniq
        omega
      have hnone : ∀ X ∈ Cs, (X.absId == aid) = false := by
        intro X hX
        by_cases hXt : X.absId == aid
        · exfalso
          have hpos : 0 < (Cs.filter (fun Y => Y.absId == aid)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hX, hXt⟩)
          rw [hlen] at hpos; omega
        · exact Bool.eq_false_iff.mpr hXt
      rcases hmemA with rfl | hACs
      · rcases hB with rfl | hBCs
        · rfl
        · exfalso; have h1 := hnone B hBCs; rw [beq_iff_eq.mpr hEq] at h1; cases h1
      · exfalso; have h1 := hnone A hACs; rw [beq_iff_eq.mpr hAid] at h1; cases h1
    · have huniq' : (Cs.filter (fun X => X.absId == aid)).length ≤ 1 := by
        simpa [List.filter_cons, hCid] using huniq
      rcases hmemA with rfl | hACs <;> rcases hB with rfl | hBCs
      · rfl
      · exfalso; exact hCid (beq_iff_eq.mpr hAid)
      · exfalso; exact hCid (beq_iff_eq.mpr hEq)
      · exact ih huniq' hACs hBCs

theorem erasedAbsEmptyVals_updateGAbsListMulti (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω)
    (targets : List GSplitPendingTarget) (v_gb : GVal) (τ_in : GTy)
    (hnonEr : ∀ t ∈ targets, ∀ A ∈ Ω.abs, A.absId = t.pipeId → A.isErased tps θ = false) :
    ErasedAbsEmptyVals tps θ (updateGAbsListMulti tps Ω targets v_gb τ_in) := by
  intro B hB hEr
  rw [updateGAbsListMulti, List.mem_map] at hB
  rcases hB with ⟨B₀, hB₀, rfl⟩
  cases hfind : targets.find? (fun t => t.pipeId == B₀.absId) with
  | none =>
    simp only [hfind] at hEr ⊢
    exact her B₀ hB₀ hEr
  | some t =>
    have htmem := List.mem_of_find?_eq_some hfind
    have hteq : B₀.absId = t.pipeId :=
      (beq_iff_eq.mp (List.find?_some (p := fun x : GSplitPendingTarget => x.pipeId == B₀.absId) hfind)).symm
    have hner : B₀.isErased tps θ = false := hnonEr t htmem B₀ hB₀ hteq
    rw [hfind] at hEr
    dsimp only at hEr
    have hErB : B₀.isErased tps θ = true := hEr
    rw [hner] at hErB; cases hErB

private theorem pipePairsAdjacent_tail_reorg {B : GRegionAbs} {xs : List GRegionAbs}
    (h : PipePairsAdjacent (B :: xs)) : PipePairsAdjacent xs :=
  fun i j hij B₁ B₃ h1 h3 => h (i + 1) (j + 1) (by omega) B₁ B₃ h1 h3

private theorem pipePairsAdjacent_dropSecond_reorg {B₁ B₂ : GRegionAbs} {xs : List GRegionAbs}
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

theorem pipePairsAdjacent_filter (p : GRegionAbs → Bool) :
    ∀ {xs : List GRegionAbs}, PipePairsAdjacent xs → PipePairsAdjacent (xs.filter p)
  | [], _ => fun _ _ _ _ _ h => by cases h
  | [B], _ => by
    intro i j hij B₁ B₃ h1 h3
    cases hpb : p B <;> simp only [List.filter_cons, hpb, ↓reduceIte, List.filter_nil] at h1 h3
    · cases h1
    · cases j with | zero => omega | succ j' => cases h3
  | B₁ :: B₂ :: rest, h => by
    have h2 : PipePairsAdjacent (B₂ :: rest) := pipePairsAdjacent_tail_reorg h
    have h13 : PipePairsAdjacent (B₁ :: rest) := pipePairsAdjacent_dropSecond_reorg h
    cases hp1 : p B₁ with
    | false =>
      simpa [List.filter_cons, hp1] using pipePairsAdjacent_filter p h2
    | true =>
      cases hp2 : p B₂ with
      | false =>
        have hrec := pipePairsAdjacent_filter p h13
        simpa [List.filter_cons, hp1, hp2] using hrec
      | true =>
        simp only [List.filter_cons, hp1, hp2, ↓reduceIte]
        have htail : PipePairsAdjacent (B₂ :: rest.filter p) := by
          simpa [List.filter_cons, hp2] using pipePairsAdjacent_filter p h2
        intro i j hij X Y hX hY
        cases i with
        | zero =>
          dsimp only [List.getElem?_cons_zero] at hX
          injection hX with hXeq
          subst hXeq
          cases j with
          | zero => omega
          | succ j' =>
            cases j' with
            | zero => omega
            | succ j'' =>
              dsimp only [List.getElem?_cons_succ] at hY
              have hYmem : Y ∈ rest.filter p := List.mem_of_getElem? hY
              rw [List.mem_filter] at hYmem
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hYmem.1
              exact h 0 (k + 2) (by omega) B₁ rest[k] rfl (List.getElem?_eq_getElem hk)
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            dsimp only [List.getElem?_cons_succ] at hX hY
            exact htail i' j' (by omega) X Y hX hY

theorem pipePairsAdjacent_map_of_shape (f : GRegionAbs → GRegionAbs)
    (hshape : ∀ B₁ B₂, isFanoutPipeMainPair (f B₁) (f B₂) = isFanoutPipeMainPair B₁ B₂)
    {xs : List GRegionAbs} (h : PipePairsAdjacent xs) : PipePairsAdjacent (xs.map f) := by
  intro i j hij B₁ B₃ h1 h3
  rw [List.getElem?_map, Option.map_eq_some_iff] at h1 h3
  rcases h1 with ⟨A₁, hA₁, rfl⟩
  rcases h3 with ⟨A₃, hA₃, rfl⟩
  rw [hshape]
  exact h i j hij A₁ A₃ hA₁ hA₃

theorem pipePairsAdjacent_setIdent {Ω : GState} (h : PipePairsAdjacent Ω.abs)
    (id : LLBCSharp.Ident) (v : GVal) : PipePairsAdjacent (Ω.setIdent id v).abs := h

theorem pipePairsAdjacent_removeAbs {Ω : GState} (h : PipePairsAdjacent Ω.abs)
    (aid : LLBCSharp.AbsId) : PipePairsAdjacent (Ω.removeAbs aid).abs :=
  pipePairsAdjacent_filter _ h

theorem pipePairsAdjacent_resolvePendingLoanProjs {Ω : GState} (h : PipePairsAdjacent Ω.abs)
    (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) :
    PipePairsAdjacent (Ω.resolvePendingLoanProjs ℓ σ_new).abs := by
  dsimp only [GState.resolvePendingLoanProjs]
  refine pipePairsAdjacent_map_of_shape _ ?_ h
  intro _ _; rfl

theorem pipePairsAdjacent_updateAbsProjs {Ω : GState} (h : PipePairsAdjacent Ω.abs)
    (aid : LLBCSharp.AbsId) (projs' : List GAbsProj) :
    PipePairsAdjacent (Ω.updateAbsProjs aid projs').abs := by
  dsimp only [GState.updateAbsProjs]
  exact pipePairsAdjacent_map_of_shape _ (fun B₁ B₂ => by
    dsimp only [isFanoutPipeMainPair]; split <;> split <;> rfl) h

theorem pipePairsAdjacent_removeWaitsOnAll {Ω : GState} (h : PipePairsAdjacent Ω.abs)
    (aid : LLBCSharp.AbsId) : PipePairsAdjacent (Ω.removeWaitsOnAll aid).abs := by
  dsimp only [GState.removeWaitsOnAll]
  refine pipePairsAdjacent_map_of_shape _ ?_ h
  intro _ _; rfl

theorem pipePairsAdjacent_updateHole? {Ω Ω' : GState} (h : PipePairsAdjacent Ω.abs)
    {h₀ : GHole} {w : GVal} (hupd : Ω.updateHole? h₀ w = some Ω') :
    PipePairsAdjacent Ω'.abs := by
  cases h₀ with
  | inVar id h' =>
    dsimp only [GState.updateHole?] at hupd
    cases hlook : Ω.lookupIdent? id with
    | none => rw [hlook] at hupd; cases hupd
    | some v =>
      rw [hlook] at hupd
      dsimp only [Option.bind_some] at hupd
      cases hval : GHole.updateVal? v h' w with
      | none => rw [hval] at hupd; cases hupd
      | some v' =>
        rw [hval] at hupd
        simp only [Option.map_some, Option.some.injEq] at hupd
        subst hupd; exact h
  | inAbs aid idx h' =>
    dsimp only [GState.updateHole?] at hupd
    cases hA : Ω.lookupAbs? aid with
    | none => rw [hA] at hupd; cases hupd
    | some A =>
      rw [hA] at hupd
      dsimp only [Option.bind_some] at hupd
      split at hupd
      · cases hidx : A.vals[idx]? with
        | none => rw [hidx] at hupd; cases hupd
        | some v =>
          rw [hidx] at hupd
          dsimp only [Option.bind_some] at hupd
          cases hval : GHole.updateVal? v h' w with
          | none => rw [hval] at hupd; cases hupd
          | some v' =>
            rw [hval] at hupd
            simp only [Option.map_some, Option.some.injEq] at hupd
            subst hupd
            exact pipePairsAdjacent_map_of_shape _ (fun B₁ B₂ => by
              dsimp only [isFanoutPipeMainPair]; split <;> split <;> rfl) h
      · cases hupd
  | _ => cases hupd

theorem pipePairsAdjacent_releaseAbsValsGen {tps : List TyParamDecl}
    {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)}
    (h : PipePairsAdjacent Ω.abs) (hrel : ReleaseAbsValsGen tps Ω vs Ω' rels) :
    PipePairsAdjacent Ω'.abs := by
  induction hrel with
  | nil _ => exact h
  | plain _ _ ih => exact ih h
  | sharedBorrow _ _ ih => exact ih h
  | mutBorrow _ _ _ _ _ _ _ _ ih => exact ih h
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    exact ih (pipePairsAdjacent_resolvePendingLoanProjs h _ _)

theorem pipePairsAdjacent_releaseAbsProjsGen {tps : List TyParamDecl}
    {Ω Ω' : GState} {ps : List GAbsProj}
    (h : PipePairsAdjacent Ω.abs) (hrel : ReleaseAbsProjsGen tps Ω ps Ω') :
    PipePairsAdjacent Ω'.abs := by
  induction hrel with
  | nil _ => exact h
  | projBorrows _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih (pipePairsAdjacent_updateAbsProjs h _ _)

theorem pipePairsAdjacent_updateAbsVals {Ω : GState} (h : PipePairsAdjacent Ω.abs)
    (aid : LLBCSharp.AbsId) (vals' : List GVal) :
    PipePairsAdjacent (Ω.updateAbsVals aid vals').abs :=
  pipePairsAdjacent_map_of_shape _ (fun B₁ B₂ => by
    dsimp only [isFanoutPipeMainPair]; split <;> split <;> rfl) h

theorem pipePairsAdjacent_updateGAbsListMulti (tps : List TyParamDecl)
    {Ω : GState} (h : PipePairsAdjacent Ω.abs)
    (targets : List GSplitPendingTarget) (v_gb : GVal) (τ_in : GTy) :
    PipePairsAdjacent (updateGAbsListMulti tps Ω targets v_gb τ_in).abs :=
  pipePairsAdjacent_map_of_shape _ (fun B₁ B₂ => by
    dsimp only [isFanoutPipeMainPair]; split <;> split <;> rfl) h

theorem uniqueAbsAt_setIdent {Ω : GState} {aid : LLBCSharp.AbsId} (h : Ω.UniqueAbsAt aid)
    (id : LLBCSharp.Ident) (v : GVal) : (Ω.setIdent id v).UniqueAbsAt aid := h

theorem uniqueAbsAt_removeAbs {Ω : GState} {aid aid' : LLBCSharp.AbsId} (h : Ω.UniqueAbsAt aid) :
    (Ω.removeAbs aid').UniqueAbsAt aid := by
  dsimp only [GState.UniqueAbsAt, GState.removeAbs] at h ⊢
  rw [List.filter_filter]
  have hsub : (Ω.abs.filter fun A => (A.absId == aid) && (A.absId != aid')).Sublist
      (Ω.abs.filter fun A => A.absId == aid) := by
    generalize Ω.abs = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      by_cases h1 : (x.absId == aid) = true
      · by_cases h2 : (x.absId != aid') = true
        · simp only [h1, h2, Bool.and_self, ↓reduceIte]; exact List.Sublist.cons_cons x ih
        · simp only [h1, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact List.Sublist.cons x ih
      · simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ih
  exact Nat.le_trans hsub.length_le h

theorem filter_map_absId_length {f : GRegionAbs → GRegionAbs}
    (hf : ∀ B, (f B).absId = B.absId) (xs : List GRegionAbs) (aid : LLBCSharp.AbsId) :
    ((xs.map f).filter fun A => A.absId == aid).length =
      (xs.filter fun A => A.absId == aid).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, hf]
    cases hx : x.absId == aid <;> simp [ih]

theorem uniqueAbsAt_map_of_absId {f : GRegionAbs → GRegionAbs}
    (hf : ∀ B, (f B).absId = B.absId) {xs : List GRegionAbs} {aid : LLBCSharp.AbsId}
    (h : (xs.filter fun A => A.absId == aid).length ≤ 1) :
    ((xs.map f).filter fun A => A.absId == aid).length ≤ 1 := by
  rw [filter_map_absId_length hf]
  exact h

theorem uniqueAbsAt_resolvePendingLoanProjs {Ω : GState} {aid : LLBCSharp.AbsId}
    (h : Ω.UniqueAbsAt aid) (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) :
    (Ω.resolvePendingLoanProjs ℓ σ_new).UniqueAbsAt aid := by
  dsimp only [GState.UniqueAbsAt, GState.resolvePendingLoanProjs]
  exact uniqueAbsAt_map_of_absId
    (f := fun B => { B with projs := B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) })
    (fun _ => rfl) h

theorem uniqueAbsAt_updateAbsVals {Ω : GState} {aid aid' : LLBCSharp.AbsId}
    (h : Ω.UniqueAbsAt aid) (vals' : List GVal) :
    (Ω.updateAbsVals aid' vals').UniqueAbsAt aid := by
  dsimp only [GState.UniqueAbsAt, GState.updateAbsVals]
  exact uniqueAbsAt_map_of_absId (fun B => by split <;> rfl) h

theorem uniqueAbsAt_updateAbsProjs {Ω : GState} {aid aid' : LLBCSharp.AbsId}
    (h : Ω.UniqueAbsAt aid) (projs' : List GAbsProj) :
    (Ω.updateAbsProjs aid' projs').UniqueAbsAt aid := by
  dsimp only [GState.UniqueAbsAt, GState.updateAbsProjs]
  exact uniqueAbsAt_map_of_absId (fun B => by split <;> rfl) h

theorem uniqueAbsAt_removeWaitsOnAll {Ω : GState} {aid aid' : LLBCSharp.AbsId}
    (h : Ω.UniqueAbsAt aid) :
    (Ω.removeWaitsOnAll aid').UniqueAbsAt aid := by
  dsimp only [GState.UniqueAbsAt, GState.removeWaitsOnAll]
  exact uniqueAbsAt_map_of_absId
    (f := fun B => { B with waitsOn := B.waitsOn.filter (· != aid') })
    (fun _ => rfl) h

theorem uniqueAbsAt_updateHole? {Ω Ω' : GState} {aid : LLBCSharp.AbsId}
    (h : Ω.UniqueAbsAt aid) {h₀ : GHole} {w : GVal} (hupd : Ω.updateHole? h₀ w = some Ω') :
    Ω'.UniqueAbsAt aid := by
  cases h₀ with
  | inVar id h' =>
    dsimp only [GState.updateHole?] at hupd
    cases hlook : Ω.lookupIdent? id with
    | none => rw [hlook] at hupd; cases hupd
    | some v =>
      rw [hlook] at hupd
      dsimp only [Option.bind_some] at hupd
      cases hval : GHole.updateVal? v h' w with
      | none => rw [hval] at hupd; cases hupd
      | some v' =>
        rw [hval] at hupd
        simp only [Option.map_some, Option.some.injEq] at hupd
        subst hupd; exact h
  | inAbs aid' idx h' =>
    dsimp only [GState.updateHole?] at hupd
    cases hA : Ω.lookupAbs? aid' with
    | none => rw [hA] at hupd; cases hupd
    | some A =>
      rw [hA] at hupd
      dsimp only [Option.bind_some] at hupd
      split at hupd
      · cases hidx : A.vals[idx]? with
        | none => rw [hidx] at hupd; cases hupd
        | some v =>
          rw [hidx] at hupd
          dsimp only [Option.bind_some] at hupd
          cases hval : GHole.updateVal? v h' w with
          | none => rw [hval] at hupd; cases hupd
          | some v' =>
            rw [hval] at hupd
            simp only [Option.map_some, Option.some.injEq] at hupd
            subst hupd
            dsimp only [GState.UniqueAbsAt, GState.updateAbsVals]
            exact uniqueAbsAt_map_of_absId (fun B => by split <;> rfl) h
      · cases hupd
  | _ => cases hupd

theorem uniqueAbsAt_releaseAbsValsGen {tps : List TyParamDecl}
    {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)}
    {aid : LLBCSharp.AbsId} (h : Ω.UniqueAbsAt aid)
    (hrel : ReleaseAbsValsGen tps Ω vs Ω' rels) :
    Ω'.UniqueAbsAt aid := by
  induction hrel with
  | nil _ => exact h
  | plain _ _ ih => exact ih h
  | sharedBorrow _ _ ih => exact ih h
  | mutBorrow _ _ _ _ _ _ _ _ ih => exact ih h
  | mutBorrowPending _ _ _ _ _ _ _ ih => exact ih (uniqueAbsAt_resolvePendingLoanProjs h _ _)

theorem uniqueAbsAt_releaseAbsProjsGen {tps : List TyParamDecl}
    {Ω Ω' : GState} {ps : List GAbsProj} {aid : LLBCSharp.AbsId}
    (h : Ω.UniqueAbsAt aid) (hrel : ReleaseAbsProjsGen tps Ω ps Ω') :
    Ω'.UniqueAbsAt aid := by
  induction hrel with
  | nil _ => exact h
  | projBorrows _ _ _ _ _ _ _ _ _ _ ih => exact ih (uniqueAbsAt_updateAbsProjs h _)

theorem uniqueAbsAt_updateGAbsListMulti (tps : List TyParamDecl)
    {Ω : GState} {aid : LLBCSharp.AbsId} (h : Ω.UniqueAbsAt aid)
    (targets : List GSplitPendingTarget) (v_gb : GVal) (τ_in : GTy) :
    (updateGAbsListMulti tps Ω targets v_gb τ_in).UniqueAbsAt aid :=
  uniqueAbsAt_map_of_absId (fun B => by dsimp only; split <;> rfl) h

private theorem interleavePairs_map_reorg {α β : Type} (g : α → β) :
    ∀ xs ys : List α, (interleavePairs xs ys).map g = interleavePairs (xs.map g) (ys.map g)
  | [], ys => by simp [interleavePairs]
  | x :: xs, [] => by simp [interleavePairs]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, interleavePairs, interleavePairs_map_reorg g xs ys]

private theorem substGAbsListFanoutAux_map_reorg (expandRefMut : Bool)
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
    · rw [List.map_append, interleavePairs_map_reorg,
        hsub B₁ List.mem_cons_self, hsub B₂ (List.mem_cons_of_mem _ List.mem_cons_self),
        substGAbsListFanoutAux_map_reorg expandRefMut loanOf tps θ metaList f g rest
          (fun C hC => hsub C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)))
          (fun C₁ hC₁ C₂ hC₂ => hpair C₁ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₁))
            C₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₂)))]
    · rw [List.map_append, hsub B₁ List.mem_cons_self]
      exact congrArg (_ ++ ·)
        (substGAbsListFanoutAux_map_reorg expandRefMut loanOf tps θ metaList f g (B₂ :: rest)
          (fun C hC => hsub C (List.mem_cons_of_mem _ hC))
          (fun C₁ hC₁ C₂ hC₂ => hpair C₁ (List.mem_cons_of_mem _ hC₁) C₂ (List.mem_cons_of_mem _ hC₂)))
termination_by xs => xs.length

private theorem mkFanoutMeta_map_self_reorg (tps : List TyParamDecl) (θ : TySubst)
    (f : GRegionAbs → GRegionAbs)
    (hf : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ) :
    ∀ xs : List GRegionAbs, mkFanoutMeta tps θ (xs.map f) = mkFanoutMeta tps θ xs
  | [] => rfl
  | B :: Bs => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf B
    simp only [mkFanoutMeta, List.map_cons, List.filterMap_cons, h1, h2, h3, h4, h5]
    split
    · exact mkFanoutMeta_map_self_reorg tps θ f hf Bs
    · exact congrArg (_ :: ·) (mkFanoutMeta_map_self_reorg tps θ f hf Bs)

theorem list_map_eq_self_reorg {α : Type} {f : α → α} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x List.mem_cons_self,
      list_map_eq_self_reorg (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem mem_mkFanoutMeta_find? {tps : List TyParamDecl} {θ : TySubst}
    {xs : List GRegionAbs} {tid : LLBCSharp.AbsId} {dstF : Bool} {dstR : List LLBC.RegionVar} {cnt : Nat}
    (hfind : (mkFanoutMeta tps θ xs).find? (fun e => e.1 == tid) = some (tid, dstF, dstR, cnt)) :
    ∃ B ∈ xs, B.absId = tid ∧ B.isErased tps θ = false ∧
      B.isFannedOut = dstF ∧ B.regions = dstR ∧ B.fanoutCount tps θ = cnt := by
  have hmem := List.mem_of_find?_eq_some hfind
  dsimp only [mkFanoutMeta] at hmem
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨B, hB, hopt⟩
  by_cases her : B.isErased tps θ
  · simp [her] at hopt
  · have herf : B.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hopt
    rcases hopt with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨B, hB, rfl, herf, rfl, rfl, rfl⟩

private theorem mkFanoutMeta_find?_none_of_fresh {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {aid : LLBCSharp.AbsId} (hfresh : Ω.FreshAbsId aid) :
    (mkFanoutMeta tps θ Ω.abs).find? (fun e => e.1 == aid) = none := by
  rw [List.find?_eq_none]
  rintro ⟨tid, dstF, dstR, cnt⟩ hmem
  dsimp only [mkFanoutMeta] at hmem
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨B, hB, hopt⟩
  split at hopt
  · cases hopt
  · simp only [Option.some.injEq, Prod.mk.injEq] at hopt
    rcases hopt with ⟨rfl, _⟩
    simp only [GState.FreshAbsId, GState.hasAbsId, List.any_eq_false] at hfresh
    have hfalse := hfresh B hB
    simpa using hfalse

theorem substGStateFanoutWith_removeWaitsOnAll_of_fresh (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} (hfresh : Ω.FreshAbsId aid) :
    substGStateFanoutWith expandRefMut loanOf tps θ (Ω.removeWaitsOnAll aid) =
      substGStateFanoutWith expandRefMut loanOf tps θ Ω := by
  let f : GRegionAbs → GRegionAbs := fun B => { B with waitsOn := B.waitsOn.filter (· != aid) }
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hnone := mkFanoutMeta_find?_none_of_fresh (tps := tps) (θ := θ) hfresh
  have hmapTargets : ∀ srcF srcR idx (ws : List LLBCSharp.AbsId),
      (ws.filter (· != aid)).flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) srcF srcR idx) =
        ws.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) srcF srcR idx) := by
    intro srcF srcR idx ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.filter_cons, List.flatMap_cons]
      by_cases hw : w == aid
      · have hweq : w = aid := beq_iff_eq.mp hw
        subst hweq
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hzero : mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) srcF srcR idx w = [] := by
          dsimp only [mapFanoutTargetIds]
          rw [hnone]
        rw [hzero, List.nil_append, ih]
      · have hne : w ≠ aid := fun heq => hw (beq_iff_eq.mpr heq)
        simp only [bne_iff_ne.mpr hne, ↓reduceIte, List.flatMap_cons]
        exact congrArg (_ ++ ·) ih
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateFanoutWith, substGAbsListFanout, GState.removeWaitsOnAll]
    rw [mkFanoutMeta_map_self_reorg tps θ f hmeta Ω.abs]
    rw [← List.map_id (substGAbsListFanoutAux expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) Ω.abs)]
    apply substGAbsListFanoutAux_map_reorg expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) f id Ω.abs
    · intro B _
      simp only [List.map_id, substGRegionAbsFanout?]
      have he1 : (f B).isErased tps θ = B.isErased tps θ := rfl
      have he2 : (f B).isFannedOut = B.isFannedOut := rfl
      have he3 : (f B).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
      rw [he1, he2, he3]
      split
      · rfl
      · split
        · apply List.map_congr_left
          intro ⟨c, idx⟩ _
          dsimp only [substGRegionAbsOne, f]
          congr 1
          exact hmapTargets B.isFannedOut B.regions idx B.waitsOn
        · simp only [substGRegionAbsOne, f, List.singleton_inj]
          congr 1
          exact hmapTargets B.isFannedOut B.regions 0 B.waitsOn
    · intro _ _ _ _; rfl

theorem foldl_removeWaitsOnAll_eq (S : LLBCSharp.State) (cids : List LLBCSharp.AbsId) :
    cids.foldl LLBCSharp.State.removeWaitsOnAll S =
      { S with abs := S.abs.map fun C => { C with waitsOn := C.waitsOn.filter (fun w => !cids.contains w) } } := by
  induction cids generalizing S with
  | nil =>
    rcases S with ⟨env, abs⟩
    dsimp only [List.foldl_nil]
    congr 1
    exact (list_map_eq_self_reorg fun C _ => by rcases C; simp).symm
  | cons cid rest ih =>
    rw [List.foldl_cons, ih]
    rcases S with ⟨env, abs⟩
    dsimp only [LLBCSharp.State.removeWaitsOnAll]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro C _
    dsimp only [Function.comp_def, LLBCSharp.RegionAbs.removeWaitsOn]
    congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro w _
    simp only [List.contains_cons]
    cases hrc : rest.contains w <;> cases hwc : (w == cid) <;> simp_all

private theorem mem_mapFanoutTargetIds_reorg (metaList : List FanoutMeta)
    (srcF : Bool) (srcR : List LLBC.RegionVar) (idx : Nat) (w x : LLBCSharp.AbsId)
    (hx : x ∈ mapFanoutTargetIds metaList srcF srcR idx w) :
    ∃ dstF dstR cnt j,
      metaList.find? (fun e => e.1 == w) = some (w, dstF, dstR, cnt) ∧
      j < cnt ∧ x = fanoutAbsId w j := by
  dsimp only [mapFanoutTargetIds] at hx
  cases hfind : metaList.find? (fun e => e.1 == w) with
  | none => rw [hfind] at hx; cases hx
  | some e =>
    rcases e with ⟨tid, dstF, dstR, cnt⟩
    have htid : tid = w :=
      beq_iff_eq.mp (List.find?_some (p := fun e : FanoutMeta => e.1 == w) hfind)
    subst htid
    rw [hfind] at hx
    dsimp only at hx
    cases hdst : dstF with
    | true =>
      simp only [hdst, ↓reduceIte] at hx
      by_cases hsame : srcF && srcR == dstR
      · simp only [hsame, ↓reduceIte] at hx
        by_cases hlt : idx < cnt
        · simp only [hlt, ↓reduceIte, List.mem_singleton] at hx
          exact ⟨true, dstR, cnt, idx, rfl, hlt, hx⟩
        · simp [hlt] at hx
      · simp only [hsame, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨j, hj, rfl⟩
        exact ⟨true, dstR, cnt, j, rfl, hj, rfl⟩
    | false =>
      simp only [hdst, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases hpos : 0 < cnt
      · simp only [hpos, ↓reduceIte, List.mem_singleton] at hx
        exact ⟨false, dstR, cnt, 0, rfl, hpos, hx⟩
      · simp [hpos] at hx

theorem substGStateFanoutWith_removeWaitsOnAll_of_abs (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    substGStateFanoutWith expandRefMut loanOf tps θ (Ω.removeWaitsOnAll aid) =
      (A.fanoutIds tps θ).foldl LLBCSharp.State.removeWaitsOnAll
        (substGStateFanoutWith expandRefMut loanOf tps θ Ω) := by
  have hAid : A.absId = aid :=
    beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
  let cids := A.fanoutIds tps θ
  let f : GRegionAbs → GRegionAbs := fun B => { B with waitsOn := B.waitsOn.filter (· != aid) }
  let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun C =>
    { C with waitsOn := C.waitsOn.filter (fun w => !cids.contains w) }
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hwaits_eq : ∀ srcF srcR idx (ws : List LLBCSharp.AbsId),
      (ws.filter (· != aid)).flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) srcF srcR idx) =
        (ws.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) srcF srcR idx)).filter
          (fun w => !cids.contains w) := by
    intro srcF srcR idx ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.filter_cons, List.flatMap_cons, List.filter_append]
      by_cases hw : w == aid
      · have hweq : w = aid := beq_iff_eq.mp hw
        subst hweq
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hdrop : (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) srcF srcR idx w).filter
            (fun x => !cids.contains x) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          obtain ⟨dstF, dstR, cnt, j, hfind, hj, rfl⟩ :=
            mem_mapFanoutTargetIds_reorg _ _ _ _ _ _ hx
          obtain ⟨B, hB, hBid, hBner, _, _, hBcnt⟩ := mem_mkFanoutMeta_find? hfind
          have hBA : B = A := uniqueAbsAt_all_eq_reorg hA huniq B hB hBid
          subst hBA
          have hmem : fanoutAbsId w j ∈ cids := by
            dsimp only [cids, GRegionAbs.fanoutIds]
            rw [List.mem_map]
            refine ⟨j, List.mem_range.mpr ?_, ?_⟩
            · rw [hBcnt]; exact hj
            · rw [hAid]
          simp [hmem]
        rw [hdrop, List.nil_append, ih]
      · have hne : w ≠ aid := fun heq => hw (beq_iff_eq.mpr heq)
        simp only [bne_iff_ne.mpr hne, ↓reduceIte, List.flatMap_cons]
        have hkeep : (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) srcF srcR idx w).filter
            (fun x => !cids.contains x) =
            mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) srcF srcR idx w := by
          rw [List.filter_eq_self]
          intro x hx
          obtain ⟨_, _, _, j, _, _, rfl⟩ := mem_mapFanoutTargetIds_reorg _ _ _ _ _ _ hx
          simp only [Bool.not_eq_true', Bool.eq_false_iff]
          intro hmem
          rw [List.contains_iff_mem] at hmem
          dsimp only [cids, GRegionAbs.fanoutIds] at hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨j', _, hEq⟩
          exact hne (hAid ▸ (fanoutAbsId_inj hEq).1).symm
        rw [hkeep, ih]
  rw [foldl_removeWaitsOnAll_eq]
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateFanoutWith, substGAbsListFanout, GState.removeWaitsOnAll]
    rw [mkFanoutMeta_map_self_reorg tps θ f hmeta Ω.abs]
    apply substGAbsListFanoutAux_map_reorg expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
    · intro B _
      dsimp only [substGRegionAbsFanout?]
      have he1 : (f B).isErased tps θ = B.isErased tps θ := rfl
      have he2 : (f B).isFannedOut = B.isFannedOut := rfl
      have he3 : (f B).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
      rw [he1, he2, he3]
      split
      · rfl
      · split
        · simp only [List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro ⟨c, idx⟩ _
          dsimp only [substGRegionAbsOne, f, g]
          congr 1
          exact hwaits_eq B.isFannedOut B.regions idx B.waitsOn
        · simp only [substGRegionAbsOne, f, g, List.map_cons, List.map_nil, List.cons.injEq, and_true]
          congr 1
          exact hwaits_eq B.isFannedOut B.regions 0 B.waitsOn
    · intro _ _ _ _; rfl

theorem substGStateFanoutWith_removeAbs_removeWaitsOnAll (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ aid → aid ∉ C.edgeOutIds)
    (hadj : PipePairsAdjacent Ω.abs) :
    substGStateFanoutWith expandRefMut loanOf tps θ (Ω.removeAbs aid) =
      (A.fanoutIds tps θ).foldl LLBCSharp.State.removeAbs
        ((A.fanoutIds tps θ).foldl LLBCSharp.State.removeWaitsOnAll
          (substGStateFanoutWith expandRefMut loanOf tps θ Ω)) := by
  have hfresh : (Ω.removeAbs aid).FreshAbsId aid := by
    simp only [GState.FreshAbsId, GState.hasAbsId, GState.removeAbs, List.any_eq_false,
      List.mem_filter, bne_iff_ne, beq_iff_eq]
    intro C hC heq; exact hC.2 heq
  have hcomm : ((Ω.removeWaitsOnAll aid).removeAbs aid) = (Ω.removeAbs aid).removeWaitsOnAll aid := by
    rcases Ω with ⟨env, abs, nl, ns, na⟩
    dsimp only [GState.removeWaitsOnAll, GState.removeAbs]
    congr 1
    clear hA huniq hnoEdgeOut hadj hfresh
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.filter_cons]
      have hid : ({ B with waitsOn := B.waitsOn.filter (· != aid) } : GRegionAbs).absId = B.absId := rfl
      rw [hid]
      cases hB : B.absId != aid
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte, List.map_cons]; exact congrArg (_ :: ·) ih
  have hA' : (Ω.removeWaitsOnAll aid).lookupAbs? aid = some { A with waitsOn := A.waitsOn.filter (· != aid) } := by
    dsimp only [GState.lookupAbs?, GState.removeWaitsOnAll] at hA ⊢
    clear hadj hnoEdgeOut hfresh hcomm
    generalize hxs : Ω.abs = xs at hA
    clear hxs
    induction xs with
    | nil => cases hA
    | cons B Bs ih =>
      simp only [List.map_cons, List.find?_cons]
      rw [List.find?_cons] at hA
      have hid : ({ B with waitsOn := B.waitsOn.filter (· != aid) } : GRegionAbs).absId = B.absId := rfl
      rw [hid]
      cases hB : B.absId == aid
      · simp only [hB] at hA ⊢; exact ih hA
      · simp only [hB, Option.some.injEq] at hA ⊢
        subst hA; rfl
  have hfanIds : ({ A with waitsOn := A.waitsOn.filter (· != aid) } : GRegionAbs).fanoutIds tps θ =
      A.fanoutIds tps θ := rfl
  have h1 := substGStateFanoutWith_removeAbs_of_not_erased expandRefMut loanOf tps θ hA'
    (uniqueAbsAt_removeWaitsOnAll huniq)
    (fun C hC hCne => by
      rw [GState.removeWaitsOnAll, List.mem_map] at hC
      rcases hC with ⟨C₀, hC₀, rfl⟩
      exact hnoEdgeOut C₀ hC₀ hCne)
    (fun C hC _ => by
      rw [GState.removeWaitsOnAll, List.mem_map] at hC
      rcases hC with ⟨C₀, _, rfl⟩
      simp [List.mem_filter])
    (pipePairsAdjacent_removeWaitsOnAll hadj aid)
  rw [hcomm, substGStateFanoutWith_removeWaitsOnAll_of_fresh _ _ _ _ hfresh, hfanIds,
    substGStateFanoutWith_removeWaitsOnAll_of_abs _ _ _ _ hA huniq] at h1
  exact h1

/-! ## Section 3: Computable Continuation Lowering & Shared-Borrow Translation -/

private def translateValCoreITreeFanout {E : Effect}
    (chase : LLBC.Loan → Option (LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal)) :
    LLBCSharp.Val → Option (LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal)
  | .lit l => some (fun _ => .ret (.lit (LLBCSharp.evalLitData l)))
  | .rawPtr bi off _ => some (fun _ => .ret (.rawPtr bi off))
  | .sym σ _ | .symB σ _ =>
    some (fun ρ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub)
  | .pair v₀ v₁ =>
    match translateValCoreITreeFanout chase v₀, translateValCoreITreeFanout chase v₁ with
    | some f₀, some f₁ =>
      some (fun ρ => (f₀ ρ).bind fun dv₀ => (f₁ ρ).bind fun dv₁ => .ret (dv₀.pair dv₁))
    | _, _ => none
  | .left v _ =>
    (translateValCoreITreeFanout chase v).map (fun f ρ => (f ρ).bind fun dv => .ret dv.inl)
  | .right v _ =>
    (translateValCoreITreeFanout chase v).map (fun f ρ => (f ρ).bind fun dv => .ret dv.inr)
  | .borrowMut _ v => translateValCoreITreeFanout chase v
  | .loanShr _ v => translateValCoreITreeFanout chase v
  | .borrowShr ℓ _ => chase ℓ
  | .borrowRes ℓ _ => chase ℓ
  | .bot τ | .loanMut _ τ | .ignored τ => some (fun _ => .ret (LLBCSharp.defaultDataVal τ))

private def translateValAuxITreeFanout {E : Effect} (Ω : LLBCSharp.State) :
    Nat → LLBCSharp.Val → Option (LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal)
  | 0, v => translateValCoreITreeFanout (fun _ => none) v
  | n + 1, v =>
    translateValCoreITreeFanout
      (fun ℓ => (Ω.findSharedLoanVal? ℓ).bind (translateValAuxITreeFanout Ω n)) v

private def translateValITreeFanout? {E : Effect} (Ω : LLBCSharp.State) (v : LLBCSharp.Val) :
    Option (LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal) :=
  translateValAuxITreeFanout Ω (Ω.allLoansShrI.length + 1) v

private theorem translateValITree_of_translateValCoreFanout {E : Effect} {Ω : LLBCSharp.State}
    {chase : LLBC.Loan → Option (LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal)}
    (hchase : ∀ ℓ f τ, chase ℓ = some f → LLBCSharp.TranslateValITree Ω (.borrowShr ℓ τ) f)
    (hchaseRes : ∀ ℓ f τ, chase ℓ = some f → LLBCSharp.TranslateValITree Ω (.borrowRes ℓ τ) f)
    {v : LLBCSharp.Val} {f : LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal}
    (h : translateValCoreITreeFanout chase v = some f) :
    LLBCSharp.TranslateValITree Ω v f := by
  induction v generalizing f with
  | lit l => simp only [translateValCoreITreeFanout, Option.some.injEq] at h; subst h; exact .lit l
  | rawPtr bi off τ =>
    simp only [translateValCoreITreeFanout, Option.some.injEq] at h; subst h; exact .rawPtr bi off τ
  | sym σ τ => simp only [translateValCoreITreeFanout, Option.some.injEq] at h; subst h; exact .sym σ τ
  | symB σ τ => simp only [translateValCoreITreeFanout, Option.some.injEq] at h; subst h; exact .symB σ τ
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [translateValCoreITreeFanout] at h
    split at h <;> try contradiction
    rename_i f₀ f₁ h₀ h₁
    injection h with hEq; subst hEq
    exact .pair (ih₀ h₀) (ih₁ h₁)
  | left v τ ih =>
    simp only [translateValCoreITreeFanout, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', rfl⟩ := h
    exact .left τ (ih hf')
  | right v τ ih =>
    simp only [translateValCoreITreeFanout, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', rfl⟩ := h
    exact .right τ (ih hf')
  | borrowMut ℓ v ih => exact .borrowMut ℓ (ih h)
  | loanShr ℓ v ih => exact .loanShr ℓ (ih h)
  | borrowShr ℓ τ => exact hchase ℓ f τ h
  | borrowRes ℓ τ => exact hchaseRes ℓ f τ h
  | bot τ => simp only [translateValCoreITreeFanout, Option.some.injEq] at h; subst h; exact .bot τ
  | loanMut ℓ τ => simp only [translateValCoreITreeFanout, Option.some.injEq] at h; subst h; exact .loanMut ℓ τ
  | ignored τ => simp only [translateValCoreITreeFanout, Option.some.injEq] at h; subst h; exact .ignored τ

private theorem translateValITree_of_translateValAuxITreeFanout {E : Effect} {Ω : LLBCSharp.State}
    {n : Nat} {v : LLBCSharp.Val} {f : LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal}
    (h : translateValAuxITreeFanout Ω n v = some f) : LLBCSharp.TranslateValITree Ω v f := by
  induction n generalizing v f with
  | zero =>
    exact translateValITree_of_translateValCoreFanout
      (by intro _ _ _ h'; cases h') (by intro _ _ _ h'; cases h') h
  | succ n ih =>
    refine translateValITree_of_translateValCoreFanout ?_ ?_ h
    · intro ℓ f τ hc
      simp only [Option.bind_eq_some_iff] at hc
      obtain ⟨w, hw, hwe⟩ := hc
      exact .borrowShr τ hw (ih hwe)
    · intro ℓ f τ hc
      simp only [Option.bind_eq_some_iff] at hc
      obtain ⟨w, hw, hwe⟩ := hc
      exact .borrowRes τ hw (ih hwe)

/-- Effect-independent boolean check matching `translateValCoreITreeFanout`. -/
def canTranslateValCoreFanout (chase : LLBC.Loan → Bool) : LLBCSharp.Val → Bool
  | .lit _ | .rawPtr _ _ _ | .sym _ _ | .symB _ _ | .bot _ | .loanMut _ _ | .ignored _ => true
  | .pair v₀ v₁ => canTranslateValCoreFanout chase v₀ && canTranslateValCoreFanout chase v₁
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => canTranslateValCoreFanout chase v
  | .borrowShr ℓ _ | .borrowRes ℓ _ => chase ℓ

/-- Effect-independent bounded shared-loan chase check matching `translateValAuxITreeFanout`. -/
def canTranslateValAuxFanout (Ω : LLBCSharp.State) : Nat → LLBCSharp.Val → Bool
  | 0, v => canTranslateValCoreFanout (fun _ => false) v
  | n + 1, v =>
    canTranslateValCoreFanout (fun ℓ =>
      match Ω.findSharedLoanVal? ℓ with
      | some w => canTranslateValAuxFanout Ω n w
      | none => false) v

/-- Effect-independent check that `translateValITreeFanout? Ω v` succeeds. -/
def canTranslateValFanout? (Ω : LLBCSharp.State) (v : LLBCSharp.Val) : Bool :=
  canTranslateValAuxFanout Ω (Ω.allLoansShrI.length + 1) v

private theorem translateValCoreITreeFanout_isSome {E : Effect.{0}}
    {chase : LLBC.Loan → Option (LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBCSharp.DataVal)}
    {bchase : LLBC.Loan → Bool}
    (hc : ∀ ℓ, bchase ℓ = true → (chase ℓ).isSome = true) :
    ∀ (v : LLBCSharp.Val), canTranslateValCoreFanout bchase v = true →
      (translateValCoreITreeFanout chase v).isSome = true := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ =>
    intro _; rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [canTranslateValCoreFanout, Bool.and_eq_true] at h
    have h₀ := ih₀ h.1
    have h₁ := ih₁ h.2
    rw [Option.isSome_iff_exists] at h₀ h₁
    obtain ⟨f₀, hf₀⟩ := h₀
    obtain ⟨f₁, hf₁⟩ := h₁
    simp [translateValCoreITreeFanout, hf₀, hf₁]
  | left v _ ih =>
    intro h
    have hv := ih h
    rw [Option.isSome_iff_exists] at hv
    obtain ⟨f, hf⟩ := hv
    simp [translateValCoreITreeFanout, hf]
  | right v _ ih =>
    intro h
    have hv := ih h
    rw [Option.isSome_iff_exists] at hv
    obtain ⟨f, hf⟩ := hv
    simp [translateValCoreITreeFanout, hf]
  | borrowMut _ v ih => exact ih
  | loanShr _ v ih => exact ih
  | borrowShr ℓ _ => exact hc ℓ
  | borrowRes ℓ _ => exact hc ℓ

theorem translateValITreeFanout?_isSome {E : Effect.{0}} {Ω : LLBCSharp.State}
    {v : LLBCSharp.Val} (h : canTranslateValFanout? Ω v = true) :
    (translateValITreeFanout? (E := E) Ω v).isSome = true := by
  dsimp only [canTranslateValFanout?, translateValITreeFanout?] at h ⊢
  generalize Ω.allLoansShrI.length + 1 = n at h ⊢
  induction n generalizing v with
  | zero =>
    exact translateValCoreITreeFanout_isSome (fun _ hc => by cases hc) v h
  | succ n ih =>
    refine translateValCoreITreeFanout_isSome (fun ℓ hc => ?_) v h
    cases hfind : Ω.findSharedLoanVal? ℓ with
    | none => rw [hfind] at hc; cases hc
    | some w =>
      rw [hfind] at hc
      have hsub := ih hc
      rw [Option.isSome_iff_exists] at hsub
      obtain ⟨f, hf⟩ := hsub
      simp [hf]

/-- Computable continuation transformer for releasing shared borrows in `shrPairs`. -/
def bindShrReleasesITreeFanout? {E : Effect.{0}} {R : Type} (Ω_rem : LLBCSharp.State) :
    List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty) →
      Option (LLBCSharp.ContITree E R → LLBCSharp.ContITree E R)
  | [] => some (fun k => k)
  | (u, ℓ, τ) :: rest =>
    match translateValITreeFanout? Ω_rem (.borrowShr ℓ τ), bindShrReleasesITreeFanout? Ω_rem rest with
    | some f_shr, some K_rest =>
      some (fun k ρ => (f_shr ρ).bind fun dv => K_rest k (ρ.setVar (.anon u) dv))
    | _, _ => none

/-- Effect-independent check that `bindShrReleasesITreeFanout? Ω_rem shrPairs` succeeds. -/
def canBindShrReleasesFanout (Ω_rem : LLBCSharp.State)
    (shrPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty)) : Bool :=
  shrPairs.all fun (_, ℓ, τ) => canTranslateValFanout? Ω_rem (.borrowShr ℓ τ)

theorem bindShrReleasesITreeFanout?_isSome {E : Effect.{0}} {R : Type}
    {Ω_rem : LLBCSharp.State} {shrPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty)}
    (h : canBindShrReleasesFanout Ω_rem shrPairs = true) :
    (bindShrReleasesITreeFanout? (E := E) (R := R) Ω_rem shrPairs).isSome = true := by
  induction shrPairs with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨u, ℓ, τ⟩
    simp only [canBindShrReleasesFanout, List.all_cons, Bool.and_eq_true] at h
    have h₁ := translateValITreeFanout?_isSome (E := E) h.1
    have h₂ := ih h.2
    rw [Option.isSome_iff_exists] at h₁ h₂
    obtain ⟨f, hf⟩ := h₁
    obtain ⟨K, hK⟩ := h₂
    simp [bindShrReleasesITreeFanout?, hf, hK]

theorem bindShrReleasesITree_of_bindShrReleasesITreeFanout? {E : Effect.{0}} {R : Type}
    {Ω_rem : LLBCSharp.State} {shrPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty)}
    {K : LLBCSharp.ContITree E R → LLBCSharp.ContITree E R}
    (h : bindShrReleasesITreeFanout? Ω_rem shrPairs = some K) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.BindShrReleasesITree Ω_rem shrPairs k (K k) := by
  induction shrPairs generalizing K with
  | nil =>
    simp only [bindShrReleasesITreeFanout?, Option.some.injEq] at h; subst h; exact .nil k
  | cons hd rest ih =>
    rcases hd with ⟨u, ℓ, τ⟩
    simp only [bindShrReleasesITreeFanout?] at h
    split at h <;> try contradiction
    rename_i f_shr K_rest hf hrest
    injection h with hEq; subst hEq
    exact .cons (translateValITree_of_translateValAuxITreeFanout hf) (ih hrest)

/-- Computably compute `(pairs, nestedPairs, shrPairs, Ω_mid_c)` for `ReleaseAbsValsGen`
    starting from concrete state `Ω_c`. -/
def lowerReleaseValsAuxFanout {tps : List TyParamDecl} (θ : TySubst) (Ω_c : LLBCSharp.State) :
    ∀ {Ω_g Ω_g' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)},
      ReleaseAbsValsGen tps Ω_g vs Ω_g' rels →
      List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty) ×
      List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.SymId × LLBCSharp.Ty) ×
      List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty) ×
      LLBCSharp.State
  | _, _, _, _, .nil _ => ([], [], [], Ω_c)
  | _, _, _, _, .plain _ hrest => lowerReleaseValsAuxFanout θ Ω_c hrest
  | _, _, _, _, .sharedBorrow (ℓ := ℓ) (τ := τ) (u := u) _ hrest =>
    let τ_c := substGTySym θ τ
    let (ps, nps, sps, Ω_mid) :=
      lowerReleaseValsAuxFanout θ (Ω_c.set (.unnamed u) (.borrowShr ℓ τ_c)) hrest
    (ps, nps, (u, ℓ, τ_c) :: sps, Ω_mid)
  | _, _, _, _, .mutBorrow (ℓ := ℓ) (u := u) (σ := σ) (τ := τ) _ _ _ _ _ _ _ hrest =>
    let τ_c := substGTySym θ τ
    let (ps, nps, sps, Ω_mid) :=
      lowerReleaseValsAuxFanout θ (Ω_c.set (.unnamed u) (.borrowMut ℓ (.sym σ τ_c))) hrest
    ((u, σ, τ_c) :: ps, nps, sps, Ω_mid)
  | _, _, _, _, .mutBorrowPending (ℓ := ℓ) (u := u) (σ_new := σ_new) (τ_in := τ_in)
      _ _ _ _ _ _ hrest =>
    let τ_c := substGTySym θ τ_in
    if τ_c.hasBorrows then
      let Ω_next :=
        (Ω_c.set (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_c))).resolvePendingLoanProjs ℓ σ_new
      let (ps, nps, sps, Ω_mid) := lowerReleaseValsAuxFanout θ Ω_next hrest
      ((u, σ_new, τ_c) :: ps, (u, ℓ, σ_new, τ_c) :: nps, sps, Ω_mid)
    else
      let Ω_next := Ω_c.set (.unnamed u) (.borrowMut ℓ (.sym σ_new τ_c))
      let (ps, nps, sps, Ω_mid) := lowerReleaseValsAuxFanout θ Ω_next hrest
      ((u, σ_new, τ_c) :: ps, nps, sps, Ω_mid)

/-- Computably compute `(links, Ω_p_c)` for the slice of `ReleaseAbsProjsGen` corresponding to
    `cOpt` (`none` for un-fanned abstraction, `some c` for fan-out region `c`). -/
def lowerReleaseProjsAtAux (tps : List TyParamDecl) (θ : TySubst)
    (cOpt : Option LLBC.RegionVar) (Ω_c : LLBCSharp.State) :
    ∀ {Ω_g Ω_g' : GState} {ps : List GAbsProj},
      ReleaseAbsProjsGen tps Ω_g ps Ω_g' → List LLBCSharp.ProjReleaseLink × LLBCSharp.State
  | _, _, _, .nil _ => ([], Ω_c)
  | _, _, _, .projBorrows (σ := σ) (τ := τ) (R := R) (ancId := ancId) (A_anc := A_anc)
      (pre := pre) (suf := suf) _ _ _ _ _ _ _ _ _ hrest =>
    let R_all := (R.flatMap (mapRegionDedup tps θ)).eraseDups
    let τ_c := substGTySym θ τ
    let hit : Bool := match cOpt with
      | none => !R_all.isEmpty
      | some c => R_all.contains c && τ_c.containsRegion c
    if !hit then
      lowerReleaseProjsAtAux tps θ cOpt Ω_c hrest
    else
      let (R_c, ancId_c, pre_c, suf_c) :=
        if A_anc.isFannedOut then
          match cOpt with
          | some c =>
            ([c], fanoutAbsId ancId ((A_anc.fanoutRegions tps θ).idxOf c),
              pre.filterMap (substGAbsProjAt? tps θ c), suf.filterMap (substGAbsProjAt? tps θ c))
          | none =>
            match R_all with
            | [c] =>
              ([c], fanoutAbsId ancId ((A_anc.fanoutRegions tps θ).idxOf c),
                pre.filterMap (substGAbsProjAt? tps θ c), suf.filterMap (substGAbsProjAt? tps θ c))
            | _ =>
              (R_all, fanoutAbsId ancId 0,
                pre.filterMap (substGAbsProjDedup? tps θ), suf.filterMap (substGAbsProjDedup? tps θ))
        else
          let R_use := match cOpt with | some c => [c] | none => R_all
          (R_use, fanoutAbsId ancId 0,
            pre.filterMap (substGAbsProjDedup? tps θ), suf.filterMap (substGAbsProjDedup? tps θ))
      let Ω_c' := Ω_c.updateAbsProjs ancId_c (pre_c ++ suf_c)
      let (links, Ω_p) := lowerReleaseProjsAtAux tps θ cOpt Ω_c' hrest
      match LLBCSharp.giveBackDataTy? R_c τ_c, Ω_c.findAbs? ancId_c with
      | some dty, some Ac_anc =>
        ({ ancId := ancId_c
           inSlotsBefore := Ac_anc.inSlotData
           inSlotsAfter := ({ Ac_anc with projs := pre_c ++ suf_c }).inSlotData
           ancSlot := .symProj σ R_c
           dty := dty
           childSlot := .symProj σ R_c } :: links, Ω_p)
      | _, _ => (links, Ω_p)

/-- Tail loop for `endAbstraction` across fanned-out copies `idx ≥ 1` (each has `vals = [], projs = []`). -/
def lowerEndAbsTailCont {E : Effect.{0}} {R : Type} (aid : LLBCSharp.AbsId)
    (Ω_curr : LLBCSharp.State) :
    List (LLBC.RegionVar × Nat) → LLBCSharp.ContITree E R → LLBCSharp.ContITree E R
  | [], k => k
  | (_, idx) :: rest, k =>
    let cid := fanoutAbsId aid idx
    match Ω_curr.findAbs? cid with
    | none => lowerEndAbsTailCont aid Ω_curr rest k
    | some Ac =>
      let Ω_rem := Ω_curr.removeAbs cid
      LLBCSharp.applyReorgEndAbsNestedITree Ac Ω_rem.abs Ω_rem [] [] []
        (lowerEndAbsTailCont aid Ω_rem rest k)

/-- Tail loop for `endAbstractionNested` across fanned-out copies `idx ≥ 1`
    (each has `vals = []` and releases projections for concrete region `c`). -/
def lowerEndAbsNestedTailCont {E : Effect.{0}} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst) (aid : LLBCSharp.AbsId)
    (Ω_curr : LLBCSharp.State) {Ω_mid Ω_p : GState} {ps : List GAbsProj}
    (hrelProjs : ReleaseAbsProjsGen tps Ω_mid ps Ω_p) :
    List (LLBC.RegionVar × Nat) → LLBCSharp.ContITree E R → LLBCSharp.ContITree E R
  | [], k => k
  | (c, idx) :: rest, k =>
    let cid := fanoutAbsId aid idx
    match Ω_curr.findAbs? cid with
    | none => lowerEndAbsNestedTailCont tps θ aid Ω_curr hrelProjs rest k
    | some Ac =>
      let Ω_rem := Ω_curr.removeAbs cid
      let (links, Ω_p_c) := lowerReleaseProjsAtAux tps θ (some c) Ω_rem hrelProjs
      let Ω_next := Ω_p_c.removeWaitsOnAll cid
      LLBCSharp.applyReorgEndAbsNestedITree Ac Ω_rem.abs Ω_p_c links [] []
        (lowerEndAbsNestedTailCont tps θ aid Ω_next hrelProjs rest k)

/-- Expand generic `targets : List GSplitPendingTarget` under fan-out into concrete
    `LLBCSharp.SplitPendingTarget`s. -/
def expandGSplitTargets (tps : List TyParamDecl) (θ : TySubst) (Ω₂ : GState) (τ_in : GTy)
    (targets : List GSplitPendingTarget) : List LLBCSharp.SplitPendingTarget :=
  let τ_in_c := substGTySym θ τ_in
  targets.flatMap fun t =>
    match Ω₂.lookupAbs? t.pipeId with
    | none => []
    | some A_pipe =>
      if A_pipe.isErased tps θ then []
      else if A_pipe.isFannedOut then
        let tR := t.R_reg.flatMap (mapRegion tps θ)
        (A_pipe.fanoutRegions tps θ).zipIdx.filterMap fun (c, idx) =>
          if tR.contains c && τ_in_c.containsRegion c then
            some { pipeId := fanoutAbsId t.pipeId idx
                   R_reg := [c]
                   pre_p := t.pre_p.filterMap (substGAbsProjAt? tps θ c)
                   suf_p := t.suf_p.filterMap (substGAbsProjAt? tps θ c) }
          else none
      else
        let R_c := (t.R_reg.flatMap (mapRegionDedup tps θ)).eraseDups
        if R_c.isEmpty then []
        else [{ pipeId := fanoutAbsId t.pipeId 0
                R_reg := R_c
                pre_p := t.pre_p.filterMap (substGAbsProjDedup? tps θ)
                suf_p := t.suf_p.filterMap (substGAbsProjDedup? tps θ) }]

/-- Computable `ContITree` transformer lowering `ReorgGen` under fan-out `substGStateFanout`. -/
def lowerReorgGenContFanout {E : Effect.{0}} {R : Type} (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω₀ Ω₁ : GState}, ReorgGen tps Ω₀ Ω₁ →
      (LLBCSharp.ContITree E R → LLBCSharp.ContITree E R)
  | _, _, .refl _ => fun k => k
  | _, _, .trans h₀₁ h₁₂ => fun k =>
    lowerReorgGenContFanout tps θ h₀₁ (lowerReorgGenContFanout tps θ h₁₂ k)
  | Ω, _, .endMutBorrow (h_loan := h_loan) (h_borrow := h_borrow)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    LLBCSharp.applyReorgEndMutITree (substGStateFanout tps θ Ω)
      (substGHoleFanout h_loan) (substGHoleFanout h_borrow)
  | _, _, .endShrBorrow _ _ _ _ _ _ => fun k => k
  | Ω, _, .endSharedLoan (h := h) _ _ _ _ _ _ _ =>
    LLBCSharp.applyReorgEndShrLoanITree (substGStateFanout tps θ Ω) (substGHoleFanout h)
  | _, _, .activateReserved _ _ _ _ _ _ _ _ _ _ _ _ _ => fun k => k
  | Ω, _, .endAbstraction (A := A) _ _ _ _ _ hrel _ _ _ =>
    if A.isErased tps θ then fun k => k
    else
      let Ω₀ := substGStateFanout tps θ Ω
      match Ω₀.findAbs? (fanoutAbsId A.absId 0) with
      | none => fun k => k
      | some Ac₀ =>
        let Ω_rem0 := Ω₀.removeAbs (fanoutAbsId A.absId 0)
        let (pairs, nestedPairs, shrPairs, Ω_mid_c) := lowerReleaseValsAuxFanout θ Ω_rem0 hrel
        let K_shr := (bindShrReleasesITreeFanout? Ω_rem0 shrPairs).getD id
        let tailZip := if A.isFannedOut then (A.fanoutRegions tps θ).zipIdx.drop 1 else []
        fun k =>
          LLBCSharp.applyReorgEndAbsNestedITree Ac₀ Ω_rem0.abs Ω_mid_c [] pairs nestedPairs
            (K_shr (lowerEndAbsTailCont A.absId Ω_mid_c tailZip k))
  | Ω, _, .endAbstractionNested (A := A) _ _ _ _ hrel _ hrelProjs _ _ =>
    if A.isErased tps θ then fun k => k
    else
      let Ω₀ := substGStateFanout tps θ Ω
      match Ω₀.findAbs? (fanoutAbsId A.absId 0) with
      | none => fun k => k
      | some Ac₀ =>
        let Ω_rem0 := Ω₀.removeAbs (fanoutAbsId A.absId 0)
        let (pairs, nestedPairs, shrPairs, Ω_mid0) := lowerReleaseValsAuxFanout θ Ω_rem0 hrel
        let K_shr := (bindShrReleasesITreeFanout? Ω_rem0 shrPairs).getD id
        let cOpt0 := if A.isFannedOut then (A.fanoutRegions tps θ)[0]? else none
        let (links0, Ω_p0) := lowerReleaseProjsAtAux tps θ cOpt0 Ω_mid0 hrelProjs
        let Ω_after0 := Ω_p0.removeWaitsOnAll (fanoutAbsId A.absId 0)
        let tailZip := if A.isFannedOut then (A.fanoutRegions tps θ).zipIdx.drop 1 else []
        fun k =>
          LLBCSharp.applyReorgEndAbsNestedITree Ac₀ Ω_rem0.abs Ω_p0 links0 pairs nestedPairs
            (K_shr (lowerEndAbsNestedTailCont tps θ A.absId Ω_after0 hrelProjs tailZip k))
  | Ω, _, .splitPendingMutBorrow (Ω₂ := Ω₂) (h_loan := h_loan) (h_borrow := h_borrow)
      (ℓ := ℓ) (τ_in := τ_in) (targets := targets)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    let targets_c := expandGSplitTargets tps θ Ω₂ τ_in targets
    if targets_c.isEmpty then fun k => k
    else LLBCSharp.applyReorgSplitPendingMultiITree (substGStateFanout tps θ Ω)
      (substGHoleFanout h_loan) (substGHoleFanout h_borrow) ℓ (substGTySym θ τ_in) targets_c
  | _, _, .dropStaticMut .. => fun k => k
  | _, _, .dropStaticLoanMut .. => fun k => k
  | _, _, .dropStaticLoanShr .. => fun k => k
  | _, _, .freezeStatic .. => fun k => k
  | _, _, .clearStaticAbs .. => fun k => k

/-! ## Section 4: `ReorgGen.validFanout` & Fan-Out ITree Lowering Soundness -/

theorem substGValWith_hasTopBorrowShrRes_fanout (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ v : GVal, (substGValWith expandRefMut loanOf θ v).hasTopBorrowShrRes = v.hasTopBorrowShrResGen
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .loanShr _ _ | .borrowShr _ _
  | .resBorrowMut _ _ | .sym _ _ => rfl
  | .left v _ | .right _ v | .borrowMut _ v => by
    simpa [substGValWith, LLBCSharp.Val.hasTopBorrowShrRes, GVal.hasTopBorrowShrResGen] using
      substGValWith_hasTopBorrowShrRes_fanout expandRefMut loanOf θ v
  | .pair v₀ v₁ => by
    simp [substGValWith, LLBCSharp.Val.hasTopBorrowShrRes, GVal.hasTopBorrowShrResGen,
      substGValWith_hasTopBorrowShrRes_fanout expandRefMut loanOf θ v₀,
      substGValWith_hasTopBorrowShrRes_fanout expandRefMut loanOf θ v₁]
  | .symB _ τ => by
    dsimp only [substGValWith, GVal.hasTopBorrowShrResGen]
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (substGTySym θ τ).hasBorrows <;> rfl
    · simp only [↓reduceIte]
      cases substGTySym θ τ <;> dsimp only <;>
        first | rfl | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl)

/-- Fan-out validity guard for `ReleaseAbsValsGen` (`mutBorrow`/`mutBorrowPending` freshness & coverage). -/
def ReleaseAbsValsGen.validFanout (A_isFannedOut : Bool) (A_projs : List GAbsProj)
    (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)},
      ReleaseAbsValsGen tps Ω vs Ω' rels → Prop
  | _, _, _, _, .nil _ => True
  | _, _, _, _, .plain _ hrest => hrest.validFanout A_isFannedOut A_projs tps θ
  | _, _, _, _, .sharedBorrow _ hrest => hrest.validFanout A_isFannedOut A_projs tps θ
  | _, _, _, _, .mutBorrow (σ := σ) _ _ _ _ _ _ _ hrest =>
    (A_isFannedOut = true → A_projs.any (fun p => p.containsSym σ) = false) ∧
    hrest.validFanout A_isFannedOut A_projs tps θ
  | Ω, _, _, _, .mutBorrowPending (ℓ := ℓ) (τ_in := τ_in) _ _ _ _ _ _ hrest =>
    ((substGTySym θ τ_in).hasBorrows = true →
      ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ∀ τ R, p = .pendingProjLoans ℓ τ R →
        ¬ (R.flatMap (mapRegion tps θ)).isEmpty ∧
        (B.isFannedOut = true → ∀ c ∈ B.fanoutRegions tps θ, c ∈ R.flatMap (mapRegion tps θ))) ∧
    hrest.validFanout A_isFannedOut A_projs tps θ

/-- Fan-out validity guard for `ReleaseAbsProjsGen` under an ending abstraction `A` with
    `(A_isFannedOut, A_fanoutRegs)`. -/
def ReleaseAbsProjsGen.validFanout (A_isFannedOut : Bool) (A_fanoutRegs : List LLBC.RegionVar)
    (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {ps : List GAbsProj},
      ReleaseAbsProjsGen tps Ω ps Ω' → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .projBorrows (τ := τ) (R := R) (A_anc := A_anc) _ _ _ _ _ _ _ _ _ hrest =>
    let R_all := (R.flatMap (mapRegionDedup tps θ)).eraseDups
    R_all.all (fun c => A_fanoutRegs.contains c) = true ∧
    (¬ R_all.isEmpty → A_anc.isErased tps θ = false ∧
      (A_anc.isFannedOut = true → R_all.all (fun c => (A_anc.fanoutRegions tps θ).contains c) = true)) ∧
    (A_isFannedOut = A_anc.isFannedOut ∨ R_all.length ≤ 1) ∧
    (A_isFannedOut = true → A_anc.isFannedOut = true ∨ A_fanoutRegs.length ≤ 1) ∧
    (A_isFannedOut ≠ A_anc.isFannedOut →
      ∀ c ∈ R_all, (substGTySym θ τ).containsRegion c = true) ∧
    hrest.validFanout A_isFannedOut A_fanoutRegs tps θ

/-- `noPureShr`-compatibility guard allowing `updateAbsListMultiKeepNoPureShr` to coincide with
    `LLBCSharp.updateAbsListMulti` under fan-out lowering and `taintFloor`. -/
def ReorgGen.splitPendingTaintOkFanout (taintFloor : Bool) (tps : List TyParamDecl) (θ : TySubst)
    (Ω₂ : GState) (τ_in : GTy) (v_gb : GVal) (targets : List GSplitPendingTarget) : Prop :=
  let targets_c := expandGSplitTargets tps θ Ω₂ τ_in targets
  let Ω₂_c := taintFloorState taintFloor (substGStateFanout tps θ Ω₂)
  let v_gb_c := substGVal θ v_gb
  ∀ A ∈ Ω₂_c.abs, ∀ t, targets_c.find? (fun t => t.pipeId == A.absId) = some t →
    A.noPureShr = true ∨ LLBCSharp.noShrPipeSymB t.R_reg v_gb_c = true

/-- Fan-out validity guard for `ReorgGen.splitPendingMutBorrow` targeting `splitPendingMutBorrowMulti`
    (modulo `noPureShr` tainting, which is guarded by `ReorgGen.splitPendingTaintOkFanout`). -/
def ReorgGen.splitPendingValidFanout (taintFloor : Bool) (tps : List TyParamDecl) (θ : TySubst)
    (Ω₂ : GState) (h_loan : GHole) (ℓ : LLBC.Loan) (τ_in : GTy) (v_gb : GVal)
    (targets : List GSplitPendingTarget) : Prop :=
  let targets_c := expandGSplitTargets tps θ Ω₂ τ_in targets
  let R_all_g := targets.flatMap GSplitPendingTarget.R_reg
  let R_all_c := targets_c.flatMap LLBCSharp.SplitPendingTarget.R_reg
  let Ω₂_c := substGStateFanout tps θ Ω₂
  let v_gb_c := substGVal θ v_gb
  let τ_in_c := substGTySym θ τ_in
  targets_c ≠ [] ∧
  (targets_c.map LLBCSharp.SplitPendingTarget.pipeId).Nodup ∧
  targets_c.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) ∧
  (τ_in_c.hasBorrows = true ∧ τ_in_c.nestedMutShapeOk = true) ∧
  v_gb_c.canSplitPendingMut = true ∧
  substGVal θ (splitPendingByTyGen tps R_all_g v_gb τ_in).1 =
    (LLBCSharp.splitPendingByTyDag R_all_c v_gb_c τ_in_c).1 ∧
  taintFloorState taintFloor (substGStateFanout tps θ (updateGAbsListMulti tps Ω₂ targets v_gb τ_in)) =
    taintFloorState taintFloor (updateAbsListMultiKeepNoPureShr Ω₂_c targets_c v_gb_c τ_in_c) ∧
  (∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧ A_pipe.isErased tps θ = false) ∧
  (∀ t ∈ targets_c, ∃ A_pipe,
    Ω₂_c.findAbs? t.pipeId = some A_pipe ∧
    Ω₂_c.UniqueAbsAt t.pipeId ∧
    A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in_c t.R_reg] ++ t.suf_p ∧
    (match (substGHoleFanout h_loan).root with
      | .abs absId _ => A_pipe.waitsOn.contains absId
      | _ => true) = true) ∧
  LLBCSharp.SplitPendingArgOKDag R_all_c v_gb_c τ_in_c = true ∧
  (∀ B ∈ Ω₂_c.abs,
    ∀ p ∈ (match targets_c.find? (fun t => t.pipeId == B.absId) with
      | some t => t.pre_p ++ t.suf_p
      | none => B.projs),
      ¬ (p.isPendingProjBorrows = true ∧
        (p.containsLoan ℓ = true ∨
          ∃ t ∈ targets_c, ∃ ℓ' τ' R',
            LLBCSharp.AbsProj.pendingProjBorrows ℓ' τ' R' ∈
              (LLBCSharp.splitPendingByTyDag t.R_reg v_gb_c τ_in_c).2.2 ∧
            p.containsLoan ℓ' = true))) ∧
  (∀ t ∈ targets_c, LLBCSharp.SplitPendingTargetNoOverlap t.R_reg v_gb_c τ_in_c = true) ∧
  (∀ ℓ_m ∈ LLBCSharp.nestedBorrowMutIds v_gb_c τ_in_c, ∀ B ∈ Ω₂_c.abs, ∀ p ∈ B.projs,
    ¬ (p.isPendingProjLoans = true ∧ p.containsLoan ℓ_m = true))

/-- Fan-out validity guard for `ReorgGen` lowering under `substGStateFanout` and `taintFloor`. -/
def ReorgGen.validFanout (taintFloor : Bool) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω₀ Ω₁ : GState}, ReorgGen tps Ω₀ Ω₁ → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ => h₀₁.validFanout taintFloor tps θ ∧ h₁₂.validFanout taintFloor tps θ
  | _, _, .endMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _, _, .endShrBorrow _ _ _ _ _ _ => True
  | _, _, .endSharedLoan _ _ _ _ _ _ _ => True
  | _, _, .activateReserved _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | Ω, _, .endAbstraction (A := A) _ _ _ _ _ hrel _ _ _ =>
    A.isErased tps θ = false →
    let Ω_rem := (substGStateFanout tps θ Ω).removeAbs (fanoutAbsId A.absId 0)
    let (_, _, shrPairs, _) := lowerReleaseValsAuxFanout θ Ω_rem hrel
    hrel.validFanout A.isFannedOut A.projs tps θ ∧ canBindShrReleasesFanout Ω_rem shrPairs = true
  | Ω, _, .endAbstractionNested (A := A) _ _ _ _ hrel _ hrelProjs _ _ =>
    A.isErased tps θ = false →
    let Ω_rem := (substGStateFanout tps θ Ω).removeAbs (fanoutAbsId A.absId 0)
    let (_, _, shrPairs, _) := lowerReleaseValsAuxFanout θ Ω_rem hrel
    hrel.validFanout A.isFannedOut A.projs tps θ ∧
    hrelProjs.validFanout A.isFannedOut (A.fanoutRegions tps θ) tps θ ∧
    canBindShrReleasesFanout Ω_rem shrPairs = true
  | _, _, .splitPendingMutBorrow (Ω₂ := Ω₂) (h_loan := h_loan)
      (ℓ := ℓ) (τ_in := τ_in) (v_gb := v_gb) (targets := targets)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    ReorgGen.splitPendingValidFanout taintFloor tps θ Ω₂ h_loan ℓ τ_in v_gb targets ∧
    ReorgGen.splitPendingTaintOkFanout taintFloor tps θ Ω₂ τ_in v_gb targets
  | _, _, .dropStaticMut .. => True
  | _, _, .dropStaticLoanMut .. => True
  | _, _, .dropStaticLoanShr .. => False
  | _, _, .freezeStatic .. => True
  | _, _, .clearStaticAbs .. => True

theorem uniqueAbsIn_of_all_reorg {Ω : GState} (h : ∀ aid, Ω.UniqueAbsAt aid)
    (h₀ : GHole) : h₀.UniqueAbsIn Ω := by
  cases ha : h₀.absId? with
  | none => simp [GHole.UniqueAbsIn, ha]
  | some aid => simpa [GHole.UniqueAbsIn, ha] using h aid

theorem uniqueAbsAt_reorgGen {tps : List TyParamDecl} :
    ∀ {Ω₀ Ω₁ : GState}, ReorgGen tps Ω₀ Ω₁ → ∀ aid, Ω₀.UniqueAbsAt aid → Ω₁.UniqueAbsAt aid
  | _, _, .refl _, _, h => h
  | _, _, .trans h₀₁ h₁₂, aid, h => uniqueAbsAt_reorgGen h₁₂ aid (uniqueAbsAt_reorgGen h₀₁ aid h)
  | _, _, .endMutBorrow _ _ _ _ _ hupd₁ hupd₂ _ _ _ _ _ _ _, _, h =>
    uniqueAbsAt_updateHole? (uniqueAbsAt_updateHole? h hupd₁) hupd₂
  | _, _, .endShrBorrow _ _ _ _ _ hupd, _, h => uniqueAbsAt_updateHole? h hupd
  | _, _, .endSharedLoan _ _ hupd _ _ _ _, _, h => uniqueAbsAt_updateHole? h hupd
  | _, _, .activateReserved _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ _ _, _, h =>
    uniqueAbsAt_updateHole? (uniqueAbsAt_updateHole? h hupd₁) hupd₂
  | _, _, .endAbstraction _ _ _ _ _ hrel _ _ _, _, h =>
    uniqueAbsAt_releaseAbsValsGen (uniqueAbsAt_removeAbs h) hrel
  | _, _, .endAbstractionNested _ _ _ _ hrel _ hrelProjs _ _, _, h =>
    uniqueAbsAt_removeWaitsOnAll (uniqueAbsAt_releaseAbsProjsGen
      (uniqueAbsAt_releaseAbsValsGen (uniqueAbsAt_removeAbs h) hrel) hrelProjs)
  | _, _, .splitPendingMutBorrow _ _ _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ _ _, _, h =>
    uniqueAbsAt_updateGAbsListMulti tps (uniqueAbsAt_updateHole? (uniqueAbsAt_updateHole? h hupd₁) hupd₂) _ _ _
  | _, _, .dropStaticMut _ _ _ _ _ _ _ _ _ _ _ hupd, _, h => uniqueAbsAt_updateHole? h hupd
  | _, _, .dropStaticLoanMut .., _, h => uniqueAbsAt_updateAbsVals h _
  | _, _, .dropStaticLoanShr .., _, h => uniqueAbsAt_updateAbsVals h _
  | _, _, .freezeStatic _ _ _ _ _ hupd _ _ _ _ _ _ _ _ _ _ _ _, _, h =>
    uniqueAbsAt_updateAbsVals (uniqueAbsAt_updateHole? h hupd) _
  | _, _, .clearStaticAbs .., _, h => uniqueAbsAt_removeAbs h

theorem erasedAbsEmptyVals_reorgGen {taintFloor : Bool} (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω₀ Ω₁ : GState} (h : ReorgGen tps Ω₀ Ω₁),
      ErasedAbsEmptyVals tps θ Ω₀ → (∀ aid, Ω₀.UniqueAbsAt aid) →
      h.validFanout taintFloor tps θ →
      ErasedAbsEmptyVals tps θ Ω₁
  | _, _, .refl _, her, _, _ => her
  | _, _, .trans h₀₁ h₁₂, her, huniqAll, hv => by
    have huniq₁ : ∀ aid, _ := fun aid => uniqueAbsAt_reorgGen h₀₁ aid (huniqAll aid)
    exact erasedAbsEmptyVals_reorgGen tps θ h₁₂
      (erasedAbsEmptyVals_reorgGen tps θ h₀₁ her huniqAll hv.1) huniq₁ hv.2
  | _, _, .endMutBorrow (Ω := Ω) (h_loan := h_loan) (h_borrow := h_borrow)
      _ _ _ hnotInAbs _ hupd₁ hupd₂ _ _ _ _ _ _ _, her, huniqAll, _ => by
    have huniq_bor := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hupd₁
    have huniq_loan₁ := uniqueAbsIn_of_all_reorg (fun aid => uniqueAbsAt_updateHole? (huniqAll aid) hupd₁) h_loan
    exact erasedAbsEmptyVals_updateHole? tps θ her₁ huniq_loan₁ hupd₂
  | _, _, .endShrBorrow (h := h) _ _ _ hnotInAbs _ hupd, her, _, _ =>
    erasedAbsEmptyVals_updateHole? tps θ her (GHole.uniqueAbsIn_of_insideAbs_false _ hnotInAbs) hupd
  | _, _, .endSharedLoan _ _ hupd _ _ huniq _, her, _, _ =>
    erasedAbsEmptyVals_updateHole? tps θ her huniq hupd
  | _, _, .activateReserved (h_loan := h_loan) (h_borrow := h_borrow)
      _ _ hloanNotAbs hborNotAbs _ _ _ _ _ hupd₁ hupd₂ _ _, her, _, _ => by
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her (GHole.uniqueAbsIn_of_insideAbs_false _ hborNotAbs) hupd₁
    exact erasedAbsEmptyVals_updateHole? tps θ her₁ (GHole.uniqueAbsIn_of_insideAbs_false _ hloanNotAbs) hupd₂
  | _, _, .endAbstraction (A := A) _ _ _ _ _ hrel _ _ _, her, _, _ =>
    erasedAbsEmptyVals_releaseAbsValsGen tps θ (erasedAbsEmptyVals_removeAbs tps θ her A.absId) hrel
  | _, _, .endAbstractionNested (A := A) _ _ _ _ hrel _ hrelProjs _ _, her, _, _ =>
    erasedAbsEmptyVals_removeWaitsOnAll tps θ
      (erasedAbsEmptyVals_releaseAbsProjsGen tps θ
        (erasedAbsEmptyVals_releaseAbsValsGen tps θ (erasedAbsEmptyVals_removeAbs tps θ her A.absId) hrel)
        hrelProjs) A.absId
  | _, _, .splitPendingMutBorrow (h_loan := h_loan) _ _ _ _ _ _ _ hnotInAbs _ _ _ hupd₁ hupd₂ hpipes _, her, huniqAll, hv => by
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her (GHole.uniqueAbsIn_of_insideAbs_false _ hnotInAbs) hupd₁
    have huniq_loan₁ := uniqueAbsIn_of_all_reorg (fun aid => uniqueAbsAt_updateHole? (huniqAll aid) hupd₁) h_loan
    have her₂ := erasedAbsEmptyVals_updateHole? tps θ her₁ huniq_loan₁ hupd₂
    have hnonEr := hv.1.2.2.2.2.2.2.2.1
    refine erasedAbsEmptyVals_updateGAbsListMulti tps θ her₂ _ _ _ (fun t ht B hB hBeq => ?_)
    obtain ⟨A_pipe, hAp, hner⟩ := hnonEr t ht
    obtain ⟨_, _, huniqP, _⟩ := hpipes t ht
    have hBA := uniqueAbsAt_all_eq_reorg hAp huniqP B hB hBeq
    rwa [hBA]
  | _, _, .dropStaticMut _ _ hnotInAbs _ _ _ _ _ _ _ _ hupd, her, _, _ =>
    erasedAbsEmptyVals_updateHole? tps θ her (GHole.uniqueAbsIn_of_insideAbs_false _ hnotInAbs) hupd
  | _, _, .dropStaticLoanMut hA hnotImp _ _ _ _ _ _ huniq, her, _, _ =>
    erasedAbsEmptyVals_updateAbsVals tps θ her hA huniq
      (by simp [GRegionAbs.isErased, hnotImp]) _
  | _, _, .dropStaticLoanShr hA hnotImp _ _ _ _ _ _ _ huniq _, her, _, _ =>
    erasedAbsEmptyVals_updateAbsVals tps θ her hA huniq
      (by simp [GRegionAbs.isErased, hnotImp]) _
  | _, _, .freezeStatic _ _ hnotInAbs _ _ hupd _ hA hnotImp _ _ _ _ _ _ huniq _ _, her, _, _ => by
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her
      (GHole.uniqueAbsIn_of_insideAbs_false _ hnotInAbs) hupd
    exact erasedAbsEmptyVals_updateAbsVals tps θ her₁ hA huniq
      (by simp [GRegionAbs.isErased, hnotImp]) _
  | _, _, .clearStaticAbs (A := A) .., her, _, _ =>
    erasedAbsEmptyVals_removeAbs tps θ her A.absId

theorem pipePairsAdjacent_reorgGen {tps : List TyParamDecl} :
    ∀ {Ω₀ Ω₁ : GState}, ReorgGen tps Ω₀ Ω₁ →
      PipePairsAdjacent Ω₀.abs → PipePairsAdjacent Ω₁.abs
  | _, _, .refl _, h => h
  | _, _, .trans h₀₁ h₁₂, h => pipePairsAdjacent_reorgGen h₁₂ (pipePairsAdjacent_reorgGen h₀₁ h)
  | _, _, .endMutBorrow _ _ _ _ _ hupd₁ hupd₂ _ _ _ _ _ _ _, h =>
    pipePairsAdjacent_updateHole? (pipePairsAdjacent_updateHole? h hupd₁) hupd₂
  | _, _, .endShrBorrow _ _ _ _ _ hupd, h => pipePairsAdjacent_updateHole? h hupd
  | _, _, .endSharedLoan _ _ hupd _ _ _ _, h => pipePairsAdjacent_updateHole? h hupd
  | _, _, .activateReserved _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ _ _, h =>
    pipePairsAdjacent_updateHole? (pipePairsAdjacent_updateHole? h hupd₁) hupd₂
  | _, _, .endAbstraction _ _ _ _ _ hrel _ _ _, h =>
    pipePairsAdjacent_releaseAbsValsGen (pipePairsAdjacent_removeAbs h _) hrel
  | _, _, .endAbstractionNested (A := A) _ _ _ _ hrel _ hrelProjs _ _, h =>
    pipePairsAdjacent_removeWaitsOnAll (pipePairsAdjacent_releaseAbsProjsGen
      (pipePairsAdjacent_releaseAbsValsGen (pipePairsAdjacent_removeAbs h A.absId) hrel) hrelProjs) A.absId
  | _, _, .splitPendingMutBorrow _ _ _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ _ _, h =>
    pipePairsAdjacent_updateGAbsListMulti tps (pipePairsAdjacent_updateHole? (pipePairsAdjacent_updateHole? h hupd₁) hupd₂) _ _ _
  | _, _, .dropStaticMut _ _ _ _ _ _ _ _ _ _ _ hupd, h => pipePairsAdjacent_updateHole? h hupd
  | _, _, .dropStaticLoanMut .., h => pipePairsAdjacent_updateAbsVals h _ _
  | _, _, .dropStaticLoanShr .., h => pipePairsAdjacent_updateAbsVals h _ _
  | _, _, .freezeStatic _ _ _ _ _ hupd _ _ _ _ _ _ _ _ _ _ _ _, h =>
    pipePairsAdjacent_updateAbsVals (pipePairsAdjacent_updateHole? h hupd) _ _
  | _, _, .clearStaticAbs .., h => pipePairsAdjacent_removeAbs h _

/-! ### Section 4B: Single-Step & Release-Loop Soundness -/

theorem reorgGen_endMutBorrow_fanout_sound {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω₁ Ω' : GState} {h_loan h_borrow : GHole} {ℓ : LLBC.Loan} {τ : GTy} {v : GVal}
    (hloan : Ω.lookupHole? h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookupHole? h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = false)
    (hnotInAbs : h_borrow.insideAbs = false)
    (hvalid : v.canEndMutBor = true)
    (hupd₁ : Ω.updateHole? h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.updateHole? h_loan v = some Ω')
    (hsize : sizeEqBool v.ty τ = true)
    (hty : v.ty.eqUpToRegions τ = true)
    (hplain_abs : h_loan.insideAbs = true → v.isPlain tps = true ∧ τ.hasBorrowsOf tps = false)
    (hnr : h_loan.insideAbs = true → τ.noRawPtrRegionsGen tps = true)
    (huniq : h_loan.UniqueAbsIn Ω)
    (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p = .pendingProjBorrows ℓ p.ty p.regions))
    (hnotStatic : h_loan.insideStaticAbs Ω = false)
    (her : ErasedAbsEmptyVals tps θ Ω)
    (huniqAll : ∀ aid, Ω.UniqueAbsAt aid)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.ReorgITree
      (substGStateFanout tps θ Ω) (substGStateFanout tps θ Ω') k
      (LLBCSharp.applyReorgEndMutITree (substGStateFanout tps θ Ω)
        (substGHoleFanout h_loan) (substGHoleFanout h_borrow) k) := by
  have hclean_loan := lookupHole?_some_isRootedClean hloan
  have hclean_bor := lookupHole?_some_isRootedClean hbor
  have huniq_bor := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
  have huniq_loan₁ := uniqueAbsIn_of_all_reorg (fun aid => uniqueAbsAt_updateHole? (huniqAll aid) hupd₁) h_loan
  have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hupd₁
  have hloanc := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq hloan
  have hborc := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq_bor hbor
  have hupd₁c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq_bor hupd₁
  have hupd₂c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her₁ huniq_loan₁ hupd₂
  dsimp only [substGValWith] at hloanc hborc hupd₁c
  have hbot : substGTySym θ (.refMut 0 v.ty) =
      .refMut 0 (substGValWith false (fun _ => 0) θ v).ty := by
    rw [substGValWith_false_ty_eq_fanout]; rfl
  rw [hbot] at hupd₁c
  refine LLBCSharp.ReorgITreeM.endMutBorrow hloanc hborc
    (by simpa [substGHoleFanout_insideBorrowedValue hclean_bor] using hnotInBor)
    (by simpa [substGHoleFanout_insideAbs hclean_bor] using hnotInAbs)
    (substGValWith_canEndMutBor false (fun _ => 0) θ hvalid)
    hupd₁c hupd₂c
    (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsize))
    (fun hAbs => by
      rw [substGHoleFanout_insideAbs hclean_loan] at hAbs
      have ⟨hvp, htb⟩ := hplain_abs hAbs
      have hnr' := noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ (hnr hAbs) htb
      exact substGValWith_hasPlainTy_multi false (fun _ => 0) hval hvp hty htb hnr')
    (substGStateFanoutWith_uniqueAbsIn false (fun _ => 0) tps θ hclean_loan huniq)
    (by
      rw [LLBCSharp.stateValTy_eq, LLBCSharp.eqUpToRegions_eraseRegions_left_iff]
      exact LLBCSharp.EqUpToRegions.trans (substGValWith_ty false (fun _ => 0) θ v)
        (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
    (substGStateFanoutWith_noPendingProjBorrows false (fun _ => 0) tps θ hnoPending)
    (fun hAbs => by
      rw [substGHoleFanout_insideAbs hclean_loan] at hAbs
      have htb' := substGTySym_hasBorrows_false_multi hval (hplain_abs hAbs).2
      simp [htb'])
    (substGHoleFanout_insideStaticAbs_false false (fun _ => 0) (fun _ htp => hval.not_containsStatic htp)
      hclean_loan huniq hnotStatic)

theorem reorgGen_endShrBorrow_fanout_sound {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {h h_loan : GHole} {ℓ : LLBC.Loan} {v v' : GVal}
    (hlook : Ω.lookupHole? h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .resBorrowMut ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = false)
    (hnotInAbs : h.insideAbs = false)
    (hloan : Ω.lookupHole? h_loan = some (.loanShr ℓ v'))
    (hupd : Ω.updateHole? h (.bot v.ty) = some Ω')
    (her : ErasedAbsEmptyVals tps θ Ω)
    (huniqAll : ∀ aid, Ω.UniqueAbsAt aid)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.ReorgITree
      (substGStateFanout tps θ Ω) (substGStateFanout tps θ Ω') k k := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have huniq_h := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
  have huniq_loan := uniqueAbsIn_of_all_reorg huniqAll h_loan
  have hlookc := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq_h hlook
  have hloanc := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq_loan hloan
  have hupdc := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq_h hupd
  dsimp only [substGValWith] at hloanc hupdc
  rw [← substGValWith_false_ty_eq_fanout (fun _ => 0) θ v] at hupdc
  rcases hv with ⟨τ_b, rfl | rfl⟩
  · exact LLBCSharp.ReorgITreeM.endSharedReservedBorrow hlookc ⟨substGTySym θ τ_b, Or.inl rfl⟩
      (by simpa [substGHoleFanout_insideBorrowedValue hclean] using hnotInBor)
      (by simpa [substGHoleFanout_insideAbs hclean] using hnotInAbs)
      hloanc hupdc
  · exact LLBCSharp.ReorgITreeM.endSharedReservedBorrow hlookc ⟨substGTySym θ τ_b, Or.inr rfl⟩
      (by simpa [substGHoleFanout_insideBorrowedValue hclean] using hnotInBor)
      (by simpa [substGHoleFanout_insideAbs hclean] using hnotInAbs)
      hloanc hupdc

theorem reorgGen_endSharedLoan_fanout_sound {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    {Ω Ω' : GState} {h : GHole} {ℓ : LLBC.Loan} {v : GVal}
    (hlook : Ω.lookupHole? h = some (.loanShr ℓ v))
    (hnoBor : Ω.containsBorrowShrRes ℓ = false)
    (hupd : Ω.updateHole? h v = some Ω')
    (hfres_abs : h.insideAbs = true → Ω'.FreshLoan ℓ)
    (hnoTopBsr : h.insideAbs = true → v.hasTopBorrowShrResGen = false)
    (huniq : h.UniqueAbsIn Ω)
    (hnotTopStatic : h.insideStaticAbs Ω = true → h.insideSharedValue = true)
    (her : ErasedAbsEmptyVals tps θ Ω)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.ReorgITree
      (substGStateFanout tps θ Ω) (substGStateFanout tps θ Ω') k
      (LLBCSharp.applyReorgEndShrLoanITree (substGStateFanout tps θ Ω) (substGHoleFanout h) k) := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have hlookc := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq hlook
  dsimp only [substGValWith] at hlookc
  exact LLBCSharp.ReorgITreeM.endSharedLoan hlookc
    (substGStateFanoutWith_not_containsBorrowShrRes false (fun _ => 0) tps θ hnoBor)
    (substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq hupd)
    (fun hAbs => by
      rw [substGHoleFanout_insideAbs hclean] at hAbs
      exact substGStateFanoutWith_freshLoan false (fun _ => 0) tps θ (by intro hc; cases hc) (hfres_abs hAbs))
    (substGStateFanoutWith_uniqueAbsIn false (fun _ => 0) tps θ hclean huniq)
    (fun hAbs => by
      rw [substGHoleFanout_insideAbs hclean] at hAbs
      rw [substGValWith_hasTopBorrowShrRes_fanout]
      exact hnoTopBsr hAbs)
    (fun hst => by
      rw [substGHoleFanout_insideSharedValue hclean]
      exact hnotTopStatic (substGHoleFanout_insideStaticAbs_imp_true false (fun _ => 0) hnc hclean huniq hst))

theorem reorgGen_activateReserved_fanout_sound {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω₁ Ω₂ Ω₃ Ω' : GState} {h_loan h_borrow : GHole} {ℓ : LLBC.Loan} {τ τ_b : GTy} {v : GVal}
    (hloan : Ω.lookupHole? h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookupHole? h_borrow = some (.resBorrowMut ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = false)
    (hborNotAbs : h_borrow.insideAbs = false)
    (hvalid : v.canEndMutBor = true)
    (hnotInShr : h_loan.insideSharedValue = false)
    (hclear₁ : Ω.updateHole? h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
    (hclear₂ : Ω₁.updateHole? h_loan v = some Ω₂)
    (hnoLoan : Ω₂.FreshLoan ℓ)
    (hupd₁ : Ω.updateHole? h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.updateHole? h_loan (.loanMut ℓ τ) = some Ω')
    (hsize : sizeEqBool v.ty τ = true)
    (hty : v.ty.eqUpToRegions τ = true)
    (her : ErasedAbsEmptyVals tps θ Ω)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.ReorgITree
      (substGStateFanout tps θ Ω) (substGStateFanout tps θ Ω') k k := by
  have hclean_loan := lookupHole?_some_isRootedClean hloan
  have hclean_bor := lookupHole?_some_isRootedClean hbor
  have huniq_loan := GHole.uniqueAbsIn_of_insideAbs_false Ω hloanNotAbs
  have huniq_bor := GHole.uniqueAbsIn_of_insideAbs_false Ω hborNotAbs
  have her_c₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hclear₁
  have her_u₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hupd₁
  have huniq_loan_c₁ := GHole.uniqueAbsIn_of_insideAbs_false Ω₁ hloanNotAbs
  have huniq_loan_u₁ := GHole.uniqueAbsIn_of_insideAbs_false Ω₃ hloanNotAbs
  have hloanc := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq_loan hloan
  have hborc := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq_bor hbor
  have hclear₁c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq_bor hclear₁
  have hclear₂c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her_c₁ huniq_loan_c₁ hclear₂
  have hupd₁c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq_bor hupd₁
  have hupd₂c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her_u₁ huniq_loan_u₁ hupd₂
  dsimp only [substGValWith] at hloanc hborc hclear₁c hupd₁c hupd₂c
  exact LLBCSharp.ReorgITreeM.activateReserved hloanc hborc
    (by simpa [substGHoleFanout_insideAbs hclean_loan] using hloanNotAbs)
    (by simpa [substGHoleFanout_insideAbs hclean_bor] using hborNotAbs)
    (substGValWith_canEndMutBor false (fun _ => 0) θ hvalid)
    (by simpa [substGHoleFanout_insideSharedValue hclean_loan] using hnotInShr)
    hclear₁c hclear₂c
    (substGStateFanoutWith_freshLoan false (fun _ => 0) tps θ (by intro hc; cases hc) hnoLoan)
    hupd₁c hupd₂c
    (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsize))
    (by rw [LLBCSharp.stateValTy_eq, LLBCSharp.eqUpToRegions_eraseRegions_left_iff]
        exact LLBCSharp.EqUpToRegions.trans (substGValWith_ty false (fun _ => 0) θ v)
          (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))

/-! ### Section 4C: Abstraction-Ending & `lowerReleaseValsAuxFanout` Soundness -/

theorem isErased_eq_of_isFanoutPipeMainPair {tps : List TyParamDecl} {θ : TySubst}
    {B₁ B₂ : GRegionAbs} (hp : isFanoutPipeMainPair B₁ B₂ = true) :
    B₁.isErased tps θ = B₂.isErased tps θ := by
  simp only [isFanoutPipeMainPair, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨hf₁, _⟩, hf₂⟩, _⟩, hreg⟩, _⟩
  simp only [GRegionAbs.isFannedOut, Bool.and_eq_true] at hf₁ hf₂
  simp only [GRegionAbs.isErased, hf₁.1, hf₂.1, hreg, Bool.true_and]

theorem substGStateFanout_removeAbs_of_erased_clean (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (herA : A.isErased tps θ = true) (hadj : PipePairsAdjacent Ω.abs) :
    substGStateFanout tps θ (Ω.removeAbs aid) = substGStateFanout tps θ Ω := by
  refine substGStateFanoutWith_removeAbs_of_erased false (fun _ => 0) tps θ hA huniq herA ?_ hadj
  intro B₁ hB₁ _ hB₁ner B₂ hB₂ hp hB₂eq
  have hAeq : B₂ = A := uniqueAbsAt_all_eq_reorg hA huniq B₂ hB₂ hB₂eq
  subst hAeq
  rw [isErased_eq_of_isFanoutPipeMainPair hp, herA] at hB₁ner
  cases hB₁ner

theorem substGAbsProj?_none_imp_at_none {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} (hn : substGAbsProj? tps θ p = none) (c : LLBC.RegionVar) :
    substGAbsProjAt? tps θ c p = none := by
  cases p with
  | projLoans _ _ R | projBorrows _ _ R | pendingProjLoans _ _ R | pendingProjBorrows _ _ R =>
    dsimp only [substGAbsProj?] at hn
    dsimp only [substGAbsProjAt?]
    split at hn <;> try contradiction
    rename_i hEmpty
    rw [List.isEmpty_iff] at hEmpty
    simp [hEmpty]

theorem substGStateFanout_updateAbsProjs_noop (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ancId : LLBCSharp.AbsId} {A_anc : GRegionAbs}
    {pre suf : List GAbsProj} {p₀ : GAbsProj}
    (hanc : Ω.lookupAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
    (hprojs : A_anc.projs = pre ++ [p₀] ++ suf)
    (hn : substGAbsProj? tps θ p₀ = none) :
    substGStateFanout tps θ (Ω.updateAbsProjs ancId (pre ++ suf)) = substGStateFanout tps θ Ω := by
  let f : GRegionAbs → GRegionAbs := fun B =>
    if B.absId == ancId then { B with projs := pre ++ suf } else B
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ := by
    intro B
    dsimp only [f]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout, GState.updateAbsProjs]
    rw [mkFanoutMeta_map_self_reorg tps θ f hmeta Ω.abs]
    have hres := substGAbsListFanoutAux_map_reorg false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) f id Ω.abs
      (fun B hB => by
        dsimp only [f]
        by_cases hBeq : B.absId = ancId
        · obtain rfl := uniqueAbsAt_all_eq_reorg hanc huniq B hB hBeq
          have hbeq : (B.absId == ancId) = true := beq_iff_eq.mpr hBeq
          rw [hbeq]
          simp only [↓reduceIte, substGRegionAbsFanout?]
          have he1 : ({ B with projs := pre ++ suf } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
          have he2 : ({ B with projs := pre ++ suf } : GRegionAbs).isFannedOut = B.isFannedOut := rfl
          have he3 : ({ B with projs := pre ++ suf } : GRegionAbs).fanoutRegions tps θ =
              B.fanoutRegions tps θ := rfl
          rw [he1, he2, he3]
          split
          · rfl
          · split
            · simp only [List.map_map, Function.comp_def]
              apply List.map_congr_left
              intro ⟨c, idx⟩ _
              dsimp only [substGRegionAbsOne]
              congr 1
              simp [fanoutMappedProjs, hprojs, substGAbsProj?_none_imp_at_none hn]
            · simp only [List.map_cons, List.map_nil, substGRegionAbsOne, List.cons.injEq, and_true, id_eq]
              congr 1
              simp [fanoutMappedProjs, hprojs, (substGAbsProj?_eq_none_iff_dedup p₀).mpr hn]
        · have hne : (B.absId == ancId) = false := beq_false_of_ne hBeq
          simp [hne])
      (fun B C _ _ => by
        dsimp only [isFanoutPipeMainPair, f]
        split <;> split <;> simp [GRegionAbs.isFannedOut])
    simpa only [List.map_id] using hres

theorem releaseAbsProjsGen_erased_eq {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {Ω_g Ω_g' : GState} {ps : List GAbsProj}, ReleaseAbsProjsGen tps Ω_g ps Ω_g' →
      (∀ p ∈ ps, substGAbsProj? tps θ p = none) →
      (∀ aid, Ω_g.UniqueAbsAt aid) →
      substGStateFanout tps θ Ω_g' = substGStateFanout tps θ Ω_g
  | _, _, _, .nil _, _, _ => rfl
  | Ω_cur, _, _, .projBorrows (σ := σ) (τ := τ) (R := R) (ancId := ancId) (A_anc := _)
      (pre := pre) (suf := suf) (τ' := τ') (R' := R') hanc huniq hprojs _ _ hty hregs _ _ hrest,
      hnone, huniqAll => by
    have hnone0 : substGAbsProj? tps θ (.projBorrows σ τ R) = none := hnone _ List.mem_cons_self
    have hnone_loan : substGAbsProj? tps θ (.projLoans σ τ' R') = none := by
      simpa [substGAbsProj?, hty, hregs] using hnone0
    have huniq_next : ∀ aid, (Ω_cur.updateAbsProjs ancId (pre ++ suf)).UniqueAbsAt aid :=
      fun aid => uniqueAbsAt_updateAbsProjs (huniqAll aid) _
    rw [releaseAbsProjsGen_erased_eq hrest (fun q hq => hnone q (List.mem_cons_of_mem _ hq)) huniq_next,
      substGStateFanout_updateAbsProjs_noop tps θ hanc huniq hprojs hnone_loan]

theorem freshAbsId_releaseAbsProjsGen {tps : List TyParamDecl} {aid : LLBCSharp.AbsId} :
    ∀ {Ω_g Ω_g' : GState} {ps : List GAbsProj},
      ReleaseAbsProjsGen tps Ω_g ps Ω_g' → Ω_g.FreshAbsId aid → Ω_g'.FreshAbsId aid
  | _, _, _, .nil _, hfr => hfr
  | _, _, _, .projBorrows _ _ _ _ _ _ _ _ _ hrest, hfr =>
    freshAbsId_releaseAbsProjsGen hrest (by
      simp only [GState.FreshAbsId, GState.hasAbsId, GState.updateAbsProjs,
        List.any_eq_false, List.mem_map] at hfr ⊢
      rintro C ⟨B, hB, rfl⟩
      split <;> exact hfr B hB)

theorem erased_endAbstractionNested_eq {tps : List TyParamDecl} {θ : TySubst}
    {Ω Ω_mid Ω_p : GState} {A : GRegionAbs} {rels : List (LLBCSharp.Unnamed × GVal)}
    (hA : Ω.lookupAbs? A.absId = some A)
    (hrel : ReleaseAbsValsGen tps (Ω.removeAbs A.absId) A.vals Ω_mid rels)
    (hrelProjs : ReleaseAbsProjsGen tps Ω_mid A.projs Ω_p)
    (her : ErasedAbsEmptyVals tps θ Ω) (huniqAll : ∀ aid, Ω.UniqueAbsAt aid)
    (hadj : PipePairsAdjacent Ω.abs) (herA : A.isErased tps θ = true) :
    substGStateFanout tps θ (Ω_p.removeWaitsOnAll A.absId) = substGStateFanout tps θ Ω := by
  have hAmem := List.mem_of_find?_eq_some hA
  obtain ⟨hvals, hprojs_none⟩ := her A hAmem herA
  rw [hvals] at hrel
  have hnil : ∀ {Ω₀ Ω₁ : GState} {rels}, ReleaseAbsValsGen tps Ω₀ [] Ω₁ rels → Ω₁ = Ω₀ := by
    intro _ _ _ hr; cases hr; rfl
  obtain rfl := hnil hrel
  have huniq_rem : ∀ aid, (Ω.removeAbs A.absId).UniqueAbsAt aid :=
    fun aid => uniqueAbsAt_removeAbs (huniqAll aid)
  have hfr0 : (Ω.removeAbs A.absId).FreshAbsId A.absId := by
    simp only [GState.FreshAbsId, GState.hasAbsId, GState.removeAbs, List.any_eq_false,
      List.mem_filter, bne_iff_ne, beq_iff_eq]
    intro B hB heq; exact hB.2 heq
  have hfresh_p : Ω_p.FreshAbsId A.absId := freshAbsId_releaseAbsProjsGen hrelProjs hfr0
  dsimp only [substGStateFanout]
  rw [substGStateFanoutWith_removeWaitsOnAll_of_fresh false (fun _ => 0) tps θ hfresh_p]
  exact (releaseAbsProjsGen_erased_eq hrelProjs hprojs_none huniq_rem).trans
    (substGStateFanout_removeAbs_of_erased_clean tps θ hA (huniqAll A.absId) herA hadj)

def ValsTailRel (tps : List TyParamDecl) (θ : TySubst)
    (A_isFannedOut : Bool) (A_projs : List GAbsProj)
    (remWaitsIds tailIds : List LLBCSharp.AbsId)
    (Ω_g : GState) (Ω_c : LLBCSharp.State) : Prop :=
  (∀ id, Ω_c id = substGStateFanout tps θ Ω_g id) ∧
  ((remWaitsIds.foldl LLBCSharp.State.removeWaitsOnAll Ω_c).abs.filter
      (fun B => !tailIds.contains B.absId)) =
    (substGStateFanout tps θ Ω_g).abs ∧
  (∀ B_c ∈ Ω_c.abs, tailIds.contains B_c.absId = true →
    B_c.vals = [] ∧
    (∀ σ, B_c.containsSym σ = true → A_isFannedOut = true ∧ A_projs.any (fun p => p.containsSym σ) = true) ∧
    (∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∉ B_c.projs))

theorem foldl_removeWaitsOnAll_abs_eq (S : LLBCSharp.State) (cids : List LLBCSharp.AbsId) :
    (cids.foldl LLBCSharp.State.removeWaitsOnAll S).abs =
      S.abs.map (fun B => { B with waitsOn := B.waitsOn.filter (fun w => !cids.contains w) }) := by
  rw [foldl_removeWaitsOnAll_eq]

private theorem valsTailRel_freshSym {tps : List TyParamDecl} {θ : TySubst}
    {A_isFannedOut : Bool} {A_projs : List GAbsProj}
    {remWaitsIds tailIds : List LLBCSharp.AbsId}
    {Ω_g : GState} {Ω_c : LLBCSharp.State}
    (hrel : ValsTailRel tps θ A_isFannedOut A_projs remWaitsIds tailIds Ω_g Ω_c)
    {σ : LLBCSharp.SymId} (hfresh : Ω_g.FreshSym σ)
    (hprojs : A_isFannedOut = true → A_projs.any (fun p => p.containsSym σ) = false) :
    Ω_c.FreshSym σ := by
  intro hc
  have hfc := substGStateFanoutWith_freshSym false (fun _ => 0) tps θ hfresh
  rcases hc with ⟨id, v, hid, hv⟩ | ⟨Bc, hBc, hsym⟩
  · exact hfc (Or.inl ⟨id, v, hrel.1 id ▸ hid, hv⟩)
  · cases htail : tailIds.contains Bc.absId
    · let Bc' : LLBCSharp.RegionAbs := { Bc with waitsOn := Bc.waitsOn.filter (fun w => !remWaitsIds.contains w) }
      have hmem : Bc' ∈ (substGStateFanout tps θ Ω_g).abs := by
        rw [← hrel.2.1, foldl_removeWaitsOnAll_abs_eq, List.mem_filter]
        refine ⟨List.mem_map.mpr ⟨Bc, hBc, rfl⟩, by simpa [Bc'] using htail⟩
      have hsym' : Bc'.containsSym σ = true := hsym
      exact hfc (Or.inr ⟨Bc', hmem, hsym'⟩)
    · have ⟨hf, hpr⟩ := (hrel.2.2 Bc hBc htail).2.1 σ hsym
      rw [hprojs hf] at hpr
      cases hpr

private theorem valsTailRel_set {tps : List TyParamDecl} {θ : TySubst}
    {A_isFannedOut : Bool} {A_projs : List GAbsProj}
    {remWaitsIds tailIds : List LLBCSharp.AbsId}
    {Ω_g : GState} {Ω_c : LLBCSharp.State}
    (hrel : ValsTailRel tps θ A_isFannedOut A_projs remWaitsIds tailIds Ω_g Ω_c)
    (id : LLBCSharp.Ident) (w : GVal) :
    ValsTailRel tps θ A_isFannedOut A_projs remWaitsIds tailIds (Ω_g.setIdent id w)
      (Ω_c.set id (substGValWith false (fun _ => 0) θ w)) := by
  refine ⟨fun q => ?_, ?_, hrel.2.2⟩
  · dsimp only [substGStateFanout]
    rw [substGStateFanoutWith_setIdent]
    by_cases hq : q = id
    · subst hq; simp
    · rw [LLBCSharp.State.set_ne _ _ hq, LLBCSharp.State.set_ne _ _ hq, hrel.1 q]; rfl
  · dsimp only [substGStateFanout]
    rw [substGStateFanoutWith_setIdent]
    dsimp only [LLBCSharp.State.set]
    rw [foldl_removeWaitsOnAll_abs_eq]
    simpa only [foldl_removeWaitsOnAll_abs_eq, substGStateFanout] using hrel.2.1

private theorem valsTailRel_resolvePendingLoanProjs {tps : List TyParamDecl} {θ : TySubst}
    {A_isFannedOut : Bool} {A_projs : List GAbsProj}
    {remWaitsIds tailIds : List LLBCSharp.AbsId}
    {Ω_g : GState} {Ω_c : LLBCSharp.State}
    (hrel : ValsTailRel tps θ A_isFannedOut A_projs remWaitsIds tailIds Ω_g Ω_c)
    {ℓ : LLBC.Loan} {σ_new : LLBCSharp.SymId}
    (hpend : ∀ B ∈ Ω_g.abs, ∀ p ∈ B.projs, ∀ τ R, p = .pendingProjLoans ℓ τ R →
      ¬ (R.flatMap (mapRegion tps θ)).isEmpty ∧
      (B.isFannedOut = true → ∀ c ∈ B.fanoutRegions tps θ, c ∈ R.flatMap (mapRegion tps θ))) :
    ValsTailRel tps θ A_isFannedOut A_projs remWaitsIds tailIds
      (Ω_g.resolvePendingLoanProjs ℓ σ_new) (Ω_c.resolvePendingLoanProjs ℓ σ_new) := by
  have hres := substGStateFanout_resolvePendingLoanProjs tps θ (ℓ := ℓ) (σ_new := σ_new)
    (fun B hB τ R hp => hpend B hB _ hp τ R rfl)
  refine ⟨fun q => ?_, ?_, ?_⟩
  · rw [hres]; exact hrel.1 q
  · rw [hres]
    dsimp only [LLBCSharp.State.resolvePendingLoanProjs]
    have h21 := hrel.2.1
    rw [foldl_removeWaitsOnAll_abs_eq] at h21 ⊢
    rw [← h21]
    dsimp only [LLBCSharp.State.resolvePendingLoanProjs]
    induction Ω_c.abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.filter_cons]
      cases ht : tailIds.contains B.absId
      · simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.cons.injEq, true_and]
        exact ih
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih
  · intro Bc' hBc' htail
    rw [LLBCSharp.State.resolvePendingLoanProjs, List.mem_map] at hBc'
    rcases hBc' with ⟨Bc, hBc, rfl⟩
    have hprev := hrel.2.2 Bc hBc htail
    have hnoPend : Bc.projs.map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new) = Bc.projs := by
      apply list_map_eq_self_reorg
      intro p hp
      cases p with
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => rfl
      | pendingProjLoans ℓ' τ R =>
        dsimp only [LLBCSharp.AbsProj.resolvePendingLoan]
        by_cases hℓ : ℓ' = ℓ
        · subst hℓ; exact False.elim (hprev.2.2 ℓ' τ R hp)
        · simp [beq_false_of_ne hℓ]
    simpa [hnoPend] using hprev

theorem list_any_containsSym_map_filterMap_reorg {tps : List TyParamDecl} {θ : TySubst}
    {ps : List GAbsProj} {σ : LLBCSharp.SymId}
    (hnoAct : ps.any GAbsProj.isActiveProj = false)
    (h : ps.any (fun p => p.containsSym σ) = false) :
    ((ps.filterMap (substGAbsProj? tps θ)).any fun p => p.symId == σ) = false ∧
    ∀ c, ((ps.filterMap (substGAbsProjAt? tps θ c)).any fun p => p.symId == σ) = false := by
  have hcheck : ∀ (f : GAbsProj → Option LLBCSharp.AbsProj),
      (∀ p q, f p = some q → p.isActiveProj = false → p.containsSym σ = false → q.symId ≠ σ) →
      ((ps.filterMap f).any fun p => p.symId == σ) = false := by
    intro f hf
    simp only [List.any_eq_false, List.mem_filterMap, forall_exists_index, and_imp, beq_iff_eq]
    intro p_c p hp hfp heq
    have hna : p.isActiveProj = false :=
      Bool.eq_false_iff.mpr (fun ht => (List.any_eq_false.mp hnoAct p hp) (by simpa using ht))
    have hns : p.containsSym σ = false :=
      Bool.eq_false_iff.mpr (fun ht => (List.any_eq_false.mp h p hp) (by simpa using ht))
    exact hf p p_c hfp hna hns heq
  refine ⟨hcheck (substGAbsProj? tps θ) ?_, fun c => hcheck (substGAbsProjAt? tps θ c) ?_⟩
  · intro p p_c hfp hna hns heq
    cases p with
    | projBorrows σ' _ _ =>
      dsimp only [substGAbsProj?] at hfp
      split at hfp <;> cases hfp
      dsimp only [LLBCSharp.AbsProj.symId] at heq
      dsimp only [GAbsProj.containsSym] at hns
      subst heq; simp at hns
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp [GAbsProj.isActiveProj] at hna
  · intro p p_c hfp hna hns heq
    cases p with
    | projBorrows σ' _ _ =>
      dsimp only [substGAbsProjAt?] at hfp
      split at hfp <;> cases hfp
      dsimp only [LLBCSharp.AbsProj.symId] at heq
      dsimp only [GAbsProj.containsSym] at hns
      subst heq; simp at hns
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp [GAbsProj.isActiveProj] at hna

theorem hasNoActiveLoans_of_substGRegionAbsOne {tps : List TyParamDecl} {θ : TySubst}
    (metaList : List FanoutMeta) {A : GRegionAbs} (hno : A.hasNoActiveLoans = true)
    (idx : Nat) (regs : List LLBC.RegionVar) (cOpt : Option LLBC.RegionVar) :
    (substGRegionAbsOne false (fun _ => 0) tps θ metaList A idx regs cOpt).hasNoActiveLoans = true := by
  simp only [GRegionAbs.hasNoActiveLoans, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.any_eq_false] at hno
  simp only [LLBCSharp.RegionAbs.hasNoActiveLoans, LLBCSharp.RegionAbs.hasNoLoans,
    Bool.and_eq_true, List.all_eq_true]
  dsimp only [substGRegionAbsOne, fanoutExtraVals]
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro vc hvc
    by_cases hidx : idx == 0
    · simp only [hidx, ↓reduceIte, List.append_nil] at hvc
      rw [List.mem_map] at hvc
      rcases hvc with ⟨v, hv, rfl⟩
      exact substGValWith_hasNoLoans_fanout false (fun _ => 0) θ v (hno.1 v hv)
    · simp only [hidx, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hvc
      cases hvc
  · intro p_c hp_c
    dsimp only [fanoutMappedProjs] at hp_c
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap] at hp_c
    cases cOpt with
    | none =>
      rcases hp_c with ⟨p, hp, hfp⟩
      have hna : p.isActiveProj = false := Bool.eq_false_iff.mpr (hno.2 p hp)
      cases p with
      | projBorrows _ _ _ =>
        dsimp only [substGAbsProjDedup?] at hfp
        split at hfp <;> cases hfp; rfl
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [GAbsProj.isActiveProj] at hna
    | some c =>
      rcases hp_c with ⟨p, hp, hfp⟩
      have hna : p.isActiveProj = false := Bool.eq_false_iff.mpr (hno.2 p hp)
      cases p with
      | projBorrows _ _ _ =>
        dsimp only [substGAbsProjAt?] at hfp
        split at hfp <;> cases hfp; rfl
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [GAbsProj.isActiveProj] at hna

theorem lowerReleaseValsAuxFanout_sound {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {A_isFannedOut : Bool} {A_projs : List GAbsProj} (projs_c : List LLBCSharp.AbsProj)
    (hnoAct : A_projs.any GAbsProj.isActiveProj = false)
    (hprojs_c : ∀ σ, A_projs.any (fun p => p.containsSym σ) = false → (projs_c.any fun p => p.symId == σ) = false)
    {remWaitsIds tailIds : List LLBCSharp.AbsId} :
    ∀ {Ω_g Ω_g' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)}
      {Ω_c : LLBCSharp.State} (hrel : ReleaseAbsValsGen tps Ω_g vs Ω_g' rels),
      hrel.validFanout A_isFannedOut A_projs tps θ →
      hrel.freshForProjsGen A_projs →
      ValsTailRel tps θ A_isFannedOut A_projs remWaitsIds tailIds Ω_g Ω_c →
      let (ps, nps, sps, Ω_mid_c) := lowerReleaseValsAuxFanout θ Ω_c hrel
      LLBCSharp.ReleaseAbsValsNestedI projs_c Ω_c (vs.map (substGValWith false (fun _ => 0) θ)) Ω_mid_c ps nps sps ∧
      ValsTailRel tps θ A_isFannedOut A_projs remWaitsIds tailIds Ω_g' Ω_mid_c ∧
      Ω_mid_c.abs.map LLBCSharp.RegionAbs.waitsOn = Ω_c.abs.map LLBCSharp.RegionAbs.waitsOn
  | _, _, _, _, _, .nil _, _, _, htail =>
    ⟨.nil _, htail, rfl⟩
  | _, _, _, _, Ω_c, .plain hplain hrest, hv, hfp, htail => by
    obtain ⟨ih1, ih2, ih3⟩ := lowerReleaseValsAuxFanout_sound hval projs_c hnoAct hprojs_c hrest hv hfp htail
    exact ⟨.plain (substGValWith_hasNoLoansOrBorrows_of_hasNoLoansOrBorrows false (fun _ => 0) θ hplain) ih1,
      ih2, ih3⟩
  | Ω_g, _, _, _, Ω_c, .sharedBorrow (ℓ := ℓ) (τ := τ) (u := u) hfresh hrest, hv, hfp, htail => by
    dsimp only [lowerReleaseValsAuxFanout, substGValWith, List.map_cons]
    have hfresh_c : Ω_c (.unnamed u) = none := by
      rw [htail.1 (.unnamed u)]
      dsimp only [substGStateFanout]
      rw [substGStateFanoutWith_lookupIdent?, hfresh]; rfl
    have htail' := valsTailRel_set htail (.unnamed u) (.borrowShr ℓ τ)
    obtain ⟨ih1, ih2, ih3⟩ := lowerReleaseValsAuxFanout_sound hval projs_c hnoAct hprojs_c hrest hv hfp htail'
    exact ⟨.sharedBorrow hfresh_c ih1, ih2, ih3⟩
  | Ω_g, _, _, _, Ω_c, .mutBorrow (ℓ := ℓ) (v' := v') (u := u) (σ := σ) (τ := τ)
      hfreshAnon hfreshSym hnonNested hsize hty hv' hnr hrest, hv, hfp, htail => by
    dsimp only [lowerReleaseValsAuxFanout, substGValWith, List.map_cons]
    have hfreshAnon_c : Ω_c (.unnamed u) = none := by
      rw [htail.1 (.unnamed u)]
      dsimp only [substGStateFanout]
      rw [substGStateFanoutWith_lookupIdent?, hfreshAnon]; rfl
    have hfreshSym_c := valsTailRel_freshSym htail hfreshSym hv.1
    have htail' := valsTailRel_set htail (.unnamed u) (.borrowMut ℓ (.sym σ τ))
    obtain ⟨ih1, ih2, ih3⟩ := lowerReleaseValsAuxFanout_sound hval projs_c hnoAct hprojs_c hrest hv.2 hfp htail'
    have hb' : (substGTySym θ τ).hasBorrows = false := substGTySym_hasBorrows_false_multi hval hnonNested
    have hnr' : (substGTySym θ τ).noRawPtrRegions = true := substGTySym_noRawPtrRegions_of_gen_multi hval τ hnr hnonNested
    have hty_eq : (substGValWith false (fun _ => 0) θ v').ty = substGTySym θ τ :=
      eq_of_eqUpToRegions_of_hasBorrows_false
        (LLBCSharp.EqUpToRegions.trans (substGValWith_ty false (fun _ => 0) θ v')
          (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ)) hb' hnr'
    have hrel' : LLBCSharp.ReleaseAbsValsNestedI projs_c Ω_c
        (LLBCSharp.Val.borrowMut ℓ (substGValWith false (fun _ => 0) θ v') :: _) _ _ _ _ :=
      LLBCSharp.ReleaseAbsValsNestedI.mutBorrow hfreshAnon_c hfreshSym_c ih1
        (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsize))
        hty_eq
        (substGValWith_isPlainOrIgnored_of_isPlainOrIgnored false (fun _ => 0) θ hv')
        (by simp [hb'])
    exact ⟨hrel', ih2, ih3⟩
  | Ω_g, _, _, _, Ω_c, .mutBorrowPending (ℓ := ℓ) (u := u) (σ_new := σ_new) (τ_in := τ_in)
      _ hshape hnoRef hexpBor hfreshAnon hfreshSym hrest, hv, hfp, htail => by
    dsimp only [lowerReleaseValsAuxFanout, substGValWith, List.map_cons]
    have hfreshAnon_c : Ω_c (.unnamed u) = none := by
      rw [htail.1 (.unnamed u)]
      dsimp only [substGStateFanout]
      rw [substGStateFanoutWith_lookupIdent?, hfreshAnon]; rfl
    have hfreshSym_c := valsTailRel_freshSym htail hfreshSym (fun _ => hfp.1)
    by_cases htb : (substGTySym θ τ_in).hasBorrows = true
    · simp only [htb, ↓reduceIte]
      have htail1 := valsTailRel_set htail (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))
      have htail2 := valsTailRel_resolvePendingLoanProjs htail1 (σ_new := σ_new) (hv.1 htb)
      obtain ⟨ih1, ih2, ih3⟩ := lowerReleaseValsAuxFanout_sound hval projs_c hnoAct hprojs_c hrest hv.2 hfp.2 htail2
      simp only [substGValWith, Bool.false_eq_true, ↓reduceIte, htb] at ih1 ih2 ih3
      have hshape' := substGTySym_nestedMutShapeOk_of_gen_multi hval hshape
      have hnoRef' := substGTySym_noRefInRef_of_gen_multi hval hnoRef
      have hrel' := LLBCSharp.ReleaseAbsValsNestedI.mutBorrowPending htb hshape' hfreshAnon_c hfreshSym_c ih1
        (hprojs_c σ_new hfp.1) hnoRef'
      refine ⟨hrel', ih2, ?_⟩
      simpa [LLBCSharp.State.resolvePendingLoanProjs, LLBCSharp.State.set, Function.comp_def] using ih3
    · have htbf : (substGTySym θ τ_in).hasBorrows = false := Bool.eq_false_iff.mpr htb
      simp only [htbf, Bool.false_eq_true, ↓reduceIte]
      have hexpF : τ_in.hasExplicitBorrowsGen = false :=
        Bool.eq_false_iff.mpr (fun ht => htb (hasExplicitBorrowsGen_imp_substGTySym θ ht))
      have hnoPend : ∀ B ∈ (Ω_g.setIdent (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))).abs,
          ∀ τ R, GAbsProj.pendingProjLoans ℓ τ R ∉ B.projs := by
        intro B hB τ R
        have hB' : B ∈ Ω_g.abs := hB
        rcases hexpBor with hExp | hNo
        · rw [hexpF] at hExp; cases hExp
        · exact hNo B hB' τ R
      have htail1 := valsTailRel_set htail (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))
      have htail2 : ValsTailRel tps θ A_isFannedOut A_projs remWaitsIds tailIds
          ((Ω_g.setIdent (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ σ_new)
          (Ω_c.set (.unnamed u) (.borrowMut ℓ (.sym σ_new (substGTySym θ τ_in)))) := by
        refine ⟨fun q => ?_, ?_, htail1.2.2⟩
        · dsimp only [substGStateFanout]
          rw [substGStateFanoutWith_resolvePendingLoanProjs_of_noPending false (fun _ => 0) tps θ hnoPend]
          simpa [substGStateFanout, substGValWith, htbf] using htail1.1 q
        · dsimp only [substGStateFanout]
          rw [substGStateFanoutWith_resolvePendingLoanProjs_of_noPending false (fun _ => 0) tps θ hnoPend]
          simpa [substGStateFanout, substGValWith, htbf] using htail1.2.1
      obtain ⟨ih1, ih2, ih3⟩ := lowerReleaseValsAuxFanout_sound hval projs_c hnoAct hprojs_c hrest hv.2 hfp.2 htail2
      have hrel' : LLBCSharp.ReleaseAbsValsNestedI projs_c Ω_c
          (LLBCSharp.Val.borrowMut ℓ (.ignored (substGTySym θ τ_in)) :: _) _ _ _ _ :=
        LLBCSharp.ReleaseAbsValsNestedI.mutBorrow hfreshAnon_c hfreshSym_c ih1 rfl rfl rfl (by simp [htbf])
      refine ⟨hrel', ih2, ?_⟩
      simpa [LLBCSharp.State.set] using ih3

private theorem list_countP_filter_le_reorg {α : Type} (p q : α → Bool) :
    ∀ xs : List α, (xs.filter q).countP p ≤ xs.countP p
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := list_countP_filter_le_reorg p q xs
    cases hq : q x <;> cases hp : p x <;> simp [hq, hp] <;> omega

private theorem list_countP_pos_of_mem_reorg {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {x : α}, x ∈ xs → p x = true → 1 ≤ xs.countP p
  | [], _, h, _ => by cases h
  | y :: ys, x, h, hp => by
    simp only [List.countP_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · simp [hp]
    · have := list_countP_pos_of_mem_reorg p hmem hp; omega

theorem state_findAbs?_eq_some_of_mem_reorg {Ω : LLBCSharp.State} {aid : LLBCSharp.AbsId}
    {B : LLBCSharp.RegionAbs} (huniq : Ω.UniqueAbsAt aid) (hmem : B ∈ Ω.abs) (hid : B.absId = aid) :
    Ω.findAbs? aid = some B := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.findAbs?] at huniq ⊢
  generalize hxs : Ω.abs = xs at huniq hmem
  clear hxs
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
        have := list_countP_pos_of_mem_reorg (fun D : LLBCSharp.RegionAbs => D.absId == aid)
          hmem_cs (beq_iff_eq.mpr hid)
        omega

theorem state_uniqueAbsAt_removeAbs {Ω : LLBCSharp.State} {cid x : LLBCSharp.AbsId}
    (h : Ω.UniqueAbsAt x) : (Ω.removeAbs cid).UniqueAbsAt x := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.removeAbs] at *
  exact Nat.le_trans (list_countP_filter_le_reorg _ _ _) h

theorem state_uniqueAbsAt_updateAbsProjs {Ω : LLBCSharp.State} {cid x : LLBCSharp.AbsId}
    {projs' : List LLBCSharp.AbsProj} (h : Ω.UniqueAbsAt x) :
    (Ω.updateAbsProjs cid projs').UniqueAbsAt x := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.updateAbsProjs] at *
  rw [List.countP_map]
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  congr 1; funext B
  dsimp only [Function.comp_def]
  by_cases hbc : B.absId == cid <;> simp [hbc]

theorem state_uniqueAbsAt_removeWaitsOnAll {Ω : LLBCSharp.State} {cid x : LLBCSharp.AbsId}
    (h : Ω.UniqueAbsAt x) : (Ω.removeWaitsOnAll cid).UniqueAbsAt x := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.removeWaitsOnAll] at *
  rw [List.countP_map]; exact h

theorem foldl_removeAbs_eq_reorg (S : LLBCSharp.State) (cids : List LLBCSharp.AbsId) :
    cids.foldl LLBCSharp.State.removeAbs S =
      { S with abs := S.abs.filter (fun B => !cids.contains B.absId) } := by
  induction cids generalizing S with
  | nil =>
    apply LLBCSharp.State.ext
    · intro _; rfl
    · dsimp only [List.foldl_nil]
      symm
      rw [List.filter_eq_self]
      intro _ _; rfl
  | cons cid rest ih =>
    simp only [List.foldl_cons, ih, LLBCSharp.State.removeAbs]
    congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro B _
    simp only [bne]
    by_cases h1 : B.absId = cid <;> by_cases h2 : B.absId ∈ rest <;> simp [h1, h2]

theorem zipIdx_drop1_map_fanoutIds (A : GRegionAbs) (tps : List TyParamDecl) (θ : TySubst)
    (hner : A.isErased tps θ = false) :
    (if A.isFannedOut then (A.fanoutRegions tps θ).zipIdx.drop 1 else []).map
        (fun (_, idx) => fanoutAbsId A.absId idx) =
      (A.fanoutIds tps θ).drop 1 := by
  by_cases hf : A.isFannedOut = true
  · simp only [hf, ↓reduceIte, GRegionAbs.fanoutIds, GRegionAbs.fanoutCount, hner, Bool.false_eq_true]
    have h1 : ∀ (xs : List LLBC.RegionVar) (k : Nat),
        (xs.zipIdx k).map (fun (_, idx) => fanoutAbsId A.absId idx) =
          (List.range xs.length).map (fun j => fanoutAbsId A.absId (k + j)) := by
      intro xs
      induction xs with
      | nil => intro k; simp [List.zipIdx]
      | cons x xs ih =>
        intro k
        simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.range_succ_eq_map,
          Nat.add_zero, List.map_map, Function.comp_def, List.cons.injEq, true_and]
        rw [ih (k + 1)]
        apply List.map_congr_left
        intro j _
        congr 1; omega
    rw [List.map_drop, h1 (A.fanoutRegions tps θ) 0]
    simp
  · have hff : A.isFannedOut = false := Bool.eq_false_iff.mpr hf
    simp [hff, GRegionAbs.fanoutIds, GRegionAbs.fanoutCount, hner]

theorem mem_zipIdx_reorg {α : Type} :
    ∀ (xs : List α) (k : Nat) (x : α) (i : Nat),
      (x, i) ∈ xs.zipIdx k → k ≤ i ∧ i < k + xs.length ∧ xs[i - k]? = some x
  | [], k, x, i, h => by simp at h
  | y :: ys, k, x, i, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hmem
    · exact ⟨Nat.le_refl _, by simp, by simp⟩
    · have ⟨h1, h2, h3⟩ := mem_zipIdx_reorg ys (k + 1) x i hmem
      refine ⟨by omega, by simp; omega, ?_⟩
      have hpos : i - k = (i - (k + 1)) + 1 := by omega
      rw [hpos]
      simpa using h3

theorem fanoutIds_cons_drop1 {tps : List TyParamDecl} {θ : TySubst} {A : GRegionAbs}
    (hner : A.isErased tps θ = false) :
    A.fanoutIds tps θ = fanoutAbsId A.absId 0 :: (A.fanoutIds tps θ).drop 1 := by
  have hpos := GRegionAbs.fanoutCount_pos_of_not_erased (tps := tps) (θ := θ) hner
  cases hcnt : A.fanoutCount tps θ with
  | zero => rw [hcnt] at hpos; cases hpos
  | succ n => simp [GRegionAbs.fanoutIds, hcnt, List.range_succ_eq_map, Function.comp_def]

theorem valsTailRel_init_rem0 {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {A : GRegionAbs} (hA : Ω.lookupAbs? A.absId = some A)
    (huniq : Ω.UniqueAbsAt A.absId) (hner : A.isErased tps θ = false)
    (hnoLoans : A.hasNoActiveLoans = true)
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
    (hadj : PipePairsAdjacent Ω.abs) (remWaitsIds : List LLBCSharp.AbsId)
    (hremW : remWaitsIds = [] ∧ (∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn) ∨
      remWaitsIds = A.fanoutIds tps θ) :
    let Ω₀ := substGStateFanout tps θ Ω
    let Ω_rem0 := Ω₀.removeAbs (fanoutAbsId A.absId 0)
    ValsTailRel tps θ A.isFannedOut A.projs remWaitsIds ((A.fanoutIds tps θ).drop 1)
      (Ω.removeAbs A.absId) Ω_rem0 := by
  intro Ω₀ Ω_rem0
  have hsub := substGStateFanoutWith_removeAbs_removeWaitsOnAll false (fun _ => 0) tps θ
    hA huniq hnoEdgeOut hadj
  have hcons := fanoutIds_cons_drop1 hner
  refine ⟨fun id => ?_, ?_, ?_⟩
  · dsimp only [Ω_rem0, Ω₀, substGStateFanout] at *
    rw [hsub, foldl_removeAbs_eq_reorg, foldl_removeWaitsOnAll_eq]; rfl
  · dsimp only [Ω_rem0, Ω₀, substGStateFanout] at *
    rw [hsub]
    have hfold_comm : ∀ (S : LLBCSharp.State) (cids : List LLBCSharp.AbsId) (cid : LLBCSharp.AbsId),
        (cids.foldl LLBCSharp.State.removeWaitsOnAll S).removeAbs cid =
          cids.foldl LLBCSharp.State.removeWaitsOnAll (S.removeAbs cid) := by
      intro S cids cid
      rw [foldl_removeWaitsOnAll_eq, foldl_removeWaitsOnAll_eq]
      apply LLBCSharp.State.ext
      · intro _; rfl
      · dsimp only [LLBCSharp.State.removeAbs]
        induction S.abs with
        | nil => rfl
        | cons B Bs ih =>
          simp only [List.map_cons, List.filter_cons]
          have hid : ({ B with waitsOn := B.waitsOn.filter (fun w => !cids.contains w) } :
              LLBCSharp.RegionAbs).absId = B.absId := rfl
          rw [hid]
          cases hne : B.absId != cid
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
          · simp only [↓reduceIte, List.map_cons, List.cons.injEq, true_and]
            exact ih
    have hfold_w : remWaitsIds.foldl LLBCSharp.State.removeWaitsOnAll
          ((substGStateFanoutWith false (fun _ => 0) tps θ Ω).removeAbs (fanoutAbsId A.absId 0)) =
        ((A.fanoutIds tps θ).foldl LLBCSharp.State.removeWaitsOnAll
          (substGStateFanoutWith false (fun _ => 0) tps θ Ω)).removeAbs (fanoutAbsId A.absId 0) := by
      rcases hremW with ⟨rfl, hnoWait⟩ | rfl
      · have hself : (A.fanoutIds tps θ).foldl LLBCSharp.State.removeWaitsOnAll
            (substGStateFanoutWith false (fun _ => 0) tps θ Ω) =
            substGStateFanoutWith false (fun _ => 0) tps θ Ω := by
          clear hfold_comm hsub
          suffices ∀ n, ((List.range n).map (fanoutAbsId A.absId)).foldl LLBCSharp.State.removeWaitsOnAll
              (substGStateFanoutWith false (fun _ => 0) tps θ Ω) =
              substGStateFanoutWith false (fun _ => 0) tps θ Ω from this _
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
              List.foldl_cons, List.foldl_nil, ih]
            exact substGStateFanoutWith_removeWaitsOnAll_eq_self false (fun _ => 0) tps θ hnoWait n
        rw [hself]; rfl
      · exact (hfold_comm _ _ _).symm
    rw [hfold_w]
    rw [foldl_removeAbs_eq_reorg]
    dsimp only [LLBCSharp.State.removeAbs]
    rw [List.filter_filter]
    apply List.filter_congr
    intro B _
    rw [hcons, List.contains_cons]
    simp [bne, Bool.and_comm]
  · intro Bc hBc htail
    have hmem₀ : Bc ∈ Ω₀.abs := by
      dsimp only [Ω_rem0, LLBCSharp.State.removeAbs] at hBc
      rw [List.mem_filter] at hBc; exact hBc.1
    have htailIds : Bc.absId ∈ (A.fanoutIds tps θ).drop 1 := by simpa using htail
    rw [GRegionAbs.fanoutIds] at htailIds
    have hfan_mem : ∃ idx, 1 ≤ idx ∧ idx < A.fanoutCount tps θ ∧ Bc.absId = fanoutAbsId A.absId idx := by
      obtain ⟨k, hk, hjk⟩ := List.mem_iff_getElem.mp htailIds
      have hlen : k < (List.map (fanoutAbsId A.absId) (List.range (A.fanoutCount tps θ))).length - 1 := by
        simpa using hk
      rw [List.getElem_drop, List.getElem_map, List.getElem_range] at hjk
      exact ⟨1 + k, Nat.le_add_right 1 k, by simp at hlen; omega, hjk.symm⟩
    rcases hfan_mem with ⟨idx, hidx1, hidxLt, hBcId⟩
    have hfind := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hner hidxLt
    have huniqC := substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq idx
    have hBc_find : Ω₀.findAbs? (fanoutAbsId A.absId idx) = some Bc :=
      state_findAbs?_eq_some_of_mem_reorg huniqC hmem₀ hBcId
    dsimp only [Ω₀, substGStateFanout] at hBc_find
    rw [hBc_find] at hfind
    by_cases hf : A.isFannedOut = true
    · simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hf] at hfind
      have hfind' := hfind.symm
      rw [List.getElem?_map, Option.map_eq_some_iff] at hfind'
      rcases hfind' with ⟨⟨c, idx'⟩, hzip, hBc_eq⟩
      rw [List.getElem?_zipIdx] at hzip
      cases hget : (A.fanoutRegions tps θ)[idx]? with
      | none => simp [hget] at hzip
      | some c0 =>
        simp only [hget, Option.map_some, Nat.zero_add, Option.some.injEq, Prod.mk.injEq] at hzip
        rcases hzip with ⟨rfl, rfl⟩
        subst hBc_eq
        have hne0 : (idx == 0) = false := beq_false_of_ne (by omega)
        simp only [GRegionAbs.hasNoActiveLoans, Bool.and_eq_true, Bool.not_eq_true',
          List.all_eq_true, List.any_eq_false] at hnoLoans
        refine ⟨?_, ?_, ?_⟩
        · simp [substGRegionAbsOne, fanoutExtraVals, hne0]
        · intro σ hsym
          simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
            LLBCSharp.RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true,
            substGRegionAbsOne, fanoutExtraVals, hne0, Bool.false_eq_true, ↓reduceIte,
            fanoutMappedProjs] at hsym
          rcases hsym with ⟨p_c, hp_c, hpsym⟩ | ⟨p_c, hp_c, hpsym⟩
          · simp at hp_c
          · rw [List.mem_filterMap] at hp_c
            rcases hp_c with ⟨p, hp, hfp⟩
            have hna : p.isActiveProj = false := Bool.eq_false_iff.mpr (hnoLoans.2 p hp)
            cases p with
            | projBorrows σ' _ _ =>
              dsimp only [substGAbsProjAt?] at hfp
              split at hfp <;> cases hfp
              simp only [LLBCSharp.AbsProj.containsSym, beq_iff_eq] at hpsym
              exact ⟨hf, List.any_eq_true.mpr ⟨_, hp, by simp [GAbsProj.containsSym, hpsym]⟩⟩
            | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
              simp [GAbsProj.isActiveProj] at hna
        · intro ℓ τ R hmem
          dsimp only [substGRegionAbsOne, fanoutMappedProjs] at hmem
          simp only [Bool.false_eq_true, ↓reduceIte] at hmem
          rw [List.mem_filterMap] at hmem
          rcases hmem with ⟨p, hp, hfp⟩
          have hna : p.isActiveProj = false := Bool.eq_false_iff.mpr (hnoLoans.2 p hp)
          cases p with
          | projBorrows _ _ _ =>
            dsimp only [substGAbsProjAt?] at hfp
            split at hfp <;> cases hfp
          | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            simp [GAbsProj.isActiveProj] at hna
    · have hcnt1 : A.fanoutCount tps θ = 1 := by
        simp [GRegionAbs.fanoutCount, hner, Bool.eq_false_iff.mpr hf]
      omega

theorem lowerEndAbsTailCont_sound {E : Effect} {R : Type}
    (aid : LLBCSharp.AbsId) (rest : List (LLBC.RegionVar × Nat)) (Ω_curr : LLBCSharp.State)
    (huniqAll : ∀ x, Ω_curr.UniqueAbsAt x)
    (hfind : ∀ p ∈ rest, ∃ Ac, Ω_curr.findAbs? (fanoutAbsId aid p.2) = some Ac ∧
      Ac.vals = [] ∧ Ac.projs = [] ∧ Ac.waitsOn = [] ∧ Ac.hasNoActiveLoans = true ∧
      Ac.isStatic = false)
    (hnoWait : ∀ p ∈ rest, ∀ B ∈ Ω_curr.abs, fanoutAbsId aid p.2 ∉ B.waitsOn)
    (hnodup : (rest.map Prod.snd).Nodup)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.ReorgITree Ω_curr
      ((rest.map (fun p => fanoutAbsId aid p.2)).foldl LLBCSharp.State.removeAbs Ω_curr)
      k (lowerEndAbsTailCont aid Ω_curr rest k) := by
  induction rest generalizing Ω_curr with
  | nil =>
    simpa [lowerEndAbsTailCont] using LLBCSharp.ReorgITreeM.none
  | cons hd rest ih =>
    rcases hd with ⟨c, idx⟩
    obtain ⟨Ac, hAc, hvals, hprojs, hwaits, hnoLoans, hnotStatic⟩ := hfind (c, idx) List.mem_cons_self
    dsimp only [lowerEndAbsTailCont]
    rw [hAc]
    let Ω_rem := Ω_curr.removeAbs (fanoutAbsId aid idx)
    have hAcId : Ac.absId = fanoutAbsId aid idx :=
      beq_iff_eq.mp (List.find?_some (p := fun B : LLBCSharp.RegionAbs => B.absId == fanoutAbsId aid idx) hAc)
    have hrem_wait : Ω_rem.removeWaitsOnAll (fanoutAbsId aid idx) = Ω_rem := by
      apply LLBCSharp.State.ext
      · intro _; rfl
      · dsimp only [LLBCSharp.State.removeWaitsOnAll, Ω_rem, LLBCSharp.State.removeAbs]
        apply list_map_eq_self_reorg
        intro B hB
        rw [List.mem_filter] at hB
        have hnw : fanoutAbsId aid idx ∉ B.waitsOn := hnoWait (c, idx) List.mem_cons_self B hB.1
        have hflt : B.waitsOn.filter (· != fanoutAbsId aid idx) = B.waitsOn := by
          rw [List.filter_eq_self]
          intro w hw; simp [ne_of_mem_of_not_mem hw hnw]
        dsimp only [LLBCSharp.RegionAbs.removeWaitsOn]
        rw [hflt]
    have hstep : LLBCSharp.ReorgITree Ω_curr Ω_rem
        (lowerEndAbsTailCont aid Ω_rem rest k)
        (LLBCSharp.applyReorgEndAbsNestedITree Ac Ω_rem.abs Ω_rem [] [] []
          (lowerEndAbsTailCont aid Ω_rem rest k)) := by
      have hstep' := LLBCSharp.ReorgITreeM.endAbstractionNested (.inr rfl)
        (by simpa [hAcId] using hAc) hnoLoans hwaits
        (by rw [hvals]; exact .nil _) (by rw [hprojs]; exact .nil _)
        (.nil (k := lowerEndAbsTailCont aid Ω_rem rest k))
        (by simpa [hAcId] using huniqAll (fanoutAbsId aid idx))
        hnotStatic
      dsimp only [Ω_rem] at hrem_wait hstep' ⊢
      rw [hAcId, hrem_wait] at hstep'
      exact hstep'
    have hnd : (rest.map Prod.snd).Nodup := (List.nodup_cons.mp hnodup).2
    have hnotin : idx ∉ rest.map Prod.snd := (List.nodup_cons.mp hnodup).1
    have ih := ih Ω_rem
      (fun x => state_uniqueAbsAt_removeAbs (huniqAll x))
      (fun p hp => by
        obtain ⟨Ap, hAp, hAp_rest⟩ := hfind p (List.mem_cons_of_mem _ hp)
        have hne : fanoutAbsId aid p.2 ≠ fanoutAbsId aid idx := by
          intro hEq
          exact hnotin ((fanoutAbsId_inj hEq).2 ▸ List.mem_map_of_mem hp)
        exact ⟨Ap, by rwa [LLBCSharp.State.findAbs?_removeAbs_ne _ hne], hAp_rest⟩)
      (fun p hp B hB => by
        dsimp only [Ω_rem, LLBCSharp.State.removeAbs] at hB
        rw [List.mem_filter] at hB
        exact hnoWait p (List.mem_cons_of_mem _ hp) B hB.1)
      hnd
    exact LLBCSharp.ReorgITreeM.seq hstep ih

theorem uniq_lowerReleaseValsAuxFanout
    {tps : List TyParamDecl} (θ : TySubst)
    {Ω_g Ω_g' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)} {Ω_c : LLBCSharp.State}
    (hr : ReleaseAbsValsGen tps Ω_g vs Ω_g' rels)
    (hu : ∀ x, Ω_c.UniqueAbsAt x) :
    ∀ x, (lowerReleaseValsAuxFanout θ Ω_c hr).2.2.2.UniqueAbsAt x := by
  induction hr generalizing Ω_c with
  | nil _ => exact hu
  | plain _ _ ih => exact ih hu
  | sharedBorrow _ _ ih =>
    exact ih (fun y => by simpa [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.set] using hu y)
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    exact ih (fun y => by simpa [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.set] using hu y)
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    dsimp only [lowerReleaseValsAuxFanout]
    split
    · exact ih (fun y => by
        have hy := hu y
        dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.resolvePendingLoanProjs,
          LLBCSharp.State.set] at hy ⊢
        rw [List.countP_map]
        exact hy)
    · exact ih (fun y => by simpa [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.set] using hu y)

theorem uniqueAbsAt_substGStateFanout
    {tps : List TyParamDecl} (θ : TySubst) {Ω : GState}
    (huniqAll : ∀ aid, Ω.UniqueAbsAt aid) :
    ∀ x, (substGStateFanout tps θ Ω).UniqueAbsAt x := by
  intro x
  dsimp only [substGStateFanout, LLBCSharp.State.UniqueAbsAt]
  rw [List.countP_eq_length_filter]
  have hperm := substGAbsListFanoutAux_perm_flatMap false (fun _ => 0) tps θ
    (mkFanoutMeta tps θ Ω.abs) Ω.abs
  by_cases hx : ∃ B ∈ (substGStateFanoutWith false (fun _ => 0) tps θ Ω).abs, B.absId = x
  · rcases hx with ⟨Bx, hBx, rfl⟩
    dsimp only [substGStateFanoutWith, substGAbsListFanout] at hBx
    have hmem_flat : Bx ∈ (Ω.abs.flatMap (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs))) :=
      hperm.mem_iff.mp hBx
    rw [List.mem_flatMap] at hmem_flat
    rcases hmem_flat with ⟨Bg, _, hBxs⟩
    have hidx_ex : ∃ j, Bx.absId = fanoutAbsId Bg.absId j := by
      by_cases hger : Bg.isErased tps θ = true
      · simp [substGRegionAbsFanout?, hger] at hBxs
      · have hgner : Bg.isErased tps θ = false := Bool.eq_false_iff.mpr hger
        by_cases hgf : Bg.isFannedOut = true
        · simp only [substGRegionAbsFanout?, hgner, Bool.false_eq_true, ↓reduceIte, hgf,
            List.mem_map] at hBxs
          rcases hBxs with ⟨⟨_, j⟩, _, rfl⟩
          exact ⟨j, rfl⟩
        · simp only [substGRegionAbsFanout?, hgner, Bool.false_eq_true, ↓reduceIte,
            Bool.eq_false_iff.mpr hgf, List.mem_singleton] at hBxs
          subst hBxs; exact ⟨0, rfl⟩
    rcases hidx_ex with ⟨j, hEqj⟩
    have hu_c := substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ (huniqAll Bg.absId) j
    simpa [LLBCSharp.State.UniqueAbsAt, hEqj, List.countP_eq_length_filter] using hu_c
  · rw [List.filter_eq_nil_iff.mpr (fun B hB hb => hx ⟨B, hB, beq_iff_eq.mp hb⟩)]
    simp

theorem findAbs?_lowerReleaseValsAuxFanout
    {tps : List TyParamDecl} (θ : TySubst)
    {Ω_g Ω_g' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)} {Ω_c : LLBCSharp.State}
    (hr : ReleaseAbsValsGen tps Ω_g vs Ω_g' rels)
    {cid : LLBCSharp.AbsId} {Ac : LLBCSharp.RegionAbs}
    (hfc : Ω_c.findAbs? cid = some Ac)
    (hnoPend : ∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∉ Ac.projs) :
    (lowerReleaseValsAuxFanout θ Ω_c hr).2.2.2.findAbs? cid = some Ac := by
  induction hr generalizing Ω_c with
  | nil _ => exact hfc
  | plain _ _ ih => exact ih hfc
  | sharedBorrow _ _ ih => exact ih (by simpa [LLBCSharp.State.findAbs?, LLBCSharp.State.set] using hfc)
  | mutBorrow _ _ _ _ _ _ _ _ ih => exact ih (by simpa [LLBCSharp.State.findAbs?, LLBCSharp.State.set] using hfc)
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    dsimp only [lowerReleaseValsAuxFanout]
    split
    · apply ih
      clear ih
      dsimp only [LLBCSharp.State.findAbs?, LLBCSharp.State.resolvePendingLoanProjs, LLBCSharp.State.set] at hfc ⊢
      generalize hxs : Ω_c.abs = xs at hfc
      clear hxs
      induction xs with
      | nil => cases hfc
      | cons B Bs ih_xs =>
        simp only [List.find?_cons, List.map_cons] at hfc ⊢
        have hid : ∀ f, ({ B with projs := f } : LLBCSharp.RegionAbs).absId = B.absId := fun _ => rfl
        rw [hid _]
        cases hbeq : B.absId == cid
        · simp only [hbeq] at hfc ⊢; exact ih_xs hfc
        · simp only [hbeq] at hfc ⊢
          simp only [Option.some.injEq] at hfc
          subst hfc
          have hmap : ∀ {ps : List LLBCSharp.AbsProj} {ℓp σp},
              (∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∉ ps) →
              ps.map (LLBCSharp.AbsProj.resolvePendingLoan ℓp σp) = ps := by
            intro ps ℓp σp hnp
            induction ps with
            | nil => rfl
            | cons p ps ihp =>
              rw [List.map_cons, ihp (fun ℓ τ R hm => hnp ℓ τ R (List.mem_cons_of_mem p hm))]
              congr 1
              cases p with
              | pendingProjLoans ℓ' τ' R' => exact False.elim (hnp ℓ' τ' R' (List.mem_cons_self ..))
              | projBorrows _ _ _ | projLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
          rw [hmap hnoPend]
    · exact ih (by simpa [LLBCSharp.State.findAbs?, LLBCSharp.State.set] using hfc)

theorem nodup_tailZip_fanout
    (A : GRegionAbs) (tps : List TyParamDecl) (θ : TySubst) :
    ((if A.isFannedOut = true then (A.fanoutRegions tps θ).zipIdx.drop 1 else []).map Prod.snd).Nodup := by
  by_cases hf : A.isFannedOut = true
  · have hmap : (((A.fanoutRegions tps θ).zipIdx 0).map Prod.snd) =
        List.range (A.fanoutRegions tps θ).length := by
      generalize hxs : A.fanoutRegions tps θ = xs
      clear hxs
      suffices ∀ (k : Nat) (ys : List LLBC.RegionVar),
          ((ys.zipIdx k).map Prod.snd) = (List.range ys.length).map (k + ·) by
        simpa using this 0 xs
      intro k ys
      induction ys generalizing k with
      | nil => simp [List.zipIdx]
      | cons y ys ih =>
        simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.range_succ_eq_map,
          List.map_map, Function.comp_def, Nat.add_zero, List.cons.injEq, true_and]
        rw [ih (k + 1)]
        apply List.map_congr_left
        intro j _; omega
    rw [show (((if A.isFannedOut = true then (A.fanoutRegions tps θ).zipIdx.drop 1 else []).map Prod.snd)) =
        ((A.fanoutRegions tps θ).zipIdx.map Prod.snd).drop 1 from by simp [hf]]
    rw [hmap]
    exact List.Pairwise.drop List.nodup_range
  · simp [Bool.eq_false_iff.mpr hf]

theorem reorgGen_endAbstraction_fanout_sound {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω' : GState} {A : GRegionAbs} {rels : List (LLBCSharp.Unnamed × GVal)}
    (hA : Ω.lookupAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = true)
    (hwaits : A.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
    (hrel : ReleaseAbsValsGen tps (Ω.removeAbs A.absId) A.vals Ω' rels)
    (hprojs : A.projs = [])
    (huniq : Ω.UniqueAbsAt A.absId)
    (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false)
    (her : ErasedAbsEmptyVals tps θ Ω)
    (huniqAll : ∀ aid, Ω.UniqueAbsAt aid)
    (hadj : PipePairsAdjacent Ω.abs)
    (hv : (ReorgGen.endAbstraction hA hnoLoans hwaits hnoWaiter hnoEdgeOut hrel hprojs huniq hnotStatic).validFanout false tps θ)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.ReorgITree
      (substGStateFanout tps θ Ω) (substGStateFanout tps θ Ω') k
      (lowerReorgGenContFanout tps θ
        (ReorgGen.endAbstraction hA hnoLoans hwaits hnoWaiter hnoEdgeOut hrel hprojs huniq hnotStatic) k) := by
  dsimp only [lowerReorgGenContFanout]
  by_cases herA : A.isErased tps θ = true
  · simp only [herA, ↓reduceIte]
    have hAmem := List.mem_of_find?_eq_some hA
    obtain ⟨hvals, _⟩ := her A hAmem herA
    rw [hvals] at hrel
    have hnil : ∀ {Ω₀ Ω₁ : GState} {rels}, ReleaseAbsValsGen tps Ω₀ [] Ω₁ rels → Ω₁ = Ω₀ := by
      intro _ _ _ hr; cases hr; rfl
    obtain rfl := hnil hrel
    rw [substGStateFanout_removeAbs_of_erased_clean tps θ hA huniq herA hadj]
    exact LLBCSharp.ReorgITreeM.none
  · have hner : A.isErased tps θ = false := Bool.eq_false_iff.mpr herA
    simp only [hner, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hv_rel, hshr_ok⟩ := hv hner
    have hcnt_pos := GRegionAbs.fanoutCount_pos_of_not_erased (tps := tps) (θ := θ) hner
    have hfind0 := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hner hcnt_pos
    cases hget0 : (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A)[0]? with
    | none =>
      have hlen : (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A).length =
          A.fanoutCount tps θ := by
        by_cases hf : A.isFannedOut = true <;>
          simp [substGRegionAbsFanout?, GRegionAbs.fanoutCount, hner, hf]
      have hlt : 0 < (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A).length := by
        rw [hlen]; exact hcnt_pos
      have hle := List.getElem?_eq_none_iff.mp hget0
      omega
    | some Ac₀ =>
      rw [hget0] at hfind0
      have hfr_ns : (A.fanoutRegions tps θ).contains LLBCSharp.staticRegion = false :=
        fanoutRegions_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnotStatic
      have hAc0_def : ∃ regs cOpt,
          regs.contains LLBCSharp.staticRegion = false ∧
          Ac₀ = substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A 0 regs cOpt := by
        by_cases hf : A.isFannedOut = true
        · simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hf,
            List.getElem?_map, Option.map_eq_some_iff] at hget0
          rcases hget0 with ⟨⟨c, idx⟩, hzip, rfl⟩
          rw [List.getElem?_zipIdx] at hzip
          cases h0 : (A.fanoutRegions tps θ)[0]? with
          | none => simp [h0] at hzip
          | some c0 =>
            simp only [h0, Option.map_some, Nat.zero_add, Option.some.injEq, Prod.mk.injEq] at hzip
            rcases hzip with ⟨rfl, rfl⟩
            have hc0_ns : [c0].contains LLBCSharp.staticRegion = false := by
              rw [Bool.eq_false_iff]; intro hm
              have hst : LLBCSharp.staticRegion = c0 := List.mem_singleton.mp (List.contains_iff_mem.mp hm)
              have hc0_mem := List.mem_of_getElem? h0
              rw [← hst] at hc0_mem
              exact Bool.noConfusion ((List.contains_iff_mem.mpr hc0_mem).symm.trans hfr_ns)
            exact ⟨[c0], some c0, hc0_ns, rfl⟩
        · have hff : A.isFannedOut = false := Bool.eq_false_iff.mpr hf
          simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hff,
            List.getElem?_cons_zero, Option.some.injEq] at hget0
          exact ⟨A.fanoutRegions tps θ, none, hfr_ns, hget0.symm⟩
      rcases hAc0_def with ⟨regs0, cOpt0, hregs0_ns, hAc0_eq⟩
      have hAc0_notStatic : Ac₀.isStatic = false := by
        rw [hAc0_eq]; dsimp only [substGRegionAbsOne, LLBCSharp.RegionAbs.isStatic]
        rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hregs0_ns; simp at hregs0_ns
      have hAc0_id : Ac₀.absId = fanoutAbsId A.absId 0 := by rw [hAc0_eq]; rfl
      have hAc0_vals : Ac₀.vals = A.vals.map (substGValWith false (fun _ => 0) θ) := by
        rw [hAc0_eq]; simp [substGRegionAbsOne, fanoutExtraVals]
      have hAc0_projs : Ac₀.projs = [] := by
        rw [hAc0_eq]; cases cOpt0 <;> simp [substGRegionAbsOne, fanoutMappedProjs, hprojs]
      have hAc0_waits : Ac₀.waitsOn = [] := by
        rw [hAc0_eq]; simp [substGRegionAbsOne, hwaits]
      have hAc0_noLoans : Ac₀.hasNoActiveLoans = true := by
        rw [hAc0_eq]; exact hasNoActiveLoans_of_substGRegionAbsOne _ hnoLoans 0 regs0 cOpt0
      dsimp only [substGStateFanout] at *
      rw [hfind0]
      dsimp only
      let Ω₀ := substGStateFanout tps θ Ω
      let Ω_rem0 := Ω₀.removeAbs (fanoutAbsId A.absId 0)
      have htail0 := valsTailRel_init_rem0 hA huniq hner hnoLoans hnoEdgeOut hadj [] (Or.inl ⟨rfl, hnoWaiter⟩)
      have hnoAct : A.projs.any GAbsProj.isActiveProj = false := by simp [hprojs]
      have hfp : hrel.freshForProjsGen A.projs := by
        clear htail0
        have hfr : ∀ {Ω_g Ω_g' : GState} {vs rels} (hr : ReleaseAbsValsGen tps Ω_g vs Ω_g' rels),
            A.projs = [] → hr.freshForProjsGen A.projs := by
          intro Ω_g Ω_g' vs rels hr hp0
          induction hr with
          | nil _ => trivial
          | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih => exact ih
          | mutBorrowPending _ _ _ _ _ _ _ ih => exact ⟨by simp [hp0], ih⟩
        exact hfr hrel hprojs
      have hvals := lowerReleaseValsAuxFanout_sound hval Ac₀.projs hnoAct (fun _ _ => by simp [hAc0_projs])
        hrel hv_rel hfp htail0
      rcases hvals with ⟨hrelI, htail_mid, hwaits_eq⟩
      rw [← hAc0_vals] at hrelI
      have hshr_some := bindShrReleasesITreeFanout?_isSome (E := E) (R := R) hshr_ok
      rw [Option.isSome_iff_exists] at hshr_some
      obtain ⟨K_shr, hK_shr⟩ := hshr_some
      have hK_eq : (bindShrReleasesITreeFanout? ((substGStateFanoutWith false (fun _ => 0) tps θ Ω).removeAbs (fanoutAbsId A.absId 0))
          (lowerReleaseValsAuxFanout θ ((substGStateFanoutWith false (fun _ => 0) tps θ Ω).removeAbs (fanoutAbsId A.absId 0)) hrel).2.2.1).getD id = K_shr := by
        rw [hK_shr]; rfl
      rw [hK_eq]
      let tailZip := if A.isFannedOut then (A.fanoutRegions tps θ).zipIdx.drop 1 else []
      let Ω_mid_c := (lowerReleaseValsAuxFanout θ Ω_rem0 hrel).2.2.2
      have hnoWait_c : ∀ idx, ∀ B ∈ Ω_rem0.abs, fanoutAbsId A.absId idx ∉ B.waitsOn := by
        intro idx B hB
        dsimp only [Ω_rem0, LLBCSharp.State.removeAbs] at hB
        rw [List.mem_filter] at hB
        have hself := substGStateFanoutWith_removeWaitsOnAll_eq_self false (fun _ => 0) tps θ hnoWaiter idx
        have hBc_map := congrArg LLBCSharp.State.abs hself
        dsimp only [LLBCSharp.State.removeWaitsOnAll] at hBc_map
        have hmem_map : ∀ {α : Type} {f : α → α} {xs : List α}, xs.map f = xs → ∀ x ∈ xs, f x = x := by
          intro α f xs hm x hx
          induction xs with
          | nil => cases hx
          | cons y ys ih =>
            simp only [List.map_cons, List.cons.injEq] at hm
            rcases List.mem_cons.mp hx with rfl | hy
            · exact hm.1
            · exact ih hm.2 hy
        have hBeq := hmem_map hBc_map B hB.1
        have hflt : B.waitsOn.filter (· != fanoutAbsId A.absId idx) = B.waitsOn := by
          have := congrArg LLBCSharp.RegionAbs.waitsOn hBeq; exact this
        intro hin
        have hin' : fanoutAbsId A.absId idx ∈ B.waitsOn.filter (· != fanoutAbsId A.absId idx) := by
          rwa [hflt]
        rw [List.mem_filter] at hin'
        simp only [bne_iff_ne, ne_eq, not_true_eq_false] at hin'
        exact hin'.2
      have hnoWait_mid : ∀ idx, ∀ B ∈ Ω_mid_c.abs, fanoutAbsId A.absId idx ∉ B.waitsOn := by
        intro idx B hB hin
        have hwm : B.waitsOn ∈ Ω_rem0.abs.map LLBCSharp.RegionAbs.waitsOn := by
          rw [← hwaits_eq]; exact List.mem_map_of_mem hB
        rw [List.mem_map] at hwm
        rcases hwm with ⟨B₀, hB₀, hweq⟩
        exact hnoWait_c idx B₀ hB₀ (hweq ▸ hin)
      have hmid_wait : Ω_mid_c.removeWaitsOnAll (fanoutAbsId A.absId 0) = Ω_mid_c := by
        apply LLBCSharp.State.ext
        · intro _; rfl
        · dsimp only [LLBCSharp.State.removeWaitsOnAll]
          apply list_map_eq_self_reorg
          intro B hB
          have hflt : B.waitsOn.filter (· != fanoutAbsId A.absId 0) = B.waitsOn := by
            rw [List.filter_eq_self]
            intro w hw; simp [ne_of_mem_of_not_mem hw (hnoWait_mid 0 B hB)]
          dsimp only [LLBCSharp.RegionAbs.removeWaitsOn]; rw [hflt]
      have huniq_rem0 : ∀ x, Ω_rem0.UniqueAbsAt x :=
        fun x => state_uniqueAbsAt_removeAbs (uniqueAbsAt_substGStateFanout θ huniqAll x)
      have hstep0 : LLBCSharp.ReorgITree Ω₀ Ω_mid_c
          (lowerEndAbsTailCont A.absId Ω_mid_c tailZip k)
          (LLBCSharp.applyReorgEndAbsNestedITree Ac₀ Ω_rem0.abs Ω_mid_c []
            (lowerReleaseValsAuxFanout θ Ω_rem0 hrel).1
            (lowerReleaseValsAuxFanout θ Ω_rem0 hrel).2.1
            (K_shr (lowerEndAbsTailCont A.absId Ω_mid_c tailZip k))) := by
        dsimp only [substGStateFanout] at hrelI
        have hst := LLBCSharp.ReorgITreeM.endAbstractionNested (.inr rfl)
          (by simpa [hAc0_id] using hfind0) hAc0_noLoans hAc0_waits
          (by simpa [hAc0_id, hAc0_projs] using hrelI)
          (by rw [hAc0_projs]; exact LLBCSharp.ReleaseAbsProjsI.nil _)
          (by rw [hAc0_id]
              simpa [substGStateFanout] using
                bindShrReleasesITree_of_bindShrReleasesITreeFanout? hK_shr
                  (lowerEndAbsTailCont A.absId Ω_mid_c tailZip k))
          (by simpa [hAc0_id] using substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq 0)
          hAc0_notStatic
        rw [hAc0_id] at hst
        have hmid_wait' : (lowerReleaseValsAuxFanout θ
            ((substGStateFanoutWith false (fun x => 0) tps θ Ω).removeAbs (fanoutAbsId A.absId 0))
            hrel).2.2.snd.removeWaitsOnAll (fanoutAbsId A.absId 0) =
            (lowerReleaseValsAuxFanout θ
            ((substGStateFanoutWith false (fun x => 0) tps θ Ω).removeAbs (fanoutAbsId A.absId 0))
            hrel).2.2.snd := hmid_wait
        rw [hmid_wait'] at hst
        exact hst
      have htail_find : ∀ p ∈ tailZip, ∃ Ac, Ω_mid_c.findAbs? (fanoutAbsId A.absId p.2) = some Ac ∧
          Ac.vals = [] ∧ Ac.projs = [] ∧ Ac.waitsOn = [] ∧ Ac.hasNoActiveLoans = true ∧
          Ac.isStatic = false := by
        intro ⟨c, idx⟩ hp
        by_cases hf : A.isFannedOut = true
        · simp only [tailZip, hf, ↓reduceIte] at hp
          have hp' : (c, idx) ∈ (A.fanoutRegions tps θ).zipIdx := List.mem_of_mem_drop hp
          have ⟨_, hidxLt, _⟩ := mem_zipIdx_reorg (A.fanoutRegions tps θ) 0 c idx hp'
          have hidx1 : 1 ≤ idx := by
            have := List.mem_iff_getElem.mp hp
            obtain ⟨j, hj, hEq⟩ := this
            rw [List.getElem_drop, List.getElem_zipIdx] at hEq
            have : idx = 1 + j := by have := (Prod.mk.inj hEq).2; omega
            omega
          have hcnt_lt : idx < A.fanoutCount tps θ := by
            simpa [GRegionAbs.fanoutCount, hner, hf] using hidxLt
          have hfind_idx := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ
            hA huniq hner hcnt_lt
          simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hf,
            List.getElem?_map, List.getElem?_zipIdx] at hfind_idx
          have hget : (A.fanoutRegions tps θ)[idx]? = some c := (mem_zipIdx_reorg _ 0 c idx hp').2.2
          simp only [hget, Option.map_some, Nat.zero_add] at hfind_idx
          let Ac := substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A idx [c] (some c)
          have hne0 : fanoutAbsId A.absId idx ≠ fanoutAbsId A.absId 0 := fun heq =>
            by have := (fanoutAbsId_inj heq).2; omega
          have hrem_find : Ω_rem0.findAbs? (fanoutAbsId A.absId idx) = some Ac := by
            rw [LLBCSharp.State.findAbs?_removeAbs_ne _ hne0]; exact hfind_idx
          have hAc_projs : Ac.projs = [] := by simp [Ac, substGRegionAbsOne, fanoutMappedProjs, hprojs]
          have hmid_find := findAbs?_lowerReleaseValsAuxFanout θ hrel hrem_find (by simp [hAc_projs])
          have hAc_ns : Ac.isStatic = false := by
            dsimp only [Ac, substGRegionAbsOne, LLBCSharp.RegionAbs.isStatic]
            rw [beq_eq_false_iff_ne]; intro heq
            have hc_eq : c = LLBCSharp.staticRegion := List.singleton_inj.mp heq
            have hc_mem := List.mem_of_getElem? hget
            rw [hc_eq] at hc_mem
            exact Bool.noConfusion ((List.contains_iff_mem.mpr hc_mem).symm.trans hfr_ns)
          refine ⟨Ac, hmid_find, ?_, hAc_projs, ?_,
            hasNoActiveLoans_of_substGRegionAbsOne _ hnoLoans idx [c] (some c), hAc_ns⟩
          · have : (idx == 0) = false := beq_false_of_ne (by omega)
            simp [Ac, substGRegionAbsOne, fanoutExtraVals, this]
          · simp [Ac, substGRegionAbsOne, hwaits]
        · simp [tailZip, Bool.eq_false_iff.mpr hf] at hp
      have hnodup_zip : (tailZip.map Prod.snd).Nodup := nodup_tailZip_fanout A tps θ
      have hstep_tail := lowerEndAbsTailCont_sound A.absId tailZip Ω_mid_c
        (uniq_lowerReleaseValsAuxFanout θ hrel huniq_rem0) htail_find
        (fun p _ B hB => hnoWait_mid p.2 B hB) hnodup_zip k
      have hfin_eq : (tailZip.map (fun p => fanoutAbsId A.absId p.2)).foldl LLBCSharp.State.removeAbs Ω_mid_c =
          substGStateFanout tps θ Ω' := by
        rw [zipIdx_drop1_map_fanoutIds A tps θ hner, foldl_removeAbs_eq_reorg]
        apply LLBCSharp.State.ext
        · intro id; exact htail_mid.1 id
        · exact htail_mid.2.1
      rw [hfin_eq] at hstep_tail
      exact LLBCSharp.ReorgITreeM.seq hstep0 hstep_tail
