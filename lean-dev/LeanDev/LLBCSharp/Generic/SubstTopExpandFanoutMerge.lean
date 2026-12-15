import LeanDev.LLBCSharp.Generic.SubstTopExpandFanout

/-!
# Expand+Fanout Leaf-Abstraction Grouping (`SubstTopExpandFanoutMerge.lean`)

Companion module to `SubstTopExpandFanout.lean` enabling repeated and mixed lifetimes
inside a single type argument `T` (e.g. `id<(&'2 mut Int, &'2 mut Int)>` and
`id<((&'2 mut Int, &'3 mut Int), &'2 mut Int)>`) without editing `Basic/*` or `ToAbsITree`.

## Strategy
1. `ToAbsITree` pushes one raw leaf abstraction `L` per `.refMut` leaf in `expandSymBVal`
   using fresh temporary `AbsId`s `fanoutAbsId absId (k_uniq + m)` (`startIdx := k_uniq`,
   where `k_uniq := (tyRefMutRegionsEF τc).eraseDups.length`).
2. Processing unique regions `c_j ∈ (tyRefMutRegionsEF τc).eraseDups` in left-to-right order
   `j = 0, ..., k_uniq - 1`, every leaf group is consolidated via `StateRelITree.mergeAbs`
   (`MergeAbs.union`) onto `fanoutAbsId absId j` at the tail of `Ω.abs` in exact `eraseDups` order:
   - **Multiplicity `≥ 2`:** left-to-right fold of `StateRelITree.mergeAbs` across the `c_j` leaves
     using fresh temporary IDs `fanoutAbsId absId (k_uniq + n_raw + ...)` for intermediate merges
     and `fanoutAbsId absId j` on the final merge.
   - **Multiplicity `1`:** materialize an empty dummy abstraction
     `{ absId := dummyId, regions := [c_j], vals := [] }`
     via `StateRelITree.anonValue` (`.lit .unit` at unoccupied `.unnamed u`) → `StateRelITree.toAbs`
     (`ToAbsITree.plain`) → `StateRelITree.absClearValue`, then apply `StateRelITree.mergeAbs`
     (`MergeAbs.union L Dummy (fanoutAbsId absId j)`) to rename `L` and append `A_{c_j}` at the tail.
3. Also houses `synthStateRelGenITreeExpandFanout` (moved from `SubstTopExpandFanout.lean`).
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.ITree

/-! ## Section 1: Pure `RegionAbs` Union & Computable Grouping Continuation Synthesis -/

/-- Exact concrete `RegionAbs` produced by `LLBCSharp.MergeAbs.union A₀ A₁ absId`. -/
def unionAbsEF (A₀ A₁ : LLBCSharp.RegionAbs) (absId : LLBCSharp.AbsId) :
    LLBCSharp.RegionAbs :=
  { absId := absId
    regions := (A₀.regions ++ A₁.regions).eraseDups
    vals := A₀.vals ++ A₁.vals
    projs := A₀.projs ++ A₁.projs
    waitsOn := LLBCSharp.dedupAbsIdsAux [] ((A₀.waitsOn ++ A₁.waitsOn).filter
      (fun id => id != A₀.absId && id != A₁.absId && id != absId))
    edgeOutTys := A₀.edgeOutTys ++ A₁.edgeOutTys
    noPureShr := A₀.noPureShr || A₁.noPureShr }

/-- Fold `MergeAbsITree` continuation transformers left-to-right across `acc :: rem`,
    emitting intermediate IDs `fanoutAbsId absId nextTmp..` and targeting `targetId` on the final merge. -/
def synthMergeManyLeavesTrans {E : Effect} {R : Type} (absId : LLBCSharp.AbsId) :
    Nat → LLBCSharp.RegionAbs → List LLBCSharp.RegionAbs → LLBCSharp.AbsId →
      Nat × (LLBCSharp.ContITree E R → LLBCSharp.ContITree E R)
  | nextTmp, _, [], _ => (nextTmp, _root_.id)
  | nextTmp, acc, [L_last], targetId =>
    let A_final := unionAbsEF acc L_last targetId
    (nextTmp, fun k => LLBCSharp.synthesizeMergeAbsITree acc L_last A_final k)
  | nextTmp, acc, L :: L' :: rest, targetId =>
    let tmpId := fanoutAbsId absId nextTmp
    let A_mid := unionAbsEF acc L tmpId
    let (nextTmp', buildRest) := synthMergeManyLeavesTrans absId (nextTmp + 1) A_mid (L' :: rest) targetId
    (nextTmp', fun k => LLBCSharp.synthesizeMergeAbsITree acc L A_mid (buildRest k))

/-- Build the continuation transformer consolidating all raw leaves for a single concrete region `c`
    into `fanoutAbsId absId targetIdx` (multiplicity `1` uses `anonValue` + `toAbs` + `absClearValue` + `mergeAbs`;
    multiplicity `≥ 2` folds `mergeAbs` left-to-right). -/
def synthMergeOneRegionTrans {E : Effect} {R : Type}
    (u : LLBCSharp.Unnamed) (absId : LLBCSharp.AbsId)
    (nextTmp : Nat) (leaves : List LLBCSharp.RegionAbs) (targetIdx : Nat) (c : LLBC.RegionVar) :
    Nat × (LLBCSharp.ContITree E R → LLBCSharp.ContITree E R) :=
  let targetId := fanoutAbsId absId targetIdx
  match leaves with
  | [] => (nextTmp, _root_.id)
  | [L] =>
    let dummyId := fanoutAbsId absId nextTmp
    let Dummy : LLBCSharp.RegionAbs := { absId := dummyId, regions := [c], vals := [] }
    let A_final := unionAbsEF L Dummy targetId
    (nextTmp + 1, fun k =>
      let k_merge := LLBCSharp.synthesizeMergeAbsITree L Dummy A_final k
      let k_toAbs : LLBCSharp.ContITree E R := fun ρ => k_merge (ρ.setBack dummyId (fun _ => .ret []))
      fun ρ => ITree.bind (.ret (.lit (LLBCSharp.evalLitData .unit)))
        (fun dv => k_toAbs (ρ.setVar (.anon u) dv)))
  | L₀ :: L₁ :: rest =>
    synthMergeManyLeavesTrans absId nextTmp L₀ (L₁ :: rest) targetId

/-- Synthesize the full region-by-region grouping continuation transformer across `uniqRegs.zipIdx`. -/
def synthGroupByRegionsITree {E : Effect} {R : Type}
    (u : LLBCSharp.Unnamed) (absId : LLBCSharp.AbsId) :
    Nat → List LLBCSharp.RegionAbs → List (LLBC.RegionVar × Nat) →
      LLBCSharp.ContITree E R → LLBCSharp.ContITree E R
  | _, _, [], k_r => k_r
  | nextTmp, allRaw, (c, j) :: rest, k_r =>
    let leaves := allRaw.filter (fun L => L.regions == [c])
    let (nextTmp', buildK) := synthMergeOneRegionTrans u absId nextTmp leaves j c
    let k_rest := synthGroupByRegionsITree u absId nextTmp' allRaw rest k_r
    buildK k_rest

/-! ## Section 2: Structural Helpers for Lists, `UniqueAbsAt`, `FreshAbsId`, and `waitsOn` -/

private theorem findAbs?_of_uniqueAbsAt_mem {Ω : LLBCSharp.State} {B : LLBCSharp.RegionAbs}
    (hB : B ∈ Ω.abs) (huniq : Ω.UniqueAbsAt B.absId) :
    Ω.findAbs? B.absId = some B := by
  dsimp only [LLBCSharp.State.UniqueAbsAt] at huniq
  dsimp only [LLBCSharp.State.findAbs?]
  rcases Ω with ⟨env, abs⟩
  dsimp only at hB huniq ⊢
  induction abs with
  | nil => cases hB
  | cons A rest ih =>
    simp only [List.mem_cons] at hB
    dsimp only [List.find?]
    by_cases heq : A.absId = B.absId
    · have hb : (A.absId == B.absId) = true := beq_iff_eq.mpr heq
      rw [hb]
      rcases hB with rfl | hrest
      · rfl
      · exfalso
        have hc1 : 1 ≤ rest.countP (fun X => X.absId == B.absId) := by
          clear ih huniq heq hb
          induction rest with
          | nil => cases hrest
          | cons Y ys ihy =>
            simp only [List.mem_cons] at hrest
            cases hrest with
            | inl h => subst h; simp only [List.countP_cons, beq_self_eq_true, ↓reduceIte]; omega
            | inr h =>
              have := ihy h
              simp only [List.countP_cons]
              split <;> omega
        simp only [List.countP_cons, hb, ↓reduceIte] at huniq
        omega
    · have hb : (A.absId == B.absId) = false := beq_false_of_ne heq
      rw [hb]
      rcases hB with rfl | hrest
      · exact absurd rfl heq
      · apply ih hrest
        simp only [List.countP_cons, hb, Bool.false_eq_true, ↓reduceIte] at huniq
        exact huniq

private theorem uniqueAbsAt_pushAbs_of_fresh_merge {Ω : LLBCSharp.State} {A : LLBCSharp.RegionAbs}
    (huniq : ∀ aid, Ω.UniqueAbsAt aid) (hfresh : Ω.FreshAbsId A.absId) :
    ∀ aid, (Ω.pushAbs A).UniqueAbsAt aid := by
  intro aid
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.pushAbs]
  rw [List.countP_append, List.countP_singleton]
  by_cases he : A.absId = aid
  · subst he
    have hz : Ω.abs.countP (fun B => B.absId == A.absId) = 0 := by
      rw [List.countP_eq_zero]
      intro B hB
      simp only [beq_iff_eq]
      exact fun h => hfresh ⟨B, hB, h⟩
    simp [hz]
  · have hf : (A.absId == aid) = false := beq_false_of_ne he
    have h0 := huniq aid
    dsimp only [LLBCSharp.State.UniqueAbsAt] at h0
    simp [hf]; exact h0

private theorem uniqueAbsAt_removeAbs_merge {Ω : LLBCSharp.State} {rm aid : LLBCSharp.AbsId}
    (huniq : Ω.UniqueAbsAt aid) : (Ω.removeAbs rm).UniqueAbsAt aid := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.removeAbs] at huniq ⊢
  have hle : ∀ xs : List LLBCSharp.RegionAbs,
      (xs.filter (fun A => A.absId != rm)).countP (fun B => B.absId == aid) ≤
        xs.countP (fun B => B.absId == aid) := by
    intro xs
    induction xs with
    | nil => simp
    | cons X rest ih =>
      simp only [List.filter, List.countP_cons]
      split
      · simp only [List.countP_cons]
        split <;> omega
      · split <;> omega
  exact Nat.le_trans (hle Ω.abs) huniq

private theorem uniqueAbsAt_pushAbsList_of_fresh_merge :
    ∀ (As : List LLBCSharp.RegionAbs) (Ω : LLBCSharp.State),
      (∀ aid, Ω.UniqueAbsAt aid) →
      (As.map (·.absId)).Nodup →
      (∀ A ∈ As, Ω.FreshAbsId A.absId) →
      ∀ aid, (Ω.pushAbsList As).UniqueAbsAt aid := by
  intro As
  induction As with
  | nil => intro Ω huniq _ _ aid; simpa [LLBCSharp.State.pushAbsList] using huniq aid
  | cons A rest ih =>
    intro Ω huniq hnd hfresh aid
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hpush_eq : Ω.pushAbsList (A :: rest) = (Ω.pushAbs A).pushAbsList rest := by
      apply LLBCSharp.State.ext
      · intro _; rfl
      · simp [LLBCSharp.State.pushAbsList, LLBCSharp.State.pushAbs, List.append_assoc]
    rw [hpush_eq]
    refine ih (Ω.pushAbs A)
      (uniqueAbsAt_pushAbs_of_fresh_merge huniq (hfresh A List.mem_cons_self))
      hnd.2 (fun B hB ⟨C, hC, hCid⟩ => ?_) aid
    simp only [LLBCSharp.State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC | rfl
    · exact hfresh B (List.mem_cons_of_mem _ hB) ⟨C, hC, hCid⟩
    · exact hnd.1 ⟨B, hB, hCid.symm⟩

private theorem freshAbsId_removeAbs_merge {Ω : LLBCSharp.State} {rm aid : LLBCSharp.AbsId}
    (h : Ω.FreshAbsId aid) : (Ω.removeAbs rm).FreshAbsId aid := by
  intro ⟨B, hB, hBid⟩
  simp only [LLBCSharp.State.removeAbs, List.mem_filter] at hB
  exact h ⟨B, hB.1, hBid⟩

private theorem mem_mapFanoutTargetIds_fst_merge (metaList : List FanoutMeta)
    (srcFanned : Bool) (srcRegs : List LLBC.RegionVar) (idx : Nat)
    (tid x : LLBCSharp.AbsId)
    (hx : x ∈ mapFanoutTargetIds metaList srcFanned srcRegs idx tid) :
    ∃ j, x = fanoutAbsId tid j := by
  dsimp only [mapFanoutTargetIds] at hx
  cases hf : metaList.find? (fun e => e.1 == tid) with
  | none => rw [hf] at hx; cases hx
  | some e =>
    rw [hf] at hx
    rcases e with ⟨_, dstFanned, dstRegs, cnt⟩
    dsimp only at hx
    split at hx
    · split at hx
      · split at hx
        · simp only [List.mem_singleton] at hx; exact ⟨idx, hx⟩
        · cases hx
      · rw [List.mem_map] at hx; obtain ⟨j, _, hj⟩ := hx; exact ⟨j, hj.symm⟩
    · split at hx
      · simp only [List.mem_singleton] at hx; exact ⟨0, hx⟩
      · cases hx

private theorem mem_substGRegionAbsExpandFanout?_unpack_merge (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {θ : TySubst} {metaList : List FanoutMeta}
    {A : GRegionAbs} {Bc : LLBCSharp.RegionAbs}
    (h : Bc ∈ substGRegionAbsExpandFanout? loanOf symOf tps θ metaList A) :
    ∃ idx cOpt regs,
      Bc = substGRegionAbsOneExpandPath loanOf symOf tps θ metaList A idx regs cOpt := by
  dsimp only [substGRegionAbsExpandFanout?] at h
  by_cases her : A.isErased tps θ
  · simp [her] at h
  · have herf : A.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte] at h
    cases hf : A.isFannedOut
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h
      exact ⟨0, none, A.fanoutRegions tps θ, h⟩
    · simp only [hf, ↓reduceIte, List.mem_map] at h
      rcases h with ⟨⟨c, idx⟩, _, rfl⟩
      exact ⟨idx, some c, [c], rfl⟩

private theorem substGStateExpandFanout_noWaitsOn_of_noEdge
    (loanOf : PathLoanFn) (symOf : PathSymFn) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {absId : LLBCSharp.AbsId}
    (hnoEdge : ∀ B ∈ Ω.abs, absId ∉ B.waitsOn ∧ absId ∉ B.edgeOutIds) :
    ∀ C ∈ (substGStateExpandFanout loanOf symOf tps θ Ω).abs,
      ∀ m : Nat, fanoutAbsId absId m ∉ C.waitsOn := by
  intro C hC m hm
  simp only [substGStateExpandFanout, mem_substGAbsListExpandFanoutAux_iff] at hC
  rcases hC with ⟨B, hB, hsub⟩
  obtain ⟨idx, _, _, rfl⟩ := mem_substGRegionAbsExpandFanout?_unpack_merge loanOf symOf hsub
  dsimp only [substGRegionAbsOneExpandPath] at hm
  rw [List.mem_flatMap] at hm
  obtain ⟨w, hw, hwm⟩ := hm
  obtain ⟨j, hj⟩ := mem_mapFanoutTargetIds_fst_merge
    (mkFanoutMeta tps θ Ω.abs) B.isFannedOut B.regions idx w (fanoutAbsId absId m) hwm
  have heq := (fanoutAbsId_inj hj).1
  exact (hnoEdge B hB).1 (heq ▸ hw)

private theorem mem_tyRefMutEntriesEF_imp_region {path : List Bool} {τc : LLBCSharp.Ty}
    {p_hit : List Bool} {c : LLBC.RegionVar} {τ_in : LLBCSharp.Ty}
    (hm : (p_hit, c, τ_in) ∈ tyRefMutEntriesEF path τc) :
    c ∈ tyRefMutRegionsEF τc := by
  induction τc generalizing path with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [tyRefMutEntriesEF, List.mem_append] at hm
    simp only [tyRefMutRegionsEF, List.mem_append]
    rcases hm with h | h
    · exact Or.inl (ih₀ h)
    · exact Or.inr (ih₁ h)
  | refMut ρ τ' =>
    simp only [tyRefMutEntriesEF, List.mem_singleton, Prod.mk.injEq] at hm
    simp [tyRefMutRegionsEF, hm.2.1]
  | _ => simp [tyRefMutEntriesEF] at hm

private theorem expandSymProjBorrowsVals_eq_filter_entries
    (loanOf : PathLoanFn) (σ : LLBCSharp.SymId) (c : LLBC.RegionVar) :
    ∀ path τc, flatTvarShapeOkExpandFanout τc = true →
      expandSymProjBorrowsVals loanOf σ (some c) path τc =
        ((tyRefMutEntriesEF path τc).filter (fun e => e.2.1 == c)).map
          (fun (p_hit, _, τ_in) => LLBCSharp.Val.borrowMut (loanOf σ p_hit) (.ignored τ_in)) := by
  intro path τc hok
  induction τc generalizing path with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at hok
    simp only [expandSymProjBorrowsVals, tyRefMutEntriesEF, List.filter_append, List.map_append]
    rw [ih₀ (path ++ [false]) hok.1, ih₁ (path ++ [true]) hok.2]
  | refMut ρ τ_in =>
    simp only [flatTvarShapeOkExpandFanout] at hok
    simp only [expandSymProjBorrowsVals, tyRefMutEntriesEF, List.filter_cons, List.filter_nil]
    by_cases hc : ρ = c <;> simp [hc, hok]
  | _ => simp [expandSymProjBorrowsVals, tyRefMutEntriesEF]

private theorem tyRefMutEntriesEF_filter_eq_expandSymBValAbsList_filter
    (loanOf : PathLoanFn) (absId : LLBCSharp.AbsId) (σ : LLBCSharp.SymId)
    (c : LLBC.RegionVar) (startIdx : Nat) (τc : LLBCSharp.Ty)
    (hok : flatTvarShapeOkExpandFanout τc = true) :
    ((expandSymBValAbsList loanOf absId σ [] startIdx τc).filter
        (fun L => L.regions == [c])).flatMap LLBCSharp.RegionAbs.vals =
      expandSymProjBorrowsVals loanOf σ (some c) [] τc := by
  rw [expandSymBValAbsList_eq_zipIdx loanOf σ absId [] startIdx τc hok,
    expandSymProjBorrowsVals_eq_filter_entries loanOf σ c [] τc hok]
  generalize tyRefMutEntriesEF [] τc = es
  generalize startIdx = idx
  induction es generalizing idx with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨p_hit, ρ, τ_in⟩
    simp only [List.zipIdx_cons, List.map_cons, List.filter_cons]
    have hbeq : ([ρ] == [c]) = (ρ == c) := by
      by_cases h : ρ = c <;> simp [h]
    rw [hbeq]
    cases hc : ρ == c <;> simp [ih (idx + 1)]

/-! ## Section 3: Leaf Invariant & `StateRelITree.mergeAbs` Step Proofs -/

/-- Structural invariant shared by raw leaf abstractions, empty dummy abstractions,
    intermediate merged abstractions, and final per-region abstractions. -/
def IsLeafOrMergedAbsEF (c : LLBC.RegionVar) (A : LLBCSharp.RegionAbs) : Prop :=
  A.regions = [c] ∧
  A.projs = [] ∧
  A.waitsOn = [] ∧
  A.edgeOutTys = [] ∧
  A.noPureShr = false ∧
  (∀ v ∈ A.vals, ∃ ℓ τ_in, v = .borrowMut ℓ (.ignored τ_in)) ∧
  [c].contains LLBCSharp.staticRegion = false

private theorem isLeafOrMergedAbsEF_union {c : LLBC.RegionVar} {A₀ A₁ : LLBCSharp.RegionAbs}
    {id : LLBCSharp.AbsId} (h₀ : IsLeafOrMergedAbsEF c A₀) (h₁ : IsLeafOrMergedAbsEF c A₁) :
    IsLeafOrMergedAbsEF c (unionAbsEF A₀ A₁ id) := by
  rcases h₀ with ⟨hr₀, hp₀, hw₀, he₀, hns₀, hv₀, hc₀⟩
  rcases h₁ with ⟨hr₁, hp₁, hw₁, he₁, hns₁, hv₁, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hc₀⟩
  · dsimp only [unionAbsEF]
    rw [hr₀, hr₁]
    simp [List.eraseDups_cons]
  · simp [unionAbsEF, hp₀, hp₁]
  · simp [unionAbsEF, hw₀, hw₁, LLBCSharp.dedupAbsIdsAux]
  · simp [unionAbsEF, he₀, he₁]
  · simp [unionAbsEF, hns₀, hns₁]
  · intro v hv
    dsimp only [unionAbsEF] at hv
    rcases List.mem_append.mp hv with h | h
    · exact hv₀ v h
    · exact hv₁ v h

private theorem isLeafOrMergedAbsEF_containsBorrowShrRes_false {c : LLBC.RegionVar}
    {A : LLBCSharp.RegionAbs} (h : IsLeafOrMergedAbsEF c A) (ℓ : LLBC.Loan) :
    A.containsBorrowShrRes ℓ = false := by
  dsimp only [LLBCSharp.RegionAbs.containsBorrowShrRes]
  rw [List.any_eq_false]
  intro v hv
  obtain ⟨ℓ', τ_in, rfl⟩ := h.2.2.2.2.2.1 v hv
  simp [LLBCSharp.Val.containsBorrowShrRes]

private theorem isLeafOrMergedAbsEF_containsLoanMut_false {c : LLBC.RegionVar}
    {A : LLBCSharp.RegionAbs} (h : IsLeafOrMergedAbsEF c A) (ℓ : LLBC.Loan) :
    A.containsLoanMut ℓ = false := by
  dsimp only [LLBCSharp.RegionAbs.containsLoanMut]
  rw [List.any_eq_false]
  intro v hv
  obtain ⟨ℓ', τ_in, rfl⟩ := h.2.2.2.2.2.1 v hv
  simp [LLBCSharp.Val.containsLoanMut]

private theorem isLeafOrMergedAbsEF_uniqProjCancel {c : LLBC.RegionVar}
    {A₀ A₁ : LLBCSharp.RegionAbs} (h₀ : IsLeafOrMergedAbsEF c A₀) (h₁ : IsLeafOrMergedAbsEF c A₁) :
    A₀.uniqProjCancel A₁ = true := by
  dsimp only [LLBCSharp.RegionAbs.uniqProjCancel]
  rw [h₀.2.1, h₁.2.1]
  simp

private theorem unionAbsEF_eq_targetAbs {c : LLBC.RegionVar} {A₀ A₁ : LLBCSharp.RegionAbs}
    {targetId : LLBCSharp.AbsId}
    (h₀ : IsLeafOrMergedAbsEF c A₀) (h₁ : IsLeafOrMergedAbsEF c A₁) :
    unionAbsEF A₀ A₁ targetId =
      { absId := targetId, regions := [c], vals := A₀.vals ++ A₁.vals, projs := [] } := by
  have hu := isLeafOrMergedAbsEF_union (id := targetId) h₀ h₁
  cases hres : unionAbsEF A₀ A₁ targetId
  have hreg : (unionAbsEF A₀ A₁ targetId).regions = [c] := hu.1
  have hpr : (unionAbsEF A₀ A₁ targetId).projs = [] := hu.2.1
  have hw : (unionAbsEF A₀ A₁ targetId).waitsOn = [] := hu.2.2.1
  have he : (unionAbsEF A₀ A₁ targetId).edgeOutTys = [] := hu.2.2.2.1
  have hnps : (unionAbsEF A₀ A₁ targetId).noPureShr = false := hu.2.2.2.2.1
  have hvals : (unionAbsEF A₀ A₁ targetId).vals = A₀.vals ++ A₁.vals := rfl
  have hid : (unionAbsEF A₀ A₁ targetId).absId = targetId := rfl
  rw [hres] at hreg hpr hw he hnps hvals hid
  cases hreg; cases hpr; cases hw; cases he; cases hnps; cases hvals; cases hid; rfl

private theorem stateRelITree_mergeAbs_leaf {E : Effect} {R : Type}
    {S : LLBCSharp.State} {c : LLBC.RegionVar}
    {A₀ A₁ : LLBCSharp.RegionAbs} {newId : LLBCSharp.AbsId} {k_r : LLBCSharp.ContITree E R}
    (h₀ : IsLeafOrMergedAbsEF c A₀) (h₁ : IsLeafOrMergedAbsEF c A₁)
    (hA₀ : S.findAbs? A₀.absId = some A₀) (hA₁ : S.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (huniq₀ : S.UniqueAbsAt A₀.absId) (huniq₁ : S.UniqueAbsAt A₁.absId)
    (hfresh : ((S.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId newId)
    (hnoWait : ∀ C ∈ S.abs, A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn) :
    LLBCSharp.StateRelITree S
      (((S.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs (unionAbsEF A₀ A₁ newId))
      k_r (LLBCSharp.synthesizeMergeAbsITree A₀ A₁ (unionAbsEF A₀ A₁ newId) k_r) := by
  let A := unionAbsEF A₀ A₁ newId
  have hmerge : LLBCSharp.MergeAbsITree A₀ A₁ A k_r (LLBCSharp.synthesizeMergeAbsITree A₀ A₁ A k_r) :=
    .mk (.union A₀ A₁ newId ⟨by rw [h₁.2.2.1]; simp, by rw [h₀.2.2.1]; simp⟩
      (by rw [h₀.1, h₁.1, h₀.2.2.2.2.2.2]; rfl))
  refine LLBCSharp.StateRelITree.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfresh
    (fun ℓ h1 _ => by
      rw [isLeafOrMergedAbsEF_containsBorrowShrRes_false h₁ ℓ] at h1; cases h1)
    (fun ℓ h0 _ => by
      rw [isLeafOrMergedAbsEF_containsLoanMut_false h₀ ℓ] at h0; cases h0)
    (fun ℓ h0 _ => by
      rw [isLeafOrMergedAbsEF_containsLoanMut_false h₀ ℓ] at h0; cases h0)
    (fun _ _ _ _ _ hp => by rw [h₀.2.1] at hp; cases hp)
    (fun p hp => by simp [LLBCSharp.RegionAbs.projBorrowsData, h₀.2.1] at hp)
    (isLeafOrMergedAbsEF_uniqProjCancel h₀ h₁)
    (fun C hC _ _ => hnoWait C hC)
    (fun ℓ τ _ _ hv => by
      dsimp only [A, unionAbsEF]
      rcases hv with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h)
    (fun ℓ _ _ _ hl => by
      rcases hl with h0 | h1
      · rw [isLeafOrMergedAbsEF_containsLoanMut_false h₀ ℓ] at h0; cases h0
      · rw [isLeafOrMergedAbsEF_containsLoanMut_false h₁ ℓ] at h1; cases h1)
    h₀.2.2.1 h₁.2.2.1
    (fun _ hp => by rw [h₀.2.1] at hp; cases hp)
    (fun _ hp => by rw [h₁.2.1] at hp; cases hp)
    (by simp [LLBCSharp.RegionAbs.childOutTys, h₀.2.2.2.1])
    (by simp [LLBCSharp.RegionAbs.childOutTys, h₁.2.2.2.1])

private theorem synthMergeManyLeavesTrans_props {E : Effect} {R : Type}
    (absId : LLBCSharp.AbsId) (c : LLBC.RegionVar) :
    ∀ (nextTmp : Nat) (acc : LLBCSharp.RegionAbs) (rem : List LLBCSharp.RegionAbs)
      (targetId : LLBCSharp.AbsId),
      rem ≠ [] →
      IsLeafOrMergedAbsEF c acc →
      (∀ L ∈ rem, IsLeafOrMergedAbsEF c L) →
      nextTmp ≤ (synthMergeManyLeavesTrans (E := E) (R := R) absId nextTmp acc rem targetId).1 := by
  intro nextTmp acc rem targetId hne hacc hrem
  induction rem generalizing nextTmp acc with
  | nil => exact absurd rfl hne
  | cons L rest ih =>
    cases rest with
    | nil =>
      dsimp only [synthMergeManyLeavesTrans]
      exact Nat.le_refl _
    | cons L' rest' =>
      dsimp only [synthMergeManyLeavesTrans]
      have hmid := isLeafOrMergedAbsEF_union (id := fanoutAbsId absId nextTmp) hacc (hrem L List.mem_cons_self)
      have ih' := ih (nextTmp + 1) (unionAbsEF acc L (fanoutAbsId absId nextTmp))
        (by simp) hmid (fun X hX => hrem X (List.mem_cons_of_mem _ hX))
      omega

private theorem synthMergeOneRegionTrans_le {E : Effect} {R : Type}
    (u : LLBCSharp.Unnamed) (absId : LLBCSharp.AbsId)
    (nextTmp : Nat) (leaves : List LLBCSharp.RegionAbs) (targetIdx : Nat) (c : LLBC.RegionVar)
    (hleaves : ∀ L ∈ leaves, IsLeafOrMergedAbsEF c L) :
    nextTmp ≤ (synthMergeOneRegionTrans (E := E) (R := R) u absId nextTmp leaves targetIdx c).1 := by
  cases leaves with
  | nil => simp [synthMergeOneRegionTrans]
  | cons L₀ rest =>
    cases rest with
    | nil => simp [synthMergeOneRegionTrans]
    | cons L₁ rest' =>
      dsimp only [synthMergeOneRegionTrans]
      exact synthMergeManyLeavesTrans_props absId c nextTmp L₀ (L₁ :: rest')
        (fanoutAbsId absId targetIdx) (by simp)
        (hleaves L₀ List.mem_cons_self)
        (fun L hL => hleaves L (List.mem_cons_of_mem _ hL))

private theorem list_filter_not_any_two {α : Type _} (xs : List α) (p₁ p₂ : α → Bool) :
    (xs.filter (fun x => !p₁ x)).filter (fun x => !p₂ x) =
      xs.filter (fun x => !(p₁ x || p₂ x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.filter]
    cases p₁ x <;> cases h2 : p₂ x <;> simp [h2, ih]

private theorem filter_removeAbs_two (xs : List LLBCSharp.RegionAbs) (a₀ a₁ : LLBCSharp.AbsId) :
    (xs.filter (fun A => A.absId != a₀)).filter (fun A => A.absId != a₁) =
      xs.filter (fun B => !(B.absId == a₀ || B.absId == a₁)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.filter]
    cases h0 : x.absId == a₀ <;> cases h1 : x.absId == a₁
    · simp only [bne, h0, h1, Bool.not_false, Bool.or_false, List.filter]
      exact congrArg (x :: ·) ih
    · simp only [bne, h0, h1, Bool.not_false, Bool.not_true, Bool.or_true, List.filter]
      exact ih
    · simp only [bne, h0, Bool.not_true, Bool.true_or]
      exact ih
    · simp only [bne, h0, Bool.not_true, Bool.true_or]
      exact ih

private theorem state_mergeManyLeaves_sound {E : Effect} {R : Type}
    (absId : LLBCSharp.AbsId) (c : LLBC.RegionVar) :
    ∀ (rem : List LLBCSharp.RegionAbs) (nextTmp : Nat) (acc : LLBCSharp.RegionAbs)
      (targetIdx : Nat) (S : LLBCSharp.State) (k_r : LLBCSharp.ContITree E R),
      rem ≠ [] →
      IsLeafOrMergedAbsEF c acc →
      (∀ L ∈ rem, IsLeafOrMergedAbsEF c L) →
      acc ∈ S.abs →
      (∀ L ∈ rem, L ∈ S.abs) →
      ((acc :: rem).map (·.absId)).Nodup →
      (∀ aid, S.UniqueAbsAt aid) →
      (∀ m : Nat, nextTmp ≤ m → S.FreshAbsId (fanoutAbsId absId m)) →
      S.FreshAbsId (fanoutAbsId absId targetIdx) →
      targetIdx < nextTmp →
      (∀ L ∈ acc :: rem, ∃ m, L.absId = fanoutAbsId absId m ∧ m < nextTmp) →
      (∀ L ∈ acc :: rem, L.absId ≠ fanoutAbsId absId targetIdx) →
      (∀ C ∈ S.abs, ∀ m : Nat, fanoutAbsId absId m ∉ C.waitsOn) →
      let res := synthMergeManyLeavesTrans (E := E) (R := R) absId nextTmp acc rem (fanoutAbsId absId targetIdx)
      let A_final : LLBCSharp.RegionAbs :=
        { absId := fanoutAbsId absId targetIdx
          regions := [c]
          vals := acc.vals ++ rem.flatMap LLBCSharp.RegionAbs.vals
          projs := [] }
      let S_out : LLBCSharp.State :=
        { env := S.env
          abs := S.abs.filter (fun B => !((acc :: rem).any (fun X => B.absId == X.absId))) ++ [A_final] }
      LLBCSharp.StateRelITree S S_out k_r (res.2 k_r) := by
  intro rem
  induction rem with
  | nil => intro _ _ _ _ _ hne; exact absurd rfl hne
  | cons L rest ih =>
    intro nextTmp acc targetIdx S k_r _ hacc hrem hacc_mem hrem_mem hnd huniq
      hfreshTmp hfreshTarget htarget_lt hm_lt hneTarget hnoWait
    have hL_leaf := hrem L List.mem_cons_self
    have hL_mem := hrem_mem L List.mem_cons_self
    have hA₀ := findAbs?_of_uniqueAbsAt_mem hacc_mem (huniq acc.absId)
    have hA₁ := findAbs?_of_uniqueAbsAt_mem hL_mem (huniq L.absId)
    have hne_id : acc.absId ≠ L.absId := by
      simp only [List.map_cons, List.nodup_cons] at hnd
      intro h; exact hnd.1 (List.mem_map.mpr ⟨L, List.mem_cons_self, h.symm⟩)
    have hnoWait_step : ∀ C ∈ S.abs, acc.absId ∉ C.waitsOn ∧ L.absId ∉ C.waitsOn := by
      intro C hC
      obtain ⟨ma, hma, _⟩ := hm_lt acc List.mem_cons_self
      obtain ⟨ml, hml, _⟩ := hm_lt L (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨hma ▸ hnoWait C hC ma, hml ▸ hnoWait C hC ml⟩
    cases rest with
    | nil =>
      dsimp only [synthMergeManyLeavesTrans]
      have hfresh_t : ((S.removeAbs acc.absId).removeAbs L.absId).FreshAbsId (fanoutAbsId absId targetIdx) :=
        freshAbsId_removeAbs_merge (freshAbsId_removeAbs_merge hfreshTarget)
      have hstep := stateRelITree_mergeAbs_leaf hacc hL_leaf hA₀ hA₁ hne_id
        (huniq acc.absId) (huniq L.absId) hfresh_t hnoWait_step (k_r := k_r)
      have hA_eq : unionAbsEF acc L (fanoutAbsId absId targetIdx) =
          { absId := fanoutAbsId absId targetIdx
            regions := [c]
            vals := acc.vals ++ ([L].flatMap LLBCSharp.RegionAbs.vals)
            projs := [] } := by
        simpa [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
          unionAbsEF_eq_targetAbs (targetId := fanoutAbsId absId targetIdx) hacc hL_leaf
      have hS_eq : (((S.removeAbs acc.absId).removeAbs L.absId).pushAbs
            (unionAbsEF acc L (fanoutAbsId absId targetIdx))) =
          ({ env := S.env
             abs := S.abs.filter (fun B => !([acc, L].any (fun X => B.absId == X.absId))) ++
               [{ absId := fanoutAbsId absId targetIdx
                  regions := [c]
                  vals := acc.vals ++ [L].flatMap LLBCSharp.RegionAbs.vals
                  projs := [] }] } : LLBCSharp.State) := by
        rw [hA_eq]
        apply LLBCSharp.State.ext
        · intro _; rfl
        · dsimp only [LLBCSharp.State.pushAbs, LLBCSharp.State.removeAbs]
          congr 1
          rw [filter_removeAbs_two]
          apply List.filter_congr
          intro B _; simp
      rw [hS_eq] at hstep
      exact hstep
    | cons L' rest' =>
      dsimp only [synthMergeManyLeavesTrans]
      let tmpId := fanoutAbsId absId nextTmp
      let A_mid := unionAbsEF acc L tmpId
      have hfresh_tmp0 : S.FreshAbsId tmpId := hfreshTmp nextTmp (Nat.le_refl _)
      have hfresh_tmp : ((S.removeAbs acc.absId).removeAbs L.absId).FreshAbsId tmpId :=
        freshAbsId_removeAbs_merge (freshAbsId_removeAbs_merge hfresh_tmp0)
      have hstep1 := stateRelITree_mergeAbs_leaf hacc hL_leaf hA₀ hA₁ hne_id
        (huniq acc.absId) (huniq L.absId) hfresh_tmp hnoWait_step
        (k_r := (synthMergeManyLeavesTrans absId (nextTmp + 1) A_mid (L' :: rest') (fanoutAbsId absId targetIdx)).2 k_r)
      let S_mid := ((S.removeAbs acc.absId).removeAbs L.absId).pushAbs A_mid
      have hA_mid_leaf : IsLeafOrMergedAbsEF c A_mid := isLeafOrMergedAbsEF_union hacc hL_leaf
      have hrem' : ∀ X ∈ L' :: rest', IsLeafOrMergedAbsEF c X :=
        fun X hX => hrem X (List.mem_cons_of_mem _ hX)
      have hA_mid_mem : A_mid ∈ S_mid.abs := by
        simp [S_mid, LLBCSharp.State.pushAbs]
      have hrem_mem' : ∀ X ∈ L' :: rest', X ∈ S_mid.abs := by
        intro X hX
        have hX_S : X ∈ S.abs := hrem_mem X (List.mem_cons_of_mem _ hX)
        have hnd' := hnd
        simp only [List.map_cons, List.nodup_cons] at hnd'
        have hne_acc : X.absId ≠ acc.absId := fun h => hnd'.1 (h ▸ List.mem_map.mpr ⟨X, List.mem_cons_of_mem _ hX, rfl⟩)
        have hne_L : X.absId ≠ L.absId := fun h => hnd'.2.1 (h ▸ List.mem_map.mpr ⟨X, hX, rfl⟩)
        simp only [S_mid, LLBCSharp.State.pushAbs, LLBCSharp.State.removeAbs,
          List.mem_append, List.mem_filter, List.mem_singleton]
        exact Or.inl ⟨⟨hX_S, bne_iff_ne.mpr hne_acc⟩, bne_iff_ne.mpr hne_L⟩
      have hnd' : ((A_mid :: L' :: rest').map (·.absId)).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨X, hX, he⟩
          have hmX : X ∈ acc :: L :: L' :: rest' := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hX)
          obtain ⟨mX, hmX_eq, hmX_lt⟩ := hm_lt X hmX
          have htmp_eq : A_mid.absId = fanoutAbsId absId nextTmp := rfl
          have := (fanoutAbsId_inj (hmX_eq.symm.trans (he ▸ htmp_eq))).2
          omega
        · exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      have huniq_mid : ∀ aid, S_mid.UniqueAbsAt aid :=
        uniqueAbsAt_pushAbs_of_fresh_merge
          (fun aid => uniqueAbsAt_removeAbs_merge (uniqueAbsAt_removeAbs_merge (huniq aid))) hfresh_tmp
      have hfreshTmp' : ∀ m : Nat, nextTmp + 1 ≤ m → S_mid.FreshAbsId (fanoutAbsId absId m) := by
        intro m hm ⟨B, hB, hBid⟩
        simp only [S_mid, LLBCSharp.State.pushAbs, LLBCSharp.State.removeAbs,
          List.mem_append, List.mem_filter, List.mem_singleton] at hB
        rcases hB with ⟨⟨hB_S, _⟩, _⟩ | rfl
        · exact hfreshTmp m (by omega) ⟨B, hB_S, hBid⟩
        · have := (fanoutAbsId_inj hBid).2; omega
      have hfreshTarget' : S_mid.FreshAbsId (fanoutAbsId absId targetIdx) := by
        intro ⟨B, hB, hBid⟩
        simp only [S_mid, LLBCSharp.State.pushAbs, LLBCSharp.State.removeAbs,
          List.mem_append, List.mem_filter, List.mem_singleton] at hB
        rcases hB with ⟨⟨hB_S, _⟩, _⟩ | rfl
        · exact hfreshTarget ⟨B, hB_S, hBid⟩
        · have := (fanoutAbsId_inj hBid).2; omega
      have hm_lt' : ∀ X ∈ A_mid :: L' :: rest', ∃ m, X.absId = fanoutAbsId absId m ∧ m < nextTmp + 1 := by
        intro X hX
        rcases List.mem_cons.mp hX with rfl | hX
        · exact ⟨nextTmp, rfl, by omega⟩
        · obtain ⟨m, hm, hlt⟩ := hm_lt X (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hX))
          exact ⟨m, hm, by omega⟩
      have hneTarget' : ∀ X ∈ A_mid :: L' :: rest', X.absId ≠ fanoutAbsId absId targetIdx := by
        intro X hX
        rcases List.mem_cons.mp hX with rfl | hX
        · intro he; have := (fanoutAbsId_inj he).2; omega
        · exact hneTarget X (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hX))
      have hnoWait' : ∀ C ∈ S_mid.abs, ∀ m : Nat, fanoutAbsId absId m ∉ C.waitsOn := by
        intro C hC m
        simp only [S_mid, LLBCSharp.State.pushAbs, LLBCSharp.State.removeAbs,
          List.mem_append, List.mem_filter, List.mem_singleton] at hC
        rcases hC with ⟨⟨hC_S, _⟩, _⟩ | rfl
        · exact hnoWait C hC_S m
        · rw [hA_mid_leaf.2.2.1]; simp
      have hstep2 := ih (nextTmp + 1) A_mid targetIdx S_mid k_r (by simp)
        hA_mid_leaf hrem' hA_mid_mem hrem_mem' hnd' huniq_mid
        hfreshTmp' hfreshTarget' (by omega) hm_lt' hneTarget' hnoWait'
      have hstep12 := LLBCSharp.StateRelITree.trans hstep1 hstep2
      have hS_out_eq :
          ({ env := S_mid.env
             abs := S_mid.abs.filter (fun B => !((A_mid :: L' :: rest').any (fun X => B.absId == X.absId))) ++
               [{ absId := fanoutAbsId absId targetIdx
                  regions := [c]
                  vals := A_mid.vals ++ (L' :: rest').flatMap LLBCSharp.RegionAbs.vals
                  projs := [] }] } : LLBCSharp.State) =
          ({ env := S.env
             abs := S.abs.filter (fun B => !((acc :: L :: L' :: rest').any (fun X => B.absId == X.absId))) ++
               [{ absId := fanoutAbsId absId targetIdx
                  regions := [c]
                  vals := acc.vals ++ (L :: L' :: rest').flatMap LLBCSharp.RegionAbs.vals
                  projs := [] }] } : LLBCSharp.State) := by
        apply LLBCSharp.State.ext
        · intro _; rfl
        · dsimp only
          have hvals_eq : A_mid.vals ++ (L' :: rest').flatMap LLBCSharp.RegionAbs.vals =
              acc.vals ++ (L :: L' :: rest').flatMap LLBCSharp.RegionAbs.vals := by
            simp [A_mid, unionAbsEF, List.flatMap_cons, List.append_assoc]
          rw [hvals_eq]
          congr 1
          dsimp only [S_mid, LLBCSharp.State.pushAbs, LLBCSharp.State.removeAbs]
          rw [List.filter_append]
          have hA_mid_drop : (!((A_mid :: L' :: rest').any (fun X => A_mid.absId == X.absId))) = false := by
            simp
          have hflt1 : [A_mid].filter (fun B => !((A_mid :: L' :: rest').any (fun X => B.absId == X.absId))) = [] := by
            dsimp only [List.filter]; rw [hA_mid_drop]
          rw [hflt1, List.append_nil, filter_removeAbs_two, list_filter_not_any_two]
          apply List.filter_congr
          intro B hB_S
          have hB_ne_mid : (B.absId == A_mid.absId) = false :=
            beq_false_of_ne (fun h => hfresh_tmp0 ⟨B, hB_S, h⟩)
          simp [List.any_cons, hB_ne_mid, Bool.or_assoc]
      rw [hS_out_eq] at hstep12
      exact hstep12

private theorem state_mergeOneRegion_sound {E : Effect} {R : Type}
    (u : LLBCSharp.Unnamed) (absId : LLBCSharp.AbsId)
    (nextTmp : Nat) (leaves : List LLBCSharp.RegionAbs) (targetIdx : Nat) (c : LLBC.RegionVar)
    (S : LLBCSharp.State) (k_r : LLBCSharp.ContITree E R)
    (hne : leaves ≠ [])
    (hS_none : S (.unnamed u) = none)
    (hleaves : ∀ L ∈ leaves, IsLeafOrMergedAbsEF c L)
    (hleaves_mem : ∀ L ∈ leaves, L ∈ S.abs)
    (hnd : (leaves.map (·.absId)).Nodup)
    (huniq : ∀ aid, S.UniqueAbsAt aid)
    (hfreshTmp : ∀ m : Nat, nextTmp ≤ m → S.FreshAbsId (fanoutAbsId absId m))
    (hfreshTarget : S.FreshAbsId (fanoutAbsId absId targetIdx))
    (htarget_lt : targetIdx < nextTmp)
    (hm_lt : ∀ L ∈ leaves, ∃ m, L.absId = fanoutAbsId absId m ∧ m < nextTmp)
    (hneTarget : ∀ L ∈ leaves, L.absId ≠ fanoutAbsId absId targetIdx)
    (hnoWait : ∀ C ∈ S.abs, ∀ m : Nat, fanoutAbsId absId m ∉ C.waitsOn) :
    let res := synthMergeOneRegionTrans (E := E) (R := R) u absId nextTmp leaves targetIdx c
    let A_final : LLBCSharp.RegionAbs :=
      { absId := fanoutAbsId absId targetIdx
        regions := [c]
        vals := leaves.flatMap LLBCSharp.RegionAbs.vals
        projs := [] }
    let S_out : LLBCSharp.State :=
      { env := S.env
        abs := S.abs.filter (fun B => !(leaves.any (fun X => B.absId == X.absId))) ++ [A_final] }
    LLBCSharp.StateRelITree S S_out k_r (res.2 k_r) := by
  cases leaves with
  | nil => exact absurd rfl hne
  | cons L₀ rest =>
    cases rest with
    | nil =>
      dsimp only [synthMergeOneRegionTrans]
      let dummyId := fanoutAbsId absId nextTmp
      let DummyInit : LLBCSharp.RegionAbs := { absId := dummyId, regions := [c], vals := [.lit .unit] }
      let Dummy : LLBCSharp.RegionAbs := { absId := dummyId, regions := [c], vals := [] }
      let targetId := fanoutAbsId absId targetIdx
      let A_final := unionAbsEF L₀ Dummy targetId
      have hL₀_leaf := hleaves L₀ List.mem_cons_self
      have hL₀_mem := hleaves_mem L₀ List.mem_cons_self
      have hfresh_dummy : S.FreshAbsId dummyId := hfreshTmp nextTmp (Nat.le_refl _)
      have hne_L₀_dummy : L₀.absId ≠ dummyId := by
        obtain ⟨m₀, hm₀, hm₀_lt⟩ := hm_lt L₀ List.mem_cons_self
        intro he
        have := (fanoutAbsId_inj (hm₀.symm.trans he)).2
        omega
      let k_merge := LLBCSharp.synthesizeMergeAbsITree L₀ Dummy A_final k_r
      let k_toAbs : LLBCSharp.ContITree E R := fun ρ => k_merge (ρ.setBack dummyId (fun _ => .ret []))
      have hstep1 : LLBCSharp.StateRelITree S (S.set (.unnamed u) (.lit .unit)) k_toAbs
          (fun ρ => ITree.bind (.ret (.lit (LLBCSharp.evalLitData .unit)))
            (fun dv => k_toAbs (ρ.setVar (.anon u) dv))) :=
        LLBCSharp.StateRelITree.anonValue hS_none rfl (.lit .unit)
      let S₁ := S.set (.unnamed u) (.lit .unit)
      have hlook₁ : S₁ (.unnamed u) = some (.lit .unit) := by
        simp [S₁, LLBCSharp.State.set_apply]
      have htoAbs₁ : LLBCSharp.ToAbsITree
          (fun ρ => match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.ub)
          (.lit .unit) [DummyInit] k_merge k_toAbs :=
        .plain dummyId [c] rfl hL₀_leaf.2.2.2.2.2.2
      have hfresh₁ : ∀ A ∈ [DummyInit], S₁.FreshAbsId A.absId := by
        intro A hA
        simp only [List.mem_singleton] at hA; subst hA
        exact hfresh_dummy
      have hstep2 := LLBCSharp.StateRelITree.toAbs hlook₁ htoAbs₁ (by simp) hfresh₁
        (fun A hA => by
          simp only [List.mem_singleton] at hA; subst hA
          simp [DummyInit, LLBCSharp.Val.noNestedMutSlots])
      have hS₂_eq : ((S₁.erase (.unnamed u)).pushAbsList [DummyInit]) = S.pushAbs DummyInit := by
        rw [LLBCSharp.State.erase_set_of_none hS_none (.lit .unit)]
        rfl
      rw [hS₂_eq] at hstep2
      let S₂ := S.pushAbs DummyInit
      have hfind_dummy : S₂.findAbs? DummyInit.absId = some DummyInit := by
        exact findAbs?_of_uniqueAbsAt_mem (by simp [S₂, LLBCSharp.State.pushAbs])
          (uniqueAbsAt_pushAbs_of_fresh_merge huniq hfresh_dummy dummyId)
      have huniq₂ : S₂.UniqueAbsAt DummyInit.absId :=
        uniqueAbsAt_pushAbs_of_fresh_merge huniq hfresh_dummy dummyId
      have hstep3 := LLBCSharp.StateRelITree.absClearValue (Ω_l := S₂) (A := DummyInit) (k_r := k_merge)
        hfind_dummy rfl (pre := []) (suf := []) rfl huniq₂
      have hS₃_eq : S₂.updateAbsVals dummyId ([] ++ []) = S.pushAbs Dummy := by
        apply LLBCSharp.State.ext
        · intro _; rfl
        · dsimp only [S₂, LLBCSharp.State.updateAbsVals, LLBCSharp.State.pushAbs]
          rw [List.map_append, List.map_singleton, List.append_nil]
          have hkeep : S.abs.map (fun A => if A.absId == dummyId then { A with vals := [] } else A) =
              S.abs := by
            conv => rhs; rw [← List.map_id S.abs]
            apply List.map_congr_left
            intro B hB
            have hne : (B.absId == dummyId) = false :=
              beq_false_of_ne (fun h => hfresh_dummy ⟨B, hB, h⟩)
            simp [hne]
          rw [hkeep]
          simp [DummyInit, Dummy]
      rw [hS₃_eq] at hstep3
      let S₃ := S.pushAbs Dummy
      have huniq₃ : ∀ aid, S₃.UniqueAbsAt aid := uniqueAbsAt_pushAbs_of_fresh_merge huniq hfresh_dummy
      have hfind_L₀ : S₃.findAbs? L₀.absId = some L₀ :=
        findAbs?_of_uniqueAbsAt_mem (by simp [S₃, LLBCSharp.State.pushAbs, hL₀_mem]) (huniq₃ L₀.absId)
      have hfind_Dummy : S₃.findAbs? Dummy.absId = some Dummy :=
        findAbs?_of_uniqueAbsAt_mem (by simp [S₃, LLBCSharp.State.pushAbs]) (huniq₃ Dummy.absId)
      have hDummy_leaf : IsLeafOrMergedAbsEF c Dummy :=
        ⟨rfl, rfl, rfl, rfl, rfl, (fun _ h => by cases h), hL₀_leaf.2.2.2.2.2.2⟩
      have hfresh_t3 : ((S₃.removeAbs L₀.absId).removeAbs Dummy.absId).FreshAbsId targetId := by
        apply freshAbsId_removeAbs_merge; apply freshAbsId_removeAbs_merge
        intro ⟨B, hB, hBid⟩
        simp only [S₃, LLBCSharp.State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact hfreshTarget ⟨B, hB, hBid⟩
        · have := (fanoutAbsId_inj hBid).2; omega
      have hnoWait₃ : ∀ C ∈ S₃.abs, L₀.absId ∉ C.waitsOn ∧ Dummy.absId ∉ C.waitsOn := by
        intro C hC
        simp only [S₃, LLBCSharp.State.pushAbs, List.mem_append, List.mem_singleton] at hC
        rcases hC with hC | rfl
        · obtain ⟨m₀, hm₀, _⟩ := hm_lt L₀ List.mem_cons_self
          exact ⟨hm₀ ▸ hnoWait C hC m₀, hnoWait C hC nextTmp⟩
        · simp [Dummy]
      have hstep4 := stateRelITree_mergeAbs_leaf hL₀_leaf hDummy_leaf hfind_L₀ hfind_Dummy
        hne_L₀_dummy (huniq₃ L₀.absId) (huniq₃ Dummy.absId) hfresh_t3 hnoWait₃ (k_r := k_r)
      have hA_eq : A_final =
          { absId := fanoutAbsId absId targetIdx
            regions := [c]
            vals := [L₀].flatMap LLBCSharp.RegionAbs.vals
            projs := [] } := by
        simpa [Dummy, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
          unionAbsEF_eq_targetAbs (targetId := targetId) hL₀_leaf hDummy_leaf
      have hS_out_eq : (((S₃.removeAbs L₀.absId).removeAbs Dummy.absId).pushAbs A_final) =
          ({ env := S.env
             abs := S.abs.filter (fun B => !([L₀].any (fun X => B.absId == X.absId))) ++
               [{ absId := fanoutAbsId absId targetIdx
                  regions := [c]
                  vals := [L₀].flatMap LLBCSharp.RegionAbs.vals
                  projs := [] }] } : LLBCSharp.State) := by
        rw [hA_eq]
        apply LLBCSharp.State.ext
        · intro _; rfl
        · dsimp only [S₃, LLBCSharp.State.pushAbs, LLBCSharp.State.removeAbs]
          congr 1
          have hkeep_Dummy : [Dummy].filter (fun A => A.absId != L₀.absId) = [Dummy] := by
            have hne_dum : (Dummy.absId != L₀.absId) = true := bne_iff_ne.mpr hne_L₀_dummy.symm
            simp [hne_dum]
          have hdrop_dum : [Dummy].filter (fun A => A.absId != Dummy.absId) = [] := by
            simp
          rw [List.filter_append, hkeep_Dummy, List.filter_append, hdrop_dum,
            List.append_nil, filter_removeAbs_two]
          apply List.filter_congr
          intro B hB
          have hB_ne : (B.absId == Dummy.absId) = false :=
            beq_false_of_ne (fun h => hfresh_dummy ⟨B, hB, h⟩)
          simp [List.any_cons, hB_ne]
      rw [hS_out_eq] at hstep4
      exact LLBCSharp.StateRelITree.trans hstep1
        (LLBCSharp.StateRelITree.trans hstep2 (LLBCSharp.StateRelITree.trans hstep3 hstep4))
    | cons L₁ rest' =>
      dsimp only [synthMergeOneRegionTrans]
      exact state_mergeManyLeaves_sound absId c (L₁ :: rest') nextTmp L₀ targetIdx S k_r
        (by simp) (hleaves L₀ List.mem_cons_self)
        (fun L hL => hleaves L (List.mem_cons_of_mem _ hL))
        (hleaves_mem L₀ List.mem_cons_self)
        (fun L hL => hleaves_mem L (List.mem_cons_of_mem _ hL))
        hnd huniq hfreshTmp hfreshTarget htarget_lt hm_lt hneTarget hnoWait

private theorem state_mergeRegions_sound {E : Effect} {R : Type}
    (u : LLBCSharp.Unnamed) (absId : LLBCSharp.AbsId)
    (Ω₀ : LLBCSharp.State) (As_raw : List LLBCSharp.RegionAbs)
    (k_uniq : Nat)
    (hΩ₀_none : Ω₀ (.unnamed u) = none)
    (hΩ₀_fresh : ∀ m : Nat, Ω₀.FreshAbsId (fanoutAbsId absId m))
    (hΩ₀_uniq : ∀ aid, Ω₀.UniqueAbsAt aid)
    (hΩ₀_noWait : ∀ C ∈ Ω₀.abs, ∀ m : Nat, fanoutAbsId absId m ∉ C.waitsOn)
    (hAs_nd : (As_raw.map (·.absId)).Nodup)
    (hAs_props : ∀ L ∈ As_raw,
      (∃ c, IsLeafOrMergedAbsEF c L) ∧
      (∃ m, L.absId = fanoutAbsId absId m ∧ k_uniq ≤ m ∧ m < k_uniq + As_raw.length)) :
    ∀ (pending done : List (LLBC.RegionVar × Nat)) (nextTmp : Nat) (k_r : LLBCSharp.ContITree E R),
      k_uniq + As_raw.length ≤ nextTmp →
      ((done ++ pending).map Prod.fst).Nodup →
      ((done ++ pending).map Prod.snd).Nodup →
      (∀ p ∈ done ++ pending, p.2 < k_uniq) →
      (∀ p ∈ pending, ∃ L ∈ As_raw, L.regions = [p.1]) →
      let remRaw := As_raw.filter (fun L => !(done.any (fun p => L.regions == [p.1])))
      let doneAbs := done.map (fun p =>
        ({ absId := fanoutAbsId absId p.2
           regions := [p.1]
           vals := (As_raw.filter (fun L => L.regions == [p.1])).flatMap LLBCSharp.RegionAbs.vals
           projs := [] } : LLBCSharp.RegionAbs))
      let S_cur : LLBCSharp.State := { env := Ω₀.env, abs := Ω₀.abs ++ remRaw ++ doneAbs }
      let allDoneAbs := (done ++ pending).map (fun p =>
        ({ absId := fanoutAbsId absId p.2
           regions := [p.1]
           vals := (As_raw.filter (fun L => L.regions == [p.1])).flatMap LLBCSharp.RegionAbs.vals
           projs := [] } : LLBCSharp.RegionAbs))
      let remEnd := As_raw.filter (fun L => !((done ++ pending).any (fun p => L.regions == [p.1])))
      let S_end : LLBCSharp.State := { env := Ω₀.env, abs := Ω₀.abs ++ remEnd ++ allDoneAbs }
      LLBCSharp.StateRelITree S_cur S_end k_r
        (synthGroupByRegionsITree u absId nextTmp As_raw pending k_r) := by
  intro pending
  induction pending with
  | nil =>
    intro done nextTmp k_r _ _ _ _ _
    simp [synthGroupByRegionsITree]
    exact LLBCSharp.StateRelITree.refl _ k_r
  | cons p rest ih =>
    rcases p with ⟨c, j⟩
    intro done nextTmp k_r hnext_ge hnd_fst hnd_snd hlt_k hhas_leaf
    dsimp only [synthGroupByRegionsITree]
    let remRaw := As_raw.filter (fun L => !(done.any (fun q => L.regions == [q.1])))
    let doneAbs := done.map (fun q =>
      ({ absId := fanoutAbsId absId q.2
         regions := [q.1]
         vals := (As_raw.filter (fun L => L.regions == [q.1])).flatMap LLBCSharp.RegionAbs.vals
         projs := [] } : LLBCSharp.RegionAbs))
    let S_cur : LLBCSharp.State := { env := Ω₀.env, abs := Ω₀.abs ++ remRaw ++ doneAbs }
    let leaves := As_raw.filter (fun L => L.regions == [c])
    have hc_not_done : c ∉ done.map Prod.fst := by
      have h1 := hnd_fst
      rw [List.map_append, List.nodup_append] at h1
      intro hc
      exact h1.2.2 c hc c (by simp) rfl
    have hj_not_done : j ∉ done.map Prod.snd := by
      have h1 := hnd_snd
      rw [List.map_append, List.nodup_append] at h1
      intro hj
      exact h1.2.2 j hj j (by simp) rfl
    have hj_lt : j < k_uniq := hlt_k (c, j) (List.mem_append_right _ List.mem_cons_self)
    have hleaves_ne : leaves ≠ [] := by
      obtain ⟨L, hL, hLr⟩ := hhas_leaf (c, j) List.mem_cons_self
      intro he
      have hm : L ∈ leaves := List.mem_filter.mpr ⟨hL, by simp [hLr]⟩
      rw [he] at hm; cases hm
    have hleaves_props : ∀ L ∈ leaves, IsLeafOrMergedAbsEF c L := by
      intro L hL
      rw [List.mem_filter] at hL
      obtain ⟨c', hc'⟩ := (hAs_props L hL.1).1
      have hreg_eq : L.regions = [c] := beq_iff_eq.mp hL.2
      have hc_eq : c' = c := by
        have := hc'.1
        rw [hreg_eq] at this; exact (List.cons.inj this).1.symm
      exact hc_eq ▸ hc'
    have hleaves_mem : ∀ L ∈ leaves, L ∈ S_cur.abs := by
      intro L hL
      rw [List.mem_filter] at hL
      have hL_rem : L ∈ remRaw := by
        rw [List.mem_filter]
        refine ⟨hL.1, ?_⟩
        rw [Bool.not_eq_true', List.any_eq_false]
        intro q hq
        have hq_ne : c ≠ q.1 := fun he => hc_not_done (he ▸ List.mem_map_of_mem hq)
        have hLr : L.regions = [c] := beq_iff_eq.mp hL.2
        simp [hLr, beq_false_of_ne hq_ne]
      simp [S_cur, List.mem_append, hL_rem]
    have hleaves_nd : (leaves.map (·.absId)).Nodup := by
      have hsub : ∀ xs : List LLBCSharp.RegionAbs, (xs.map (·.absId)).Nodup →
          ∀ p : LLBCSharp.RegionAbs → Bool, ((xs.filter p).map (·.absId)).Nodup := by
        intro xs hxs p
        induction xs with
        | nil => exact .nil
        | cons X xs' ihx =>
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hxs
          dsimp only [List.filter]
          split
          · simp only [List.map_cons, List.nodup_cons, List.mem_map]
            refine ⟨fun ⟨Y, hY, hYe⟩ => hxs.1 ⟨Y, (List.mem_filter.mp hY).1, hYe⟩, ihx hxs.2⟩
          · exact ihx hxs.2
      exact hsub As_raw hAs_nd _
    have hcur_fresh_ge : ∀ m : Nat, k_uniq + As_raw.length ≤ m → S_cur.FreshAbsId (fanoutAbsId absId m) := by
      intro m hm ⟨B, hB, hBid⟩
      simp only [S_cur, List.mem_append] at hB
      rcases hB with (hB | hB) | hB
      · exact hΩ₀_fresh m ⟨B, hB, hBid⟩
      · rw [List.mem_filter] at hB
        obtain ⟨mB, hmB, _, hmB_lt⟩ := (hAs_props B hB.1).2
        have := (fanoutAbsId_inj (hmB.symm.trans hBid)).2
        omega
      · rw [List.mem_map] at hB
        obtain ⟨q, hq, rfl⟩ := hB
        have hq_lt := hlt_k q (List.mem_append_left _ hq)
        have := (fanoutAbsId_inj hBid).2
        omega
    have hcur_fresh_j : S_cur.FreshAbsId (fanoutAbsId absId j) := by
      intro ⟨B, hB, hBid⟩
      simp only [S_cur, List.mem_append] at hB
      rcases hB with (hB | hB) | hB
      · exact hΩ₀_fresh j ⟨B, hB, hBid⟩
      · rw [List.mem_filter] at hB
        obtain ⟨mB, hmB, hk_le, _⟩ := (hAs_props B hB.1).2
        have := (fanoutAbsId_inj (hmB.symm.trans hBid)).2
        omega
      · rw [List.mem_map] at hB
        obtain ⟨q, hq, rfl⟩ := hB
        have := (fanoutAbsId_inj hBid).2
        exact hj_not_done (this ▸ List.mem_map_of_mem hq)
    have hcur_uniq : ∀ aid, S_cur.UniqueAbsAt aid := by
      have hrem_nd : (remRaw.map (·.absId)).Nodup := by
        have hsub : ∀ xs : List LLBCSharp.RegionAbs, (xs.map (·.absId)).Nodup →
            ∀ p : LLBCSharp.RegionAbs → Bool, ((xs.filter p).map (·.absId)).Nodup := by
          intro xs hxs p
          induction xs with
          | nil => exact .nil
          | cons X xs' ihx =>
            simp only [List.map_cons, List.nodup_cons, List.mem_map] at hxs
            dsimp only [List.filter]
            split
            · simp only [List.map_cons, List.nodup_cons, List.mem_map]
              refine ⟨fun ⟨Y, hY, hYe⟩ => hxs.1 ⟨Y, (List.mem_filter.mp hY).1, hYe⟩, ihx hxs.2⟩
            · exact ihx hxs.2
        exact hsub As_raw hAs_nd _
      have hdone_nd : (doneAbs.map (·.absId)).Nodup := by
        dsimp only [doneAbs]
        rw [List.map_map]
        have hnd_done_snd : (done.map Prod.snd).Nodup := by
          have h1 := hnd_snd; rw [List.map_append, List.nodup_append] at h1; exact h1.1
        have hgen : ∀ (xs : List (LLBC.RegionVar × Nat)), (xs.map Prod.snd).Nodup →
            (xs.map (fun x => fanoutAbsId absId x.2)).Nodup := by
          intro xs hxs
          induction xs with
          | nil => exact .nil
          | cons q qs ihq =>
            simp only [List.map_cons, List.nodup_cons, List.mem_map] at hxs ⊢
            exact ⟨fun ⟨r, hr, he⟩ => hxs.1 ⟨r, hr, (fanoutAbsId_inj he).2⟩, ihq hxs.2⟩
        exact hgen done hnd_done_snd
      have hcomb_nd : ((remRaw ++ doneAbs).map (·.absId)).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hrem_nd, hdone_nd, fun a ha b hb heq => ?_⟩
        rw [List.mem_map] at ha hb
        obtain ⟨L, hL, rfl⟩ := ha
        obtain ⟨D, hD, rfl⟩ := hb
        rw [List.mem_filter] at hL
        obtain ⟨mL, hmL, hk_le, _⟩ := (hAs_props L hL.1).2
        dsimp only [doneAbs] at hD
        rw [List.mem_map] at hD
        obtain ⟨q, hq, rfl⟩ := hD
        have hq_lt := hlt_k q (List.mem_append_left _ hq)
        have := (fanoutAbsId_inj (hmL.symm.trans heq)).2
        omega
      have hcomb_fresh : ∀ A ∈ remRaw ++ doneAbs, Ω₀.FreshAbsId A.absId := by
        intro A hA
        rcases List.mem_append.mp hA with hA | hA
        · rw [List.mem_filter] at hA
          obtain ⟨mA, hmA, _⟩ := (hAs_props A hA.1).2
          rw [hmA]; exact hΩ₀_fresh mA
        · rw [List.mem_map] at hA
          obtain ⟨q, _, rfl⟩ := hA
          exact hΩ₀_fresh q.2
      have hpush := uniqueAbsAt_pushAbsList_of_fresh_merge (remRaw ++ doneAbs) Ω₀ hΩ₀_uniq hcomb_nd hcomb_fresh
      simpa [S_cur, LLBCSharp.State.pushAbsList, List.append_assoc] using hpush
    have hcur_noWait : ∀ C ∈ S_cur.abs, ∀ m : Nat, fanoutAbsId absId m ∉ C.waitsOn := by
      intro C hC m
      simp only [S_cur, List.mem_append] at hC
      rcases hC with (hC | hC) | hC
      · exact hΩ₀_noWait C hC m
      · rw [List.mem_filter] at hC
        obtain ⟨c', hc'⟩ := (hAs_props C hC.1).1
        rw [hc'.2.2.1]; simp
      · rw [List.mem_map] at hC
        obtain ⟨_, _, rfl⟩ := hC
        simp
    have hleaves_lt : ∀ L ∈ leaves, ∃ m, L.absId = fanoutAbsId absId m ∧ m < nextTmp := by
      intro L hL
      rw [List.mem_filter] at hL
      obtain ⟨m, hm, _, hm_lt⟩ := (hAs_props L hL.1).2
      exact ⟨m, hm, Nat.lt_of_lt_of_le hm_lt hnext_ge⟩
    have hleaves_ne_j : ∀ L ∈ leaves, L.absId ≠ fanoutAbsId absId j := by
      intro L hL he
      rw [List.mem_filter] at hL
      obtain ⟨m, hm, hk_le, _⟩ := (hAs_props L hL.1).2
      have := (fanoutAbsId_inj (hm.symm.trans he)).2
      omega
    have hstep1 := state_mergeOneRegion_sound u absId nextTmp leaves j c S_cur
      (synthGroupByRegionsITree u absId
        (synthMergeOneRegionTrans (E := E) (R := R) u absId nextTmp leaves j c).1
        As_raw rest k_r)
      hleaves_ne hΩ₀_none hleaves_props hleaves_mem hleaves_nd hcur_uniq
      (fun m hm => hcur_fresh_ge m (Nat.le_trans hnext_ge hm))
      hcur_fresh_j (Nat.lt_of_lt_of_le hj_lt (Nat.le_trans (Nat.le_add_right _ _) hnext_ge))
      hleaves_lt hleaves_ne_j hcur_noWait
    let nextTmp' := (synthMergeOneRegionTrans (E := E) (R := R) u absId nextTmp leaves j c).1
    have hnext'_ge : k_uniq + As_raw.length ≤ nextTmp' :=
      Nat.le_trans hnext_ge (synthMergeOneRegionTrans_le u absId nextTmp leaves j c hleaves_props)
    have hnd_fst' : (((done ++ [(c, j)]) ++ rest).map Prod.fst).Nodup := by
      simpa [List.append_assoc] using hnd_fst
    have hnd_snd' : (((done ++ [(c, j)]) ++ rest).map Prod.snd).Nodup := by
      simpa [List.append_assoc] using hnd_snd
    have hlt_k' : ∀ q ∈ (done ++ [(c, j)]) ++ rest, q.2 < k_uniq := by
      intro q hq; apply hlt_k; simpa [List.append_assoc] using hq
    have hhas_leaf' : ∀ q ∈ rest, ∃ L ∈ As_raw, L.regions = [q.1] :=
      fun q hq => hhas_leaf q (List.mem_cons_of_mem _ hq)
    have hstep2 := ih (done ++ [(c, j)]) nextTmp' k_r hnext'_ge hnd_fst' hnd_snd' hlt_k' hhas_leaf'
    have hmid_eq :
        ({ env := S_cur.env
           abs := S_cur.abs.filter (fun B => !(leaves.any (fun X => B.absId == X.absId))) ++
             [{ absId := fanoutAbsId absId j
                regions := [c]
                vals := leaves.flatMap LLBCSharp.RegionAbs.vals
                projs := [] }] } : LLBCSharp.State) =
        ({ env := Ω₀.env
           abs := Ω₀.abs ++
             As_raw.filter (fun L => !((done ++ [(c, j)]).any (fun q => L.regions == [q.1]))) ++
             (done ++ [(c, j)]).map (fun q =>
               ({ absId := fanoutAbsId absId q.2
                  regions := [q.1]
                  vals := (As_raw.filter (fun L => L.regions == [q.1])).flatMap LLBCSharp.RegionAbs.vals
                  projs := [] } : LLBCSharp.RegionAbs)) } : LLBCSharp.State) := by
      apply LLBCSharp.State.ext
      · intro _; rfl
      · dsimp only [S_cur]
        rw [List.map_append, List.map_singleton, ← List.append_assoc]
        congr 1
        rw [List.filter_append, List.filter_append]
        have hΩ₀_keep : Ω₀.abs.filter (fun B => !(leaves.any (fun X => B.absId == X.absId))) = Ω₀.abs := by
          rw [List.filter_eq_self]
          intro B hB
          rw [Bool.not_eq_true', List.any_eq_false]
          intro X hX he
          rw [List.mem_filter] at hX
          obtain ⟨mX, hmX, _⟩ := (hAs_props X hX.1).2
          exact hΩ₀_fresh mX ⟨B, hB, hmX ▸ (beq_iff_eq.mp he)⟩
        have hdone_keep : doneAbs.filter (fun B => !(leaves.any (fun X => B.absId == X.absId))) = doneAbs := by
          rw [List.filter_eq_self]
          intro B hB
          rw [Bool.not_eq_true', List.any_eq_false]
          intro X hX he
          rw [List.mem_filter] at hX
          obtain ⟨mX, hmX, hk_le, _⟩ := (hAs_props X hX.1).2
          dsimp only [doneAbs] at hB
          rw [List.mem_map] at hB
          obtain ⟨q, hq, rfl⟩ := hB
          have hq_lt := hlt_k q (List.mem_append_left _ hq)
          have := (fanoutAbsId_inj (hmX.symm.trans (beq_iff_eq.mp he).symm)).2
          omega
        have hrem_eq : remRaw.filter (fun B => !(leaves.any (fun X => B.absId == X.absId))) =
            As_raw.filter (fun L => !((done ++ [(c, j)]).any (fun q => L.regions == [q.1]))) := by
          dsimp only [remRaw]
          rw [list_filter_not_any_two]
          apply List.filter_congr
          intro L hL
          have hin : leaves.any (fun X => L.absId == X.absId) = (L.regions == [c]) := by
            by_cases hLc : L.regions = [c]
            · simp only [hLc, beq_self_eq_true]
              rw [List.any_eq_true]
              exact ⟨L, List.mem_filter.mpr ⟨hL, by simp [hLc]⟩, beq_self_eq_true _⟩
            · have hbf : (L.regions == [c]) = false := beq_false_of_ne hLc
              rw [hbf]
              rw [Bool.eq_false_iff]
              intro h_any
              rw [List.any_eq_true] at h_any
              rcases h_any with ⟨X, hX, hXe⟩
              rw [List.mem_filter] at hX
              have hid_eq : L.absId = X.absId := beq_iff_eq.mp hXe
              have hLX : L = X := by
                have hnd_s : ∀ ys : List LLBCSharp.RegionAbs, (ys.map (·.absId)).Nodup →
                    ∀ a ∈ ys, ∀ b ∈ ys, a.absId = b.absId → a = b := by
                  intro ys hys a ha b hb hab
                  induction ys with
                  | nil => cases ha
                  | cons y ys' ihy =>
                    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hys
                    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
                    · rfl
                    · exact absurd ⟨b, hb', hab.symm⟩ hys.1
                    · exact absurd ⟨a, ha', hab⟩ hys.1
                    · exact ihy hys.2 ha' hb'
                exact hnd_s As_raw hAs_nd L hL X hX.1 hid_eq
              subst hLX
              exact hLc (beq_iff_eq.mp hX.2)
          rw [hin]
          simp [List.any_append]
        rw [hΩ₀_keep, hrem_eq, hdone_keep]
    dsimp only [S_cur] at hstep1
    rw [hmid_eq] at hstep1
    have hstep12 := LLBCSharp.StateRelITree.trans hstep1 hstep2
    have hend_eq :
        ({ env := Ω₀.env
           abs := Ω₀.abs ++
             As_raw.filter (fun L : LLBCSharp.RegionAbs => !(((done ++ [(c, j)]) ++ rest).any (fun q => L.regions == [q.1]))) ++
             ((done ++ [(c, j)]) ++ rest).map (fun q : LLBC.RegionVar × Nat =>
               ({ absId := fanoutAbsId absId q.2
                  regions := [q.1]
                  vals := (As_raw.filter (fun L => L.regions == [q.1])).flatMap LLBCSharp.RegionAbs.vals
                  projs := [] } : LLBCSharp.RegionAbs)) } : LLBCSharp.State) =
        ({ env := Ω₀.env
           abs := Ω₀.abs ++
             As_raw.filter (fun L : LLBCSharp.RegionAbs => !((done ++ (c, j) :: rest).any (fun q => L.regions == [q.1]))) ++
             (done ++ (c, j) :: rest).map (fun q : LLBC.RegionVar × Nat =>
               ({ absId := fanoutAbsId absId q.2
                  regions := [q.1]
                  vals := (As_raw.filter (fun L => L.regions == [q.1])).flatMap LLBCSharp.RegionAbs.vals
                  projs := [] } : LLBCSharp.RegionAbs)) } : LLBCSharp.State) := by
      simp [List.append_assoc]
    rw [hend_eq] at hstep12
    exact hstep12

/-! ## Section 4: Top-Level `expandSymBVal_toAbs_grouped_itree` Theorem -/

private theorem zipIdx_map_fst_eq {α : Type _} :
    ∀ (xs : List α) (k : Nat), (xs.zipIdx k).map Prod.fst = xs
  | [], _ => rfl
  | x :: xs, k => by simp [List.zipIdx_cons, zipIdx_map_fst_eq xs (k + 1)]

private theorem zipIdx_map_snd_eq_range_merge {α : Type _} :
    ∀ (xs : List α) (k : Nat), (xs.zipIdx k).map Prod.snd = (List.range xs.length).map (· + k)
  | [], _ => rfl
  | _ :: xs, k => by
    simp only [List.zipIdx_cons, List.map_cons, List.length_cons, zipIdx_map_snd_eq_range_merge xs (k + 1)]
    have hr : (List.range (xs.length + 1)).map (· + k) =
        k :: (List.range xs.length).map (· + (k + 1)) := by
      generalize xs.length = n
      induction n with
      | zero => simp [List.range_succ]
      | succ m ihm =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ihm,
          List.range_succ, List.map_append, List.map_cons, List.map_nil]
        simp only [List.cons_append, Nat.add_assoc, List.cons.injEq,
          List.append_cancel_left_eq, and_true, true_and]
        omega
    exact hr.symm

private theorem tyRefMutEntriesEF_noBorrows_of_mem
    {p_hit : List Bool} {c : LLBC.RegionVar} {τ_in : LLBCSharp.Ty} :
    ∀ (τ : LLBCSharp.Ty) (p0 : List Bool),
      flatTvarShapeOkExpandFanout τ = true →
      (p_hit, c, τ_in) ∈ tyRefMutEntriesEF p0 τ →
      τ_in.hasBorrows = false
  | .pair τ₀ τ₁, p0, hok, hm => by
    simp only [flatTvarShapeOkExpandFanout, Bool.and_eq_true] at hok
    simp only [tyRefMutEntriesEF, List.mem_append] at hm
    rcases hm with h | h
    · exact tyRefMutEntriesEF_noBorrows_of_mem τ₀ (p0 ++ [false]) hok.1 h
    · exact tyRefMutEntriesEF_noBorrows_of_mem τ₁ (p0 ++ [true]) hok.2 h
  | .refMut _ _, _, hok, hm => by
    simp only [tyRefMutEntriesEF, List.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨_, _, rfl⟩
    simpa [flatTvarShapeOkExpandFanout, Bool.not_eq_true'] using hok
  | .bool, _, _, hm | .int, _, _, hm | .unit, _, _, hm | .rawPtr _, _, _, hm
  | .ref _ _, _, _, hm | .sum _ _, _, _, hm | .unsafeCell _, _, _, hm | .adt _, _, _, hm => by
    simp [tyRefMutEntriesEF] at hm

private theorem tyRefMutEntriesEF_exists_of_mem (c : LLBC.RegionVar) :
    ∀ (τ : LLBCSharp.Ty) (p0 : List Bool),
      c ∈ tyRefMutRegionsEF τ →
      ∃ p_hit τ_in, (p_hit, c, τ_in) ∈ tyRefMutEntriesEF p0 τ
  | .pair τ₀ τ₁, p0, hc => by
    simp only [tyRefMutRegionsEF, List.mem_append] at hc
    simp only [tyRefMutEntriesEF, List.mem_append]
    rcases hc with h | h
    · obtain ⟨ph, ti, hm⟩ := tyRefMutEntriesEF_exists_of_mem c τ₀ (p0 ++ [false]) h
      exact ⟨ph, ti, Or.inl hm⟩
    · obtain ⟨ph, ti, hm⟩ := tyRefMutEntriesEF_exists_of_mem c τ₁ (p0 ++ [true]) h
      exact ⟨ph, ti, Or.inr hm⟩
  | .refMut ρ τ_in, p0, hc => by
    simp only [tyRefMutRegionsEF, List.mem_singleton] at hc
    subst hc
    exact ⟨p0, τ_in, List.mem_singleton.mpr rfl⟩
  | .bool, _, hc | .int, _, hc | .unit, _, hc | .rawPtr _, _, hc
  | .ref _ _, _, hc | .sum _ _, _, hc | .unsafeCell _, _, hc | .adt _, _, hc => by
    simp [tyRefMutRegionsEF] at hc

private theorem exists_zipIdx_of_mem_merge {α : Type _} :
    ∀ {xs : List α} {x : α} (k : Nat), x ∈ xs → ∃ idx, (x, idx) ∈ xs.zipIdx k
  | [], _, _, h => by cases h
  | y :: ys, x, k, h => by
    simp only [List.mem_cons] at h
    simp only [List.zipIdx_cons, List.mem_cons]
    rcases h with rfl | hm
    · exact ⟨k, Or.inl rfl⟩
    · obtain ⟨idx, hidx⟩ := exists_zipIdx_of_mem_merge (k + 1) hm
      exact ⟨idx, Or.inr hidx⟩

private theorem tyRefMutRegionsEF_not_containsStatic :
    ∀ (τ : LLBCSharp.Ty),
      τ.containsRegion LLBCSharp.staticRegion = false →
      ∀ c ∈ tyRefMutRegionsEF τ, [c].contains LLBCSharp.staticRegion = false
  | .pair τ₀ τ₁, hns, c, hc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hns
    simp only [tyRefMutRegionsEF, List.mem_append] at hc
    rcases hc with h | h
    · exact tyRefMutRegionsEF_not_containsStatic τ₀ hns.1 c h
    · exact tyRefMutRegionsEF_not_containsStatic τ₁ hns.2 c h
  | .refMut ρ _, hns, c, hc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hns
    simp only [tyRefMutRegionsEF, List.mem_singleton] at hc
    subst hc
    simp only [List.contains_cons, List.contains_nil, Bool.or_false]
    rw [beq_eq_false_iff_ne]
    exact fun heq => beq_eq_false_iff_ne.mp hns.1 heq
  | .bool, _, _, hc | .int, _, _, hc | .unit, _, _, hc | .rawPtr _, _, _, hc
  | .ref _ _, _, _, hc | .sum _ _, _, _, hc | .unsafeCell _, _, _, hc | .adt _, _, _, hc => by
    simp [tyRefMutRegionsEF] at hc

/-- Full grouped `.toAbsSymB` lowering theorem:
    starts with `StateRelITree.toAbs` pushing raw per-leaf abstractions `As_raw` at `startIdx := k_uniq`,
    then consolidates every unique concrete region `c_j ∈ (tyRefMutRegionsEF τc).eraseDups` in exact
    `eraseDups` order into `fanoutAbsId absId j` matching `substGRegionAbsExpandFanout?`. -/
theorem expandSymBVal_toAbs_grouped_itree {E : Effect} {R : Type}
    (loanOf : PathLoanFn) (symOf : PathSymFn) (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {u : LLBCSharp.Unnamed} {σ : LLBCSharp.SymId} {τ : GTy}
    {absId : LLBCSharp.AbsId} {r : LLBC.RegionVar}
    (hlook : Ω_l.lookupIdent? (.unnamed u) = some (.symB σ τ))
    (hfresh : Ω_l.FreshAbsId absId)
    (huniq : ∀ aid, Ω_l.UniqueAbsAt aid)
    (hnoEdge : ∀ B ∈ Ω_l.abs, absId ∉ B.waitsOn ∧ absId ∉ B.edgeOutIds)
    (hok : flatTvarShapeOkExpandFanout (substGTySym θ τ) = true)
    (hns : (substGTySym θ τ).containsRegion LLBCSharp.staticRegion = false)
    (hne : tyRefMutRegionsEF (substGTySym θ τ) ≠ [])
    (hmap : mapRegion tps θ r = tyRefMutRegionsEF (substGTySym θ τ))
    (k_r : LLBCSharp.ContITree E R) :
    let τc := substGTySym θ τ
    let uniqRegs := (tyRefMutRegionsEF τc).eraseDups
    let k_uniq := uniqRegs.length
    let As_raw := expandSymBValAbsList loanOf absId σ [] k_uniq τc
    let nextTmp0 := k_uniq + (tyRefMutRegionsEF τc).length
    let m_u : LLBCSharp.SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) LLBCSharp.DataVal := fun ρ =>
      match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.ub
    let k_grouped := synthGroupByRegionsITree u absId nextTmp0 As_raw uniqRegs.zipIdx k_r
    let A : GRegionAbs :=
      { absId := absId, regions := [r], isImplicit := true, projs := [.projBorrows σ τ [r]] }
    LLBCSharp.StateRelITree
      (substGStateExpandFanout loanOf symOf tps θ Ω_l)
      (((substGStateExpandFanout loanOf symOf tps θ Ω_l).erase (.unnamed u)).pushAbsList
        (substGRegionAbsExpandFanout? loanOf symOf tps θ [] A))
      k_r (synthExpandSymBValToAbsITree loanOf symOf absId σ m_u [] k_uniq τc k_grouped) := by
  intro τc uniqRegs k_uniq As_raw nextTmp0 m_u k_grouped A
  let Ω_c := substGStateExpandFanout loanOf symOf tps θ Ω_l
  let Ω₀ := Ω_c.erase (.unnamed u)
  have hlook_c : Ω_c.get? (.unnamed u) = some (expandSymBVal loanOf symOf σ [] τc) := by
    dsimp only [Ω_c, τc]
    rw [substGStateExpandFanout_lookupIdent?]
    simp [hlook, substGValExpandPath]
  have htoAbs_c := expandSymBVal_toAbsITree loanOf symOf absId σ m_u [] k_uniq τc k_grouped hok hns
  have hlen_As : As_raw.length = (tyRefMutRegionsEF τc).length := by
    dsimp only [As_raw]
    have h := congrArg List.length (expandSymBValAbsList_map_absId loanOf absId σ [] k_uniq τc)
    simpa [List.length_map, List.length_range] using h
  have hnodup_c : (As_raw.map LLBCSharp.RegionAbs.absId).Nodup := by
    dsimp only [As_raw]
    rw [expandSymBValAbsList_map_absId]
    clear htoAbs_c hlook_c
    have hinj : ∀ x y : Nat, fanoutAbsId absId (k_uniq + x) = fanoutAbsId absId (k_uniq + y) → x = y := by
      intro x y he; have := (fanoutAbsId_inj he).2; omega
    have hnd : (List.range (tyRefMutRegionsEF τc).length).Nodup := List.nodup_range
    generalize List.range (tyRefMutRegionsEF τc).length = xs at hnd ⊢
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      simp only [List.nodup_cons, List.map_cons, List.mem_map] at hnd ⊢
      exact ⟨fun ⟨y, hy, he⟩ => hnd.1 (hinj y x he ▸ hy), ih hnd.2⟩
  have hfresh_c : ∀ Ac ∈ As_raw, Ω_c.FreshAbsId Ac.absId := by
    intro Ac hAc
    have hmem_id : Ac.absId ∈ As_raw.map LLBCSharp.RegionAbs.absId := List.mem_map_of_mem hAc
    dsimp only [As_raw] at hmem_id
    rw [expandSymBValAbsList_map_absId, List.mem_map] at hmem_id
    obtain ⟨m, _, hAid⟩ := hmem_id
    rw [← hAid]
    exact substGStateExpandFanout_freshAbsId loanOf symOf tps θ hfresh (k_uniq + m)
  have hnonNested_c : ∀ Ac ∈ As_raw, Ac.vals.all LLBCSharp.Val.noNestedMutSlots = true := by
    intro Ac hAc
    dsimp only [As_raw] at hAc
    rw [expandSymBValAbsList_eq_zipIdx loanOf σ absId [] k_uniq τc hok, List.mem_map] at hAc
    obtain ⟨⟨⟨p_hit, c, τ_in⟩, m⟩, hm_zip, rfl⟩ := hAc
    have hm_ent : (p_hit, c, τ_in) ∈ tyRefMutEntriesEF [] τc := by
      have hzip : ∀ {α : Type _} {xs : List α} {k : Nat} {x : α} {idx : Nat},
          (x, idx) ∈ xs.zipIdx k → x ∈ xs := by
        intro α xs k x idx hm
        induction xs generalizing k with
        | nil => cases hm
        | cons y ys ihy =>
          simp only [List.zipIdx_cons, List.mem_cons] at hm
          rcases hm with ⟨rfl, _⟩ | hm'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem y (ihy hm')
      exact hzip hm_zip
    have hτ_in : τ_in.hasBorrows = false :=
      tyRefMutEntriesEF_noBorrows_of_mem τc [] hok hm_ent
    simp [LLBCSharp.Val.noNestedMutSlots, LLBCSharp.Val.ty, hτ_in]
  have hstep1 := LLBCSharp.StateRelITree.toAbs hlook_c htoAbs_c hnodup_c hfresh_c hnonNested_c
  have hΩ₀_none : Ω₀ (.unnamed u) = none := by
    dsimp only [Ω₀, LLBCSharp.State.erase]
    change Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
      (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_c.env (.unnamed u)) (.unnamed u) = none
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
    simp
  have hΩ₀_fresh : ∀ m : Nat, Ω₀.FreshAbsId (fanoutAbsId absId m) :=
    fun m => substGStateExpandFanout_freshAbsId loanOf symOf tps θ hfresh m
  have hΩ₀_uniq : ∀ aid, Ω₀.UniqueAbsAt aid :=
    fun aid => substGStateExpandFanout_uniqueAbsAt loanOf symOf tps θ huniq aid
  have hΩ₀_noWait : ∀ C ∈ Ω₀.abs, ∀ m : Nat, fanoutAbsId absId m ∉ C.waitsOn :=
    substGStateExpandFanout_noWaitsOn_of_noEdge loanOf symOf tps θ hnoEdge
  have hAs_props : ∀ L ∈ As_raw,
      (∃ c, IsLeafOrMergedAbsEF c L) ∧
      (∃ m, L.absId = fanoutAbsId absId m ∧ k_uniq ≤ m ∧ m < k_uniq + As_raw.length) := by
    intro L hL
    dsimp only [As_raw] at hL
    rw [expandSymBValAbsList_eq_zipIdx loanOf σ absId [] k_uniq τc hok, List.mem_map] at hL
    obtain ⟨⟨⟨p_hit, c, τ_in⟩, m⟩, hm_zip, rfl⟩ := hL
    have hzip_bounds : ∀ {α : Type _} {xs : List α} {k : Nat} {x : α} {idx : Nat},
        (x, idx) ∈ xs.zipIdx k → k ≤ idx ∧ idx < k + xs.length := by
      intro α xs k x idx hm
      induction xs generalizing k with
      | nil => cases hm
      | cons y ys ihy =>
        simp only [List.zipIdx_cons, List.mem_cons, List.length_cons] at hm ⊢
        rcases hm with ⟨rfl, rfl⟩ | hm'
        · omega
        · have := ihy hm'; omega
    have hb := hzip_bounds hm_zip
    have hlen_ent : (tyRefMutEntriesEF [] τc).length = (tyRefMutRegionsEF τc).length := by
      clear htoAbs_c hlook_c hnodup_c hfresh_c hnonNested_c hstep1 hm_zip hb
      generalize ([] : List Bool) = p0
      induction τc generalizing p0 with
      | pair a b iha ihb => simp [tyRefMutEntriesEF, tyRefMutRegionsEF, iha, ihb]
      | refMut _ _ => rfl
      | _ => rfl
    have hm_ent : (p_hit, c, τ_in) ∈ tyRefMutEntriesEF [] τc := by
      have hzip : ∀ {α : Type _} {xs : List α} {k : Nat} {x : α} {idx : Nat},
          (x, idx) ∈ xs.zipIdx k → x ∈ xs := by
        intro α xs k x idx hm
        induction xs generalizing k with
        | nil => cases hm
        | cons y ys ihy =>
          simp only [List.zipIdx_cons, List.mem_cons] at hm
          rcases hm with ⟨rfl, _⟩ | hm'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem y (ihy hm')
      exact hzip hm_zip
    refine ⟨⟨c, rfl, rfl, rfl, rfl, rfl, (fun v hv => by
      simp only [List.mem_singleton] at hv; exact ⟨loanOf σ p_hit, τ_in, hv ▸ rfl⟩),
      tyRefMutRegionsEF_not_containsStatic τc hns c (mem_tyRefMutEntriesEF_imp_region hm_ent)⟩,
      ⟨m, rfl, hb.1, by rw [hlen_As, ← hlen_ent]; exact hb.2⟩⟩
  have hnd_fst : (([], uniqRegs.zipIdx).1 ++ uniqRegs.zipIdx |>.map Prod.fst).Nodup := by
    simp only [List.nil_append]
    rw [zipIdx_map_fst_eq]
    exact nodup_eraseDups _
  have hnd_snd : ((uniqRegs.zipIdx).map Prod.snd).Nodup := by
    rw [zipIdx_map_snd_eq_range_merge]
    simp only [Nat.add_zero, List.map_id']
    exact List.nodup_range
  have hlt_k : ∀ p ∈ uniqRegs.zipIdx, p.2 < k_uniq := by
    intro p hp
    have hm : p.2 ∈ (uniqRegs.zipIdx).map Prod.snd := List.mem_map_of_mem hp
    rw [zipIdx_map_snd_eq_range_merge] at hm
    simp only [Nat.add_zero, List.map_id', List.mem_range] at hm
    exact hm
  have hhas_leaf : ∀ p ∈ uniqRegs.zipIdx, ∃ L ∈ As_raw, L.regions = [p.1] := by
    intro ⟨c, j⟩ hcj
    have hc_mem : c ∈ uniqRegs := by
      have hm := List.mem_map_of_mem (f := Prod.fst) hcj
      rw [zipIdx_map_fst_eq] at hm; exact hm
    have hc_raw : c ∈ tyRefMutRegionsEF τc := List.mem_eraseDups.mp hc_mem
    have hex_ent : ∃ p_hit τ_in, (p_hit, c, τ_in) ∈ tyRefMutEntriesEF [] τc :=
      tyRefMutEntriesEF_exists_of_mem c τc [] hc_raw
    obtain ⟨p_hit, τ_in, hm_ent⟩ := hex_ent
    dsimp only [As_raw]
    rw [expandSymBValAbsList_eq_zipIdx loanOf σ absId [] k_uniq τc hok]
    obtain ⟨idx, hidx⟩ := exists_zipIdx_of_mem_merge k_uniq hm_ent
    exact ⟨_, List.mem_map.mpr ⟨_, hidx, rfl⟩, rfl⟩
  have hstep2 := state_mergeRegions_sound u absId Ω₀ As_raw k_uniq hΩ₀_none hΩ₀_fresh hΩ₀_uniq
    hΩ₀_noWait hnodup_c hAs_props uniqRegs.zipIdx [] nextTmp0 k_r
    (by dsimp only [nextTmp0]; rw [hlen_As]; exact Nat.le_refl _)
    (by simp only [List.nil_append, zipIdx_map_fst_eq]; exact nodup_eraseDups _)
    (by simpa using hnd_snd)
    (by simpa using hlt_k)
    hhas_leaf
  have hcur_eq : ({ env := Ω₀.env, abs := Ω₀.abs ++ As_raw ++ [] } : LLBCSharp.State) =
      Ω₀.pushAbsList As_raw := by
    apply LLBCSharp.State.ext
    · intro _; rfl
    · simp [Ω₀, LLBCSharp.State.pushAbsList]
  have hend_eq :
      ({ env := Ω₀.env
         abs := Ω₀.abs ++
           As_raw.filter (fun L : LLBCSharp.RegionAbs => !(([] ++ uniqRegs.zipIdx).any (fun p => L.regions == [p.1]))) ++
           (([] : List (LLBC.RegionVar × Nat)) ++ uniqRegs.zipIdx).map (fun p : LLBC.RegionVar × Nat =>
             ({ absId := fanoutAbsId absId p.2
                regions := [p.1]
                vals := (As_raw.filter (fun L => L.regions == [p.1])).flatMap LLBCSharp.RegionAbs.vals
                projs := [] } : LLBCSharp.RegionAbs)) } : LLBCSharp.State) =
      Ω₀.pushAbsList (substGRegionAbsExpandFanout? loanOf symOf tps θ [] A) := by
    have hrem_nil : As_raw.filter (fun L => !(uniqRegs.zipIdx.any (fun p => L.regions == [p.1]))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro L hL
      rw [Bool.not_eq_true', Bool.eq_false_iff, Classical.not_not, List.any_eq_true]
      obtain ⟨c, hc⟩ := (hAs_props L hL).1
      have hc_raw : c ∈ tyRefMutRegionsEF τc := by
        dsimp only [As_raw] at hL
        rw [expandSymBValAbsList_eq_zipIdx loanOf σ absId [] k_uniq τc hok, List.mem_map] at hL
        obtain ⟨⟨⟨p_hit, c', τ_in⟩, m⟩, hm_zip, rfl⟩ := hL
        have hm_ent : (p_hit, c', τ_in) ∈ tyRefMutEntriesEF [] τc := by
          have hzip : ∀ {α : Type _} {xs : List α} {k : Nat} {x : α} {idx : Nat},
              (x, idx) ∈ xs.zipIdx k → x ∈ xs := by
            intro α xs k x idx hm
            induction xs generalizing k with
            | nil => cases hm
            | cons y ys ihy =>
              simp only [List.zipIdx_cons, List.mem_cons] at hm
              rcases hm with ⟨rfl, _⟩ | hm'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem y (ihy hm')
          exact hzip hm_zip
        have hc_eq : c = c' := (List.cons.inj hc.1).1.symm
        rw [hc_eq]
        exact mem_tyRefMutEntriesEF_imp_region hm_ent
      have hc_uniq : c ∈ uniqRegs := List.mem_eraseDups.mpr hc_raw
      have hc_zip : ∃ j, (c, j) ∈ uniqRegs.zipIdx := by
        have hm : c ∈ uniqRegs.zipIdx.map Prod.fst := by rw [zipIdx_map_fst_eq]; exact hc_uniq
        obtain ⟨⟨c', j⟩, hmem, hfst⟩ := List.mem_map.mp hm
        dsimp only at hfst; subst hfst; exact ⟨j, hmem⟩
      obtain ⟨j, hj⟩ := hc_zip
      exact ⟨(c, j), hj, by simp [hc.1]⟩
    have hfan_regs : A.fanoutRegions tps θ = uniqRegs := by
      dsimp only [A, GRegionAbs.fanoutRegions, uniqRegs, τc]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, mapRegionDedup]
      rw [hmap]
      exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
    have hAer : A.isErased tps θ = false := by
      dsimp only [A, GRegionAbs.isErased]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmap]
      cases he : tyRefMutRegionsEF τc with
      | nil => exact absurd he hne
      | cons _ _ => rfl
    have hfan_true : A.isFannedOut = true := rfl
    have hsub_eq : substGRegionAbsExpandFanout? loanOf symOf tps θ [] A =
        uniqRegs.zipIdx.map (fun p =>
          ({ absId := fanoutAbsId absId p.2
             regions := [p.1]
             vals := (As_raw.filter (fun L => L.regions == [p.1])).flatMap LLBCSharp.RegionAbs.vals
             projs := [] } : LLBCSharp.RegionAbs)) := by
      dsimp only [substGRegionAbsExpandFanout?]
      simp only [hAer, Bool.false_eq_true, ↓reduceIte, hfan_true, hfan_regs]
      apply List.map_congr_left
      intro ⟨c, j⟩ hcj
      have hc_mem : c ∈ uniqRegs := by
        have hm := List.mem_map_of_mem (f := Prod.fst) hcj
        rw [zipIdx_map_fst_eq] at hm; exact hm
      have hc_raw : c ∈ tyRefMutRegionsEF τc := List.mem_eraseDups.mp hc_mem
      have hc_in_map : (mapRegion tps θ r).contains c = true := by
        rw [hmap]; exact List.contains_iff_mem.mpr hc_raw
      have hok' : flatTvarShapeOkExpandFanout (substGTySym θ τ) = true := hok
      dsimp only [substGRegionAbsOneExpandPath, A, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
      simp only [GRegionAbs.isFannedOut, List.filterMap_cons, List.filterMap_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_nil,
        hc_in_map, hok', Bool.and_self, ↓reduceIte]
      have hvals_c : (As_raw.filter (fun L => L.regions == [c])).flatMap LLBCSharp.RegionAbs.vals =
          expandSymProjBorrowsVals loanOf σ (some c) [] τc :=
        tyRefMutEntriesEF_filter_eq_expandSymBValAbsList_filter loanOf absId σ c k_uniq τc hok
      have hite_nil : (if j == 0 then ([] : List LLBCSharp.Val) else []) = [] := by
        split <;> rfl
      rw [hite_nil, List.nil_append]
      dsimp only [τc] at hvals_c
      rw [hvals_c]
    apply LLBCSharp.State.ext
    · intro _; rfl
    · simp only [List.nil_append, hrem_nil, List.append_nil, LLBCSharp.State.pushAbsList, hsub_eq]
  dsimp only at hstep2
  simp only [List.any_nil, Bool.not_false, List.filter_eq_self.mpr (fun _ _ => rfl),
    List.map_nil] at hstep2
  rw [hcur_eq, hend_eq] at hstep2
  exact LLBCSharp.StateRelITree.trans hstep1 hstep2

/-! ## Section 5: `synthStateRelGenITreeExpandFanout` (moved from `SubstTopExpandFanout.lean`) -/

/-- Computable continuation transformer lowering a `StateRelGen` step under
    path-indexed `expandRefMut = true` fan-out (with grouped `.toAbsSymB` leaves). -/
def synthStateRelGenITreeExpandFanout {E : Effect} {R : Type}
    (loanOf : PathLoanFn) (symOf : PathSymFn) (tps : List TyParamDecl) (θ : TySubst) :
    {Ω_l Ω_r : GState} → StateRelGen tps Ω_l Ω_r → LLBCSharp.ContITree E R → LLBCSharp.ContITree E R
  | _, _, .refl _, k_r => k_r
  | _, _, .trans h₀₁ h₁₂, k_r =>
    synthStateRelGenITreeExpandFanout loanOf symOf tps θ h₀₁
      (synthStateRelGenITreeExpandFanout loanOf symOf tps θ h₁₂ k_r)
  | Ω_l, _, .toSymbolic (h := h) (v := v) (σ := σ) .., k_r =>
    let Ω_c := substGStateExpandFanout loanOf symOf tps θ Ω_l
    fun ρ => ITree.bind
      (holeOrFallbackReaderITreeEF Ω_c (substGHoleFanout h) (substGValExpandPath loanOf symOf θ v) ρ)
      (fun dv => k_r (ρ.setVar (.sym σ) dv))
  | Ω_l, _, .moveValue (h := h) (v := v) (u := u) .., k_r =>
    let Ω_c := substGStateExpandFanout loanOf symOf tps θ Ω_l
    fun ρ => ITree.bind
      (holeOrFallbackReaderITreeEF Ω_c (substGHoleFanout h) (substGValExpandPath loanOf symOf θ v) ρ)
      (fun dv => k_r (ρ.setVar (.anon u) dv))
  | _, _, .toAbs (u := u) (htoAbs := htoAbs) .., k_r =>
    let m_u : LLBCSharp.SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) LLBCSharp.DataVal := fun ρ =>
      match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.ub
    synthToAbsGenITreeNoSymBEF loanOf symOf tps θ m_u htoAbs k_r
  | _, _, .toAbsSymB (u := u) (σ := σ) (τ := τ) (absId := absId) .., k_r =>
    let m_u : LLBCSharp.SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) LLBCSharp.DataVal := fun ρ =>
      match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.ub
    let τc := substGTySym θ τ
    if τc.hasBorrows = false then k_r
    else
      let uniqRegs := (tyRefMutRegionsEF τc).eraseDups
      let k_uniq := uniqRegs.length
      let As_raw := expandSymBValAbsList loanOf absId σ [] k_uniq τc
      let nextTmp0 := k_uniq + (tyRefMutRegionsEF τc).length
      let k_grouped := synthGroupByRegionsITree u absId nextTmp0 As_raw uniqRegs.zipIdx k_r
      synthExpandSymBValToAbsITree loanOf symOf absId σ m_u [] k_uniq τc k_grouped
  | Ω_l, _, .substSymBAt h σ_new σ_old τ .., k_r =>
    let Ω_c := substGStateExpandFanout loanOf symOf tps θ Ω_l
    let τc := substGTySym θ τ
    let Ω_mid := applySubstSymBLoanFoldEF loanOf σ_new σ_old Ω_c (refMutPathsEF [] τc)
    synthSubstSymBToSymITreeEF loanOf symOf σ_new σ_old Ω_mid (substGHoleFanout h) [] τc k_r
  | _, _, .substLoan .., k_r => k_r
  | Ω_l, _, .reborrowMutBorrow (h := h) (v := v) (u := u) .., k_r =>
    let Ω_c := substGStateExpandFanout loanOf symOf tps θ Ω_l
    fun ρ => ITree.bind
      (holeOrFallbackReaderITreeEF Ω_c (substGHoleFanout h) (substGValExpandPath loanOf symOf θ v) ρ)
      (fun dv => k_r (ρ.setVar (.anon u) dv))
  | _, _, .mergeAbs .., k_r | _, _, .mergeAbsWaits .., k_r | _, _, .mergeParentChildWaits .., k_r => k_r
  | Ω_l, _, .absPerm (A := A) (vals' := vals') .., k_r =>
    let Ω_c := substGStateExpandFanout loanOf symOf tps θ Ω_l
    match Ω_c.findAbs? (fanoutAbsId A.absId 0) with
    | some A_c =>
      LLBCSharp.synthesizeAbsPermITree A_c
        (vals'.map (substGValExpandPath loanOf symOf θ) ++
          A_c.vals.drop (A.vals.map (substGValExpandPath loanOf symOf θ)).length) k_r
    | none => k_r
  | Ω_l, _, .absPermProjs (A := A) (projs' := projs') .., k_r =>
    let Ω_c := substGStateExpandFanout loanOf symOf tps θ Ω_l
    if A.isErased tps θ then k_r
    else if A.isFannedOut then
      (A.fanoutRegions tps θ).zipIdx.foldr (fun p k =>
        match Ω_c.findAbs? (fanoutAbsId A.absId p.2) with
        | some A_c =>
          let newVals := (if p.2 == 0 then A.vals.map (substGValExpandPath loanOf symOf θ) else []) ++
            fanoutExtraValsExpandPath loanOf tps θ (some p.1) projs'
          let newProjs := fanoutMappedProjsExpandPath tps θ (some p.1) projs'
          LLBCSharp.synthesizeAbsPermITree A_c newVals
            (LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := newVals } newProjs k)
        | none => k) k_r
    else
      match Ω_c.findAbs? (fanoutAbsId A.absId 0) with
      | some A_c =>
        let newVals := A.vals.map (substGValExpandPath loanOf symOf θ) ++
          fanoutExtraValsExpandPath loanOf tps θ none projs'
        let newProjs := fanoutMappedProjsExpandPath tps θ none projs'
        LLBCSharp.synthesizeAbsPermITree A_c newVals
          (LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := newVals } newProjs k_r)
      | none => k_r
  | _, _, .absClearValue .., k_r => k_r
  | _, _, .absTaintNoPureShr .., k_r => k_r
  | _, _, .dropStaticMut .., k_r | _, _, .dropStaticLoanMut .., k_r
  | _, _, .dropStaticShr .., k_r | _, _, .dropStaticLoanShr .., k_r
  | _, _, .clearStaticAbs .., k_r | _, _, .introEmptyAbs .., k_r => k_r

end LeanDev.LLBCSharp.Generic
