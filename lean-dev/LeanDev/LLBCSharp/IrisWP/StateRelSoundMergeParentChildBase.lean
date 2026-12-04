import LeanDev.LLBCSharp.IrisWP.StateRelSoundNested

/-!
# Stage 1b `mergeParentChildWaits` Entry & Remap Soundness (`StateRelSoundMergeParentChildBase`)

Standalone companion to `StateRelSoundNested` providing:
1. `remapParentSlotKey`, `mergeParentChildCtx`, `mergeParentChildBackCore`, and
   `remapParentWaitingBacksCore` matching `LLBCSharp.synthesizeMergeParentChildITree`.
2. `OwnAbsEntryNested.mergeParentChildWaits`: combines parent `A₀` (waiting directly on `A₁`)
   and child `A₁` (`hnoPending₀`, `hnoPending₁`), feeding `A₁`'s `ctx.remAbs A₁.absId childVals₁`
   and `A₁ → A₀` `HandoffEdge`s directly into `A₀`.
3. `OwnAbsListNested.remapParentWaitingBacksCore`: remaps `childOut A₀.absId idx ↦ childOut A.absId idx`
   for remaining abstractions `C ∈ Ω₂.abs` (none of which wait on `A₁`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

section MergeParentChildBase

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ## Section 1: Context, Slot-Key & Closure Definitions -/

def remapParentSlotKey (a_new a₀ : AbsId) :
    LLBCSharp.SlotKey → LLBCSharp.SlotKey
  | .childOut cid idx => if cid == a₀ then .childOut a_new idx else .childOut cid idx
  | k => k

private theorem remapParentSlotKey_not_childOut (a_new a₀ : AbsId)
    {k : LLBCSharp.SlotKey} (hn : ∀ cid idx, k ≠ .childOut cid idx) :
    remapParentSlotKey a_new a₀ k = k := by
  cases k with
  | childOut cid idx => exact absurd rfl (hn cid idx)
  | loan _ | symProj _ _ | pending _ _ => rfl

def remapParentExtraIn (a_new a₀ : AbsId)
    (p : AbsId × (List DataVal → IProp GF)) : AbsId × (List DataVal → IProp GF) :=
  (if p.1 == a₀ then a_new else p.1, p.2)

/-- Context extension for `mergeParentChildWaits` replacing `A₀, A₁` with `A`
    (`A.childOutTys = A₀.childOutTys`; `A₁`'s child residual is consumed by `A₀`). -/
def mergeParentChildCtx (ctx : NestedResCtx GF) (A₀ _A₁ A : RegionAbs) : NestedResCtx GF :=
  { ctx with
    childTys := fun id => if id == A.absId then ctx.childTys A₀.absId else ctx.childTys id
    remAbs := fun id outs => if id == A.absId then ctx.remAbs A₀.absId outs else ctx.remAbs id outs
    loanChildSlot? := fun ℓ => (ctx.loanChildSlot? ℓ).map (remapParentSlotKey A.absId A₀.absId) }

/-- Stage 1b `synthesizeMergeParentChildITree` core parameterized by explicit `childTys`. -/
def mergeParentChildBackCore {E : LeanDev.ITree.Effect}
    (A₀ A₁ A : RegionAbs) (childTys : AbsId → List DataTy)
    (back₀ back₁ : BackClosure E) : BackClosure E := fun allIns => do
  let ct' : AbsId → List DataTy := fun id => if id == A.absId then A₀.childOutTys else childTys id
  let inTable := (A.allInSlotData ct').zip allIns
  let argsFor₁ := (A₁.allInSlotData childTys).map (lookupSlotDataVal inTable)
  let allOuts₁ ← back₁ argsFor₁
  let outVals₁ := allOuts₁.take A₁.allOutSlotData.length
  let childVals₁ := allOuts₁.drop A₁.allOutSlotData.length
  let outTable₁ := A₁.allOutSlotData.zip outVals₁
  let outTable₁_nonPend := A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length)
  let childOutSlots₁ := (childTys A₁.absId).mapIdx fun idx dty => (.childOut A₁.absId idx, dty)
  let childOutTable₁ := childOutSlots₁.zip childVals₁
  let argsFor₀ := (A₀.allInSlotData childTys).map
    (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ childOutTable₁ ++ inTable))
  let allOuts₀ ← back₀ argsFor₀
  let outVals₀ := allOuts₀.take A₀.allOutSlotData.length
  let childVals₀ := allOuts₀.drop A₀.allOutSlotData.length
  let outTable₀ := A₀.allOutSlotData.zip outVals₀
  let mergedOutVals := A.allOutSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
  return mergedOutVals ++ childVals₀

/-- Stage 1b `remapParentWaitingBacks` passing `C.allInSlotData` and `C_after.allInSlotData`. -/
def remapParentWaitingBacksCore {E : LeanDev.ITree.Effect} (a_new a₀ a₁ : AbsId)
    (childTys : AbsId → List DataTy) : List RegionAbs → SemEnv E → SemEnv E
  | [], ρ => ρ
  | C :: rest, ρ =>
    let childTys' : AbsId → List DataTy := fun id =>
      if id == a_new then childTys a₀ else childTys id
    let C_after := C.rewriteWaitsOn a_new a₀
    let ρ' :=
      if C.absId != a₀ && C.absId != a₁ && C.waitsOn.contains a₀ then
        match ρ.getBack C.absId with
        | some backC =>
          ρ.setBack C.absId (remapMergedChildOutBackCore a_new a₀ a₀ 0
            (C.allInSlotData childTys) (C_after.allInSlotData childTys') backC)
        | none => ρ
      else ρ
    remapParentWaitingBacksCore a_new a₀ a₁ childTys rest ρ'

theorem remapParentWaitingBacksCore_getBack_eq {E : LeanDev.ITree.Effect}
    (a_new a₀ a₁ : AbsId) (childTys : AbsId → List DataTy) :
    ∀ (absList : List RegionAbs) (ρ : SemEnv E) (id : AbsId),
      id ∉ absList.map RegionAbs.absId →
      (remapParentWaitingBacksCore a_new a₀ a₁ childTys absList ρ).getBack id = ρ.getBack id
  | [], _, _, _ => rfl
  | C :: rest, ρ, id, hnot => by
    have hne : id ≠ C.absId := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : id ∉ rest.map RegionAbs.absId := fun h => hnot (List.mem_cons_of_mem _ h)
    dsimp only [remapParentWaitingBacksCore]
    rw [remapParentWaitingBacksCore_getBack_eq a_new a₀ a₁ childTys rest _ id hnot']
    split
    · cases ρ.getBack C.absId with
      | none => rfl
      | some _ => simp [SemEnv.getBack_setBack, hne]
    · rfl

theorem remapParentWaitingBacksCore_getBack_mem {E : LeanDev.ITree.Effect}
    (a_new a₀ a₁ : AbsId) (childTys : AbsId → List DataTy) :
    ∀ {absList : List RegionAbs} {ρ : SemEnv E} {C : RegionAbs},
      (absList.map RegionAbs.absId).Nodup →
      C ∈ absList → C.absId ≠ a₀ → C.absId ≠ a₁ →
      (remapParentWaitingBacksCore a_new a₀ a₁ childTys absList ρ).getBack C.absId =
        if C.waitsOn.contains a₀ then
          let childTys' : AbsId → List DataTy := fun id =>
            if id == a_new then childTys a₀ else childTys id
          let C_after := C.rewriteWaitsOn a_new a₀
          (ρ.getBack C.absId).map (remapMergedChildOutBackCore a_new a₀ a₀ 0
            (C.allInSlotData childTys) (C_after.allInSlotData childTys'))
        else ρ.getBack C.absId
  | B :: rest, ρ, C, hnd, hmem, h0, h1 => by
    obtain ⟨hB_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    dsimp only [remapParentWaitingBacksCore]
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · rw [remapParentWaitingBacksCore_getBack_eq a_new a₀ a₁ childTys rest _ C.absId hB_not]
      have hcond : (C.absId != a₀ && C.absId != a₁ && C.waitsOn.contains a₀) = C.waitsOn.contains a₀ := by
        simp [bne_iff_ne, h0, h1]
      rw [hcond]
      cases C.waitsOn.contains a₀
      · simp
      · simp only [↓reduceIte]
        cases hgb : ρ.getBack C.absId with
        | none => dsimp only; rw [hgb]; rfl
        | some _ => dsimp only; simp [SemEnv.getBack_setBack]
    · have hne : C.absId ≠ B.absId := fun h => hB_not (h ▸ List.mem_map.mpr ⟨C, hmem_rest, rfl⟩)
      rw [remapParentWaitingBacksCore_getBack_mem a_new a₀ a₁ childTys hnd_rest hmem_rest h0 h1]
      have hstep :
          (if (B.absId != a₀ && B.absId != a₁ && B.waitsOn.contains a₀) = true then
              match ρ.getBack B.absId with
              | some backC =>
                ρ.setBack B.absId
                  (remapMergedChildOutBackCore a_new a₀ a₀ 0 (B.allInSlotData childTys)
                    ((B.rewriteWaitsOn a_new a₀).allInSlotData
                      (fun id => if id == a_new then childTys a₀ else childTys id))
                    backC)
              | none => ρ
            else ρ).getBack C.absId = ρ.getBack C.absId := by
        split
        · cases ρ.getBack B.absId with
          | none => rfl
          | some _ => simp [SemEnv.getBack_setBack, hne]
        · rfl
      rw [hstep]

/-! ## Section 2: General List / Slot / Mut / Proj Helpers -/

private def listZipSep {α β : Type _} (P : α → β → IProp GF) : List α → List β → IProp GF
  | a :: xs, b :: ys => iprop(P a b ∗ listZipSep P xs ys)
  | _, _ => iprop(emp)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem listZipSep_append {α β : Type _} (P : α → β → IProp GF) :
    ∀ {xs₀ xs₁ : List α} {ys₀ ys₁ : List β}, ys₀.length = xs₀.length →
      listZipSep P (xs₀ ++ xs₁) (ys₀ ++ ys₁) ⊣⊢ listZipSep P xs₀ ys₀ ∗ listZipSep P xs₁ ys₁
  | [], xs₁, [], ys₁, _ => BI.emp_sep.symm
  | a :: xs₀, xs₁, b :: ys₀, ys₁, hlen => by
    dsimp only [List.cons_append, listZipSep]
    have ih := listZipSep_append P (xs₀ := xs₀) (xs₁ := xs₁) (ys₀ := ys₀) (ys₁ := ys₁) (by simpa using hlen)
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem listZipSep_map_perm {α β : Type _} (P : α → β → IProp GF) (f : α → β) :
    ∀ {xs ys : List α}, xs.Perm ys →
      listZipSep P xs (xs.map f) ⊢ listZipSep P ys (ys.map f)
  | _, _, .nil => .rfl
  | _ :: _, _ :: _, .cons _ h => BI.sep_mono .rfl (listZipSep_map_perm P f h)
  | _ :: _ :: _, _, .swap _ _ _ => BI.sep_left_comm.mp
  | _, _, .trans h₁ h₂ => (listZipSep_map_perm P f h₁).trans (listZipSep_map_perm P f h₂)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem listZipSep_congr_elem {α β : Type _} (P Q : α → β → IProp GF) :
    ∀ {xs : List α} {ys : List β},
      (∀ a ∈ xs, ∀ b, P a b = Q a b) →
      listZipSep P xs ys = listZipSep Q xs ys
  | [], _, _ | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, h => by
    dsimp only [listZipSep]
    rw [h x List.mem_cons_self y, listZipSep_congr_elem P Q (fun a ha b => h a (List.mem_cons_of_mem _ ha) b)]

private theorem mem_zip_map_eq {α β : Type _} {f : α → β} :
    ∀ {xs : List α} {a : α} {b : β}, (a, b) ∈ xs.zip (xs.map f) → b = f a
  | x :: xs, a, b, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h; rfl
    · exact mem_zip_map_eq h

private theorem list_map_of_zip_perm {α β : Type _} {f : α → β}
    {xs ys : List α} {hvs : List β} (hlen : hvs.length = ys.length)
    (hp : (xs.zip (xs.map f)).Perm (ys.zip hvs)) : hvs = ys.map f := by
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
  have hmem : (ys[i], hvs[i]) ∈ ys.zip hvs :=
    List.mem_iff_getElem.mpr ⟨i, by simp [hlen]; omega, by simp⟩
  have hmem' := hp.symm.subset hmem
  simpa [List.getElem_map] using mem_zip_map_eq hmem'

private theorem activeLoansMutData_eq_map (v : LLBCSharp.Val) :
    v.activeLoansMutData = (activeLoanMutTys v).map (fun (ℓ, τ) => (ℓ, LLBCSharp.eraseTyData τ)) := by
  induction v <;> simp [LLBCSharp.Val.activeLoansMutData, activeLoanMutTys, *]

private theorem activeBorrowsMutData_eq_map (v : LLBCSharp.Val) :
    v.activeBorrowsMutData = (activeBorrowMutTys v).map (fun (ℓ, τ) => (ℓ, LLBCSharp.eraseTyData τ)) := by
  induction v <;> simp [LLBCSharp.Val.activeBorrowsMutData, activeBorrowMutTys, *]

private theorem loansMutData_eq_map (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map (fun (ℓ, τ) => (ℓ, LLBCSharp.eraseTyData τ)) := by
  simp [LLBCSharp.RegionAbs.loansMutData, regionAbsLoanMutTys]
  induction A.vals with
  | nil => rfl
  | cons v vs ih => simp [activeLoansMutData_eq_map, ih]

private theorem borrowsMutData_eq_map (A : RegionAbs) :
    A.borrowsMutData = (regionAbsBorrowMutTys A).map (fun (ℓ, τ) => (ℓ, LLBCSharp.eraseTyData τ)) := by
  simp [LLBCSharp.RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  induction A.vals with
  | nil => rfl
  | cons v vs ih => simp [activeBorrowsMutData_eq_map, ih]

private theorem lookupSlotDataVal_append_of_mem_fst
    (t₀ t₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) {k : LLBCSharp.SlotKey × DataTy}
    (h : k ∈ t₀.map Prod.fst) :
    lookupSlotDataVal (t₀ ++ t₁) k = lookupSlotDataVal t₀ k := by
  obtain ⟨⟨k', v⟩, hm, rfl⟩ := List.mem_map.mp h
  have hfs : t₀.findSome? (fun p => if p.1 == k' then some p.2 else none) ≠ none := by
    induction t₀ with
    | nil => cases hm
    | cons p rest ih =>
      simp only [List.findSome?_cons]
      rcases List.mem_cons.mp hm with rfl | htl
      · simp
      · cases hpk : (if p.1 == k' then some p.2 else none)
        · exact ih htl (List.mem_map.mpr ⟨(k', v), htl, rfl⟩)
        · simp
  dsimp only [lookupSlotDataVal]
  rw [List.findSome?_append]
  cases hval : t₀.findSome? (fun p => if p.1 == k' then some p.2 else none) with
  | none => exact absurd hval hfs
  | some _ => rfl

private theorem lookupSlotDataVal_zip_mid {l pfx mid suf : List (LLBCSharp.SlotKey × DataTy)}
    {vs : List DataVal} (hl : l = pfx ++ mid ++ suf) (hnd : l.Nodup) (hlen : vs.length = l.length) :
    ∀ k ∈ mid,
      lookupSlotDataVal (l.zip vs) k =
        lookupSlotDataVal (mid.zip ((vs.drop pfx.length).take mid.length)) k := by
  intro k hk
  obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp hk
  have hl_len : pfx.length + mid.length ≤ l.length := by simp only [hl, List.length_append]; omega
  have hmid_nd : mid.Nodup := by
    rw [hl] at hnd
    exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  have hvs_mid_len : ((vs.drop pfx.length).take mid.length).length = mid.length := by
    rw [List.length_take, List.length_drop, hlen]; omega
  let v := ((vs.drop pfx.length).take mid.length)[i]'(by omega)
  have hv_mem_mid : (k, v) ∈ mid.zip ((vs.drop pfx.length).take mid.length) :=
    List.mem_iff_getElem.mpr ⟨i, by simp [hvs_mid_len, hi], by simp [hik, v]⟩
  have hv_mem_l : (k, v) ∈ l.zip vs := List.mem_iff_getElem.mpr
    ⟨pfx.length + i, by rw [List.length_zip, hlen, Nat.min_self]; omega, by
      simp only [List.getElem_zip, Prod.ext_iff]
      refine ⟨?_, ?_⟩
      · simp [hl, List.getElem_append_right (Nat.le_add_right _ _),
          List.getElem_append_left hi, hik]
      · simp [v, List.getElem_take, List.getElem_drop]⟩
  have heq1 := lookupSlotDataVal_of_mem_nodup (by rw [List.map_fst_zip (by simp [hvs_mid_len])]; exact hmid_nd) hv_mem_mid
  have heq2 := lookupSlotDataVal_of_mem_nodup (by rw [List.map_fst_zip (by omega)]; exact hnd) hv_mem_l
  exact heq2.trans heq1.symm

private theorem map_lookupSlotDataVal_zip_mid {l pfx mid suf : List (LLBCSharp.SlotKey × DataTy)}
    {vs : List DataVal} (hl : l = pfx ++ mid ++ suf) (hnd : l.Nodup) (hlen : vs.length = l.length) :
    mid.map (lookupSlotDataVal (l.zip vs)) = (vs.drop pfx.length).take mid.length := by
  have hl_len : pfx.length + mid.length ≤ l.length := by simp only [hl, List.length_append]; omega
  have hmid_nd : mid.Nodup := by
    rw [hl] at hnd
    exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  have hvs_len : ((vs.drop pfx.length).take mid.length).length = mid.length := by
    rw [List.length_take, List.length_drop, hlen]; omega
  refine List.ext_getElem (by simp [hvs_len]) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_map]
  rw [lookupSlotDataVal_zip_mid hl hnd hlen _ (List.getElem_mem (by simpa using hi₁))]
  have hmem : (mid[i]'(by simpa using hi₁), ((vs.drop pfx.length).take mid.length)[i]'hi₂) ∈
      mid.zip ((vs.drop pfx.length).take mid.length) :=
    List.mem_iff_getElem.mpr ⟨i, by simp [hvs_len]; simpa using hi₁, by simp [List.getElem_zip]⟩
  exact lookupSlotDataVal_of_mem_nodup (by rw [List.map_fst_zip (by simp [hvs_len])]; exact hmid_nd) hmem

private theorem lookupSlotDataVal_zip_map {ks : List (LLBCSharp.SlotKey × DataTy)}
    {f : (LLBCSharp.SlotKey × DataTy) → DataVal} (hnd : ks.Nodup)
    {k : LLBCSharp.SlotKey × DataTy} (hk : k ∈ ks) :
    lookupSlotDataVal (ks.zip (ks.map f)) k = f k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
  have hmem : (ks[i], f ks[i]) ∈ ks.zip (ks.map f) := by
    have hz := List.getElem_mem (l := ks.zip (ks.map f)) (n := i) (by simp [hi])
    simpa [List.getElem_zip, List.getElem_map] using hz
  exact lookupSlotDataVal_of_mem_nodup
    (by simpa [List.map_fst_zip (Nat.le_of_eq (List.length_map _).symm)] using hnd) hmem

private theorem list_perm_filterMap {α β : Type _} (f : α → Option β) :
    ∀ {xs ys : List α}, xs.Perm ys → (xs.filterMap f).Perm (ys.filterMap f)
  | _, _, .nil => .nil
  | x :: _, _ :: _, .cons _ h => by
    cases hx : f x <;> simp only [List.filterMap_cons, hx]
    · exact list_perm_filterMap f h
    · exact (list_perm_filterMap f h).cons _
  | x :: y :: _, _, .swap _ _ _ => by
    cases hx : f x <;> cases hy : f y <;> simp only [List.filterMap_cons, hx, hy]
    · exact .refl _
    · exact .refl _
    · exact .refl _
    · exact .swap _ _ _
  | _, _, .trans h₁ h₂ => (list_perm_filterMap f h₁).trans (list_perm_filterMap f h₂)

private theorem findSome?_eq_of_unique {α β : Type _} (f : α → Option β) :
    ∀ {xs : List α} {a : α} {b : β}, a ∈ xs → f a = some b →
      (∀ (i j : Nat) (x y : α), xs[i]? = some x → (f x).isSome → xs[j]? = some y → (f y).isSome → i = j) →
      xs.findSome? f = some b
  | x :: xs, a, b, hmem, hfa, huniq => by
    simp only [List.findSome?_cons]
    cases hfx : f x with
    | some w =>
      obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp hmem
      have hij := huniq 0 j x a rfl (by simp [hfx]) (by rw [← hja]; exact List.getElem?_eq_getElem hj) (by simp [hfa])
      subst hij; simp only [List.getElem_cons_zero] at hja; rw [← hja, hfx] at hfa; exact hfa
    | none =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp [hfx] at hfa
      · exact findSome?_eq_of_unique f htl hfa fun i j u v hi hu hj hv =>
          Nat.succ.inj (huniq (i + 1) (j + 1) u v hi hu hj hv)

private theorem mem_of_findSome?_eq_some {α β : Type _} {f : α → Option β} {b : β} :
    ∀ {xs : List α}, xs.findSome? f = some b → ∃ a ∈ xs, f a = some b
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.findSome?_cons] at h
    cases hx : f x with
    | some w => rw [hx] at h; cases h; exact ⟨x, List.mem_cons_self, hx⟩
    | none =>
      rw [hx] at h
      obtain ⟨a, ha, hfa⟩ := mem_of_findSome?_eq_some h
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

private theorem allIn_split (childTys : AbsId → List DataTy) (B : RegionAbs) :
    B.allInSlotData childTys =
      (B.inSlotData ++ B.pendingProjLoansData) ++ B.childOutSlotData childTys := by
  simp [LLBCSharp.RegionAbs.allInSlotData, List.append_assoc]

private theorem allIn_take_loansMut_eq (childTys : AbsId → List DataTy) (B : RegionAbs)
    {allIns : List DataVal} (hnd : (B.allInSlotData childTys).Nodup)
    (hlen : allIns.length = (B.allInSlotData childTys).length) :
    allIns.take B.numLoansMut =
      (regionAbsLoanMutTys B).map (fun p => lookupSlotDataVal ((B.allInSlotData childTys).zip allIns)
        (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
  have hall : B.allInSlotData childTys = B.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) ++
      (B.projLoansData ++ B.pendingProjLoansData ++ B.childOutSlotData childTys) := by
    simp [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, List.append_assoc]
  have hlen_lm : (B.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).length = B.numLoansMut := by
    dsimp only [LLBCSharp.RegionAbs.numLoansMut]; rw [List.length_map, LLBCSharp.RegionAbs.loansMutData_length]
  have hmid := map_lookupSlotDataVal_zip_mid (pfx := [])
    (mid := B.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)))
    (suf := B.projLoansData ++ B.pendingProjLoansData ++ B.childOutSlotData childTys)
    (vs := allIns) (by simpa using hall) hnd hlen
  simp only [List.length_nil, List.drop_zero, hlen_lm] at hmid
  rw [← hmid, loansMutData_eq_map, List.map_map, List.map_map]
  rfl

private theorem allIn_drop_loansMut_take_projLoans (childTys : AbsId → List DataTy) (B : RegionAbs)
    {allIns : List DataVal} (hnd : (B.allInSlotData childTys).Nodup)
    (hlen : allIns.length = (B.allInSlotData childTys).length) :
    (allIns.drop B.numLoansMut).take B.projLoansData.length =
      B.projLoansData.map (lookupSlotDataVal ((B.allInSlotData childTys).zip allIns)) := by
  have hall : B.allInSlotData childTys = B.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) ++
      B.projLoansData ++ (B.pendingProjLoansData ++ B.childOutSlotData childTys) := by
    simp [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, List.append_assoc]
  have hlen_lm : (B.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).length = B.numLoansMut := by
    dsimp only [LLBCSharp.RegionAbs.numLoansMut]; rw [List.length_map, LLBCSharp.RegionAbs.loansMutData_length]
  have hmid := map_lookupSlotDataVal_zip_mid (l := B.allInSlotData childTys)
    (pfx := B.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)))
    (mid := B.projLoansData) (suf := B.pendingProjLoansData ++ B.childOutSlotData childTys)
    (vs := allIns) hall hnd hlen
  rw [hlen_lm] at hmid; exact hmid.symm

private theorem allIn_drop_childOut (childTys : AbsId → List DataTy) (B : RegionAbs)
    {allIns : List DataVal} (hnd : (B.allInSlotData childTys).Nodup)
    (hlen : allIns.length = (B.allInSlotData childTys).length) :
    allIns.drop (B.numInSlots + B.pendingProjLoansData.length) =
      (B.childOutSlotData childTys).map (lookupSlotDataVal ((B.allInSlotData childTys).zip allIns)) := by
  have hall : B.allInSlotData childTys = (B.inSlotData ++ B.pendingProjLoansData) ++ B.childOutSlotData childTys := by
    simp [LLBCSharp.RegionAbs.allInSlotData]
  have hlen_in : B.inSlotData.length = B.numInSlots := rfl
  have hlen_pre : (B.inSlotData ++ B.pendingProjLoansData).length = B.numInSlots + B.pendingProjLoansData.length := by
    rw [List.length_append, hlen_in]
  have hmid := map_lookupSlotDataVal_zip_mid (l := B.allInSlotData childTys)
    (pfx := B.inSlotData ++ B.pendingProjLoansData) (mid := B.childOutSlotData childTys)
    (suf := []) (vs := allIns) (by simpa using hall) hnd hlen
  have hlen_c : (B.childOutSlotData childTys).length = allIns.length - (B.numInSlots + B.pendingProjLoansData.length) := by
    rw [hlen, hall, List.length_append, hlen_pre]; omega
  rw [hlen_pre] at hmid
  rw [hmid, hlen_c, List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)]

private theorem allOut_take_borrowsMut_eq (B : RegionAbs) {outVals : List DataVal}
    (hnd : B.outSlotData.Nodup) (hlen : outVals.length = B.allOutSlotData.length) :
    outVals.take B.numBorrowsMut =
      (regionAbsBorrowMutTys B).map (fun p => lookupSlotDataVal (B.allOutSlotData.zip outVals)
        (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
  have hall : B.allOutSlotData = B.outSlotData ++ B.pendingProjBorrowsData := rfl
  have hout : B.outSlotData = B.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) ++
      B.projBorrowsData := rfl
  have hlen_out : B.outSlotData.length = B.numOutSlots := rfl
  have hlen_bm : (B.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).length = B.numBorrowsMut := by
    dsimp only [LLBCSharp.RegionAbs.numBorrowsMut]; rw [List.length_map, LLBCSharp.RegionAbs.borrowsMutData_length]
  have hle_out : B.numOutSlots ≤ B.allOutSlotData.length := by rw [← hlen_out, hall]; simp
  have htake_len : (outVals.take B.numOutSlots).length = B.numOutSlots := by
    rw [List.length_take, hlen, Nat.min_eq_left hle_out]
  have htake_eq : B.allOutSlotData.zip outVals =
      B.outSlotData.zip (outVals.take B.numOutSlots) ++ B.pendingProjBorrowsData.zip (outVals.drop B.numOutSlots) := by
    calc B.allOutSlotData.zip outVals
      _ = (B.outSlotData ++ B.pendingProjBorrowsData).zip (outVals.take B.numOutSlots ++ outVals.drop B.numOutSlots) := by
        rw [hall, List.take_append_drop]
      _ = B.outSlotData.zip (outVals.take B.numOutSlots) ++ B.pendingProjBorrowsData.zip (outVals.drop B.numOutSlots) :=
        List.zip_append (hlen_out.trans htake_len.symm)
  have hmid := map_lookupSlotDataVal_zip_mid (l := B.outSlotData) (pfx := [])
    (mid := B.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)))
    (suf := B.projBorrowsData) (vs := outVals.take B.numOutSlots) (by simp [hout]) hnd
    (by rw [hlen_out, htake_len])
  simp only [List.length_nil, List.drop_zero, hlen_bm] at hmid
  have hle_bm : B.numBorrowsMut ≤ B.numOutSlots := by
    have hlen_c : B.outSlotData.length = B.numBorrowsMut + B.projBorrowsData.length :=
      (congrArg List.length hout).trans (List.length_append.trans (congrArg (· + B.projBorrowsData.length) hlen_bm))
    rw [← hlen_out, hlen_c]; omega
  rw [List.take_take, Nat.min_eq_left hle_bm] at hmid
  rw [← hmid, borrowsMutData_eq_map, List.map_map, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  dsimp only [Function.comp_def]
  rw [htake_eq, lookupSlotDataVal_append_of_mem_fst]
  rw [List.map_fst_zip (by rw [hlen_out, htake_len]; exact Nat.le_refl _)]
  rw [hout]; exact List.mem_append_left _ (List.mem_map.mpr ⟨(p.1, eraseTyData p.2), by
    rw [borrowsMutData_eq_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)

private theorem outTable_map_projBorrows {B : RegionAbs} {vs : List DataVal}
    (hnd : B.outSlotData.Nodup) (hlen : vs.length = B.allOutSlotData.length) :
    B.projBorrowsData.map (lookupSlotDataVal (B.allOutSlotData.zip vs)) =
      (vs.take B.numOutSlots).drop B.numBorrowsMut := by
  have hall : B.allOutSlotData = B.outSlotData ++ B.pendingProjBorrowsData := rfl
  have hout : B.outSlotData = B.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) ++
      B.projBorrowsData := rfl
  have hlen_out : B.outSlotData.length = B.numOutSlots := rfl
  have hlen_bm : (B.borrowsMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).length = B.numBorrowsMut := by
    dsimp only [LLBCSharp.RegionAbs.numBorrowsMut]; rw [List.length_map, LLBCSharp.RegionAbs.borrowsMutData_length]
  have hle_out : B.numOutSlots ≤ B.allOutSlotData.length := by
    rw [← hlen_out, hall]; simp
  have htake_len : (vs.take B.numOutSlots).length = B.numOutSlots := by
    rw [List.length_take, hlen, Nat.min_eq_left hle_out]
  have htake_eq : B.allOutSlotData.zip vs =
      B.outSlotData.zip (vs.take B.numOutSlots) ++ B.pendingProjBorrowsData.zip (vs.drop B.numOutSlots) := by
    calc B.allOutSlotData.zip vs
      _ = (B.outSlotData ++ B.pendingProjBorrowsData).zip (vs.take B.numOutSlots ++ vs.drop B.numOutSlots) := by
        rw [hall, List.take_append_drop]
      _ = B.outSlotData.zip (vs.take B.numOutSlots) ++ B.pendingProjBorrowsData.zip (vs.drop B.numOutSlots) :=
        List.zip_append (hlen_out.trans htake_len.symm)
  have hsub : B.projBorrowsData.map (lookupSlotDataVal (B.allOutSlotData.zip vs)) =
      B.projBorrowsData.map (lookupSlotDataVal (B.outSlotData.zip (vs.take B.numOutSlots))) := by
    refine List.map_congr_left fun k hk => ?_
    rw [htake_eq, lookupSlotDataVal_append_of_mem_fst]
    rw [List.map_fst_zip (by rw [hlen_out, htake_len]; exact Nat.le_refl _)]
    exact List.mem_append_right _ hk
  rw [hsub]
  have hmid := map_lookupSlotDataVal_zip_mid (l := B.outSlotData) (pfx := B.borrowsMutData.map (fun (ℓ, τ) => (.loan ℓ, τ)))
    (mid := B.projBorrowsData) (suf := []) (vs := vs.take B.numOutSlots)
    (by simp [hout]) hnd (by rw [hlen_out, htake_len])
  rw [hlen_bm] at hmid
  have hle_m : B.projBorrowsData.length = B.numOutSlots - B.numBorrowsMut := by
    have hlen_c : B.outSlotData.length = B.numBorrowsMut + B.projBorrowsData.length :=
      (congrArg List.length hout).trans
        (List.length_append.trans (congrArg (· + B.projBorrowsData.length) hlen_bm))
    rw [← hlen_out, hlen_c]; omega
  rw [hmid, hle_m, List.take_of_length_le (by rw [List.length_drop, htake_len]; exact Nat.le_refl _)]

private theorem outTable_mem_fst_cases (B : RegionAbs) {vs : List DataVal} (k : LLBCSharp.SlotKey × DataTy)
    (hk : k ∈ (B.allOutSlotData.zip vs).map Prod.fst) :
    (∃ ℓ d', k = (.loan ℓ, d')) ∨
    (∃ σ' τ' R' d', LLBCSharp.AbsProj.projBorrows σ' τ' R' ∈ B.projs ∧ k = (.symProj σ' R', d') ∧
      k ∈ B.projBorrowsData) ∨
    (∃ ℓ R' d', k = (.pending ℓ R', d')) := by
  have hk' : k ∈ B.allOutSlotData := by
    obtain ⟨⟨k', v⟩, hm, rfl⟩ := List.mem_map.mp hk; exact (List.of_mem_zip hm).1
  simp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData, List.mem_append,
    List.mem_map] at hk'
  rcases hk' with (⟨⟨ℓ, d'⟩, _, h⟩ | hk_pb) | hk_ppb
  · exact .inl ⟨ℓ, d', h.symm⟩
  · obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp (show k ∈ B.projBorrowsData from hk_pb)
    cases p with
    | projBorrows σ' τ' R' =>
      dsimp only [LLBCSharp.AbsProj.projBorrowsSlotData?] at h
      cases hg : giveBackDataTy? R' τ' <;> simp only [hg, Option.map_none, Option.map_some] at h
      · cases h
      · cases h; exact .inr (.inl ⟨σ', τ', R', _, hp, rfl, hk_pb⟩)
    | _ => cases h
  · obtain ⟨p, _, h⟩ := List.mem_filterMap.mp (show k ∈ B.pendingProjBorrowsData from hk_ppb)
    cases p with
    | pendingProjBorrows ℓ τ' R' =>
      dsimp only [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at h
      cases hg : giveBackDataTy? R' τ' <;> simp only [hg, Option.map_none, Option.map_some] at h
      · cases h
      · cases h; exact .inr (.inr ⟨ℓ, R', _, rfl⟩)
    | _ => cases h

/-! ## Section 3: Mut-Loan / Mut-Borrow / Proj-Mut / Shared Helpers -/

private def mutBorrowAtom (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan)
    (S_sym : SymCtx) (ctx : NestedResCtx GF) (projs : List LLBCSharp.AbsProj)
    (p : LLBCSharp.Loan × LLBCSharp.Ty) (hv : DataVal) : IProp GF :=
  match absProjKeyPresFor? p.1 projs with
  | some (σ_old, τ_kp) =>
      iprop(∃ (v_out_llbc : LLBC.Val) (shr_new : ShrList),
        (L p.1 ↦mut[γt] v_out_llbc) ∗ symRawShrTokBag γt shr_new ∗
        ⌜SymTyMatchesOwn τ_kp v_out_llbc hv ∧
         SymShrTokMatch shr_new (symShrLeaves τ_kp v_out_llbc hv) ∧
         (match S_sym σ_old with
          | some r_old => KeyPresMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
              τ_kp r_old.lv r_old.shrOrig v_out_llbc shr_new
          | none => False)⌝)
  | none =>
      if isNestedMutSlot p.2 then
        iprop(∃ (v_new : LLBC.Val) (shr_new : ShrList),
          (L p.1 ↦mut[γt] v_new) ∗ symRawShrTokBag γt shr_new ∗ ctx.resBor p.1 v_new shr_new ∗
          ⌜SymTyMatchesOwn p.2 v_new hv ∧ SymShrTokMatch shr_new (symShrLeaves p.2 v_new hv)⌝)
      else
        iprop(∃ (v_out_llbc : LLBC.Val),
          (L p.1 ↦mut[γt] v_out_llbc) ∗ ⌜OwnPlainValTy p.2 v_out_llbc hv⌝)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutBorrowOutputsWithKPNested_eq_listZipSep {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S_sym : SymCtx} {ctx : NestedResCtx GF}
    {projs : List LLBCSharp.AbsProj} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      hvs.length = slots.length →
      absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx projs slots hvs =
        listZipSep (mutBorrowAtom γt L S_sym ctx projs) slots hvs
  | [], [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, hlen => by
    dsimp only [absMutBorrowOutputsWithKPNested, listZipSep, mutBorrowAtom]
    rw [absMutBorrowOutputsWithKPNested_eq_listZipSep (by simpa using hlen)]
    cases hkp : absProjKeyPresFor? ℓ projs with
    | none => by_cases hn : isNestedMutSlot τ = Bool.true <;> simp [hn]
    | some p => rcases p with ⟨_, _⟩; rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mutBorrow_canc_to_loanInputs {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S_sym : SymCtx} {ctx : NestedResCtx GF} {projs : List LLBCSharp.AbsProj} :
    ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
      hvs.length = slots.length →
      (∀ p ∈ slots, absProjKeyPresFor? p.1 projs = none) →
      listZipSep (mutBorrowAtom (GF := GF) γt L S_sym ctx projs) slots hvs ⊢
        ∃ nestedIns, absMutLoanInputsNested γt L slots hvs nestedIns
  | [], [], _, _ => by
    dsimp only [listZipSep]; iintro _
    iexists []; dsimp only [absMutLoanInputsNested]; ipureintro; trivial
  | (ℓ, τ) :: rest, hv :: hvs, hlen, hnone => by
    dsimp only [listZipSep, mutBorrowAtom]
    rw [hnone (ℓ, τ) List.mem_cons_self]
    iintro ⟨Hhd, Htl⟩
    icases (mutBorrow_canc_to_loanInputs (by simpa using hlen)
      (fun p hp => hnone p (List.mem_cons_of_mem _ hp))) $$ Htl with ⟨%ns', Hns'⟩
    by_cases hn : isNestedMutSlot τ = Bool.true
    · irevert Hhd; simp only [hn, ↓reduceIte]; iintro Hhd
      icases Hhd with ⟨%v_new, %shr_new, Hpt, Hbag, _, %Hp⟩
      iexists (v_new, shr_new) :: ns'
      dsimp only [absMutLoanInputsNested]; simp only [hn, ↓reduceIte]
      isplitl [Hpt Hbag]
      · iframe Hpt Hbag; ipureintro; exact Hp
      · iexact Hns'
    · irevert Hhd; simp only [hn, Bool.false_eq_true, ↓reduceIte]; iintro Hhd
      iexists ns'
      dsimp only [absMutLoanInputsNested]; simp only [hn, Bool.false_eq_true, ↓reduceIte]
      isplitl [Hhd]; · iexact Hhd
      · iexact Hns'

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutLoanInputsNested_append_intro {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots₀ slots₁ : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs₀ hvs₁ : List DataVal}
      {ns₀ ns₁ : List (LLBC.Val × ShrList)},
      hvs₀.length = slots₀.length →
      absMutLoanInputsNested (GF := GF) γt L slots₀ hvs₀ ns₀ ∗
        absMutLoanInputsNested γt L slots₁ hvs₁ ns₁ ⊢
        absMutLoanInputsNested γt L (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) (ns₀ ++ ns₁) ∗
        (absNestedLoanResiduals ctx (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) (ns₀ ++ ns₁) -∗
          absNestedLoanResiduals ctx slots₀ hvs₀ ns₀ ∗
          absNestedLoanResiduals ctx slots₁ hvs₁ ns₁)
  | [], slots₁, [], hvs₁, ns₀, ns₁, _ => by
    cases ns₀ with
    | nil =>
      simp only [List.nil_append]
      iintro ⟨_, H1⟩; isplitl [H1]; · iexact H1
      · iintro Hres; isplitr [Hres]; · (dsimp only [absNestedLoanResiduals]; ipureintro; trivial)
        · iexact Hres
    | cons _ _ =>
      dsimp only [absMutLoanInputsNested]
      iintro ⟨Hbot, _⟩; icases Hbot with %hf; exact False.elim hf
  | (ℓ, τ) :: s₀, s₁, hv :: hvs₀, hvs₁, ns₀, ns₁, hlen => by
    have ih := fun n0 => absMutLoanInputsNested_append_intro (γt := γt) (L := L) (ctx := ctx)
      (slots₀ := s₀) (slots₁ := s₁) (hvs₀ := hvs₀) (hvs₁ := hvs₁) (ns₀ := n0) (ns₁ := ns₁) (by simpa using hlen)
    by_cases hn : isNestedMutSlot τ = Bool.true
    · cases ns₀ with
      | nil =>
        simp only [absMutLoanInputsNested, hn, ↓reduceIte]
        iintro ⟨Hbot, _⟩; icases Hbot with %hf; exact False.elim hf
      | cons p ns₀' =>
        rcases p with ⟨v_gb, shr_gb⟩
        simp only [List.cons_append, absMutLoanInputsNested, hn, ↓reduceIte]
        iintro ⟨⟨Hp, H0⟩, H1⟩
        ihave Hrec := (ih ns₀') $$ [H0 H1]; · iframe H0 H1
        icases Hrec with ⟨Hrest, Hwand⟩
        isplitl [Hp Hrest]; · iframe Hp Hrest
        iintro Hres
        irevert Hres; simp only [absNestedLoanResiduals, hn, ↓reduceIte]; iintro ⟨Hr0, Hrt⟩
        ihave Hw := Hwand $$ Hrt
        icases Hw with ⟨Hr0', Hr1⟩
        isplitl [Hr0 Hr0']; · iframe Hr0 Hr0'
        · iexact Hr1
    · simp only [List.cons_append, absMutLoanInputsNested, hn, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨Hp, H0⟩, H1⟩
      ihave Hrec := (ih ns₀) $$ [H0 H1]; · iframe H0 H1
      icases Hrec with ⟨Hrest, Hwand⟩
      isplitl [Hp Hrest]; · iframe Hp Hrest
      iintro Hres
      irevert Hres; simp only [absNestedLoanResiduals, hn, Bool.false_eq_true, ↓reduceIte]; iintro Hres
      iapply Hwand $$ Hres

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutLoanInputsNested_append_elim {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots₀ slots₁ : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs₀ hvs₁ : List DataVal}
      {ns : List (LLBC.Val × ShrList)},
      hvs₀.length = slots₀.length →
      absMutLoanInputsNested (GF := GF) γt L (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) ns ⊢
        ∃ ns₀ ns₁,
          absMutLoanInputsNested γt L slots₀ hvs₀ ns₀ ∗
          absMutLoanInputsNested γt L slots₁ hvs₁ ns₁ ∗
          (absNestedLoanResiduals ctx slots₀ hvs₀ ns₀ -∗
            absNestedLoanResiduals ctx slots₁ hvs₁ ns₁ -∗
            absNestedLoanResiduals ctx (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) ns)
  | [], slots₁, [], hvs₁, ns, _ => by
    simp only [List.nil_append]
    iintro H1; iexists [], ns
    isplitl []; · (dsimp only [absMutLoanInputsNested]; ipureintro; trivial)
    isplitl [H1]; · iexact H1
    · iintro _ Hres; iexact Hres
  | (ℓ, τ) :: s₀, s₁, hv :: hvs₀, hvs₁, ns, hlen => by
    by_cases hn : isNestedMutSlot τ = Bool.true
    · cases ns with
      | nil =>
        simp only [List.cons_append, absMutLoanInputsNested, hn, ↓reduceIte]
        iintro Hbot; icases Hbot with %hf; exact False.elim hf
      | cons p ns' =>
        rcases p with ⟨v_gb, shr_gb⟩
        simp only [List.cons_append, absMutLoanInputsNested, hn, ↓reduceIte]
        iintro ⟨Hp, Hrest⟩
        icases (absMutLoanInputsNested_append_elim (ctx := ctx) (by simpa using hlen)) $$ Hrest with
          ⟨%ns₀, %ns₁, H0, H1, Hw⟩
        iexists (v_gb, shr_gb) :: ns₀, ns₁
        isplitl [Hp H0]; · dsimp only; iframe Hp H0
        isplitl [H1]; · iexact H1
        · iintro Hr0 Hr1
          irevert Hr0; simp only [absNestedLoanResiduals, hn, ↓reduceIte]
          iintro ⟨Hr0_hd, Hr0_tl⟩
          isplitl [Hr0_hd]; · iexact Hr0_hd
          · iapply Hw $$ Hr0_tl Hr1
    · simp only [List.cons_append, absMutLoanInputsNested, hn, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hp, Hrest⟩
      icases (absMutLoanInputsNested_append_elim (ctx := ctx) (by simpa using hlen)) $$ Hrest with
        ⟨%ns₀, %ns₁, H0, H1, Hw⟩
      iexists ns₀, ns₁
      isplitl [Hp H0]; · iframe Hp H0
      isplitl [H1]; · iexact H1
      · iintro Hr0 Hr1
        irevert Hr0; simp only [absNestedLoanResiduals, hn, Bool.false_eq_true, ↓reduceIte]
        iintro Hr0
        iapply Hw $$ Hr0 Hr1

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutLoanInputsNested_perm {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {ctx : NestedResCtx GF} {slots slots' : List (LLBCSharp.Loan × LLBCSharp.Ty)}
    (hp : slots.Perm slots') :
    ∀ {hvs : List DataVal} {ns : List (LLBC.Val × ShrList)},
      hvs.length = slots.length →
      absMutLoanInputsNested (GF := GF) γt L slots hvs ns ⊢
        ∃ (hvs' : List DataVal) (ns' : List (LLBC.Val × ShrList)),
          ⌜hvs'.length = slots'.length ∧ (slots.zip hvs).Perm (slots'.zip hvs')⌝ ∗
          absMutLoanInputsNested γt L slots' hvs' ns' ∗
          (absNestedLoanResiduals ctx slots' hvs' ns' -∗
            absNestedLoanResiduals ctx slots hvs ns) := by
  induction hp with
  | nil =>
    intro hvs ns hlen
    cases hvs with
    | cons _ _ => cases hlen
    | nil =>
      cases ns with
      | cons _ _ =>
        dsimp only [absMutLoanInputsNested]
        iintro Hbot; icases Hbot with %hf; exact False.elim hf
      | nil =>
        iintro _
        iexists [], []
        isplitl []; · ipureintro; exact ⟨rfl, .nil⟩
        isplitl []; · (dsimp only [absMutLoanInputsNested]; ipureintro; trivial)
        · iintro _; dsimp only [absNestedLoanResiduals]; ipureintro; trivial
  | @cons x s s' _ ih =>
    intro hvs ns hlen
    rcases x with ⟨ℓ, τ⟩
    cases hvs with
    | nil => cases hlen
    | cons hv hvs_t =>
      by_cases hn : isNestedMutSlot τ = Bool.true
      · cases ns with
        | nil =>
          simp only [absMutLoanInputsNested, hn, ↓reduceIte]
          iintro Hbot; icases Hbot with %hf; exact False.elim hf
        | cons p ns_t =>
          rcases p with ⟨v_gb, shr_gb⟩
          simp only [absMutLoanInputsNested, hn, ↓reduceIte]
          iintro ⟨Hp, Hrest⟩
          icases (ih (by simpa using hlen)) $$ Hrest with ⟨%hvs', %ns', ⟨%hl', %hpz⟩, Htl, Hw⟩
          iexists hv :: hvs', (v_gb, shr_gb) :: ns'
          isplitl []; · ipureintro; exact ⟨by simp [hl'], (hpz.cons _)⟩
          isplitl [Hp Htl]; · simp only [absMutLoanInputsNested, hn, ↓reduceIte]; iframe Hp Htl
          · iintro Hres
            irevert Hres; simp only [absNestedLoanResiduals, hn, ↓reduceIte]; iintro ⟨Hr0, Hrt⟩
            isplitl [Hr0]; · iexact Hr0
            · iapply Hw $$ Hrt
      · simp only [absMutLoanInputsNested, hn, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨Hp, Hrest⟩
        icases (ih (by simpa using hlen)) $$ Hrest with ⟨%hvs', %ns', ⟨%hl', %hpz⟩, Htl, Hw⟩
        iexists hv :: hvs', ns'
        isplitl []; · ipureintro; exact ⟨by simp [hl'], (hpz.cons _)⟩
        isplitl [Hp Htl]; · simp only [absMutLoanInputsNested, hn, Bool.false_eq_true, ↓reduceIte]; iframe Hp Htl
        · iintro Hres
          irevert Hres; simp only [absNestedLoanResiduals, hn, Bool.false_eq_true, ↓reduceIte]; iintro Hres
          iapply Hw $$ Hres
  | @swap x y s =>
    intro hvs ns hlen
    rcases x with ⟨ℓx, τx⟩; rcases y with ⟨ℓy, τy⟩
    rcases hvs with _ | ⟨hvy, _ | ⟨hvx, hvs_t⟩⟩ <;> simp only [List.length_cons] at hlen
    · cases hlen
    · cases hlen
    · by_cases hny : isNestedMutSlot τy = Bool.true <;> by_cases hnx : isNestedMutSlot τx = Bool.true
      · rcases ns with _ | ⟨⟨vy, sy⟩, _ | ⟨⟨vx, sx⟩, ns_t⟩⟩
        · simp only [absMutLoanInputsNested, hny, ↓reduceIte]
          iintro Hbot; icases Hbot with %hf; exact False.elim hf
        · simp only [absMutLoanInputsNested, hny, hnx, ↓reduceIte]
          iintro ⟨_, Hbot⟩; icases Hbot with %hf; exact False.elim hf
        · simp only [absMutLoanInputsNested, hny, hnx, ↓reduceIte]
          iintro ⟨Hy, Hx, Htl⟩
          iexists hvx :: hvy :: hvs_t, (vx, sx) :: (vy, sy) :: ns_t
          isplitl []; · ipureintro; exact ⟨by simpa using hlen, .swap _ _ _⟩
          isplitl [Hy Hx Htl]; · simp only [absMutLoanInputsNested, hnx, hny, ↓reduceIte]; iframe Hx Hy Htl
          · iintro Hres
            irevert Hres; simp only [absNestedLoanResiduals, hny, hnx, ↓reduceIte]; iintro ⟨Rx, Ry, Rtl⟩; iframe Ry Rx Rtl
      · rcases ns with _ | ⟨⟨vy, sy⟩, ns_t⟩
        · simp only [absMutLoanInputsNested, hny, ↓reduceIte]
          iintro Hbot; icases Hbot with %hf; exact False.elim hf
        · simp only [absMutLoanInputsNested, hny, hnx, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨Hy, Hx, Htl⟩
          iexists hvx :: hvy :: hvs_t, (vy, sy) :: ns_t
          isplitl []; · ipureintro; exact ⟨by simpa using hlen, .swap _ _ _⟩
          isplitl [Hy Hx Htl]; · simp only [absMutLoanInputsNested, hnx, hny, Bool.false_eq_true, ↓reduceIte]; iframe Hx Hy Htl
          · iintro Hres
            irevert Hres; simp only [absNestedLoanResiduals, hny, hnx, Bool.false_eq_true, ↓reduceIte]; iintro Hres; iexact Hres
      · rcases ns with _ | ⟨⟨vx, sx⟩, ns_t⟩
        · simp only [absMutLoanInputsNested, hny, hnx, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨_, Hbot⟩; icases Hbot with %hf; exact False.elim hf
        · simp only [absMutLoanInputsNested, hny, hnx, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨Hy, Hx, Htl⟩
          iexists hvx :: hvy :: hvs_t, (vx, sx) :: ns_t
          isplitl []; · ipureintro; exact ⟨by simpa using hlen, .swap _ _ _⟩
          isplitl [Hy Hx Htl]; · simp only [absMutLoanInputsNested, hnx, hny, Bool.false_eq_true, ↓reduceIte]; iframe Hx Hy Htl
          · iintro Hres
            irevert Hres; simp only [absNestedLoanResiduals, hny, hnx, Bool.false_eq_true, ↓reduceIte]; iintro Hres; iexact Hres
      · simp only [absMutLoanInputsNested, hny, hnx, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨Hy, Hx, Htl⟩
        iexists hvx :: hvy :: hvs_t, ns
        isplitl []; · ipureintro; exact ⟨by simpa using hlen, .swap _ _ _⟩
        isplitl [Hy Hx Htl]; · simp only [absMutLoanInputsNested, hnx, hny, Bool.false_eq_true, ↓reduceIte]; iframe Hx Hy Htl
        · iintro Hres
          irevert Hres; simp only [absNestedLoanResiduals, hny, hnx, Bool.false_eq_true, ↓reduceIte]; iintro Hres; iexact Hres
  | @trans _ _ _ _ _ ih₁ ih₂ =>
    intro hvs ns hlen
    iintro H1
    icases (ih₁ hlen) $$ H1 with ⟨%hvs₂, %ns₂, ⟨%hl₂, %hp₁₂⟩, H2, Hw₁₂⟩
    icases (ih₂ hl₂) $$ H2 with ⟨%hvs₃, %ns₃, ⟨%hl₃, %hp₂₃⟩, H3, Hw₂₃⟩
    iexists hvs₃, ns₃
    isplitl []; · ipureintro; exact ⟨hl₃, hp₁₂.trans hp₂₃⟩
    isplitl [H3]; · iexact H3
    · iintro Hr3; iapply Hw₁₂; iapply Hw₂₃ $$ Hr3

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjShr_merge_step_core {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {A₀ A₁ A : RegionAbs}, LLBCSharp.MergeAbs A₀ A₁ A →
    ∃ U_in₀ U_out₁ : IProp GF,
      (absProjShrInputs (GF := GF) γt S_sym A.projs ⊢ U_in₀ ∗ absProjShrInputs γt S_sym A₁.projs) ∧
      (U_in₀ ∗ absProjShrOutputs γt S_sym A₁.projs ⊢ absProjShrInputs γt S_sym A₀.projs ∗ U_out₁) ∧
      (absProjShrOutputs γt S_sym A₀.projs ∗ U_out₁ ⊢ absProjShrOutputs γt S_sym A.projs)
  | _, _, _, .union A₀ A₁ _ _ =>
    ⟨_, _, (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) A₀.projs A₁.projs).mp, .rfl,
      (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) A₀.projs A₁.projs).mpr⟩
  | _, _, _, .mutCancel _ _ hm | _, _, _, .sharedCancel _ _ hm => by
    simpa using absProjShr_merge_step_core hm
  | _, _, _, @LLBCSharp.MergeAbs.projCancel _ _ _ σ τ₀ τ' R₀ R' pre₀ suf₀ pre₁ suf₁ hprojs₀ hprojs₁ hmatch _ hm => by
    obtain ⟨U_in₀, U_out₁, h1, h2, h3⟩ := absProjShr_merge_step_core (γt := γt) (S_sym := S_sym) hm
    refine ⟨U_in₀, U_out₁, ?_, ?_, ?_⟩
    · refine h1.trans (BI.sep_mono .rfl ?_)
      rw [hprojs₁, List.append_assoc]
      exact (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mp.trans
        ((BI.sep_mono .rfl (by simp only [List.singleton_append, absProjShrInputs]; exact .rfl)).trans
          (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr)
    · rw [hprojs₁, hprojs₀]
      have hsplit : absProjShrOutputs (GF := GF) γt S_sym (pre₁ ++ [.projBorrows σ τ' R'] ++ suf₁) ⊢
          absProjShrOutputs γt S_sym [.projBorrows σ τ' R'] ∗ absProjShrOutputs γt S_sym (pre₁ ++ suf₁) := by
        rw [List.append_assoc]
        refine (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mp.trans ?_
        refine (BI.sep_mono .rfl (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) [_] _).mp).trans ?_
        exact BI.sep_left_comm.mp.trans (BI.sep_mono .rfl (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr)
      iintro ⟨Hu, H1⟩
      icases hsplit $$ H1 with ⟨Hb, H1'⟩
      ihave Hw := h2 $$ [Hu H1']; · iframe Hu H1'
      icases Hw with ⟨H0, Ho⟩
      isplitr [Ho]
      · ihave Hc := (absProjShrCancel (σ := σ) (pre₀ := pre₀) (suf₀ := suf₀) (pre₁ := []) (suf₁ := []) hmatch) $$ [H0 Hb]
        · iframe H0; irevert Hb; simp only [List.nil_append, List.append_nil]; iintro Hb; iexact Hb
        · icases Hc with ⟨H0', _⟩; iexact H0'
      · iexact Ho
    · refine (BI.sep_mono ?_ .rfl).trans h3
      rw [hprojs₀, List.append_assoc]
      exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mp.trans
        ((BI.sep_mono .rfl (by simp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
          (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr)

private theorem mergeAbs_proj_partition_core {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) :
    ∃ (canc : List (LLBCSharp.AbsProj × LLBCSharp.AbsProj)) (uncanc₀ uncanc₁ : List LLBCSharp.AbsProj),
      A₀.projs.Perm (canc.map Prod.fst ++ uncanc₀) ∧
      A₁.projs.Perm (canc.map Prod.snd ++ uncanc₁) ∧
      A.projs.Perm (uncanc₀ ++ uncanc₁) ∧
      (∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
        c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
        LLBCSharp.projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ τ₀.noRawPtrRegions = Bool.true) := by
  induction hm with
  | union A₀' A₁' _ _ => exact ⟨[], A₀'.projs, A₁'.projs, .refl _, .refl _, .refl _, fun _ h => (nomatch h)⟩
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih
  | @projCancel _ _ _ σ τ₀ τ₁ R₀ R₁ _ _ _ _ hp₀ hp₁ hmatch hnr _ ih =>
    obtain ⟨canc, u₀, u₁, h0, h1, hA, hspec⟩ := ih
    refine ⟨(.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) :: canc, u₀, u₁, ?_, ?_, hA, ?_⟩
    · rw [hp₀]; simp only [List.append_assoc, List.singleton_append]; exact List.perm_middle.trans (h0.cons _)
    · rw [hp₁]; simp only [List.append_assoc, List.singleton_append]; exact List.perm_middle.trans (h1.cons _)
    · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨σ, τ₀, R₀, τ₁, R₁, rfl, hmatch, hnr⟩
      · exact hspec c hc

private def projLoansTyped? : LLBCSharp.AbsProj → Option ((LLBCSharp.SymId × LLBCSharp.Ty × List LLBCSharp.RegionVar) × DataTy)
  | .projLoans σ τ R => (giveBackDataTy? R τ).map fun d => ((σ, τ, R), d)
  | _ => none

private def projBorrowsTyped? : LLBCSharp.AbsProj → Option ((LLBCSharp.SymId × LLBCSharp.Ty × List LLBCSharp.RegionVar) × DataTy)
  | .projBorrows σ τ R => (giveBackDataTy? R τ).map fun d => ((σ, τ, R), d)
  | _ => none

private def projTypedSlot (x : (LLBCSharp.SymId × LLBCSharp.Ty × List LLBCSharp.RegionVar) × DataTy) :
    LLBCSharp.SlotKey × DataTy := (.symProj x.1.1 x.1.2.2, x.2)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMutInputs_eq_listZipSep {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ ps hvs, hvs.length = (ps.filterMap projLoansTyped?).length →
      absProjMutInputs (GF := GF) γt S_sym ps hvs =
        listZipSep (fun x hv => projMutAtom γt S_sym x.1.1 x.1.2.1 x.1.2.2 hv) (ps.filterMap projLoansTyped?) hvs
  | [], [], _ => rfl
  | [], _ :: _, hlen => by cases hlen
  | .projLoans σ τ R :: ps, hvs, hlen => by
    simp only [absProjMutInputs, List.filterMap_cons, projLoansTyped?] at hlen ⊢
    cases h : giveBackDataTy? R τ <;> simp only [h, Option.map_none, Option.map_some] at hlen ⊢
    · exact absProjMutInputs_eq_listZipSep ps hvs hlen
    · cases hvs with
      | nil => cases hlen
      | cons hv hvs' =>
        simp only [listZipSep]
        rw [absProjMutInputs_eq_listZipSep ps hvs' (by simpa using hlen)]
  | .projBorrows _ _ _ :: ps, hvs, hlen | .pendingProjLoans _ _ _ :: ps, hvs, hlen
  | .pendingProjBorrows _ _ _ :: ps, hvs, hlen | .keyPres _ _ _ :: ps, hvs, hlen =>
    absProjMutInputs_eq_listZipSep ps hvs hlen

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMutOutputs_eq_listZipSep {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ ps hvs, hvs.length = (ps.filterMap projBorrowsTyped?).length →
      absProjMutOutputs (GF := GF) γt S_sym ps hvs =
        listZipSep (fun x hv => projMutAtom γt S_sym x.1.1 x.1.2.1 x.1.2.2 hv) (ps.filterMap projBorrowsTyped?) hvs
  | [], [], _ => rfl
  | [], _ :: _, hlen => by cases hlen
  | .projBorrows σ τ R :: ps, hvs, hlen => by
    simp only [absProjMutOutputs, List.filterMap_cons, projBorrowsTyped?] at hlen ⊢
    cases h : giveBackDataTy? R τ <;> simp only [h, Option.map_none, Option.map_some] at hlen ⊢
    · exact absProjMutOutputs_eq_listZipSep ps hvs hlen
    · cases hvs with
      | nil => cases hlen
      | cons hv hvs' =>
        simp only [listZipSep]
        rw [absProjMutOutputs_eq_listZipSep ps hvs' (by simpa using hlen)]
  | .projLoans _ _ _ :: ps, hvs, hlen | .pendingProjLoans _ _ _ :: ps, hvs, hlen
  | .pendingProjBorrows _ _ _ :: ps, hvs, hlen | .keyPres _ _ _ :: ps, hvs, hlen =>
    absProjMutOutputs_eq_listZipSep ps hvs hlen

private theorem filterMap_projLoansTyped?_map (ps : List LLBCSharp.AbsProj) :
    (ps.filterMap projLoansTyped?).map projTypedSlot = ps.filterMap LLBCSharp.AbsProj.projLoansSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [List.filterMap_cons, projLoansTyped?, LLBCSharp.AbsProj.projLoansSlotData?, ih] <;>
      first | rfl | (cases giveBackDataTy? _ _ <;> simp [projTypedSlot, ih])

private theorem filterMap_projBorrowsTyped?_map (ps : List LLBCSharp.AbsProj) :
    (ps.filterMap projBorrowsTyped?).map projTypedSlot = ps.filterMap LLBCSharp.AbsProj.projBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [List.filterMap_cons, projBorrowsTyped?, LLBCSharp.AbsProj.projBorrowsSlotData?, ih] <;>
      first | rfl | (cases giveBackDataTy? _ _ <;> simp [projTypedSlot, ih])

private theorem cancelProjOutTable_fst_sublist (A₀ A₁ : RegionAbs)
    (outTable₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) :
    ((cancelProjOutTable A₀ A₁ outTable₁).map Prod.fst).Sublist A₀.projLoansData := by
  dsimp only [cancelProjOutTable, LLBCSharp.RegionAbs.projLoansData]
  induction A₀.projs with
  | nil => exact .slnil
  | cons p ps ih =>
    cases p <;> simp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?]
    case projLoans σ τ R =>
      cases giveBackDataTy? R τ with
      | none => exact ih
      | some d =>
        cases A₁.projs.findSome? _ with
        | none => exact List.Sublist.cons _ ih
        | some hv => exact List.Sublist.cons_cons _ ih
    all_goals exact ih

private theorem cancelProjOutTable_lookup_canc {A₀ A₁ : RegionAbs}
    {outTable₁ inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {σ : LLBCSharp.SymId} {τ₀ τ₁ : LLBCSharp.Ty} {R₀ R₁ : List LLBCSharp.RegionVar} {d : DataTy}
    (hc₀ : LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs)
    (hc₁ : LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs)
    (hmatch : LLBCSharp.projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true)
    (hgb₀ : giveBackDataTy? R₀ τ₀ = some d)
    (hnd_in0 : A₀.projLoansData.Nodup)
    (huniqProjCancel : LLBCSharp.RegionAbs.uniqProjCancel A₀ A₁ = Bool.true) :
    lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable) (.symProj σ R₀, d) =
      lookupSlotDataVal outTable₁ (.symProj σ R₁, d) := by
  have hgb₁ : giveBackDataTy? R₁ τ₁ = some d := (giveBackDataTy?_eq_of_projMaskMatch hmatch).symm.trans hgb₀
  let f₁ : LLBCSharp.AbsProj → Option DataVal := fun
    | .projBorrows σ' τ' R' =>
      if (σ' == σ) && LLBCSharp.projMaskMatch τ₀ R₀ τ' R' then
        (giveBackDataTy? R' τ').map (fun dty' => lookupSlotDataVal outTable₁ (.symProj σ' R', dty'))
      else none
    | _ => none
  have hf₁ : f₁ (.projBorrows σ τ₁ R₁) = some (lookupSlotDataVal outTable₁ (.symProj σ R₁, d)) := by
    simp [f₁, hmatch, hgb₁]
  have hfind₁ : A₁.projs.findSome? f₁ = some (lookupSlotDataVal outTable₁ (.symProj σ R₁, d)) := by
    refine findSome?_eq_of_unique f₁ hc₁ hf₁ fun i j x y hi hx hj hy => ?_
    cases x with
    | projBorrows σx τx Rx =>
      dsimp only [f₁] at hx
      cases y with
      | projBorrows σy τy Ry =>
        dsimp only [f₁] at hy
        by_cases hij : i = j; · exact hij
        exfalso
        have hcx : σx = σ ∧ LLBCSharp.projMaskMatch τ₀ R₀ τx Rx = true := by
          split at hx
          · next h => simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
          · simp at hx
        have hcy : σy = σ ∧ LLBCSharp.projMaskMatch τ₀ R₀ τy Ry = true := by
          split at hy
          · next h => simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
          · simp at hy
        obtain ⟨rfl, hmx⟩ := hcx; obtain ⟨rfl, hmy⟩ := hcy
        exact (LLBCSharp.RegionAbs.uniqProjCancel_spec huniqProjCancel).2 i j _ _ _ _ _ hij hi hj
          τ₀ R₀ hc₀ ⟨hmx, hmy⟩
      | _ => simp [f₁] at hy
    | _ => simp [f₁] at hx
  have hmem_c : ((.symProj σ R₀, d), lookupSlotDataVal outTable₁ (.symProj σ R₁, d)) ∈
      cancelProjOutTable A₀ A₁ outTable₁ := by
    dsimp only [cancelProjOutTable]
    refine List.mem_filterMap.mpr ⟨.projLoans σ τ₀ R₀, hc₀, ?_⟩
    simp only [hgb₀]
    change (match A₁.projs.findSome? f₁ with | some hv => some ((LLBCSharp.SlotKey.symProj σ R₀, d), hv) | none => none) = _
    rw [hfind₁]
  rw [List.append_assoc, lookupSlotDataVal_append_of_mem_fst _ _ (List.mem_map.mpr ⟨_, hmem_c, rfl⟩)]
  exact lookupSlotDataVal_of_mem_nodup ((cancelProjOutTable_fst_sublist A₀ A₁ outTable₁).nodup hnd_in0) hmem_c

private theorem cancelProjOutTable_lookup_uncanc {A₀ A₁ : RegionAbs}
    {outTable₁ inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {σ : LLBCSharp.SymId} {R₀ : List LLBCSharp.RegionVar} {d : DataTy}
    (hnoB₁ : ∀ τ₁ R₁, LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∉ A₁.projs)
    (hout₁_sub : ∀ k ∈ outTable₁.map Prod.fst,
      (∃ ℓ d', k = (.loan ℓ, d')) ∨
      (∃ σ' τ' R' d', LLBCSharp.AbsProj.projBorrows σ' τ' R' ∈ A₁.projs ∧ k = (.symProj σ' R', d') ∧
        k ∈ A₁.projBorrowsData) ∨
      (∃ ℓ R' d', k = (.pending ℓ R', d'))) :
    lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable) (.symProj σ R₀, d) =
      lookupSlotDataVal inTable (.symProj σ R₀, d) := by
  rw [List.append_assoc, lookupSlotDataVal_append_of_forall_ne, lookupSlotDataVal_append_of_forall_ne]
  · intro p hp heq
    rcases hout₁_sub p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) with ⟨_, _, hk⟩ | ⟨_, τ', R', _, hb, hk, _⟩ | ⟨_, _, _, hk⟩
    · rw [hk] at heq; cases heq
    · rw [hk] at heq; cases heq; exact hnoB₁ _ _ hb
    · rw [hk] at heq; cases heq
  · intro p hp heq
    dsimp only [cancelProjOutTable] at hp
    obtain ⟨q, _, hfq⟩ := List.mem_filterMap.mp hp
    cases q with
    | projLoans σ' τ' R' =>
      dsimp only at hfq
      cases hgb : giveBackDataTy? R' τ' <;> simp only [hgb] at hfq
      · cases hfq
      · split at hfq
        · next _ hfs =>
          cases hfq; dsimp only at heq; cases heq
          obtain ⟨q₁, hq₁, hfq₁⟩ := mem_of_findSome?_eq_some hfs
          cases q₁ with
          | projBorrows σ₁ τ₁ R₁ =>
            dsimp only at hfq₁
            split at hfq₁
            · next hc => simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hnoB₁ τ₁ R₁ (hc.1 ▸ hq₁)
            · cases hfq₁
          | _ => cases hfq₁
        · cases hfq
    | _ => cases hfq

private theorem filterMap_projLoansTyped?_eq_nil_of_borrows {canc : List (LLBCSharp.AbsProj × LLBCSharp.AbsProj)}
    (hspec : ∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
      c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
      LLBCSharp.projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ τ₀.noRawPtrRegions = Bool.true) :
    (canc.map Prod.snd).filterMap projLoansTyped? = [] := by
  induction canc with
  | nil => rfl
  | cons c canc ih =>
    obtain ⟨_, _, _, _, _, heq, _⟩ := hspec c List.mem_cons_self
    rw [List.map_cons, heq]; simp only [List.filterMap_cons, projLoansTyped?]
    exact ih fun d hd => hspec d (List.mem_cons_of_mem _ hd)

private theorem filterMap_projBorrowsTyped?_eq_nil_of_loans {canc : List (LLBCSharp.AbsProj × LLBCSharp.AbsProj)}
    (hspec : ∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
      c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
      LLBCSharp.projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ τ₀.noRawPtrRegions = Bool.true) :
    (canc.map Prod.fst).filterMap projBorrowsTyped? = [] := by
  induction canc with
  | nil => rfl
  | cons c canc ih =>
    obtain ⟨_, _, _, _, _, heq, _⟩ := hspec c List.mem_cons_self
    rw [List.map_cons, heq]; simp only [List.filterMap_cons, projBorrowsTyped?]
    exact ih fun d hd => hspec d (List.mem_cons_of_mem _ hd)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMut_merge_step_core {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {A₀ A₁ A : RegionAbs} {allIns_A : List DataVal} {childTys' : AbsId → List DataTy}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A)
    (hnoUncancProj : ∀ σ τ₀ τ₁ R₀ R₁,
      LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
      LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧
      LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (huniqProjCancel : LLBCSharp.RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
    (hnd_in0 : A₀.projLoansData.Nodup)
    (hnd_allIn : (A.allInSlotData childTys').Nodup)
    (hnd_out0_slots : A₀.outSlotData.Nodup) (hnd_out1_slots : A₁.outSlotData.Nodup)
    (hlen_in : allIns_A.length = (A.allInSlotData childTys').length) :
    let inTable := (A.allInSlotData childTys').zip allIns_A
    ∃ U_in₀ : IProp GF,
      (absProjMutInputs (GF := GF) γt S_sym A.projs ((allIns_A.drop A.numLoansMut).take A.projLoansData.length) ⊢
        U_in₀ ∗ absProjMutInputs γt S_sym A₁.projs
          ((A₁.projLoansData.map (lookupSlotDataVal inTable)))) ∧
      ∀ (outVals₁ : List DataVal), outVals₁.length = A₁.allOutSlotData.length →
        let outTable₁ := A₁.allOutSlotData.zip outVals₁
        ∃ U_out₁ : IProp GF,
          (U_in₀ ∗ absProjMutOutputs γt S_sym A₁.projs ((outVals₁.take A₁.numOutSlots).drop A₁.numBorrowsMut) ⊢
            absProjMutInputs γt S_sym A₀.projs
              ((A₀.projLoansData.map (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable)))) ∗
            U_out₁) ∧
          ∀ (outVals₀ : List DataVal), outVals₀.length = A₀.allOutSlotData.length →
            let outTable₀ := A₀.allOutSlotData.zip outVals₀
            (absProjMutOutputs γt S_sym A₀.projs ((outVals₀.take A₀.numOutSlots).drop A₀.numBorrowsMut) ∗ U_out₁ ⊢
              absProjMutOutputs γt S_sym A.projs
                ((A.projBorrowsData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))))) := by
  intro inTable
  obtain ⟨canc, uncanc₀, uncanc₁, hp₀, hp₁, hpA, hspec⟩ := mergeAbs_proj_partition_core hm
  let P := fun (x : (LLBCSharp.SymId × LLBCSharp.Ty × List LLBCSharp.RegionVar) × DataTy) hv =>
    projMutAtom (GF := GF) γt S_sym x.1.1 x.1.2.1 x.1.2.2 hv
  let u₀_in := uncanc₀.filterMap projLoansTyped?
  refine ⟨listZipSep P u₀_in (u₀_in.map fun x => lookupSlotDataVal inTable (projTypedSlot x)), ?_, ?_⟩
  · have hA_in : ((allIns_A.drop A.numLoansMut).take A.projLoansData.length) =
        A.projLoansData.map (lookupSlotDataVal inTable) := by
      have hlm : (A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))).length = A.numLoansMut := by
        dsimp only [LLBCSharp.RegionAbs.numLoansMut]; rw [List.length_map, LLBCSharp.RegionAbs.loansMutData_length]
      have hall : A.allInSlotData childTys' =
          (A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ))) ++ A.projLoansData ++
            (A.pendingProjLoansData ++ A.childOutSlotData childTys') := by
        simp [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, List.append_assoc]
      rw [← hlm, ← map_lookupSlotDataVal_zip_mid hall hnd_allIn hlen_in]
    have hp_inA : (A.projs.filterMap projLoansTyped?).Perm (u₀_in ++ uncanc₁.filterMap projLoansTyped?) := by
      rw [← List.filterMap_append]; exact list_perm_filterMap projLoansTyped? hpA
    have hp_in1 : (A₁.projs.filterMap projLoansTyped?).Perm (uncanc₁.filterMap projLoansTyped?) := by
      have h := list_perm_filterMap projLoansTyped? hp₁
      rw [List.filterMap_append, filterMap_projLoansTyped?_eq_nil_of_borrows hspec, List.nil_append] at h
      exact h
    rw [hA_in,
      absProjMutInputs_eq_listZipSep _ _ (by simp [LLBCSharp.RegionAbs.projLoansData, ← filterMap_projLoansTyped?_map]),
      absProjMutInputs_eq_listZipSep _ _ (by simp [LLBCSharp.RegionAbs.projLoansData, ← filterMap_projLoansTyped?_map])]
    dsimp only [LLBCSharp.RegionAbs.projLoansData]
    rw [← filterMap_projLoansTyped?_map A.projs, ← filterMap_projLoansTyped?_map A₁.projs]
    simp only [List.map_map, Function.comp_def]
    refine (listZipSep_map_perm P (fun x => lookupSlotDataVal inTable (projTypedSlot x)) hp_inA).trans ?_
    rw [List.map_append]
    refine (listZipSep_append P (by simp)).mp.trans (BI.sep_mono .rfl ?_)
    exact listZipSep_map_perm P (fun x => lookupSlotDataVal inTable (projTypedSlot x)) hp_in1.symm
  intro outVals₁ hlen_out1 outTable₁
  let u₁_out := uncanc₁.filterMap projBorrowsTyped?
  refine ⟨listZipSep P u₁_out (u₁_out.map fun x => lookupSlotDataVal outTable₁ (projTypedSlot x)), ?_, ?_⟩
  · have hp_out1 : (A₁.projs.filterMap projBorrowsTyped?).Perm
        ((canc.map Prod.snd).filterMap projBorrowsTyped? ++ u₁_out) := by
      rw [← List.filterMap_append]; exact list_perm_filterMap projBorrowsTyped? hp₁
    have hp_in0 : (A₀.projs.filterMap projLoansTyped?).Perm
        ((canc.map Prod.fst).filterMap projLoansTyped? ++ u₀_in) := by
      rw [← List.filterMap_append]; exact list_perm_filterMap projLoansTyped? hp₀
    have h1_out : ((outVals₁.take A₁.numOutSlots).drop A₁.numBorrowsMut) =
        A₁.projBorrowsData.map (lookupSlotDataVal outTable₁) :=
      (outTable_map_projBorrows hnd_out1_slots hlen_out1).symm
    let fullTbl := cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable
    have htr :
        listZipSep P ((canc.map Prod.snd).filterMap projBorrowsTyped?)
          (((canc.map Prod.snd).filterMap projBorrowsTyped?).map fun x => lookupSlotDataVal outTable₁ (projTypedSlot x)) ⊢
        listZipSep P ((canc.map Prod.fst).filterMap projLoansTyped?)
          (((canc.map Prod.fst).filterMap projLoansTyped?).map fun x => lookupSlotDataVal fullTbl (projTypedSlot x)) := by
      have hsub₀ : ∀ c ∈ canc, c.1 ∈ A₀.projs := fun c hc =>
        hp₀.symm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      have hsub₁ : ∀ c ∈ canc, c.2 ∈ A₁.projs := fun c hc =>
        hp₁.symm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      clear hp₀ hp₁ hpA hp_out1 hp_in0
      induction canc with
      | nil => exact .rfl
      | cons c canc ih =>
        obtain ⟨σ, τ₀, R₀, τ₁, R₁, heq, hmatch, hnr⟩ := hspec c List.mem_cons_self
        have hc0 : LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs := by
          have := hsub₀ c List.mem_cons_self; rw [heq] at this; exact this
        have hc1 : LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs := by
          have := hsub₁ c List.mem_cons_self; rw [heq] at this; exact this
        have ih' := ih (fun d hd => hspec d (List.mem_cons_of_mem _ hd))
          (fun d hd => hsub₀ d (List.mem_cons_of_mem _ hd)) (fun d hd => hsub₁ d (List.mem_cons_of_mem _ hd))
        rw [List.map_cons, List.map_cons, heq]
        dsimp only [List.filterMap_cons, projBorrowsTyped?, projLoansTyped?]
        cases hgb₀ : giveBackDataTy? R₀ τ₀ with
        | none =>
          have hgb₁ : giveBackDataTy? R₁ τ₁ = none := by
            rw [← giveBackDataTy?_eq_of_projMaskMatch hmatch, hgb₀]
          rw [hgb₁]; exact ih'
        | some d =>
          have hgb₁ : giveBackDataTy? R₁ τ₁ = some d := by
            rw [← giveBackDataTy?_eq_of_projMaskMatch hmatch, hgb₀]
          rw [hgb₁]
          dsimp only [Option.map_some]
          rw [List.map_cons, List.map_cons]
          dsimp only [listZipSep, P, projTypedSlot]
          rw [cancelProjOutTable_lookup_canc (inTable := inTable) hc0 hc1 hmatch hgb₀ hnd_in0 huniqProjCancel]
          exact BI.sep_mono (absProjMutCancel hmatch hnr) ih'
    rw [h1_out,
      absProjMutOutputs_eq_listZipSep _ _ (by simp [LLBCSharp.RegionAbs.projBorrowsData, ← filterMap_projBorrowsTyped?_map]),
      absProjMutInputs_eq_listZipSep _ _ (by simp [LLBCSharp.RegionAbs.projLoansData, ← filterMap_projLoansTyped?_map])]
    dsimp only [LLBCSharp.RegionAbs.projBorrowsData, LLBCSharp.RegionAbs.projLoansData]
    rw [← filterMap_projBorrowsTyped?_map A₁.projs, ← filterMap_projLoansTyped?_map A₀.projs]
    simp only [List.map_map, Function.comp_def]
    have hsplit_out1 :
        listZipSep P (List.filterMap projBorrowsTyped? (List.map Prod.snd canc) ++ u₁_out)
          ((List.filterMap projBorrowsTyped? (List.map Prod.snd canc) ++ u₁_out).map
            (fun x => lookupSlotDataVal outTable₁ (projTypedSlot x))) ⊢
        listZipSep P (List.filterMap projBorrowsTyped? (List.map Prod.snd canc))
          ((List.filterMap projBorrowsTyped? (List.map Prod.snd canc)).map
            (fun x => lookupSlotDataVal outTable₁ (projTypedSlot x))) ∗
        listZipSep P u₁_out (u₁_out.map (fun x => lookupSlotDataVal outTable₁ (projTypedSlot x))) := by
      rw [List.map_append]; exact (listZipSep_append P (by simp)).mp
    refine (BI.sep_mono .rfl ((listZipSep_map_perm P (fun x => lookupSlotDataVal outTable₁ (projTypedSlot x)) hp_out1).trans
      hsplit_out1)).trans ?_
    iintro ⟨Hu0, ⟨Hc1, Hu1⟩⟩
    isplitr [Hu1]
    · iapply (listZipSep_map_perm P (fun x => lookupSlotDataVal fullTbl (projTypedSlot x)) hp_in0.symm)
      rw [List.map_append]
      iapply (listZipSep_append P (by simp)).mpr
      isplitl [Hc1]
      · iapply htr $$ Hc1
      · have hu0_congr : u₀_in.map (fun x => lookupSlotDataVal inTable (projTypedSlot x)) =
            u₀_in.map (fun x => lookupSlotDataVal fullTbl (projTypedSlot x)) := by
          refine List.map_congr_left fun z hz => ?_
          obtain ⟨p, hpu, hfp⟩ := List.mem_filterMap.mp hz
          cases p with
          | projLoans σ τ R =>
            dsimp only [projLoansTyped?] at hfp
            cases hg : giveBackDataTy? R τ <;> simp [hg] at hfp
            rcases hfp with ⟨rfl, rfl⟩
            have hpA_mem : LLBCSharp.AbsProj.projLoans σ τ R ∈ A.projs :=
              hpA.symm.subset (List.mem_append_left _ hpu)
            have hp₀_mem : LLBCSharp.AbsProj.projLoans σ τ R ∈ A₀.projs :=
              hp₀.symm.subset (List.mem_append_right _ hpu)
            exact (cancelProjOutTable_lookup_uncanc
              (fun τ₁ R₁ hb₁ => (hnoUncancProj σ τ τ₁ R R₁ hp₀_mem hb₁).1 hpA_mem)
              (outTable_mem_fst_cases A₁)).symm
          | _ => cases hfp
        rw [← hu0_congr]; iexact Hu0
    · iexact Hu1
  intro outVals₀ hlen_out0 outTable₀
  · have hp_out0 : (A₀.projs.filterMap projBorrowsTyped?).Perm (uncanc₀.filterMap projBorrowsTyped?) := by
      have h := list_perm_filterMap projBorrowsTyped? hp₀
      rw [List.filterMap_append, filterMap_projBorrowsTyped?_eq_nil_of_loans hspec, List.nil_append] at h
      exact h
    have hp_outA : (A.projs.filterMap projBorrowsTyped?).Perm
        (uncanc₀.filterMap projBorrowsTyped? ++ u₁_out) := by
      rw [← List.filterMap_append]; exact list_perm_filterMap projBorrowsTyped? hpA
    have h0_out : ((outVals₀.take A₀.numOutSlots).drop A₀.numBorrowsMut) =
        A₀.projBorrowsData.map (lookupSlotDataVal outTable₀) :=
      (outTable_map_projBorrows hnd_out0_slots hlen_out0).symm
    let outTbl := outTable₀ ++ outTable₁
    rw [h0_out,
      absProjMutOutputs_eq_listZipSep _ _ (by simp [LLBCSharp.RegionAbs.projBorrowsData, ← filterMap_projBorrowsTyped?_map]),
      absProjMutOutputs_eq_listZipSep _ _ (by simp [LLBCSharp.RegionAbs.projBorrowsData, ← filterMap_projBorrowsTyped?_map])]
    dsimp only [LLBCSharp.RegionAbs.projBorrowsData]
    rw [← filterMap_projBorrowsTyped?_map A₀.projs, ← filterMap_projBorrowsTyped?_map A.projs]
    simp only [List.map_map, Function.comp_def]
    have hcon₀ : (A₀.projs.filterMap projBorrowsTyped?).map (fun x => lookupSlotDataVal outTable₀ (projTypedSlot x)) =
        (A₀.projs.filterMap projBorrowsTyped?).map (fun x => lookupSlotDataVal outTbl (projTypedSlot x)) := by
      refine List.map_congr_left fun z hz => (lookupSlotDataVal_append_of_mem_fst _ _ ?_).symm
      have hz_mem : projTypedSlot z ∈ A₀.projBorrowsData := by
        dsimp only [LLBCSharp.RegionAbs.projBorrowsData]; rw [← filterMap_projBorrowsTyped?_map]; exact List.mem_map_of_mem hz
      have hmem_all : projTypedSlot z ∈ A₀.allOutSlotData :=
        List.mem_append_left _ (List.mem_append_right _ hz_mem)
      rw [List.map_fst_zip (by rw [hlen_out0]; exact Nat.le_refl _)]; exact hmem_all
    have hcon₁ : u₁_out.map (fun x => lookupSlotDataVal outTable₁ (projTypedSlot x)) =
        u₁_out.map (fun x => lookupSlotDataVal outTbl (projTypedSlot x)) := by
      refine List.map_congr_left fun z hz => Eq.symm (lookupSlotDataVal_append_of_forall_ne _ _ _ ?_)
      have hz_mem : projTypedSlot z ∈ A₁.projBorrowsData := by
        dsimp only [LLBCSharp.RegionAbs.projBorrowsData]; rw [← filterMap_projBorrowsTyped?_map]
        have hp' := list_perm_filterMap projBorrowsTyped? hp₁.symm
        rw [List.filterMap_append] at hp'
        exact List.mem_map_of_mem (hp'.subset (List.mem_append_right _ hz))
      intro q hq heq
      rcases outTable_mem_fst_cases A₀ q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) with
        ⟨_, _, hk⟩ | ⟨σ', τ', R', d', _, _, hpb₀⟩ | ⟨_, _, _, hk⟩
      · rw [hk] at heq; cases heq
      · exact hdisjProjBorrows q.1 hpb₀ (projTypedSlot z) hz_mem (congrArg Prod.fst heq)
      · rw [hk] at heq; cases heq
    rw [hcon₀, hcon₁]
    refine (BI.sep_mono (listZipSep_map_perm P (fun x => lookupSlotDataVal outTbl (projTypedSlot x)) hp_out0) .rfl).trans ?_
    refine (listZipSep_append P (by simp)).mpr.trans ?_
    rw [← List.map_append]
    exact listZipSep_map_perm P (fun x => lookupSlotDataVal outTbl (projTypedSlot x)) hp_outA.symm

private def mergeLoans (ls₀ ls₁ : List LLBCSharp.Loan) : List LLBCSharp.Loan :=
  ls₀ ++ ls₁.filter (fun ℓ => !ls₀.contains ℓ)

private theorem mergeLoans_nodup {ls₀ ls₁ : List LLBCSharp.Loan}
    (hn₀ : ls₀.Nodup) (hn₁ : ls₁.Nodup) : (mergeLoans ls₀ ls₁).Nodup :=
  List.nodup_append.mpr ⟨hn₀, hn₁.filter _, fun ℓ h₀ ℓ' h₁ heq => by
    have hmem := (List.mem_filter.mp h₁).2
    subst heq; simp at hmem; exact hmem h₀⟩

private theorem mem_mergeLoans {ls₀ ls₁ : List LLBCSharp.Loan} {ℓ : LLBCSharp.Loan} :
    ℓ ∈ mergeLoans ls₀ ls₁ ↔ ℓ ∈ ls₀ ∨ ℓ ∈ ls₁ := by
  simp only [mergeLoans, List.mem_append, List.mem_filter, Bool.not_eq_true']
  by_cases h : ℓ ∈ ls₀ <;> simp [h]

private theorem lookupSlotDataVal_not_childOut_mem_applied
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {rest : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {cid : AbsId} {i : Nat} {t : DataTy}
    (hdisj : ∀ e ∈ appliedTable, ∀ j, e.1.1 ≠ LLBCSharp.SlotKey.childOut cid j) :
    lookupSlotDataVal (appliedTable ++ rest) (LLBCSharp.SlotKey.childOut cid i, t) =
      lookupSlotDataVal rest (LLBCSharp.SlotKey.childOut cid i, t) :=
  lookupSlotDataVal_append_of_forall_ne appliedTable rest _ fun q hq heq => by
    have h1 := congrArg Prod.fst heq
    exact hdisj q hq i h1

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem shrTokBag_merge_local {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {f₀ f₁ : FracMap} {ls₀ ls₁ : List LLBCSharp.Loan}
    (hn₀ : ls₀.Nodup) (hn₁ : ls₁.Nodup)
    (hcov₀ : ∀ ℓ, (f₀ ℓ).isSome = Bool.true → ℓ ∈ ls₀)
    (hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls₁) :
    (shrTokBag (GF := GF) γt L S f₀ ls₀ ∗ shrTokBag γt L S f₁ ls₁) ⊢
      shrTokBag γt L S (FracMap.add f₀ f₁) (mergeLoans ls₀ ls₁) := by
  have hnd := mergeLoans_nodup hn₀ hn₁
  have hr₀ := (shrTokBag_relist (GF := GF) (γt := γt) (L := L) (S := S) (f := f₀) hn₀ hnd hcov₀
    fun ℓ h => mem_mergeLoans.mpr (.inl (hcov₀ ℓ h))).mp
  have hr₁ := (shrTokBag_relist (GF := GF) (γt := γt) (L := L) (S := S) (f := f₁) hn₁ hnd hcov₁
    fun ℓ h => mem_mergeLoans.mpr (.inr (hcov₁ ℓ h))).mp
  exact (BI.sep_mono hr₀ hr₁).trans (shrTokBag_add γt L S f₀ f₁ (mergeLoans ls₀ ls₁)).mpr

private theorem regionAbsLoanMutTys_containsLoanMut {B : RegionAbs} {p : LLBCSharp.Loan × LLBCSharp.Ty}
    (hp : p ∈ regionAbsLoanMutTys B) : B.containsLoanMut p.1 = Bool.true := by
  have hval : ∀ w : LLBCSharp.Val, ∀ q ∈ activeLoanMutTys w, w.containsLoanMut q.1 = Bool.true := by
    intro w q hq; induction w <;> simp only [activeLoanMutTys, List.mem_nil_iff, List.mem_singleton,
      List.mem_append] at hq
    all_goals first | contradiction | subst hq; simp [LLBCSharp.Val.containsLoanMut] |
      rcases hq with h | h <;> simp [LLBCSharp.Val.containsLoanMut, *] |
      simp [LLBCSharp.Val.containsLoanMut, *]
  simp only [regionAbsLoanMutTys, List.mem_flatMap] at hp
  obtain ⟨w, hw, hq⟩ := hp
  exact List.any_eq_true.mpr ⟨w, hw, hval w p hq⟩

private theorem regionAbsBorrowMutTys_containsBorrowMut {B : RegionAbs} {p : LLBCSharp.Loan × LLBCSharp.Ty}
    (hp : p ∈ regionAbsBorrowMutTys B) : B.containsBorrowMut p.1 = Bool.true := by
  have hval : ∀ w : LLBCSharp.Val, ∀ q ∈ activeBorrowMutTys w, w.containsBorrowMut q.1 = Bool.true := by
    intro w q hq; induction w <;> simp only [activeBorrowMutTys, List.mem_nil_iff, List.mem_singleton,
      List.mem_append] at hq
    all_goals first | contradiction | subst hq; simp [LLBCSharp.Val.containsBorrowMut] |
      rcases hq with h | h <;> simp [LLBCSharp.Val.containsBorrowMut, *] |
      simp [LLBCSharp.Val.containsBorrowMut, *]
  simp only [regionAbsBorrowMutTys, List.mem_flatMap] at hp
  obtain ⟨w, hw, hq⟩ := hp
  exact List.any_eq_true.mpr ⟨w, hw, hval w p hq⟩

private theorem absProjKeyPresFor?_filter_keyPres (ℓ : LLBCSharp.Loan) (ps : List LLBCSharp.AbsProj) :
    absProjKeyPresFor? ℓ ps = absProjKeyPresFor? ℓ (ps.filter LLBCSharp.AbsProj.isKeyPres) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | keyPres ℓ' σ R =>
      simp only [absProjKeyPresFor?, LLBCSharp.AbsProj.isKeyPres, List.filter_cons, ↓reduceIte]
      split <;> simp [ih]
    | _ => simp [absProjKeyPresFor?, LLBCSharp.AbsProj.isKeyPres, ih]

private theorem absProjKeyPresFor?_append_eq (ℓ : LLBCSharp.Loan) (ps₀ ps₁ : List LLBCSharp.AbsProj) :
    absProjKeyPresFor? ℓ (ps₀ ++ ps₁) = (absProjKeyPresFor? ℓ ps₀).or (absProjKeyPresFor? ℓ ps₁) := by
  induction ps₀ with
  | nil => rfl
  | cons p ps₀ ih =>
    cases p with
    | keyPres ℓ' σ R =>
      dsimp only [List.cons_append, absProjKeyPresFor?]
      split <;> simp [ih]
    | _ => exact ih

private theorem mergeAbs_projs_filter_keyPres_local {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) :
    A.projs.filter LLBCSharp.AbsProj.isKeyPres =
      A₀.projs.filter LLBCSharp.AbsProj.isKeyPres ++ A₁.projs.filter LLBCSharp.AbsProj.isKeyPres := by
  induction hm with
  | union _ _ _ => exact List.filter_append ..
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih
  | @projCancel A₀ A₁ A σ τ₀ R₀ τ₁ R₁ p₀ s₀ p₁ s₁ hp₀ hp₁ _ _ _ ih =>
    have h0 : ({ A₀ with projs := p₀ ++ s₀ } : RegionAbs).projs.filter LLBCSharp.AbsProj.isKeyPres =
        A₀.projs.filter LLBCSharp.AbsProj.isKeyPres := by
      simp [hp₀, List.filter_append, LLBCSharp.AbsProj.isKeyPres]
    have h1 : ({ A₁ with projs := p₁ ++ s₁ } : RegionAbs).projs.filter LLBCSharp.AbsProj.isKeyPres =
        A₁.projs.filter LLBCSharp.AbsProj.isKeyPres := by
      simp [hp₁, List.filter_append, LLBCSharp.AbsProj.isKeyPres]
    simpa [h0, h1] using ih

private theorem mergeAbs_keyPres_helpers_local {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) (hdisjKP : A₀.disjKeyPres A₁ = Bool.true) :
    (∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → absProjKeyPresFor? ℓ A₁.projs = none) ∧
    (∀ ℓ, A₀.containsBorrowMut ℓ = Bool.true → absProjKeyPresFor? ℓ A₀.projs = absProjKeyPresFor? ℓ A.projs) ∧
    (∀ ℓ, A₁.containsBorrowMut ℓ = Bool.true → absProjKeyPresFor? ℓ A₁.projs = absProjKeyPresFor? ℓ A.projs) := by
  have hof := LLBCSharp.RegionAbs.of_disjKeyPres hdisjKP
  have heq : ∀ ℓ, absProjKeyPresFor? ℓ A.projs =
      (absProjKeyPresFor? ℓ A₀.projs).or (absProjKeyPresFor? ℓ A₁.projs) := fun ℓ => by
    rw [absProjKeyPresFor?_filter_keyPres, mergeAbs_projs_filter_keyPres_local hm,
      ← List.filter_append, ← absProjKeyPresFor?_filter_keyPres, absProjKeyPresFor?_append_eq]
  refine ⟨fun ℓ hl => absProjKeyPresFor?_eq_none_of_noKeyPres (fun ℓ' σ R hm₁ he => ?_),
    fun ℓ hb => ?_, fun ℓ hb => ?_⟩
  · have hno := (hof.2 ℓ' σ R hm₁).2; rw [he, hl] at hno; cases hno
  · have hn₁ : absProjKeyPresFor? ℓ A₁.projs = none :=
      absProjKeyPresFor?_eq_none_of_noKeyPres fun ℓ' σ R hm₁ he => by
        have hno := (hof.2 ℓ' σ R hm₁).1; rw [he, hb] at hno; cases hno
    rw [heq, hn₁]; cases absProjKeyPresFor? ℓ A₀.projs <;> rfl
  · have hn₀ : absProjKeyPresFor? ℓ A₀.projs = none :=
      absProjKeyPresFor?_eq_none_of_noKeyPres fun ℓ' σ R hm₀ he => by
        have hno := (hof.1 ℓ' σ R hm₀).1; rw [he, hb] at hno; cases hno
    rw [heq, hn₀]; rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mutBorrowAtom_congr_left {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S_sym : SymCtx} {ctx : NestedResCtx GF} {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) (hdisjKP : A₀.disjKeyPres A₁ = Bool.true) :
    listZipSep (mutBorrowAtom γt L S_sym ctx A₀.projs) (regionAbsBorrowMutTys A₀) xs ⊢
      listZipSep (mutBorrowAtom γt L S_sym ctx A.projs) (regionAbsBorrowMutTys A₀) xs := by
  obtain ⟨_, hkp_bm0, _⟩ := mergeAbs_keyPres_helpers_local hm hdisjKP
  rw [listZipSep_congr_elem (mutBorrowAtom γt L S_sym ctx A₀.projs) (mutBorrowAtom γt L S_sym ctx A.projs)
    fun p hp y => by simp [mutBorrowAtom, hkp_bm0 p.1 (regionAbsBorrowMutTys_containsBorrowMut hp)]]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mutBorrowAtom_congr_right {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S_sym : SymCtx} {ctx : NestedResCtx GF} {A₀ A₁ A : RegionAbs}
    (hm : LLBCSharp.MergeAbs A₀ A₁ A) (hdisjKP : A₀.disjKeyPres A₁ = Bool.true)
    {sub : List (LLBCSharp.Loan × LLBCSharp.Ty)} (hsub : ∀ p ∈ sub, p ∈ regionAbsBorrowMutTys A₁) :
    listZipSep (mutBorrowAtom γt L S_sym ctx A₁.projs) sub xs ⊢
      listZipSep (mutBorrowAtom γt L S_sym ctx A.projs) sub xs := by
  obtain ⟨_, _, hkp_bm1⟩ := mergeAbs_keyPres_helpers_local hm hdisjKP
  rw [listZipSep_congr_elem (mutBorrowAtom γt L S_sym ctx A₁.projs) (mutBorrowAtom γt L S_sym ctx A.projs)
    fun p hp y => by simp [mutBorrowAtom, hkp_bm1 p.1 (regionAbsBorrowMutTys_containsBorrowMut (hsub p hp))]]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mergeParent_mutLoanInputs_left {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {ctx : NestedResCtx GF}
    {A₀ : RegionAbs} {lm₀_rem canc_mut : List (LLBCSharp.Loan × Ty)}
    {fullTbl : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {inVals₀ : List DataVal} {ns_lm0 ns_canc : List (LLBC.Val × ShrList)}
    (hp_lm0 : (regionAbsLoanMutTys A₀).Perm (lm₀_rem ++ canc_mut))
    (hnd_allIn₀ : (A₀.allInSlotData ctx.childTys).Nodup)
    (hlen_in0 : inVals₀.length = (A₀.allInSlotData ctx.childTys).length)
    (hinVals₀ : inVals₀ = (A₀.allInSlotData ctx.childTys).map (lookupSlotDataVal fullTbl)) :
    absMutLoanInputsNested (GF := GF) γt L lm₀_rem
      (lm₀_rem.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2))) ns_lm0 ∗
    absMutLoanInputsNested γt L canc_mut
      (canc_mut.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2))) ns_canc ⊢
    ∃ (ns₀ : List (LLBC.Val × ShrList)),
      absMutLoanInputsNested γt L (regionAbsLoanMutTys A₀) (inVals₀.take A₀.numLoansMut) ns₀ ∗
      (absNestedLoanResiduals ctx (regionAbsLoanMutTys A₀) (inVals₀.take A₀.numLoansMut) ns₀ -∗
        absNestedLoanResiduals ctx lm₀_rem
          (lm₀_rem.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2))) ns_lm0 ∗
        absNestedLoanResiduals ctx canc_mut
          (canc_mut.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2))) ns_canc) := by
  iintro ⟨Hmut_lm0, Hmut_canc⟩
  icases (absMutLoanInputsNested_append_intro (ctx := ctx) (slots₀ := lm₀_rem) (slots₁ := canc_mut)
    (hvs₀ := lm₀_rem.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)))
    (hvs₁ := canc_mut.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)))
    (by rw [List.length_map])) $$ [Hmut_lm0 Hmut_canc] with ⟨Hmut_app0, Hres_app0⟩
  · iframe Hmut_lm0 Hmut_canc
  irevert Hmut_app0; rw [← List.map_append]; iintro Hmut_app0
  icases (absMutLoanInputsNested_perm (ctx := ctx) hp_lm0.symm
    (hvs := (lm₀_rem ++ canc_mut).map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)))
    (by simp only [List.length_append, List.length_map])) $$ Hmut_app0 with
    ⟨%hvs_0, %ns₀, %⟨hlen_0, hp_zip_0⟩, Hmut0, Hres_back0⟩
  have hvs0_eq : hvs_0 = (regionAbsLoanMutTys A₀).map
      (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) :=
    list_map_of_zip_perm hlen_0 hp_zip_0
  have hlm_0_eq : inVals₀.take A₀.numLoansMut =
      (regionAbsLoanMutTys A₀).map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
    rw [allIn_take_loansMut_eq ctx.childTys A₀ hnd_allIn₀ hlen_in0, hinVals₀]
    exact List.map_congr_left fun p hp => lookupSlotDataVal_zip_map hnd_allIn₀ (by
      simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, List.mem_append]
      exact .inl (.inl (.inl (List.mem_map.mpr ⟨(p.1, eraseTyData p.2), by
        rw [loansMutData_eq_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩))))
  irevert Hmut0; rw [hvs0_eq, ← hlm_0_eq]; iintro Hmut0
  iexists ns₀; isplitl [Hmut0]; · iexact Hmut0
  iintro Hres0
  ihave Hres_app0_in := Hres_back0 $$ Hres0
  iapply Hres_app0 $$ Hres_app0_in

private theorem optQpLe_add_sub_self_local (a b : Option ShrFrac) :
    optQpLe a (optQpAdd (optQpSub a b) b) := by
  rw [optQpLe_iff_nfrac, optToNFrac_add, optToNFrac_sub]
  intro p
  simp only [NFrac.add_fn, NFrac.sub_fn, Qnn.add_val, Qnn.sub]
  split <;> grind

/-! ## Section 4: `childOut` + `extraIn` Feeding Between `A₁` and `A₀` -/

private theorem absChildOutInputs_append (ctx : NestedResCtx GF) :
    ∀ {ws₀ ws₁ : List AbsId} {v₀ v₁ : List DataVal},
      v₀.length = (ws₀.flatMap (fun cid => (ctx.childTys cid).mapIdx fun i t => (LLBCSharp.SlotKey.childOut cid i, t))).length →
      absChildOutInputs ctx (ws₀ ++ ws₁) (v₀ ++ v₁) ⊣⊢
        absChildOutInputs ctx ws₀ v₀ ∗ absChildOutInputs ctx ws₁ v₁
  | [], _, v₀, _, h => by
    have hnil : v₀ = [] := List.eq_nil_iff_length_eq_zero.mpr (by simpa using h)
    subst hnil; exact BI.emp_sep.symm
  | w :: ws₀, ws₁, v₀, v₁, h => by
    have hlen_flat : ((w :: ws₀).flatMap (fun cid => (ctx.childTys cid).mapIdx fun i t => (LLBCSharp.SlotKey.childOut cid i, t))).length =
        (ctx.childTys w).length + (ws₀.flatMap (fun cid => (ctx.childTys cid).mapIdx fun i t => (LLBCSharp.SlotKey.childOut cid i, t))).length := by
      simp [List.length_append, List.length_mapIdx]
    have hle : (ctx.childTys w).length ≤ v₀.length := by rw [h, hlen_flat]; exact Nat.le_add_right _ _
    have hle' : (ctx.childTys w).length ≤ (v₀ ++ v₁).length := by rw [List.length_append]; omega
    have hlen_drop : (v₀.drop (ctx.childTys w).length).length =
        (ws₀.flatMap (fun cid => (ctx.childTys cid).mapIdx fun i t => (LLBCSharp.SlotKey.childOut cid i, t))).length := by
      rw [List.length_drop, h, hlen_flat]; omega
    have ih := absChildOutInputs_append ctx (ws₀ := ws₀) (ws₁ := ws₁)
      (v₀ := v₀.drop (ctx.childTys w).length) (v₁ := v₁) hlen_drop
    dsimp only [List.cons_append, absChildOutInputs]
    simp only [hle, hle', ↓reduceIte, List.take_append_of_le_length hle, List.drop_append_of_le_length hle]
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutInputs_insert_erase (ctx : NestedResCtx GF)
    (childOutTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
    {cid_ins : AbsId} {childVals : List DataVal}
    (hlen_cv : childVals.length = (ctx.childTys cid_ins).length)
    (hlookup_ins : ∀ idx (hi : idx < (ctx.childTys cid_ins).length),
      lookupSlotDataVal childOutTable (.childOut cid_ins idx, (ctx.childTys cid_ins)[idx]) =
        childVals[idx]'(hlen_cv ▸ hi)) :
    ∀ {ws : List AbsId} {v_erase : List DataVal},
      cid_ins ∈ ws → ws.Nodup →
      v_erase = (ws.erase cid_ins).flatMap (fun cid => ((ctx.childTys cid).mapIdx fun idx dty =>
        (LLBCSharp.SlotKey.childOut cid idx, dty)).map (lookupSlotDataVal childOutTable)) →
      ctx.remAbs cid_ins childVals ∗ absChildOutInputs ctx (ws.erase cid_ins) v_erase ⊢
        absChildOutInputs ctx ws
          (ws.flatMap fun cid => ((ctx.childTys cid).mapIdx fun idx dty =>
            (LLBCSharp.SlotKey.childOut cid idx, dty)).map (lookupSlotDataVal childOutTable))
  | [], _, hmem, _, _ => nomatch hmem
  | w :: ws, v_erase, hmem, hnd, hv_er => by
    obtain ⟨hw_not, hnd_ws⟩ := List.nodup_cons.mp hnd
    by_cases hweq : w = cid_ins
    · subst hweq
      have her : (w :: ws).erase w = ws := List.erase_cons_head w ws
      rw [her] at hv_er ⊢
      have hhd_eq : (((ctx.childTys w).mapIdx fun idx dty =>
            (LLBCSharp.SlotKey.childOut w idx, dty)).map (lookupSlotDataVal childOutTable)) = childVals := by
        apply List.ext_getElem
        · simp [hlen_cv]
        · intro idx hi1 hi2
          simp only [List.getElem_map, List.getElem_mapIdx]
          exact hlookup_ins idx (by simpa using hi1)
      rw [List.flatMap_cons, hhd_eq, ← hv_er]
      dsimp only [absChildOutInputs]
      have hle : (ctx.childTys w).length ≤ (childVals ++ v_erase).length := by
        rw [List.length_append, hlen_cv]; exact Nat.le_add_right _ _
      simp only [hle, ↓reduceIte, List.take_left' hlen_cv, List.drop_left' hlen_cv]
      exact .rfl
    · have hmem_ws : cid_ins ∈ ws := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hweq
        · exact h
      have her : (w :: ws).erase cid_ins = w :: ws.erase cid_ins :=
        List.erase_cons_tail (by simpa [beq_iff_eq] using hweq)
      rw [her] at hv_er ⊢
      let v_w := ((ctx.childTys w).mapIdx fun idx dty =>
        (LLBCSharp.SlotKey.childOut w idx, dty)).map (lookupSlotDataVal childOutTable)
      let v_tl_er := (ws.erase cid_ins).flatMap fun cid =>
        ((ctx.childTys cid).mapIdx fun idx dty => (LLBCSharp.SlotKey.childOut cid idx, dty)).map (lookupSlotDataVal childOutTable)
      have hlen_vw : v_w.length = (ctx.childTys w).length := by simp [v_w]
      have hv_split : v_erase = v_w ++ v_tl_er := by rw [hv_er, List.flatMap_cons]
      have hle_er' : (ctx.childTys w).length ≤ (v_w ++ v_tl_er).length := by
        rw [List.length_append, hlen_vw]; exact Nat.le_add_right _ _
      have hle_ws' : (ctx.childTys w).length ≤ (v_w ++
          ws.flatMap fun cid => ((ctx.childTys cid).mapIdx fun idx dty =>
            (LLBCSharp.SlotKey.childOut cid idx, dty)).map (lookupSlotDataVal childOutTable)).length := by
        rw [List.length_append, hlen_vw]; exact Nat.le_add_right _ _
      have hv_w_eq : List.map (lookupSlotDataVal childOutTable)
          ((ctx.childTys w).mapIdx fun idx dty => (LLBCSharp.SlotKey.childOut w idx, dty)) = v_w := rfl
      rw [List.flatMap_cons, hv_w_eq, hv_split]
      rw [absChildOutInputs, absChildOutInputs]
      simp only [hle_er', hle_ws', ↓reduceIte,
        List.take_left' hlen_vw, List.drop_left' hlen_vw]
      iintro ⟨Hrem_c, ⟨Hrem_w, Htl_er⟩⟩
      isplitl [Hrem_w]; · iexact Hrem_w
      · iapply (absChildOutInputs_insert_erase ctx childOutTable hlen_cv hlookup_ins hmem_ws hnd_ws rfl)
        iframe Hrem_c Htl_er

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem extraInsEval_perm {ctx : NestedResCtx GF}
    {xs ys : List (AbsId × (List DataVal → IProp GF))}
    (hp : xs.Perm ys) (tbl : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) :
    extraInsEval ctx xs tbl ⊢ extraInsEval ctx ys tbl := by
  induction hp with
  | nil => exact .rfl
  | cons _ _ ih => exact BI.sep_mono .rfl ih
  | swap _ _ _ => exact BI.sep_left_comm.mp
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem list_perm_partition_bool {α : Type _} (p : α → Bool) :
    ∀ xs : List α, xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => .nil
  | x :: xs => by
    have ih := list_perm_partition_bool p xs
    cases h : p x with
    | true =>
      simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact ih.cons x
    | false =>
      simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact (ih.cons x).trans List.perm_middle.symm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem extraInsEval_childOut_eq_extraOutsEval
    {ctx : NestedResCtx GF} {a_child : AbsId} {childVals : List DataVal}
    (hlen : childVals.length = (ctx.childTys a_child).length)
    (tbl : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
    (hlook : extractChildVals ctx.childTys a_child tbl = childVals) :
    ∀ {xs : List (AbsId × (List DataVal → IProp GF))},
      (∀ p ∈ xs, p.1 = a_child) →
      extraInsEval ctx xs tbl = extraOutsEval xs childVals
  | [], _ => rfl
  | p :: xs, h => by
    have hp := h p List.mem_cons_self
    change iprop(p.2 (extractChildVals ctx.childTys p.1 tbl) ∗ extraInsEval ctx xs tbl) =
      iprop(p.2 childVals ∗ extraOutsEval xs childVals)
    rw [hp, hlook, extraInsEval_childOut_eq_extraOutsEval hlen tbl hlook fun q hq => h q (List.mem_cons_of_mem _ hq)]

private theorem allOut_drop_outSlots_eq (B : RegionAbs) {outVals : List DataVal}
    (hnd : B.allOutSlotData.Nodup) (hlen : outVals.length = B.allOutSlotData.length) :
    outVals.drop B.numOutSlots = B.pendingProjBorrowsData.map (lookupSlotDataVal (B.allOutSlotData.zip outVals)) := by
  have hall : B.allOutSlotData = B.outSlotData ++ B.pendingProjBorrowsData := rfl
  have hlen_out : B.outSlotData.length = B.numOutSlots := rfl
  have hmid := map_lookupSlotDataVal_zip_mid (l := B.allOutSlotData) (pfx := B.outSlotData)
    (mid := B.pendingProjBorrowsData) (suf := []) (vs := outVals) (by simp [hall]) hnd hlen
  have hlen_p : B.pendingProjBorrowsData.length = outVals.length - B.numOutSlots := by
    rw [hlen, hall, List.length_append, hlen_out]; omega
  rw [hlen_out] at hmid
  rw [hmid, hlen_p, List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)]

/-! ## Section 5: `OwnAbsEntryNested.mergeParentChildWaits` -/

private theorem mergeParentChild_shr_branch {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {q₀ f₀ q₁ f₁ : FracMap} {A₀ A₁ A' : RegionAbs}
    {raw₀ raw₁ : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {psh₀ psh₁ Hboth₀ Hboth₁ : IProp GF}
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false)
    (hm : LLBCSharp.MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
    (rem₁ keep₁ : FracMap)
    (hrem₁_def : rem₁ = fun ℓ => if A'.containsBorrowShrRes ℓ then none else f₁ ℓ)
    (hkeep₁_def : keep₁ = fun ℓ => if A'.containsBorrowShrRes ℓ then f₁ ℓ else none)
    (hf1_eq : f₁ = FracMap.add keep₁ rem₁)
    (h_shr₀ : Hboth₀ ⊢ (⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true⌝ -∗
      ∀ (ls_in : List LLBCSharp.Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (q₀ ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag γt L S q₀ ls_in -∗ rawShrTokBag γt raw₀ -∗ psh₀ -∗
        absProjShrInputs γt S_sym A₀.projs -∗ absPendingProjShrInputs γt ctx A₀.projs -∗
        absChildOutShrInputs ctx A₀.waitsOn ={M}=∗
          ∃ (ls_out : List LLBCSharp.Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f₀ ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L S f₀ ls_out ∗ absProjShrOutputs γt S_sym A₀.projs ∗
            absPendingProjShrOutputs γt M ctx A₀.projs))
    (h_shr₁ : Hboth₁ ⊢ (⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true⌝ -∗
      ∀ (ls_in : List LLBCSharp.Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (q₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag γt L S q₁ ls_in -∗ rawShrTokBag γt raw₁ -∗ psh₁ -∗
        absProjShrInputs γt S_sym A₁.projs -∗ absPendingProjShrInputs γt ctx A₁.projs -∗
        absChildOutShrInputs ctx A₁.waitsOn ={M}=∗
          ∃ (ls_out : List LLBCSharp.Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L S f₁ ls_out ∗ absProjShrOutputs γt S_sym A₁.projs ∗
            absPendingProjShrOutputs γt M ctx A₁.projs)) :
    let A := { A' with childOutTys := A₀.childOutTys }
    let ctx' := mergeParentChildCtx ctx A₀ A₁ A
    Hboth₀ -∗ Hboth₁ -∗
    ⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true⌝ -∗
      ∀ (ls_in : List LLBCSharp.Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) q₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag γt L S (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) q₁) ls_in -∗
        rawShrTokBag γt (raw₀ ++ raw₁) -∗ (psh₀ ∗ psh₁) -∗
        absProjShrInputs γt S_sym A.projs -∗ absPendingProjShrInputs γt ctx' A.projs -∗
        absChildOutShrInputs ctx' A.waitsOn ={M}=∗
          ∃ (ls_out : List LLBCSharp.Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (FracMap.add f₀ keep₁ ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L S (FracMap.add f₀ keep₁) ls_out ∗ absProjShrOutputs γt S_sym A.projs ∗
            absPendingProjShrOutputs γt M ctx' A.projs := by
  intro A ctx'
  have hnoP' : ∀ p ∈ A'.projs, p.isPending = Bool.false := fun p hp => by
    rcases MergeAbs.projs_mem hm hp with h | h
    · exact hnoPending₀ p h
    · exact hnoPending₁ p h
  have hnp_l0 : ∀ p ∈ A₀.projs, p.isPendingProjLoans = Bool.false := fun p hp => by
    have h := hnoPending₀ p hp; cases p <;> simp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjLoans] at h ⊢
  have hnp_l1 : ∀ p ∈ A₁.projs, p.isPendingProjLoans = Bool.false := fun p hp => by
    have h := hnoPending₁ p hp; cases p <;> simp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjLoans] at h ⊢
  have hnp_bA : ∀ p ∈ A'.projs, p.isPendingProjBorrows = Bool.false := fun p hp => by
    have h := hnoP' p hp; cases p <;> simp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjBorrows] at h ⊢
  iintro Hboth₀ Hboth₁ %hp %ls_in %⟨hnd_in, hcov_in⟩ Hshr Hraw ⟨Hpsh0, Hpsh1⟩ Hpsi _ _
  ihave Hrel₀ := h_shr₀ $$ Hboth₀
  ihave Hrel₁ := h_shr₁ $$ Hboth₁
  icases (rawShrTokBag_append raw₀ raw₁).mp $$ Hraw with ⟨Hraw0, Hraw1⟩
  icases (shrTokBag_add γt L S (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) q₁ ls_in).mp $$ Hshr with ⟨Hshr0, Hshr1⟩
  have hcov0_sub : ∀ ℓ, (optQpSub (q₀ ℓ) (rem₁ ℓ)).isSome = Bool.true → ℓ ∈ ls_in := fun ℓ hs => hcov_in ℓ (by
    rw [FracMap.add_apply]; cases h0 : optQpSub (q₀ ℓ) (rem₁ ℓ) <;> cases h1 : q₁ ℓ <;> simp [h0, optQpAdd] at hs ⊢)
  have hcov1 : ∀ ℓ, (q₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in := fun ℓ hs => hcov_in ℓ (by
    rw [FracMap.add_apply]; cases h0 : optQpSub (q₀ ℓ) (rem₁ ℓ) <;> cases h1 : q₁ ℓ <;> simp [h1, optQpAdd] at hs ⊢)
  obtain ⟨U_in0, U_out1, hps_1, hps_2, hps_3⟩ := absProjShr_merge_step_core (GF := GF) (γt := γt) (S_sym := S_sym) hm
  icases hps_1 $$ Hpsi with ⟨HUin0, Hpsi1⟩
  ihave Hpend1 : absPendingProjShrInputs (GF := GF) γt ctx A₁.projs $$ []
  · istop; exact absPendingProjShrInputs_emp_of_noPending hnp_l1
  ihave Hch1 : absChildOutShrInputs (GF := GF) ctx A₁.waitsOn $$ []
  · dsimp only [absChildOutShrInputs]; ipureintro; trivial
  imod Hrel₁ $$ %hp %ls_in %⟨hnd_in, hcov1⟩ Hshr1 Hraw1 Hpsh1 Hpsi1 Hpend1 Hch1 with
    ⟨%ls_o1, %⟨hnd_o1, hcov_o1⟩, Hsh_o1, Hpso1, _⟩
  icases hps_2 $$ [HUin0 Hpso1] with ⟨Hpsi0, HUout1⟩
  · iframe HUin0 Hpso1
  have hcov_keep : ∀ ℓ, (keep₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
    rw [hkeep₁_def] at hs; dsimp only at hs; split at hs
    · exact hcov_o1 ℓ hs
    · cases hs
  have hcov_rem1 : ∀ ℓ, (rem₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
    rw [hrem₁_def] at hs; dsimp only at hs; split at hs
    · cases hs
    · exact hcov_o1 ℓ hs
  irevert Hsh_o1; rw [hf1_eq]; iintro Hsh_o1
  icases (shrTokBag_add γt L S keep₁ rem₁ ls_o1).mp $$ Hsh_o1 with ⟨Hkeep, Hrem1⟩
  ihave Hm0 : shrTokBag (GF := GF) γt L S (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) rem₁)
      (mergeLoans ls_in ls_o1) $$ [Hshr0 Hrem1]
  · iapply (shrTokBag_merge_local hnd_in hnd_o1 hcov0_sub hcov_rem1); iframe Hshr0 Hrem1
  have hle0 : ∀ ℓ, optQpLe (q₀ ℓ) (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) rem₁ ℓ) :=
    fun ℓ => by rw [FracMap.add_apply]; exact optQpLe_add_sub_self_local _ _
  icases (shrTokBag_split_le γt L S hle0 (mergeLoans ls_in ls_o1)).1 $$ Hm0 with ⟨Hshr0_full, _⟩
  have hcov0 : ∀ ℓ, (q₀ ℓ).isSome = Bool.true → ℓ ∈ mergeLoans ls_in ls_o1 := fun ℓ hs => by
    have h := optQpLe_isSome (hle0 ℓ) hs
    rw [FracMap.add_apply] at h
    cases h1 : rem₁ ℓ with
    | none =>
      rw [h1, optQpAdd_none_right] at h
      exact mem_mergeLoans.mpr (.inl (hcov0_sub ℓ (by rw [h1]; exact h)))
    | some _ =>
      exact mem_mergeLoans.mpr (.inr (hcov_rem1 ℓ (by simp [h1])))
  ihave Hpend0 : absPendingProjShrInputs (GF := GF) γt ctx A₀.projs $$ []
  · istop; exact absPendingProjShrInputs_emp_of_noPending hnp_l0
  ihave Hch0 : absChildOutShrInputs (GF := GF) ctx A₀.waitsOn $$ []
  · dsimp only [absChildOutShrInputs]; ipureintro; trivial
  imod Hrel₀ $$ %hp %(mergeLoans ls_in ls_o1) %⟨mergeLoans_nodup hnd_in hnd_o1, hcov0⟩
    Hshr0_full Hraw0 Hpsh0 Hpsi0 Hpend0 Hch0 with
    ⟨%ls_o0, %⟨hnd_o0, hcov_o0⟩, Hsh_o0, Hpso0, _⟩
  imodintro
  iexists mergeLoans ls_o0 ls_o1
  isplitl []
  · ipureintro; refine ⟨mergeLoans_nodup hnd_o0 hnd_o1, fun ℓ hs => mem_mergeLoans.mpr ?_⟩
    rw [FracMap.add_apply] at hs
    cases h0 : f₀ ℓ <;> cases hk : keep₁ ℓ <;> simp only [optQpAdd, h0, hk, Option.isSome_some, Option.isSome_none] at hs
    · cases hs
    · exact Or.inr (hcov_keep ℓ (by simp [hk]))
    · exact Or.inl (hcov_o0 ℓ (by simp [h0]))
    · exact Or.inl (hcov_o0 ℓ (by simp [h0]))
  isplitl [Hsh_o0 Hkeep]; · iapply (shrTokBag_merge_local hnd_o0 hnd_o1 hcov_o0 hcov_keep); iframe Hsh_o0 Hkeep
  isplitl [Hpso0 HUout1]; · iapply hps_3; iframe Hpso0 HUout1
  · istop; exact BI.affine.trans (absPendingProjShrOutputs_emp_of_noPending hnp_bA)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrInputs_emp_of_noPending_proof {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps : List LLBCSharp.AbsProj},
      (∀ p ∈ ps, p.isPendingProjLoans = Bool.false) →
      (emp : IProp GF) ⊢ absPendingProjShrInputs γt ctx ps
  | [], _ => .rfl
  | .pendingProjLoans _ _ _ :: _, h => by
    have := h _ List.mem_cons_self; simp [LLBCSharp.AbsProj.isPendingProjLoans] at this
  | .projLoans _ _ _ :: ps, h | .projBorrows _ _ _ :: ps, h
  | .pendingProjBorrows _ _ _ :: ps, h | .keyPres _ _ _ :: ps, h =>
    absPendingProjShrInputs_emp_of_noPending_proof (ps := ps) (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem pendingProj_nil_of_noPending {ps : List LLBCSharp.AbsProj}
    (hnp : ∀ p ∈ ps, p.isPending = Bool.false) :
    ps.filterMap LLBCSharp.AbsProj.pendingProjLoansSlotData? = [] ∧
    ps.filterMap LLBCSharp.AbsProj.pendingProjBorrowsSlotData? = [] := by
  induction ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    have hp := hnp p List.mem_cons_self
    have ⟨ih₁, ih₂⟩ := ih fun q hq => hnp q (List.mem_cons_of_mem _ hq)
    cases p with
    | pendingProjLoans => simp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjLoans] at hp
    | pendingProjBorrows => simp [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjBorrows] at hp
    | _ => exact ⟨by simpa [LLBCSharp.AbsProj.pendingProjLoansSlotData?] using ih₁,
                 by simpa [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] using ih₂⟩

private theorem extraOutsEval_congr_snd {xs ys : List (AbsId × (List DataVal → IProp GF))}
    (h : xs.map Prod.snd = ys.map Prod.snd) (vs : List DataVal) :
    extraOutsEval xs vs = extraOutsEval ys vs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      dsimp only [extraOutsEval, List.foldr_cons]
      rw [h.1]
      exact congrArg (fun acc => iprop(y.2 vs ∗ acc)) (ih h.2)

private theorem lookupSlotDataVal_skip_childOutTable₁
    (childOutTable₁ inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
    (hch₁ : ∀ q ∈ childOutTable₁, ∃ cid idx dty, q.1 = (.childOut cid idx, dty))
    (k : LLBCSharp.SlotKey × DataTy) (hn : ∀ cid idx, k.1 ≠ .childOut cid idx) :
    lookupSlotDataVal (childOutTable₁ ++ inTable) k = lookupSlotDataVal inTable k :=
  lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => by
    obtain ⟨cid, idx, dty, hqk⟩ := hch₁ q hq
    exact absurd (hqk ▸ congrArg Prod.fst heq |>.symm) (hn cid idx)

private theorem lookupSlotDataVal_skip_prefix_to_childOut
    (cancTbl outTable₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
    (hcanc : ∀ q ∈ cancTbl, ∃ σ R dty, q.1 = (.symProj σ R, dty))
    (hout₁ : ∀ q ∈ outTable₁, (∃ ℓ dty, q.1 = (.loan ℓ, dty)) ∨
      (∃ σ R dty, q.1 = (.symProj σ R, dty)) ∨ (∃ ℓ R dty, q.1 = (.pending ℓ R, dty)))
    (cid : AbsId) (idx : Nat) (dty : DataTy)
    (rest : List ((LLBCSharp.SlotKey × DataTy) × DataVal)) :
    lookupSlotDataVal (cancTbl ++ outTable₁ ++ rest) (.childOut cid idx, dty) =
      lookupSlotDataVal rest (.childOut cid idx, dty) := by
  rw [List.append_assoc]
  rw [lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => by
    obtain ⟨σ, R, d, hqk⟩ := hcanc q hq
    have hf := congrArg Prod.fst heq; rw [hqk] at hf; cases hf]
  refine lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => ?_
  have hf := congrArg Prod.fst heq
  rcases hout₁ q hq with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at hf <;> cases hf

/-- Entry-level soundness for `mergeParentChildWaits`: merges `A₀` (waiting directly on `A₁`)
    with `A₁` under `hnoPending₀`, `hnoPending₁`, feeding `A₁`'s `ctx.remAbs A₁.absId childVals₁`
    and `A₁ → A₀` `extraOuts` directly into `A₀`'s `absChildOutInputs` and `extraIns`. -/
theorem OwnAbsEntryNested.mergeParentChildWaits {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ ρ' : SemEnv Eff} {ctx : NestedResCtx GF}
    {q₀ f₀ q₁ f₁ : FracMap} {A₀ A₁ A' : RegionAbs}
    {extraOuts₀ extraIn₀ extraOuts₁ extraIn₁ : List (AbsId × (List DataVal → IProp GF))}
    (hchild : A₁.absId ∈ A₀.waitsOn) (huniqW : A₀.waitsOn.Nodup)
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false)
    (hm : LLBCSharp.MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
    (hchildTys₀ : ctx.childTys A₀.absId = A₀.childOutTys)
    (hnoSelf₀ : A₀.absId ∉ A₀.waitsOn) (hnoSelf₁ : A₁.absId ∉ A₁.waitsOn)
    (hnotA₀_erase : A'.absId ∉ A₀.waitsOn.erase A₁.absId) (hnotA₁ : A'.absId ∉ A₁.waitsOn)
    (hdisjW : ∀ w, w ∈ A₀.waitsOn → w ≠ A₁.absId → w ∉ A₁.waitsOn)
    (hnd_w₁ : A₁.waitsOn.Nodup)
    (hnd_allIn₀ : (A₀.allInSlotData ctx.childTys).Nodup)
    (hnd_allIn₁ : (A₁.allInSlotData ctx.childTys).Nodup)
    (hnd_allInA : ({ A' with childOutTys := A₀.childOutTys }.allInSlotData
      (mergeParentChildCtx ctx A₀ A₁ { A' with childOutTys := A₀.childOutTys }).childTys).Nodup)
    (hnd_allOut₀ : A₀.allOutSlotData.Nodup)
    (hnd_allOut₁ : A₁.allOutSlotData.Nodup)
    (hnd_allOutA : A'.allOutSlotData.Nodup)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A'.containsLoanMut ℓ = Bool.false ∧ A'.containsBorrowMut ℓ = Bool.false)
    (hnoUncancProj : ∀ σ τ₀ τ₁ R₀ R₁, LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
      LLBCSharp.AbsProj.projLoans σ τ₀ R₀ ∉ A'.projs ∧ LLBCSharp.AbsProj.projBorrows σ τ₁ R₁ ∉ A'.projs)
    (hdisjBm : ∀ p ∈ regionAbsBorrowMutTys A₀, ∀ q ∈ regionAbsBorrowMutTys A₁, p.1 ≠ q.1)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (hdisjKeyPres : A₀.disjKeyPres A₁ = Bool.true)
    (huniqProjCancel : A₀.uniqProjCancel A₁ = Bool.true)
    (hexIn₀_match : (extraIn₀.filter (fun p => p.1 == A₁.absId)).map Prod.snd =
      extraOuts₁.map Prod.snd)
    (hback_rel : ∀ vb₀ vb₁ : BackClosure Eff,
      ρ.getBack A₀.absId = some vb₀ → ρ.getBack A₁.absId = some vb₁ →
      ρ'.getBack A'.absId = some (mergeParentChildBackCore A₀ A₁ { A' with childOutTys := A₀.childOutTys } ctx.childTys vb₀ vb₁)) :
    let A := { A' with childOutTys := A₀.childOutTys }
    let rem₁ : FracMap := fun ℓ => if A.containsBorrowShrRes ℓ then none else f₁ ℓ
    let keep₁ : FracMap := fun ℓ => if A.containsBorrowShrRes ℓ then f₁ ℓ else none
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q₀ f₀ A₀ extraOuts₀ extraIn₀ ∗
      OwnAbsEntryNested γt M L S S_sym ρ ctx q₁ f₁ A₁ extraOuts₁ extraIn₁ ⊢
    OwnAbsEntryNested γt M L S S_sym ρ' (mergeParentChildCtx ctx A₀ A₁ A)
      (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) q₁) (FracMap.add f₀ keep₁) A
      extraOuts₀
      (extraIn₀.filter (fun p => p.1 != A₁.absId) ++ extraIn₁) := by
  intro A rem₁ keep₁
  let A₀_e : RegionAbs := { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId }
  let ctx' := mergeParentChildCtx ctx A₀ A₁ A
  have hf1_eq : f₁ = FracMap.add keep₁ rem₁ := by
    funext ℓ; by_cases hc : A.containsBorrowShrRes ℓ = Bool.true <;>
      simp [keep₁, rem₁, hc, FracMap.add, optQpAdd] <;> cases f₁ ℓ <;> rfl
  have hnd_e : A₀_e.waitsOn.Nodup := huniqW.erase A₁.absId
  have hnoSelf_e : A₀_e.absId ∉ A₀_e.waitsOn := fun h => hnoSelf₀ (List.mem_of_mem_erase h)
  have hdisj_e : ∀ w ∈ A₀_e.waitsOn, w ∉ A₁.waitsOn := fun w hw =>
    hdisjW w (List.mem_of_mem_erase hw) (fun he => List.Nodup.not_mem_erase huniqW (he ▸ hw))
  have hm_e : LLBCSharp.MergeAbs A₀_e A₁ A' := hm
  have hwaits_eq : A.waitsOn = A₀_e.waitsOn ++ A₁.waitsOn :=
    show A'.waitsOn = A₀_e.waitsOn ++ A₁.waitsOn from
      MergeAbs.waitsOn_eq_append hm_e hnd_e hnd_w₁ hdisj_e hnoSelf_e hnoSelf₁ hnotA₀_erase hnotA₁
  have hnotA₁_inA : A₁.absId ∉ A.waitsOn := fun h => by
    rw [hwaits_eq, List.mem_append] at h
    exact h.elim (List.Nodup.not_mem_erase huniqW) hnoSelf₁
  have hnotA_inA : A.absId ∉ A.waitsOn := fun h => by
    rw [hwaits_eq, List.mem_append] at h; exact h.elim hnotA₀_erase hnotA₁
  have ⟨hp0_l, hp0_b⟩ := pendingProj_nil_of_noPending hnoPending₀
  have ⟨hp1_l, hp1_b⟩ := pendingProj_nil_of_noPending hnoPending₁
  have hpend_eq := MergeAbs.pendingProj_eq_append hm
  have hpA_l : A.pendingProjLoansData = [] := by
    change A'.pendingProjLoansData = []; rw [hpend_eq.1]; exact List.append_eq_nil_iff.mpr ⟨hp0_l, hp1_l⟩
  have hpA_b : A.pendingProjBorrowsData = [] := by
    change A'.pendingProjBorrowsData = []; rw [hpend_eq.2]; exact List.append_eq_nil_iff.mpr ⟨hp0_b, hp1_b⟩
  have hnpA_b : ∀ p ∈ A.projs, p.isPendingProjBorrows = Bool.false := fun p hp => by
    rcases MergeAbs.projs_mem hm hp with h | h
    · have := hnoPending₀ p h; cases p <;> simp_all [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjBorrows]
    · have := hnoPending₁ p h; cases p <;> simp_all [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjBorrows]
  have hnp0_l : ∀ p ∈ A₀.projs, p.isPendingProjLoans = Bool.false := fun p hp => by
    have := hnoPending₀ p hp; cases p <;> simp_all [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjLoans]
  have hnp1_l : ∀ p ∈ A₁.projs, p.isPendingProjLoans = Bool.false := fun p hp => by
    have := hnoPending₁ p hp; cases p <;> simp_all [LLBCSharp.AbsProj.isPending, LLBCSharp.AbsProj.isPendingProjLoans]
  have hnd_out₀ : A₀.outSlotData.Nodup := (List.nodup_append.mp hnd_allOut₀).1
  have hnd_out₁ : A₁.outSlotData.Nodup := (List.nodup_append.mp hnd_allOut₁).1
  have hnd_proj₀ : A₀.projLoansData.Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_allIn₀).1).1).2.1
  dsimp only [OwnAbsEntryNested]
  iintro ⟨⟨#Hag₀, %vb₀, %raw₀, %tbl₀, %psh₀, %pmh₀, %res₀, ⟨%hb₀, %hq₀, %hdisj₀, %hin₀⟩,
      Hraw₀, Hpsh₀, Hpmh₀, Hres₀, Hinter₀⟩,
    ⟨#Hag₁, %vb₁, %raw₁, %tbl₁, %psh₁, %pmh₁, %res₁, ⟨%hb₁, %hq₁, %hdisj₁, %hin₁⟩,
      Hraw₁, Hpsh₁, Hpmh₁, Hres₁, Hinter₁⟩⟩
  isplitl []
  · have htr_sub : ∀ ℓ_s p ℓ, NestedShrTriple A.vals ℓ_s p ℓ →
        NestedShrTriple A₀.vals ℓ_s p ℓ ∨ NestedShrTriple A₁.vals ℓ_s p ℓ := fun ℓ_s p ℓ h => by
      obtain ⟨v, hv, hrest⟩ := h
      rcases LLBCSharp.MergeAbs.vals_subset hm hv with h0 | h1
      · exact .inl ⟨v, h0, hrest⟩
      · exact .inr ⟨v, h1, hrest⟩
    iapply (TriplesAddrAgree.union htr_sub)
    isplitl []
    · iexact Hag₀
    · iexact Hag₁
  iexists mergeParentChildBackCore A₀ A₁ A ctx.childTys vb₀ vb₁, raw₀ ++ raw₁, [], BI.sep psh₀ psh₁, BI.sep pmh₀ pmh₁, BI.sep res₀ res₁
  isplitl []
  · ipureintro; refine ⟨hback_rel vb₀ vb₁ hb₀ hb₁, fun ℓ hs => ?_, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
    · rw [FracMap.add_apply] at hs
      have hq0_sub : (optQpSub (q₀ ℓ) (rem₁ ℓ)).isSome = Bool.true → (q₀ ℓ).isSome = Bool.true := fun h => by
        cases hq0 : q₀ ℓ <;> simp [hq0] at h ⊢
      cases hsub : optQpSub (q₀ ℓ) (rem₁ ℓ) <;> cases hq1 : q₁ ℓ <;>
        simp only [optQpAdd, hsub, hq1, Option.isSome_some, Option.isSome_none] at hs
      · cases hs
      · exact MergeAbs.containsLoanShr_of_left_or_right hm (Or.inr (hq₁ ℓ (by simp [hq1])))
      · exact MergeAbs.containsLoanShr_of_left_or_right hm (Or.inl (hq₀ ℓ (hq0_sub (by simp [hsub]))))
      · exact MergeAbs.containsLoanShr_of_left_or_right hm (Or.inl (hq₀ ℓ (hq0_sub (by simp [hsub]))))
    · intro p hp
      rw [hwaits_eq, List.mem_append]
      rcases List.mem_append.mp hp with hp0 | hp1
      · have hpf := List.mem_filter.mp hp0
        have hne1 : p.1 ≠ A₁.absId := by simpa [bne_iff_ne] using hpf.2
        exact .inl (List.mem_erase_of_ne hne1 |>.mpr (hin₀ p hpf.1))
      · exact .inr (hin₁ p hp1)
  isplitl [Hraw₀ Hraw₁]; · iapply (rawShrTokBag_append raw₀ raw₁).mpr; iframe Hraw₀ Hraw₁
  isplitl [Hpsh₀ Hpsh₁]; · iframe Hpsh₀ Hpsh₁
  isplitl [Hpmh₀ Hpmh₁]; · iframe Hpmh₀ Hpmh₁
  isplitl [Hres₀ Hres₁]; · iframe Hres₀ Hres₁
  dsimp only [InterpAbsNested]
  icases Hinter₀ with ⟨%hfout₀, Hboth₀⟩
  icases Hinter₁ with ⟨%hfout₁, Hboth₁⟩
  isplitl []
  · ipureintro; intro ℓ
    rw [FracMap.add_apply]; cases hf0 : f₀ ℓ with
    | some q =>
      have hc0 : A₀_e.containsBorrowShrRes ℓ = Bool.true := by
        change A₀.containsBorrowShrRes ℓ = Bool.true; rw [← hfout₀]; simp [hf0]
      have hcA' := MergeAbs.containsBorrowShrRes_left hm_e hc0
      have hcA : A.containsBorrowShrRes ℓ = Bool.true := hcA'
      cases keep₁ ℓ <;> simp [optQpAdd, hcA]
    | none =>
      have hnc0 : A₀_e.containsBorrowShrRes ℓ = Bool.false := by
        change A₀.containsBorrowShrRes ℓ = Bool.false
        cases hc : A₀.containsBorrowShrRes ℓ <;> simp [← hfout₀, hf0] at hc ⊢
      dsimp only [keep₁]; split
      · next hcA =>
        cases hcb : f₁ ℓ with
        | some q => simp [optQpAdd, hcA]
        | none =>
          have hnc1 : A₁.containsBorrowShrRes ℓ = Bool.false := by rw [← hfout₁]; simp [hcb]
          exfalso; rcases MergeAbs.containsBorrowShrRes_imp hm_e hcA with h0 | h1
          · rw [hnc0] at h0; cases h0
          · rw [hnc1] at h1; cases h1
      · next hncA => simp [optQpAdd, hncA]
  isplit
  · iapply (mergeParentChild_shr_branch (raw₀ := raw₀) (raw₁ := raw₁) (psh₀ := psh₀) (psh₁ := psh₁)
      hnoPending₀ hnoPending₁ hm rem₁ keep₁ rfl rfl hf1_eq BI.and_elim_l BI.and_elim_l) $$ Hboth₀ Hboth₁
  · icases BI.and_elim_r $$ Hboth₀ with Hfun₀
    icases BI.and_elim_r $$ Hboth₁ with Hfun₁
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_in, %hnd_ls, %hcov_ls⟩
      Hwp Hmut Hpmut _Hpend Hch ⟨Hpm0, Hpm1⟩ ⟨Hres0, Hres1⟩ HexIn Hshr Hraw ⟨Hpsh0, Hpsh1⟩ Hpsi
    let inTable := (A.allInSlotData ctx'.childTys).zip allIns
    let inVals₁ := (A₁.allInSlotData ctx.childTys).map (lookupSlotDataVal inTable)
    have hlen_in1 : inVals₁.length = (A₁.allInSlotData ctx.childTys).length := List.length_map ..
    have hct'_A : (fun id => if id == A.absId then A₀.childOutTys else ctx.childTys id) = ctx'.childTys := by
      funext id; dsimp only [ctx', mergeParentChildCtx]; rw [hchildTys₀]
    have hwp_unfold : mergeParentChildBackCore A₀ A₁ A ctx.childTys vb₀ vb₁ allIns =
        ITree.ITree.bind (vb₁ inVals₁) (fun allOuts₁ =>
          let outVals₁ := allOuts₁.take A₁.allOutSlotData.length
          let childVals₁ := allOuts₁.drop A₁.allOutSlotData.length
          let outTable₁ := A₁.allOutSlotData.zip outVals₁
          let outTable₁_nonPend := A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length)
          let childOutSlots₁ := (ctx.childTys A₁.absId).mapIdx fun idx dty => (.childOut A₁.absId idx, dty)
          let childOutTable₁ := childOutSlots₁.zip childVals₁
          ITree.ITree.bind (vb₀ ((A₀.allInSlotData ctx.childTys).map
            (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ childOutTable₁ ++ inTable)))) (fun allOuts₀ =>
          let outVals₀ := allOuts₀.take A₀.allOutSlotData.length
          let childVals₀ := allOuts₀.drop A₀.allOutSlotData.length
          let outTable₀ := A₀.allOutSlotData.zip outVals₀
          let mergedOutVals := A.allOutSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))
          ITree.ITree.ret (mergedOutVals ++ childVals₀))) := by
      dsimp only [mergeParentChildBackCore, inVals₁, inTable]; rw [hct'_A]; rfl
    irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWith]; rw [hwp_unfold, LeanDev.ITree.Iris.wpWith_bind_eq]; iintro Hwp
    icases (extraInsEval_append ctx' (extraIn₀.filter fun p => p.1 != A₁.absId) extraIn₁ ([] ++ inTable)).mp $$ HexIn with
      ⟨HexIn0_ext, HexIn1⟩
    icases (rawShrTokBag_append raw₀ raw₁).mp $$ Hraw with ⟨Hraw0, Hraw1⟩
    icases (shrTokBag_add γt L S (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) q₁ ls_in).mp $$ Hshr with ⟨Hshr0, Hshr1⟩
    have hcov0_sub : ∀ ℓ, (optQpSub (q₀ ℓ) (rem₁ ℓ)).isSome = Bool.true → ℓ ∈ ls_in := fun ℓ hs => hcov_ls ℓ (by
      rw [FracMap.add_apply]; cases h0 : optQpSub (q₀ ℓ) (rem₁ ℓ) <;> cases h1 : q₁ ℓ <;>
        simp [optQpAdd, h0] at hs ⊢)
    have hcov1 : ∀ ℓ, (q₁ ℓ).isSome = Bool.true → ℓ ∈ ls_in := fun ℓ hs => hcov_ls ℓ (by
      rw [FracMap.add_apply]; cases h0 : optQpSub (q₀ ℓ) (rem₁ ℓ) <;> cases h1 : q₁ ℓ <;>
        simp [optQpAdd, h1] at hs ⊢)
    obtain ⟨bm₁_rem, lm₀_rem, canc_mut, hp_bm1, hp_lm0, hp_bmA, hp_lmA⟩ := MergeAbs.slot_decomp hm
    have hlm_A_eq : allIns.take A.numLoansMut =
        (regionAbsLoanMutTys A).map (fun p => lookupSlotDataVal inTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) :=
      allIn_take_loansMut_eq ctx'.childTys A hnd_allInA hlen_in
    have hlm_1_eq : inVals₁.take A₁.numLoansMut =
        (regionAbsLoanMutTys A₁).map (fun p => lookupSlotDataVal inTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
      rw [allIn_take_loansMut_eq ctx.childTys A₁ hnd_allIn₁ hlen_in1]
      refine List.map_congr_left fun p hp => ?_
      have hmem1 : (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2) ∈ A₁.allInSlotData ctx.childTys := by
        simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, List.mem_append]
        exact .inl (.inl (.inl (List.mem_map.mpr ⟨(p.1, eraseTyData p.2), by
          rw [loansMutData_eq_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)))
      exact lookupSlotDataVal_zip_map hnd_allIn₁ hmem1
    have hp_lmA' : (regionAbsLoanMutTys A).Perm (lm₀_rem ++ regionAbsLoanMutTys A₁) := hp_lmA
    irevert Hmut; rw [hlm_A_eq]; iintro Hmut
    icases (absMutLoanInputsNested_perm (ctx := ctx) hp_lmA' (by simp)) $$ Hmut with
      ⟨%hvs_lm, %ns_lm, %⟨hlen_lm, hp_zip_lm⟩, Hmut_perm, Hres_lm_back⟩
    have hvs_lm_eq : hvs_lm = (lm₀_rem ++ regionAbsLoanMutTys A₁).map
        (fun p => lookupSlotDataVal inTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) :=
      list_map_of_zip_perm hlen_lm hp_zip_lm
    irevert Hmut_perm; rw [hvs_lm_eq, List.map_append]; iintro Hmut_perm
    icases (absMutLoanInputsNested_append_elim (ctx := ctx) (by simp)) $$ Hmut_perm with
      ⟨%ns_lm0, %ns_lm1, Hmut_lm0, Hmut_lm1, Hres_lm_app⟩
    irevert Hmut_lm1; rw [← hlm_1_eq]; iintro Hmut_lm1
    have hpl_1_eq : (inVals₁.drop A₁.numLoansMut).take A₁.projLoansData.length =
        A₁.projLoansData.map (lookupSlotDataVal inTable) := by
      rw [allIn_drop_loansMut_take_projLoans ctx.childTys A₁ hnd_allIn₁ hlen_in1]
      refine List.map_congr_left fun k hk => lookupSlotDataVal_zip_map hnd_allIn₁ (by
        simp [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, hk])
    have hch_A_eq : allIns.drop (A.numInSlots + A.pendingProjLoansData.length) =
        ((A₀_e.childOutSlotData ctx.childTys).map (lookupSlotDataVal inTable)) ++
          ((A₁.childOutSlotData ctx.childTys).map (lookupSlotDataVal inTable)) := by
      rw [allIn_drop_childOut ctx'.childTys A hnd_allInA hlen_in]
      have hch_s : A.childOutSlotData ctx'.childTys =
          A₀_e.childOutSlotData ctx.childTys ++ A₁.childOutSlotData ctx.childTys := by
        simp only [LLBCSharp.RegionAbs.childOutSlotData, hwaits_eq, List.flatMap, List.map_append, List.flatten_append]
        congr 1
        · congr 1; exact List.map_congr_left fun cid hcid => by
            have hneA : cid ≠ A.absId := fun h => hnotA₀_erase (h ▸ hcid)
            dsimp only [ctx', mergeParentChildCtx]; simp [hneA]
        · congr 1; exact List.map_congr_left fun cid hcid => by
            have hneA : cid ≠ A.absId := fun h => hnotA₁ (h ▸ hcid)
            dsimp only [ctx', mergeParentChildCtx]; simp [hneA]
      rw [hch_s, List.map_append]
    have hch_1_eq : inVals₁.drop (A₁.numInSlots + A₁.pendingProjLoansData.length) =
        (A₁.childOutSlotData ctx.childTys).map (lookupSlotDataVal inTable) := by
      rw [allIn_drop_childOut ctx.childTys A₁ hnd_allIn₁ hlen_in1]
      refine List.map_congr_left fun k hk => lookupSlotDataVal_zip_map hnd_allIn₁ (by
        simp [LLBCSharp.RegionAbs.allInSlotData, hk])
    have hch_len_e : ((A₀_e.childOutSlotData ctx.childTys).map (lookupSlotDataVal inTable)).length =
        (A₀_e.waitsOn.flatMap fun cid => (ctx'.childTys cid).mapIdx fun i t => (LLBCSharp.SlotKey.childOut cid i, t)).length := by
      rw [List.length_map]
      have h0 : A₀_e.childOutSlotData ctx.childTys =
          A₀_e.waitsOn.flatMap fun cid => (ctx'.childTys cid).mapIdx fun i t => (LLBCSharp.SlotKey.childOut cid i, t) := by
        simp only [LLBCSharp.RegionAbs.childOutSlotData, List.flatMap]
        congr 1; exact List.map_congr_left fun cid hcid => by
          have hneA : cid ≠ A.absId := fun h => hnotA₀_erase (h ▸ hcid)
          dsimp only [ctx', mergeParentChildCtx]; simp [hneA]
      rw [h0]
    irevert Hch; rw [hch_A_eq, hwaits_eq]; iintro Hch
    icases (absChildOutInputs_append ctx' (ws₀ := A₀_e.waitsOn) (ws₁ := A₁.waitsOn) hch_len_e).mp $$ Hch with
      ⟨Hch_erase_c, Hch1_c⟩
    ihave Hch_erase : absChildOutInputs ctx A₀_e.waitsOn ((A₀_e.childOutSlotData ctx.childTys).map (lookupSlotDataVal inTable)) $$ [Hch_erase_c]
    · iapply (absChildOutInputs_congr_ctx fun cid hcid => by
        have hneA : cid ≠ A.absId := fun h => hnotA₀_erase (h ▸ hcid)
        refine ⟨by dsimp only [ctx', mergeParentChildCtx]; simp [hneA], fun outs => by
          dsimp only [ctx', mergeParentChildCtx]; simp [hneA]⟩) $$ Hch_erase_c
    ihave Hch1 : absChildOutInputs ctx A₁.waitsOn (inVals₁.drop (A₁.numInSlots + A₁.pendingProjLoansData.length)) $$ [Hch1_c]
    · rw [hch_1_eq]
      iapply (absChildOutInputs_congr_ctx fun cid hcid => by
        have hneA : cid ≠ A.absId := fun h => hnotA₁ (h ▸ hcid)
        refine ⟨by dsimp only [ctx', mergeParentChildCtx]; simp [hneA], fun outs => by
          dsimp only [ctx', mergeParentChildCtx]; simp [hneA]⟩) $$ Hch1_c
    have hnil1 : (inVals₁.drop A₁.numInSlots |>.take A₁.pendingProjLoansData.length) = [] := by
      simp [show A₁.pendingProjLoansData = [] from hp1_l]
    have hpend1_eq : absPendingProjInputs (GF := GF) γt ctx A₁.projs
        (inVals₁.drop A₁.numInSlots |>.take A₁.pendingProjLoansData.length) =
        absPendingProjInputs γt ctx A₁.projs [] := by rw [hnil1]
    ihave Hpend1 : absPendingProjInputs (GF := GF) γt ctx A₁.projs [] $$ []
    · istop; exact BI.affine.trans (absPendingProjInputs_emp_of_noPending hnp1_l)
    irevert Hpend1; rw [← hpend1_eq]; iintro Hpend1
    obtain ⟨U_ps0, U_ps1, hps1, hps2, hps3⟩ := absProjShr_merge_step_core (GF := GF) (γt := γt) (S_sym := S_sym) hm
    icases hps1 $$ Hpsi with ⟨HUps0, Hpsi1⟩
    obtain ⟨U_pm0, hpm1, hpm_cont1⟩ := absProjMut_merge_step_core (GF := GF) (γt := γt) (S_sym := S_sym)
      (allIns_A := allIns) (childTys' := ctx'.childTys)
      hm hnoUncancProj hdisjProjBorrows huniqProjCancel hnd_proj₀ hnd_allInA hnd_out₀ hnd_out₁ hlen_in
    have hpmut_A_eq : absProjMutInputs (GF := GF) γt S_sym A.projs
        (List.take A.projLoansData.length (List.drop A.numLoansMut allIns)) =
        absProjMutInputs γt S_sym A'.projs
          (List.take A'.projLoansData.length (List.drop A'.numLoansMut allIns)) := rfl
    have hA_inTable_eq : (A'.allInSlotData ctx'.childTys).zip allIns = inTable := rfl
    irevert Hpmut; rw [hpmut_A_eq]; iintro Hpmut
    rw [hA_inTable_eq] at hpm1 hpm_cont1
    icases hpm1 $$ Hpmut with ⟨HUpm0, Hpmut1⟩
    irevert Hpmut1; rw [← hpl_1_eq]; iintro Hpmut1
    have hexIn1_eq : extraInsEval (GF := GF) ctx' extraIn₁ ([] ++ inTable) =
        extraInsEval ctx extraIn₁ (tbl₁ ++ (A₁.allInSlotData ctx.childTys).zip inVals₁) := by
      rw [extraInsEval_congr_ctx (c₀ := ctx') (c₁ := ctx) (fun p hp => by
        have hneA : p.1 ≠ A.absId := fun h => hnotA₁ (h ▸ hin₁ p hp)
        simp [ctx', mergeParentChildCtx, hneA])]
      refine extraInsEval_congr_table ctx fun p hp => ?_
      have hp_w := hin₁ p hp
      dsimp only [extractChildVals]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hi_lt : i < (ctx.childTys p.1).length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_mapIdx, List.nil_append]
        have hmem_slot : (LLBCSharp.SlotKey.childOut p.1 i, (ctx.childTys p.1)[i]) ∈
            A₁.allInSlotData ctx.childTys := by
          simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData,
            List.mem_append, List.mem_flatMap, List.mem_mapIdx]
          exact .inr ⟨p.1, hp_w, i, hi_lt, rfl⟩
        rw [lookupSlotDataVal_not_childOut_mem_applied (fun e he j => hdisj₁ e he p.1 hp_w j)]
        exact (lookupSlotDataVal_zip_map hnd_allIn₁ hmem_slot).symm
    irevert HexIn1; rw [hexIn1_eq]; iintro HexIn1
    imod Hfun₁ $$ %inVals₁ %ns_lm1 %Φ_panic %(fun allOuts₁ => ITree.Iris.wpMWith M Φ_panic
        (let outVals₁ := allOuts₁.take A₁.allOutSlotData.length
         let childVals₁ := allOuts₁.drop A₁.allOutSlotData.length
         let outTable₁ := A₁.allOutSlotData.zip outVals₁
         let outTable₁_nonPend := A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length)
         let childOutSlots₁ := (ctx.childTys A₁.absId).mapIdx fun idx dty => (LLBCSharp.SlotKey.childOut A₁.absId idx, dty)
         let childOutTable₁ := childOutSlots₁.zip childVals₁
         ITree.ITree.bind (vb₀ ((A₀.allInSlotData ctx.childTys).map
           (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ childOutTable₁ ++ inTable)))) fun allOuts₀ =>
         let outVals₀ := allOuts₀.take A₀.allOutSlotData.length
         let childVals₀ := allOuts₀.drop A₀.allOutSlotData.length
         let outTable₀ := A₀.allOutSlotData.zip outVals₀
         ITree.ITree.ret ((A.allOutSlotData.map (lookupSlotDataVal (outTable₀ ++ outTable₁))) ++ childVals₀)) Ψ)
      %ls_in %⟨hlen_in1, hnd_ls, hcov1⟩ Hwp Hmut_lm1 Hpmut1 Hpend1 Hch1 Hpm1 Hres1 HexIn1 Hshr1 Hraw1 Hpsh1 Hpsi1 with
      ⟨%allOuts₁, %ls_o1, %⟨hlen_o1, hnd_o1, hcov_o1⟩, Hwp₁, Hbm1, Hpout1, _Hpend_o1, HresLoan1, Hrem1, Hshr_o1, Hpso1, Hextra1⟩
    have hcov_keep : ∀ ℓ, (keep₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
      by_cases hc : A.containsBorrowShrRes ℓ = Bool.true <;> simp [keep₁, hc] at hs
      exact hcov_o1 ℓ hs
    have hcov_rem1 : ∀ ℓ, (rem₁ ℓ).isSome = Bool.true → ℓ ∈ ls_o1 := fun ℓ hs => by
      by_cases hc : A.containsBorrowShrRes ℓ = Bool.true <;> simp [rem₁, hc] at hs
      exact hcov_o1 ℓ hs
    irevert Hshr_o1; rw [hf1_eq]; iintro Hshr_o1
    icases (shrTokBag_add γt L S keep₁ rem₁ ls_o1).mp $$ Hshr_o1 with ⟨Hkeep, Hrem1_tok⟩
    ihave Hm0 : shrTokBag (GF := GF) γt L S (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) rem₁)
        (mergeLoans ls_in ls_o1) $$ [Hshr0 Hrem1_tok]
    · iapply (shrTokBag_merge_local hnd_ls hnd_o1 hcov0_sub hcov_rem1); iframe Hshr0 Hrem1_tok
    have hle0 : ∀ ℓ, optQpLe (q₀ ℓ) (FracMap.add (fun ℓ => optQpSub (q₀ ℓ) (rem₁ ℓ)) rem₁ ℓ) :=
      fun ℓ => by rw [FracMap.add_apply]; exact optQpLe_add_sub_self_local _ _
    icases (shrTokBag_split_le γt L S hle0 (mergeLoans ls_in ls_o1)).1 $$ Hm0 with ⟨Hshr0_full, _⟩
    have hcov0 : ∀ ℓ, (q₀ ℓ).isSome = Bool.true → ℓ ∈ mergeLoans ls_in ls_o1 := fun ℓ hs => by
      have h := optQpLe_isSome (hle0 ℓ) hs
      rw [FracMap.add_apply] at h
      cases h1 : rem₁ ℓ with
      | none =>
        rw [h1, optQpAdd_none_right] at h
        exact mem_mergeLoans.mpr (.inl (hcov0_sub ℓ (by rw [h1]; exact h)))
      | some _ =>
        exact mem_mergeLoans.mpr (.inr (hcov_rem1 ℓ (by simp [h1])))
    let outVals₁ := allOuts₁.take A₁.allOutSlotData.length
    let childVals₁ := allOuts₁.drop A₁.allOutSlotData.length
    let outTable₁ := A₁.allOutSlotData.zip outVals₁
    let outTable₁_nonPend := A₁.outSlotData.zip (outVals₁.take A₁.outSlotData.length)
    let childOutSlots₁ := (ctx.childTys A₁.absId).mapIdx fun idx dty => (LLBCSharp.SlotKey.childOut A₁.absId idx, dty)
    let childOutTable₁ := childOutSlots₁.zip childVals₁
    let fullTbl := cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁_nonPend ++ childOutTable₁ ++ inTable
    let inVals₀ := (A₀.allInSlotData ctx.childTys).map (lookupSlotDataVal fullTbl)
    have hlen_out1 : outVals₁.length = A₁.allOutSlotData.length := by
      rw [List.length_take, hlen_o1]; exact Nat.min_eq_left (Nat.le_add_right _ _)
    have hlen_ch1 : childVals₁.length = (ctx.childTys A₁.absId).length := by
      rw [List.length_drop, hlen_o1]; omega
    have hout1_np_eq : outTable₁_nonPend = outTable₁ := by
      have hlen_np : A₁.outSlotData = A₁.allOutSlotData := by
        dsimp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.pendingProjBorrowsData]
        rw [hp1_b, List.append_nil]
      have htk : outVals₁.take A₁.outSlotData.length = outVals₁ :=
        List.take_of_length_le (by rw [hlen_out1, ← hlen_np]; exact Nat.le_refl _)
      dsimp only [outTable₁_nonPend, outTable₁]; rw [htk, hlen_np]
    have hlen_in0 : inVals₀.length = (A₀.allInSlotData ctx.childTys).length := List.length_map ..
    have hno_canc_in_out1 : ∀ (k : LLBCSharp.SlotKey × DataTy),
        k ∈ (cancelProjOutTable A₀ A₁ outTable₁).map Prod.fst →
        ∃ σ R, k.1 = LLBCSharp.SlotKey.symProj σ R := fun k hk => by
      obtain ⟨⟨k', v⟩, hp, rfl⟩ := List.mem_map.mp hk
      dsimp only [cancelProjOutTable] at hp
      obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp hp
      cases q with
      | projLoans σ τ₀ R₀ =>
        dsimp only at hq
        cases hg : giveBackDataTy? R₀ τ₀ <;> simp only [hg] at hq
        · cases hq
        · split at hq
          · cases hq; exact ⟨σ, R₀, rfl⟩
          · cases hq
      | _ => cases hq
    have hch1_keys : ∀ q ∈ childOutTable₁, ∃ cid idx dty, q.1 = (.childOut cid idx, dty) ∧ cid = A₁.absId := fun q hq => by
      have hm1 := (List.of_mem_zip hq).1
      obtain ⟨idx, _, hidx⟩ := List.mem_mapIdx.mp hm1
      exact ⟨A₁.absId, idx, _, hidx.symm, rfl⟩
    have hout1_keys : ∀ q ∈ outTable₁, (∃ ℓ dty, q.1 = (.loan ℓ, dty)) ∨
        (∃ σ R dty, q.1 = (.symProj σ R, dty)) ∨ (∃ ℓ R dty, q.1 = (.pending ℓ R, dty)) := fun q hq => by
      have hm1 := outTable_mem_fst_cases A₁ q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
      rcases hm1 with ⟨ℓ, d, h⟩ | ⟨σ, _, R, d, _, h, _⟩ | ⟨ℓ, R, d, h⟩
      · exact .inl ⟨ℓ, d, h⟩
      · exact .inr (.inl ⟨σ, R, d, h⟩)
      · exact .inr (.inr ⟨ℓ, R, d, h⟩)
    have hfull_eq_sym : ∀ {σ R d},
        lookupSlotDataVal fullTbl (.symProj σ R, d) =
          lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable) (.symProj σ R, d) := by
      intro σ R d
      dsimp only [fullTbl]; rw [hout1_np_eq]
      rw [List.append_assoc (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁) childOutTable₁ inTable]
      dsimp only [lookupSlotDataVal]
      rw [List.findSome?_append, List.findSome?_append,
        List.findSome?_append (xs := childOutTable₁) (ys := inTable),
        List.findSome?_append, List.findSome?_append]
      have hskip : childOutTable₁.findSome? (fun p => if (p.1 == (.symProj σ R, d)) = true then some p.2 else none) = none := by
        rw [List.findSome?_eq_none_iff]
        intro q hq
        obtain ⟨_, _, _, hqk, _⟩ := hch1_keys q hq
        have hne : q.1 ≠ (.symProj σ R, d) := fun he => by rw [hqk] at he; cases he
        simp [hne]
      rw [hskip, Option.none_or]
    obtain ⟨U_pm1, hpm2, hpm_cont0⟩ := hpm_cont1 outVals₁ hlen_out1
    have hpout1_eq : (allOuts₁.take A₁.allOutSlotData.length).take A₁.numOutSlots = outVals₁.take A₁.numOutSlots := rfl
    irevert Hpout1; rw [hpout1_eq]; iintro Hpout1
    icases hpm2 $$ [HUpm0 Hpout1] with ⟨Hpmut0, HUpm1⟩
    · iframe HUpm0 Hpout1
    have hpl_0_eq : (inVals₀.drop A₀.numLoansMut).take A₀.projLoansData.length =
        A₀.projLoansData.map (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable)) := by
      rw [allIn_drop_loansMut_take_projLoans ctx.childTys A₀ hnd_allIn₀ hlen_in0]
      refine List.map_congr_left fun k hk => ?_
      rw [lookupSlotDataVal_zip_map hnd_allIn₀ (by
        simp [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.inSlotData, hk])]
      obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hk
      cases r with
      | projLoans σ τ R =>
        simp only [LLBCSharp.AbsProj.projLoansSlotData?] at hr
        cases hg : giveBackDataTy? R τ <;> simp [hg] at hr
        rcases hr with ⟨rfl, rfl⟩
        exact hfull_eq_sym
      | _ => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hr
    have hpmut0_A0_eq :
        (A₀.projLoansData.map (lookupSlotDataVal (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ inTable))) =
        (A₀_e.projLoansData.map (lookupSlotDataVal (cancelProjOutTable A₀_e A₁ outTable₁ ++ outTable₁ ++ inTable))) := rfl
    irevert Hpmut0; rw [← hpmut0_A0_eq, ← hpl_0_eq]; iintro Hpmut0
    icases hps2 $$ [HUps0 Hpso1] with ⟨Hpsi0, HUps1⟩
    · iframe HUps0 Hpso1
    have hbm1_eq : (allOuts₁.take A₁.allOutSlotData.length).take A₁.numBorrowsMut =
        (regionAbsBorrowMutTys A₁).map (fun p => lookupSlotDataVal outTable₁ (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) :=
      allOut_take_borrowsMut_eq A₁ hnd_out₁ hlen_out1
    irevert Hbm1; rw [hbm1_eq, absMutBorrowOutputsWithKPNested_eq_listZipSep (by simp)]; iintro Hbm1
    ihave Hbm1' := (listZipSep_map_perm (mutBorrowAtom γt L S_sym ctx A₁.projs)
      (fun p => lookupSlotDataVal outTable₁ (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) hp_bm1) $$ Hbm1
    irevert Hbm1'; rw [List.map_append]; iintro Hbm1'
    icases (listZipSep_append (mutBorrowAtom γt L S_sym ctx A₁.projs) (by simp)).mp $$ Hbm1' with
      ⟨Hbm1_rem, Hcanc⟩
    have hcanc_eq : canc_mut.map (fun p => lookupSlotDataVal outTable₁ (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) =
        canc_mut.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
      refine List.map_congr_left fun p hp => ?_
      have hp1 := hp_bm1.symm.subset (List.mem_append_right _ hp)
      have hp_out : (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2) ∈ A₁.outSlotData := by
        simp only [LLBCSharp.RegionAbs.outSlotData, List.mem_append]
        exact .inl (List.mem_map.mpr ⟨(p.1, eraseTyData p.2), by
          rw [borrowsMutData_eq_map]; exact List.mem_map.mpr ⟨p, hp1, rfl⟩, rfl⟩)
      have hmem_np : (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2) ∈ outTable₁.map Prod.fst := by
        rw [List.map_fst_zip (Nat.le_of_eq hlen_out1.symm)]
        dsimp only [LLBCSharp.RegionAbs.allOutSlotData]
        exact List.mem_append_left _ hp_out
      symm
      dsimp only [fullTbl]; rw [hout1_np_eq]
      rw [show cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ childOutTable₁ ++ inTable =
        cancelProjOutTable A₀ A₁ outTable₁ ++ (outTable₁ ++ (childOutTable₁ ++ inTable)) by
        simp [List.append_assoc]]
      rw [lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => by
        obtain ⟨σ, R, hs⟩ := hno_canc_in_out1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
        rw [congrArg Prod.fst heq] at hs; cases hs]
      exact lookupSlotDataVal_append_of_mem_fst _ _ hmem_np
    irevert Hcanc; rw [hcanc_eq]; iintro Hcanc
    have hkp_none : ∀ p ∈ canc_mut, absProjKeyPresFor? p.1 A₁.projs = none := fun p hp =>
      (mergeAbs_keyPres_helpers_local hm hdisjKeyPres).1 p.1
        (regionAbsLoanMutTys_containsLoanMut (hp_lm0.symm.subset (List.mem_append_right _ hp)))
    icases (mutBorrow_canc_to_loanInputs (by simp) hkp_none) $$ Hcanc with ⟨%ns_canc, Hmut_canc⟩
    have hlm0_eq : lm₀_rem.map (fun p => lookupSlotDataVal inTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) =
        lm₀_rem.map (fun p => lookupSlotDataVal fullTbl (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
      refine List.map_congr_left fun p hp => Eq.symm ?_
      have hp_A : A.containsLoanMut p.1 = Bool.true :=
        regionAbsLoanMutTys_containsLoanMut (hp_lmA.symm.subset (List.mem_append_left _ hp))
      have hp_0 : A₀.containsLoanMut p.1 = Bool.true :=
        regionAbsLoanMutTys_containsLoanMut (hp_lm0.symm.subset (List.mem_append_left _ hp))
      have hnb1 : A₁.containsBorrowMut p.1 = Bool.false := by
        cases hc : A₁.containsBorrowMut p.1
        · rfl
        · have hp_A' : A'.containsLoanMut p.1 = Bool.true := hp_A
          have hf := (hnoUncanc p.1 hp_0 hc).1; rw [hp_A'] at hf; cases hf
      dsimp only [fullTbl]; rw [hout1_np_eq]
      rw [show cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁ ++ childOutTable₁ ++ inTable =
          cancelProjOutTable A₀ A₁ outTable₁ ++ (outTable₁ ++ (childOutTable₁ ++ inTable)) by
          simp [List.append_assoc],
        lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => by
          obtain ⟨σ, R, hs⟩ := hno_canc_in_out1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
          rw [congrArg Prod.fst heq] at hs; cases hs]
      rw [lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => by
        have hq_mem : q.1 ∈ A₁.outSlotData := by
          have h := (List.map_fst_zip (Nat.le_of_eq hlen_out1.symm)) ▸ List.mem_map.mpr ⟨q, hq, rfl⟩
          dsimp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.pendingProjBorrowsData] at h
          rw [hp1_b, List.append_nil] at h; exact h
        dsimp only [LLBCSharp.RegionAbs.outSlotData] at hq_mem
        rcases List.mem_append.mp hq_mem with hbm | hpb
        · obtain ⟨⟨ℓ'', τ''⟩, hm_b, h1⟩ := List.mem_map.mp hbm
          rw [← h1] at heq; injection heq with h1' _; injection h1' with hl
          rw [borrowsMutData_eq_map, List.mem_map] at hm_b
          obtain ⟨r, hr, hre⟩ := hm_b; cases hre
          have hbm1 : A₁.containsBorrowMut r.1 = Bool.true := regionAbsBorrowMutTys_containsBorrowMut hr
          rw [← hl] at hnb1; rw [hbm1] at hnb1; cases hnb1
        · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hpb
          cases r with
          | projBorrows _ τ R =>
            dsimp only [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr
            cases hg : giveBackDataTy? R τ with
            | none => simp [hg] at hr
            | some dty =>
              simp [hg] at hr
              have hf := congrArg Prod.fst heq
              rw [← hr] at hf; cases hf
          | _ => dsimp only [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr; cases hr]
      exact lookupSlotDataVal_skip_childOutTable₁ childOutTable₁ inTable
        (fun q hq => by obtain ⟨cid, idx, dty, hqk, _⟩ := hch1_keys q hq; exact ⟨cid, idx, dty, hqk⟩)
        _ (fun cid idx h => by cases h)
    irevert Hmut_lm0; rw [hlm0_eq]; iintro Hmut_lm0
    have hp_lm0' : (regionAbsLoanMutTys A₀).Perm (lm₀_rem ++ canc_mut) := hp_lm0
    icases (mergeParent_mutLoanInputs_left (ctx := ctx) hp_lm0' hnd_allIn₀ hlen_in0 rfl) $$
        [Hmut_lm0 Hmut_canc] with ⟨%ns₀, Hmut0, Hres_left_back⟩
    · iframe Hmut_lm0 Hmut_canc
    have hnil0 : (inVals₀.drop A₀.numInSlots |>.take A₀.pendingProjLoansData.length) = [] := by
      simp [show A₀.pendingProjLoansData = [] from hp0_l]
    have hpend0_eq : absPendingProjInputs (GF := GF) γt ctx A₀.projs
        (inVals₀.drop A₀.numInSlots |>.take A₀.pendingProjLoansData.length) =
        absPendingProjInputs γt ctx A₀.projs [] := by rw [hnil0]
    ihave Hpend0 : absPendingProjInputs (GF := GF) γt ctx A₀.projs [] $$ []
    · istop; exact BI.affine.trans (absPendingProjInputs_emp_of_noPending hnp0_l)
    irevert Hpend0; rw [← hpend0_eq]; iintro Hpend0
    have hch1_nodup : (childOutTable₁.map Prod.fst).Nodup := by
      rw [List.map_fst_zip (by simp [childOutSlots₁, hlen_ch1])]
      simpa [childOutSlots₁] using
        nodup_childOutSlotData ctx.childTys (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    have hlook_ch1 : ∀ idx (hi : idx < (ctx.childTys A₁.absId).length),
        lookupSlotDataVal fullTbl (.childOut A₁.absId idx, (ctx.childTys A₁.absId)[idx]) =
          childVals₁[idx]'(hlen_ch1 ▸ hi) := fun idx hi => by
      dsimp only [fullTbl]; rw [hout1_np_eq]
      rw [List.append_assoc (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁) childOutTable₁ inTable]
      rw [lookupSlotDataVal_skip_prefix_to_childOut _ _
        (fun q hq => by
          obtain ⟨σ, R, hs⟩ := hno_canc_in_out1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
          exact ⟨σ, R, q.1.2, Prod.ext hs rfl⟩)
        hout1_keys]
      have hmem_z : ((LLBCSharp.SlotKey.childOut A₁.absId idx, (ctx.childTys A₁.absId)[idx]),
          childVals₁[idx]'(hlen_ch1 ▸ hi)) ∈ childOutTable₁ := by
        have hz := List.getElem_mem (l := childOutTable₁) (n := idx)
          (by simp [childOutTable₁, childOutSlots₁, hlen_ch1, hi])
        simpa [childOutTable₁, childOutSlots₁] using hz
      rw [lookupSlotDataVal_append_of_mem_fst _ _ (List.mem_map.mpr ⟨_, hmem_z, rfl⟩)]
      exact lookupSlotDataVal_of_mem_nodup hch1_nodup hmem_z
    have hlook_other : ∀ cid idx dty, cid ≠ A₁.absId →
        lookupSlotDataVal fullTbl (.childOut cid idx, dty) =
          lookupSlotDataVal inTable (.childOut cid idx, dty) := fun cid idx dty hne_cid => by
      dsimp only [fullTbl]; rw [hout1_np_eq]
      rw [List.append_assoc (cancelProjOutTable A₀ A₁ outTable₁ ++ outTable₁) childOutTable₁ inTable]
      rw [lookupSlotDataVal_skip_prefix_to_childOut _ _
        (fun q hq => by
          obtain ⟨σ, R, hs⟩ := hno_canc_in_out1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
          exact ⟨σ, R, q.1.2, Prod.ext hs rfl⟩)
        hout1_keys]
      exact lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => by
        obtain ⟨cid', _, _, hqk, hcid'⟩ := hch1_keys q hq
        have hf := congrArg Prod.fst heq
        rw [hqk] at hf; injection hf with hc; exact hne_cid (hc.symm.trans hcid')
    have hch0_drop : inVals₀.drop (A₀.numInSlots + A₀.pendingProjLoansData.length) =
        A₀.waitsOn.flatMap fun cid =>
          ((ctx.childTys cid).mapIdx fun idx dty => (LLBCSharp.SlotKey.childOut cid idx, dty)).map
            (lookupSlotDataVal fullTbl) := by
      rw [allIn_drop_childOut ctx.childTys A₀ hnd_allIn₀ hlen_in0]
      simp only [inVals₀]
      rw [List.map_congr_left fun k hk => lookupSlotDataVal_zip_map hnd_allIn₀ (by
        simp [LLBCSharp.RegionAbs.allInSlotData, hk])]
      simp [LLBCSharp.RegionAbs.childOutSlotData, List.map_flatMap]
    have hv_er_eq : (A₀_e.childOutSlotData ctx.childTys).map (lookupSlotDataVal inTable) =
        (A₀.waitsOn.erase A₁.absId).flatMap fun cid =>
          ((ctx.childTys cid).mapIdx fun idx dty => (LLBCSharp.SlotKey.childOut cid idx, dty)).map
            (lookupSlotDataVal fullTbl) := by
      dsimp only [A₀_e, LLBCSharp.RegionAbs.childOutSlotData]
      rw [List.map_flatMap]
      simp only [List.flatMap]
      congr 1
      refine List.map_congr_left fun cid hcid => ?_
      have hne_cid : cid ≠ A₁.absId := fun he => List.Nodup.not_mem_erase huniqW (he ▸ hcid)
      refine List.map_congr_left fun k hk => ?_
      obtain ⟨idx, _, rfl⟩ := List.mem_mapIdx.mp hk
      exact (hlook_other cid idx _ hne_cid).symm
    ihave Hch0 : absChildOutInputs ctx A₀.waitsOn (inVals₀.drop (A₀.numInSlots + A₀.pendingProjLoansData.length)) $$ [Hrem1 Hch_erase]
    · rw [hch0_drop]
      iapply (absChildOutInputs_insert_erase ctx fullTbl hlen_ch1 hlook_ch1 hchild huniqW hv_er_eq)
      iframe Hrem1 Hch_erase
    have hexIn0_ext_eq : extraInsEval (GF := GF) ctx' (extraIn₀.filter fun p => p.1 != A₁.absId) ([] ++ inTable) =
        extraInsEval ctx (extraIn₀.filter fun p => p.1 != A₁.absId)
          (tbl₀ ++ (A₀.allInSlotData ctx.childTys).zip inVals₀) := by
      have hfil_mem : ∀ p ∈ extraIn₀.filter (fun p => p.1 != A₁.absId),
          p.1 ∈ A₀.waitsOn ∧ p.1 ≠ A₁.absId ∧ p.1 ≠ A.absId := fun p hp => by
        have hpf := List.mem_filter.mp hp
        have hne1 : p.1 ≠ A₁.absId := by simpa [bne_iff_ne] using hpf.2
        have hpw := hin₀ p hpf.1
        have hneA : p.1 ≠ A.absId := fun h => hnotA₀_erase (h ▸ (List.mem_erase_of_ne hne1).mpr hpw)
        exact ⟨hpw, hne1, hneA⟩
      rw [extraInsEval_congr_ctx (c₀ := ctx') (c₁ := ctx) (fun p hp => by
        simp [ctx', mergeParentChildCtx, (hfil_mem p hp).2.2])]
      refine extraInsEval_congr_table ctx fun p hp => ?_
      obtain ⟨hpw, hne1, _⟩ := hfil_mem p hp
      dsimp only [extractChildVals]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hi_lt : i < (ctx.childTys p.1).length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_mapIdx, List.nil_append]
        have hmem_slot : (LLBCSharp.SlotKey.childOut p.1 i, (ctx.childTys p.1)[i]) ∈
            A₀.allInSlotData ctx.childTys := by
          simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData,
            List.mem_append, List.mem_flatMap, List.mem_mapIdx]
          exact .inr ⟨p.1, hpw, i, hi_lt, rfl⟩
        rw [lookupSlotDataVal_not_childOut_mem_applied (fun e he j => hdisj₀ e he p.1 hpw j),
          lookupSlotDataVal_zip_map hnd_allIn₀ hmem_slot,
          hlook_other p.1 i _ hne1]
    have hexIn0_ch1 : extraOutsEval extraOuts₁ childVals₁ =
        extraInsEval ctx (extraIn₀.filter fun p => p.1 == A₁.absId)
          (tbl₀ ++ (A₀.allInSlotData ctx.childTys).zip inVals₀) := by
      have hex_ch1_tbl : extractChildVals ctx.childTys A₁.absId (tbl₀ ++ (A₀.allInSlotData ctx.childTys).zip inVals₀) = childVals₁ := by
        dsimp only [extractChildVals]
        apply List.ext_getElem
        · simp [hlen_ch1]
        · intro i hi1 hi2
          have hi_lt : i < (ctx.childTys A₁.absId).length := by simpa using hi1
          simp only [List.getElem_map, List.getElem_mapIdx]
          have hmem_slot : (LLBCSharp.SlotKey.childOut A₁.absId i, (ctx.childTys A₁.absId)[i]) ∈
              A₀.allInSlotData ctx.childTys := by
            simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData,
              List.mem_append, List.mem_flatMap, List.mem_mapIdx]
            exact .inr ⟨A₁.absId, hchild, i, hi_lt, rfl⟩
          rw [lookupSlotDataVal_not_childOut_mem_applied (fun e he j => hdisj₀ e he A₁.absId hchild j),
            lookupSlotDataVal_zip_map hnd_allIn₀ hmem_slot,
            hlook_ch1 i hi_lt]
      rw [extraInsEval_childOut_eq_extraOutsEval hlen_ch1 _ hex_ch1_tbl
        (fun p hp => by simpa [beq_iff_eq] using (List.mem_filter.mp hp).2)]
      exact extraOutsEval_congr_snd hexIn₀_match.symm childVals₁
    irevert HexIn0_ext Hextra1; rw [hexIn0_ext_eq, hexIn0_ch1]; iintro HexIn0_ext Hextra1
    ihave HexIn0 : extraInsEval (GF := GF) ctx extraIn₀ (tbl₀ ++ (A₀.allInSlotData ctx.childTys).zip inVals₀) $$ [Hextra1 HexIn0_ext]
    · have hp_part := (list_perm_partition_bool (fun p : AbsId × (List DataVal → IProp GF) => p.1 == A₁.absId) extraIn₀).symm
      iapply (extraInsEval_perm hp_part _)
      iapply (extraInsEval_append ctx _ _ _).mpr
      isplitl [Hextra1]; · iexact Hextra1
      · have hf_eq : (extraIn₀.filter fun p => !(p.1 == A₁.absId)) =
            extraIn₀.filter fun p => p.1 != A₁.absId := rfl
        rw [hf_eq]; iexact HexIn0_ext
    irevert Hwp₁; dsimp only [LeanDev.ITree.Iris.wpMWith]; rw [LeanDev.ITree.Iris.wpWith_bind_eq]; iintro Hwp₁
    imod Hfun₀ $$ %inVals₀ %ns₀ %Φ_panic %(fun allOuts₀ => ITree.Iris.wpMWith M Φ_panic
        (let outTable := A₀.allOutSlotData.zip (allOuts₀.take A₀.allOutSlotData.length) ++ outTable₁
         ITree.ITree.ret ((A.allOutSlotData.map (lookupSlotDataVal outTable)) ++
           allOuts₀.drop A₀.allOutSlotData.length)) Ψ)
      %(mergeLoans ls_in ls_o1) %⟨hlen_in0, mergeLoans_nodup hnd_ls hnd_o1, hcov0⟩
        Hwp₁ Hmut0 Hpmut0 Hpend0 Hch0 Hpm0 Hres0 HexIn0 Hshr0_full Hraw0 Hpsh0 Hpsi0 with
      ⟨%allOuts₀, %ls_o0, %⟨hlen_o0, hnd_o0, hcov_o0⟩, Hwp₀, Hbm0, Hpout0, _Hpend_o0, HresLoan0, Hrem0, Hshr_o0, Hpso0, Hextra0⟩
    let outVals₀ := allOuts₀.take A₀.allOutSlotData.length
    let childVals₀ := allOuts₀.drop A₀.allOutSlotData.length
    let outTable₀ := A₀.allOutSlotData.zip outVals₀
    let outTable := outTable₀ ++ outTable₁
    let allOuts_A := (A.allOutSlotData.map (lookupSlotDataVal outTable)) ++ childVals₀
    have hlen_out0 : outVals₀.length = A₀.allOutSlotData.length := by
      rw [List.length_take, hlen_o0]; exact Nat.min_eq_left (Nat.le_add_right _ _)
    have hlen_ch0 : childVals₀.length = (ctx.childTys A₀.absId).length := by
      rw [List.length_drop, hlen_o0]; omega
    have hlen_allA : allOuts_A.length = A.allOutSlotData.length + (ctx'.childTys A.absId).length := by
      simp [allOuts_A, ctx', mergeParentChildCtx, List.length_append, List.length_map, hlen_ch0]
    have htake_allA : allOuts_A.take A.allOutSlotData.length = A.allOutSlotData.map (lookupSlotDataVal outTable) := by
      rw [List.take_left' (by simp [List.length_map])]
    have hdrop_allA : allOuts_A.drop A.allOutSlotData.length = childVals₀ := by
      rw [List.drop_left' (by simp [List.length_map])]
    irevert Hwp₀; dsimp only [LeanDev.ITree.Iris.wpMWith]; rw [LeanDev.ITree.Iris.wpWith_ret]; iintro Hwp₀
    imod Hwp₀ with HΨ
    imodintro
    iexists allOuts_A, mergeLoans ls_o0 ls_o1
    isplitl []
    · ipureintro; refine ⟨hlen_allA, mergeLoans_nodup hnd_o0 hnd_o1, fun ℓ hs => mem_mergeLoans.mpr ?_⟩
      rw [FracMap.add_apply] at hs
      cases h0 : f₀ ℓ <;> cases hk : keep₁ ℓ <;> simp only [optQpAdd, h0, hk, Option.isSome_some, Option.isSome_none] at hs
      · cases hs
      · exact Or.inr (hcov_keep ℓ (by simp [hk]))
      · exact Or.inl (hcov_o0 ℓ (by simp [h0]))
      · exact Or.inl (hcov_o0 ℓ (by simp [h0]))
    iframe HΨ
    isplitl [Hbm0 Hbm1_rem]
    · have hbm0_eq : (allOuts₀.take A₀.allOutSlotData.length).take A₀.numBorrowsMut =
          (regionAbsBorrowMutTys A₀).map (fun p => lookupSlotDataVal outTable₀ (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) :=
        allOut_take_borrowsMut_eq A₀ hnd_out₀ hlen_out0
      irevert Hbm0; rw [hbm0_eq, absMutBorrowOutputsWithKPNested_eq_listZipSep (by simp)]; iintro Hbm0
      have hcon₀ : (regionAbsBorrowMutTys A₀).map (fun p => lookupSlotDataVal outTable₀ (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) =
          (regionAbsBorrowMutTys A₀).map (fun p => lookupSlotDataVal outTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
        refine List.map_congr_left fun p hp => Eq.symm (lookupSlotDataVal_append_of_mem_fst _ _ ?_)
        rw [List.map_fst_zip (by simp [hlen_out0])]
        simp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData, List.mem_append]
        exact .inl (.inl (List.mem_map.mpr ⟨(p.1, eraseTyData p.2), by
          rw [borrowsMutData_eq_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩))
      have hcon₁ : bm₁_rem.map (fun p => lookupSlotDataVal outTable₁ (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) =
          bm₁_rem.map (fun p => lookupSlotDataVal outTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
        refine List.map_congr_left fun p hp => Eq.symm (lookupSlotDataVal_append_of_forall_ne _ _ _ fun q hq heq => ?_)
        rcases outTable_mem_fst_cases A₀ q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) with
          ⟨ℓ', d_q, hqk⟩ | ⟨_, _, _, _, _, hqk, _⟩ | ⟨_, _, _, hqk⟩
        · rw [hqk] at heq; injection heq with h1 _; injection h1 with hl
          have hq_mem : (LLBCSharp.SlotKey.loan ℓ', d_q) ∈ A₀.allOutSlotData :=
            hqk ▸ (List.of_mem_zip hq).1
          simp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData, List.mem_append] at hq_mem
          rcases hq_mem with (hbm | hpb) | hppb
          · obtain ⟨⟨ℓ'', τ''⟩, hm', h1⟩ := List.mem_map.mp hbm
            cases h1; rw [borrowsMutData_eq_map, List.mem_map] at hm'
            obtain ⟨r, hr, hre⟩ := hm'; cases hre
            exact hdisjBm r hr p (hp_bm1.symm.subset (List.mem_append_left _ hp)) hl
          · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hpb
            cases r with | projBorrows _ _ _ => simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr | _ => simp [LLBCSharp.AbsProj.projBorrowsSlotData?] at hr
          · obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hppb
            cases r with | pendingProjBorrows _ _ _ => simp [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at hr | _ => simp [LLBCSharp.AbsProj.pendingProjBorrowsSlotData?] at hr
        · rw [hqk] at heq; cases heq
        · rw [hqk] at heq; cases heq
      irevert Hbm0 Hbm1_rem; rw [hcon₀, hcon₁]; iintro Hbm0 Hbm1_rem
      have hbmA_eq : (allOuts_A.take A.allOutSlotData.length).take A.numBorrowsMut =
          (regionAbsBorrowMutTys A).map (fun p => lookupSlotDataVal outTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) := by
        rw [htake_allA, allOut_take_borrowsMut_eq A (List.nodup_append.mp hnd_allOutA).1 (List.length_map ..)]
        refine List.map_congr_left fun p hp => lookupSlotDataVal_zip_map hnd_allOutA (by
          simp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData, List.mem_append]
          exact .inl (.inl (List.mem_map.mpr ⟨(p.1, eraseTyData p.2), by
            rw [borrowsMutData_eq_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)))
      have hp_bmA' : (regionAbsBorrowMutTys A).Perm (regionAbsBorrowMutTys A₀ ++ bm₁_rem) := hp_bmA
      rw [hbmA_eq, absMutBorrowOutputsWithKPNested_eq_listZipSep (by simp)]
      iapply (listZipSep_map_perm (mutBorrowAtom γt L S_sym ctx' A.projs)
        (fun p => lookupSlotDataVal outTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2)) hp_bmA'.symm)
      rw [List.map_append]
      iapply (listZipSep_append (mutBorrowAtom γt L S_sym ctx' A.projs) (by simp)).mpr
      isplitl [Hbm0]
      · rw [listZipSep_congr_elem (mutBorrowAtom γt L S_sym ctx' A.projs) (mutBorrowAtom γt L S_sym ctx A.projs)
          (fun _ _ _ => by dsimp only [mutBorrowAtom, ctx', mergeParentChildCtx])]
        have hbm0_A0 : listZipSep (mutBorrowAtom γt L S_sym ctx A₀.projs) (regionAbsBorrowMutTys A₀)
              ((regionAbsBorrowMutTys A₀).map (fun p => lookupSlotDataVal outTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2))) ⊢
            listZipSep (mutBorrowAtom γt L S_sym ctx A.projs) (regionAbsBorrowMutTys A₀)
              ((regionAbsBorrowMutTys A₀).map (fun p => lookupSlotDataVal outTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2))) :=
          mutBorrowAtom_congr_left (A₀ := A₀_e) (A := A') hm_e hdisjKeyPres
        iapply hbm0_A0; iexact Hbm0
      · rw [listZipSep_congr_elem (mutBorrowAtom γt L S_sym ctx' A.projs) (mutBorrowAtom γt L S_sym ctx A.projs)
          (fun _ _ _ => by dsimp only [mutBorrowAtom, ctx', mergeParentChildCtx])]
        have hbm1_A : listZipSep (mutBorrowAtom γt L S_sym ctx A₁.projs) bm₁_rem
              (bm₁_rem.map (fun p => lookupSlotDataVal outTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2))) ⊢
            listZipSep (mutBorrowAtom γt L S_sym ctx A.projs) bm₁_rem
              (bm₁_rem.map (fun p => lookupSlotDataVal outTable (LLBCSharp.SlotKey.loan p.1, eraseTyData p.2))) :=
          mutBorrowAtom_congr_right (A₀ := A₀_e) (A := A') hm_e hdisjKeyPres fun p hp =>
            hp_bm1.symm.subset (List.mem_append_left _ hp)
        iapply hbm1_A; iexact Hbm1_rem
    isplitl [Hpout0 HUpm1]
    · have hpout0_eq : (allOuts₀.take A₀.allOutSlotData.length).take A₀.numOutSlots = outVals₀.take A₀.numOutSlots := rfl
      have hpoutA_eq : ((allOuts_A.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut =
          A.projBorrowsData.map (lookupSlotDataVal outTable) := by
        rw [htake_allA, ← outTable_map_projBorrows (B := A) (List.nodup_append.mp hnd_allOutA).1 (List.length_map ..)]
        refine List.map_congr_left fun k hk => lookupSlotDataVal_zip_map hnd_allOutA (by
          dsimp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData]
          exact List.mem_append_left _ (List.mem_append_right _ hk))
      have hpm_f' : absProjMutOutputs (GF := GF) γt S_sym A₀.projs
            ((outVals₀.take A₀.numOutSlots).drop A₀.numBorrowsMut) ∗ U_pm1 ⊢
          absProjMutOutputs γt S_sym A.projs (A.projBorrowsData.map (lookupSlotDataVal outTable)) :=
        hpm_cont0 outVals₀ hlen_out0
      irevert Hpout0; rw [hpout0_eq]; iintro Hpout0; rw [hpoutA_eq]
      iapply hpm_f'; iframe Hpout0 HUpm1
    isplitl []
    · have hnil : (allOuts_A.take A.allOutSlotData.length).drop A.numOutSlots = [] := by
        rw [htake_allA, allOut_drop_outSlots_eq A hnd_allOutA (List.length_map ..), hpA_b]; rfl
      rw [hnil]; istop; exact BI.affine.trans (absPendingProjOutputs_emp_of_noPending hnpA_b)
    isplitl [HresLoan0 HresLoan1 Hres_lm_back Hres_lm_app Hres_left_back]
    · iapply (absNestedLoanResiduals_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ => by
        simp [ctx', mergeParentChildCtx])
      ihave ⟨Hres_lm0, _⟩ := Hres_left_back $$ HresLoan0
      ihave Hres_lm_step := Hres_lm_app $$ Hres_lm0
      ihave Hres_lm_in := Hres_lm_step $$ HresLoan1
      iapply Hres_lm_back; iexact Hres_lm_in
    isplitl [Hrem0]
    · rw [hdrop_allA]
      simp only [mergeParentChildCtx, beq_self_eq_true, ↓reduceIte]
      iexact Hrem0
    isplitl [Hshr_o0 Hkeep]; · iapply (shrTokBag_merge_local hnd_o0 hnd_o1 hcov_o0 hcov_keep); iframe Hshr_o0 Hkeep
    isplitl [Hpso0 HUps1]; · iapply hps3; iframe Hpso0 HUps1
    · rw [hdrop_allA]; iexact Hextra0

/-! ## Section 6: `OwnAbsListNested.remapParentWaitingBacksCore` -/

-- `nodup_childOutSlotData` is imported from `StateRelSoundNested`.

private theorem nodup_rewriteWaitsOn_parent (a_new a₀ : AbsId) :
    ∀ {ws : List AbsId}, ws.Nodup → (∀ w ∈ ws, w ≠ a₀ → w ≠ a_new) →
      (ws.map fun w => if w == a₀ then a_new else w).Nodup
  | [], _, _ => List.nodup_nil
  | w :: ws, hnd, hnot => by
    obtain ⟨hw, hnd'⟩ := List.nodup_cons.mp hnd
    have ih := nodup_rewriteWaitsOn_parent a_new a₀ hnd' fun u hu => hnot u (List.mem_cons_of_mem _ hu)
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp hm
    by_cases hw0 : w = a₀ <;> by_cases hu0 : u = a₀
    · exact hw (hw0.trans hu0.symm ▸ hu)
    · simp only [hw0, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hu0, Bool.false_eq_true] at heq
      exact hnot u (List.mem_cons_of_mem _ hu) hu0 heq
    · simp only [hu0, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hw0, Bool.false_eq_true] at heq
      exact hnot w List.mem_cons_self hw0 heq.symm
    · simp only [beq_false_of_ne hw0, beq_false_of_ne hu0, Bool.false_eq_true, ↓reduceIte] at heq
      exact hw (heq ▸ hu)

private theorem inSlotData_not_childOut_local (C : RegionAbs)
    {p : LLBCSharp.SlotKey × DataTy} (hp : p ∈ C.inSlotData ++ C.pendingProjLoansData) :
    ∀ cid idx, p.1 ≠ .childOut cid idx := by
  intro cid idx
  dsimp only [LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.loansMutData,
    LLBCSharp.RegionAbs.projLoansData, LLBCSharp.RegionAbs.pendingProjLoansData] at hp
  simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hp
  rcases hp with (⟨⟨ℓ, τ⟩, _, rfl⟩ | ⟨q, _, hq⟩) | ⟨q, _, hq⟩
  · simp
  · cases q with
    | projLoans σ τ R => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hq; rcases hq with ⟨_, _, rfl⟩; simp
    | _ => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hq
  · cases q with
    | pendingProjLoans ℓ τ R => simp [LLBCSharp.AbsProj.pendingProjLoansSlotData?] at hq; rcases hq with ⟨_, _, rfl⟩; simp
    | _ => simp [LLBCSharp.AbsProj.pendingProjLoansSlotData?] at hq

private theorem pendingProjLoansData_not_inSlotData_local (C : RegionAbs)
    {p : LLBCSharp.SlotKey × DataTy} (hp : p ∈ C.pendingProjLoansData) : p ∉ C.inSlotData := by
  intro hin
  dsimp only [LLBCSharp.RegionAbs.pendingProjLoansData] at hp
  obtain ⟨r, _, hr⟩ := List.mem_filterMap.mp hp
  cases r with
  | pendingProjLoans ℓ τ R =>
    simp [LLBCSharp.AbsProj.pendingProjLoansSlotData?] at hr
    rcases hr with ⟨_, _, rfl⟩
    dsimp only [LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.loansMutData, LLBCSharp.RegionAbs.projLoansData] at hin
    simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hin
    rcases hin with ⟨⟨_, _⟩, _, h⟩ | ⟨q, _, hq⟩
    · cases h
    · cases q with
      | projLoans _ τ' R' =>
        simp [LLBCSharp.AbsProj.projLoansSlotData?] at hq
      | _ => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hq
  | _ => simp [LLBCSharp.AbsProj.pendingProjLoansSlotData?] at hr

private theorem childOutSlotData_not_pre_local (childTys : AbsId → List DataTy) (C : RegionAbs)
    {p : LLBCSharp.SlotKey × DataTy} (hp : p ∈ C.childOutSlotData childTys) :
    p ∉ C.inSlotData ++ C.pendingProjLoansData := by
  intro hpre
  obtain ⟨cid, _, idx, _, rfl⟩ := by
    simp only [LLBCSharp.RegionAbs.childOutSlotData, List.mem_flatMap, List.mem_mapIdx] at hp; exact hp
  exact inSlotData_not_childOut_local C hpre cid idx rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutInputs_rewriteParentWaits {ctx : NestedResCtx GF}
    {A₀ A₁ A : RegionAbs} {table : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    (hnd : (table.map Prod.fst).Nodup) :
    ∀ {ws : List AbsId} {remCh : List DataVal},
      (∀ w ∈ ws, w ≠ A₀.absId → w ≠ A.absId) →
      (∀ cid dty idx dv, ((LLBCSharp.SlotKey.childOut cid idx, dty), dv) ∈
        ((ws.map fun w => if w == A₀.absId then A.absId else w).flatMap fun cid =>
          ((mergeParentChildCtx ctx A₀ A₁ A).childTys cid).mapIdx fun i t => (LLBCSharp.SlotKey.childOut cid i, t)).zip remCh →
        ((LLBCSharp.SlotKey.childOut cid idx, dty), dv) ∈ table) →
      absChildOutInputs (mergeParentChildCtx ctx A₀ A₁ A)
          (ws.map fun w => if w == A₀.absId then A.absId else w) remCh ⊢
        absChildOutInputs ctx ws
          ((ws.flatMap fun cid => (ctx.childTys cid).mapIdx fun idx dty => (LLBCSharp.SlotKey.childOut cid idx, dty)).map
            fun p => lookupSlotDataVal table (remapParentSlotKey A.absId A₀.absId p.1, p.2))
  | [], [], _, _ => .rfl
  | [], _ :: _, _, _ => by simp only [absChildOutInputs, List.flatMap_nil, List.map_nil]; exact BI.false_elim
  | w :: ws, remCh, hno, hsub => by
    let ctx' := mergeParentChildCtx ctx A₀ A₁ A
    let w' := if w == A₀.absId then A.absId else w
    by_cases hle : (ctx'.childTys w').length ≤ remCh.length
    · have hw_ct : ctx'.childTys w' = ctx.childTys w := by
        by_cases hw0 : w = A₀.absId
        · simp [w', hw0, ctx', mergeParentChildCtx]
        · have hneA : w ≠ A.absId := hno w List.mem_cons_self hw0
          simp [w', hw0, hneA, ctx', mergeParentChildCtx]
      have hw_rem : ∀ outs, ctx'.remAbs w' outs = ctx.remAbs w outs := fun outs => by
        by_cases hw0 : w = A₀.absId
        · simp [w', hw0, ctx', mergeParentChildCtx]
        · have hneA : w ≠ A.absId := hno w List.mem_cons_self hw0
          simp [w', hw0, hneA, ctx', mergeParentChildCtx]
      have hlen_hd : (remCh.take (ctx'.childTys w').length).length = (ctx'.childTys w').length :=
        List.length_take_of_le hle
      have hzip_split :
          (((w' :: ws.map fun u => if u == A₀.absId then A.absId else u).flatMap fun cid =>
              (ctx'.childTys cid).mapIdx fun i t => (LLBCSharp.SlotKey.childOut cid i, t)).zip remCh) =
            ((ctx'.childTys w').mapIdx fun i t => (LLBCSharp.SlotKey.childOut w' i, t)).zip
              (remCh.take (ctx'.childTys w').length) ++
            (((ws.map fun u => if u == A₀.absId then A.absId else u).flatMap fun cid =>
              (ctx'.childTys cid).mapIdx fun i t => (LLBCSharp.SlotKey.childOut cid i, t)).zip
              (remCh.drop (ctx'.childTys w').length)) := by
        rw [List.flatMap_cons]
        conv => lhs; rhs; rw [← List.take_append_drop (ctx'.childTys w').length remCh]
        exact List.zip_append (by simp [hlen_hd])
      have hsub_tl : ∀ cid dty idx dv, ((LLBCSharp.SlotKey.childOut cid idx, dty), dv) ∈
          ((ws.map fun u => if u == A₀.absId then A.absId else u).flatMap fun cid =>
            (ctx'.childTys cid).mapIdx fun i t => (LLBCSharp.SlotKey.childOut cid i, t)).zip
              (remCh.drop (ctx'.childTys w').length) →
          ((LLBCSharp.SlotKey.childOut cid idx, dty), dv) ∈ table := fun cid dty idx dv hm =>
        hsub cid dty idx dv (hzip_split ▸ List.mem_append_right _ hm)
      have hsub_hd : ∀ cid dty idx dv, ((LLBCSharp.SlotKey.childOut cid idx, dty), dv) ∈
          ((ctx'.childTys w').mapIdx fun i t => (LLBCSharp.SlotKey.childOut w' i, t)).zip
            (remCh.take (ctx'.childTys w').length) →
          ((LLBCSharp.SlotKey.childOut cid idx, dty), dv) ∈ table := fun cid dty idx dv hm =>
        hsub cid dty idx dv (hzip_split ▸ List.mem_append_left _ hm)
      have hhd_eq :
          ((ctx.childTys w).mapIdx fun idx dty => (LLBCSharp.SlotKey.childOut w idx, dty)).map
            (fun p => lookupSlotDataVal table (remapParentSlotKey A.absId A₀.absId p.1, p.2)) =
          remCh.take (ctx'.childTys w').length := by
        apply List.ext_getElem
        · rw [List.length_map, List.length_mapIdx, hlen_hd, hw_ct]
        · intro idx hi1 hi2
          have hi_w : idx < (ctx.childTys w).length := by simpa using hi1
          have hi_w' : idx < (ctx'.childTys w').length := hw_ct ▸ hi_w
          simp only [List.getElem_map, List.getElem_mapIdx]
          have hmem_z := List.getElem_mem (l := ((ctx'.childTys w').mapIdx fun j t => (LLBCSharp.SlotKey.childOut w' j, t)).zip
            (remCh.take (ctx'.childTys w').length)) (n := idx)
            (by simp [hlen_hd, hi_w'])
          rw [List.getElem_zip, List.getElem_mapIdx] at hmem_z
          have hmem_t := hsub_hd w' (ctx'.childTys w')[idx] idx _ hmem_z
          have hremap_w : remapParentSlotKey A.absId A₀.absId (.childOut w idx) = .childOut w' idx := by
            by_cases hw0 : w = A₀.absId <;> simp [remapParentSlotKey, w', hw0]
          rw [hremap_w]
          have hpair_eq : (LLBCSharp.SlotKey.childOut w' idx, (ctx.childTys w)[idx]) =
              (LLBCSharp.SlotKey.childOut w' idx, (ctx'.childTys w')[idx]) := by
            congr 1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem hi_w, ← List.getElem?_eq_getElem hi_w', hw_ct])
          rw [hpair_eq]
          exact (lookupSlotDataVal_of_mem_nodup hnd hmem_t).trans (by simp)
      have hdrop_len : (remCh.take (ctx'.childTys w').length).length = (ctx.childTys w).length := by
        rw [hlen_hd, hw_ct]
      have hle_ws : (ctx.childTys w).length ≤
          ((remCh.take (ctx'.childTys w').length) ++
            ((ws.flatMap fun cid => (ctx.childTys cid).mapIdx fun idx dty => (LLBCSharp.SlotKey.childOut cid idx, dty)).map
              (fun p => lookupSlotDataVal table (remapParentSlotKey A.absId A₀.absId p.1, p.2)))).length := by
        rw [List.length_append, hdrop_len]; exact Nat.le_add_right _ _
      change absChildOutInputs ctx' (w' :: ws.map fun u => if u == A₀.absId then A.absId else u) remCh ⊢ _
      conv => lhs; rw [absChildOutInputs]
      simp only [hle, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      ihave Htl' := absChildOutInputs_rewriteParentWaits hnd
        (fun u hu => hno u (List.mem_cons_of_mem _ hu)) hsub_tl $$ Htl
      rw [List.flatMap_cons, List.map_append, hhd_eq]
      rw [absChildOutInputs]
      simp only [hle_ws, ↓reduceIte, List.take_left' hdrop_len, List.drop_left' hdrop_len]
      isplitl [Hhd]
      · istop; rw [hw_rem]
      · iexact Htl'
    · change absChildOutInputs ctx' (w' :: ws.map fun u => if u == A₀.absId then A.absId else u) remCh ⊢ _
      conv => lhs; rw [absChildOutInputs]
      simp only [hle, ↓reduceIte]
      exact BI.false_elim

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem extraInsEval_remapParentExtraIn
    {ctx : NestedResCtx GF} {A₀ A₁ A C : RegionAbs}
    (hnotA : ∀ w ∈ C.waitsOn, w ≠ A₀.absId → w ≠ A.absId)
    {appliedTable remTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {origIns : List DataVal}
    {extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hin_w : ∀ p ∈ extraIn, p.1 ∈ C.waitsOn)
    (hdisj_tbl : ∀ e ∈ appliedTable, ∀ aid ∈ C.waitsOn, ∀ i, e.1.1 ≠ LLBCSharp.SlotKey.childOut aid i)
    (horig_eq : origIns = (C.allInSlotData ctx.childTys).map (fun (k, τ) =>
      lookupSlotDataVal remTable (remapParentSlotKey A.absId A₀.absId k, τ)))
    (hnd_orig : (C.allInSlotData ctx.childTys).Nodup) :
    extraInsEval (GF := GF) (mergeParentChildCtx ctx A₀ A₁ A)
        (extraIn.map (remapParentExtraIn A.absId A₀.absId))
        ([] ++ remTable) =
      extraInsEval ctx extraIn (appliedTable ++ (C.allInSlotData ctx.childTys).zip origIns) := by
  let ctx' := mergeParentChildCtx ctx A₀ A₁ A
  have hlk_orig : ∀ cid i t, cid ∈ C.waitsOn → (i, t) ∈ (ctx.childTys cid).mapIdx Prod.mk →
      lookupSlotDataVal (appliedTable ++ (C.allInSlotData ctx.childTys).zip origIns)
        (LLBCSharp.SlotKey.childOut cid i, t) =
      lookupSlotDataVal remTable (remapParentSlotKey A.absId A₀.absId (LLBCSharp.SlotKey.childOut cid i), t) := by
    intro cid i t hcid hit
    rw [lookupSlotDataVal_not_childOut_mem_applied (fun e he j => hdisj_tbl e he cid hcid j)]
    have hmem_slot : (LLBCSharp.SlotKey.childOut cid i, t) ∈ C.allInSlotData ctx.childTys := by
      simp only [LLBCSharp.RegionAbs.allInSlotData, LLBCSharp.RegionAbs.childOutSlotData,
        List.mem_append, List.mem_flatMap, List.mem_mapIdx]
      refine .inr ⟨cid, hcid, i, ?_, ?_⟩
      · obtain ⟨k, hk, hpair⟩ := List.mem_mapIdx.mp hit; cases hpair; exact hk
      · obtain ⟨k, hk, hpair⟩ := List.mem_mapIdx.mp hit; cases hpair; rfl
    subst horig_eq
    exact lookupSlotDataVal_zip_map hnd_orig hmem_slot
  induction extraIn with
  | nil => rfl
  | cons p ps ih =>
    have hp_w := hin_w p List.mem_cons_self
    have ih' := ih (fun q hq => hin_w q (List.mem_cons_of_mem _ hq))
    dsimp only [List.map_cons, extraInsEval, List.foldr_cons]
    change iprop(_ ∗ extraInsEval ctx' _ _) = iprop(_ ∗ extraInsEval ctx _ _)
    rw [ih']; congr 1
    dsimp only [remapParentExtraIn]
    by_cases hp0 : p.1 = A₀.absId
    · have hp_w0 : A₀.absId ∈ C.waitsOn := hp0 ▸ hp_w
      simp only [hp0, beq_self_eq_true, ↓reduceIte, extractChildVals, mergeParentChildCtx]
      refine congrArg p.2 ?_
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        have hi0 : i < (ctx.childTys A₀.absId).length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_mapIdx, List.nil_append]
        have hit : (i, (ctx.childTys A₀.absId)[i]) ∈ (ctx.childTys A₀.absId).mapIdx Prod.mk :=
          List.mem_mapIdx.mpr ⟨i, hi0, rfl⟩
        rw [hlk_orig A₀.absId i _ hp_w0 hit]; simp [remapParentSlotKey]
    · have hneA : p.1 ≠ A.absId := hnotA p.1 hp_w hp0
      simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte, extractChildVals,
        mergeParentChildCtx, beq_false_of_ne hneA, List.nil_append]
      refine congrArg p.2 ?_
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        have hi_lt : i < (ctx.childTys p.1).length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_mapIdx]
        have hit : (i, (ctx.childTys p.1)[i]) ∈ (ctx.childTys p.1).mapIdx Prod.mk :=
          List.mem_mapIdx.mpr ⟨i, hi_lt, rfl⟩
        rw [hlk_orig p.1 i _ hp_w hit]; simp [remapParentSlotKey, hp0]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrInputs_rewriteParent :
    ∀ {ctx₀ ctx₁ : NestedResCtx GF} {ws₀ ws₁ : List AbsId},
      absChildOutShrInputs ctx₀ ws₀ ⊢ absChildOutShrInputs ctx₁ ws₁
  | _, _, _, _ => .rfl

theorem OwnAbsEntryNested.remapParentMergedChildOut {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A₀ A₁ A C : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hCA : C.absId ≠ A.absId) (hnotA : ∀ w ∈ C.waitsOn, w ≠ A₀.absId → w ≠ A.absId)
    (hnd_in : C.inSlotData.Nodup) (hnd_ppl : C.pendingProjLoansData.Nodup)
    (hnd_w : C.waitsOn.Nodup) (_hnoA1 : A₁.absId ∉ C.waitsOn)
    (hresLoan_indep : ∀ ℓ v shr hv₁ hv₂, ctx.resLoan ℓ v shr hv₁ ⊢ ctx.resLoan ℓ v shr hv₂)
    (hback_rel : ∀ v_back, ρ.getBack C.absId = some v_back →
      if C.waitsOn.contains A₀.absId then
        let C_after := C.rewriteWaitsOn A.absId A₀.absId
        ρ'.getBack C.absId = some (remapMergedChildOutBackCore A.absId A₀.absId A₀.absId 0
          (C.allInSlotData ctx.childTys)
          (C_after.allInSlotData (mergeParentChildCtx ctx A₀ A₁ A).childTys) v_back)
      else ρ'.getBack C.absId = some v_back) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out C extraOuts extraIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ' (mergeParentChildCtx ctx A₀ A₁ A) q_req f_out
        (C.rewriteWaitsOn A.absId A₀.absId)
        extraOuts (extraIn.map (remapParentExtraIn A.absId A₀.absId)) := by
  let ctx' := mergeParentChildCtx ctx A₀ A₁ A
  let C_after := C.rewriteWaitsOn A.absId A₀.absId
  have hC_numIn : C_after.numInSlots = C.numInSlots := rfl
  have hC_ppl : C_after.pendingProjLoansData = C.pendingProjLoansData := rfl
  have hC_lm : C_after.numLoansMut = C.numLoansMut := rfl
  have hC_pl : C_after.projLoansData = C.projLoansData := rfl
  by_cases hwait : C.waitsOn.contains A₀.absId = true
  · dsimp only [OwnAbsEntryNested]
    iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hback, %hqreq, %hdisj_tbl, %hin_w⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
    have hback' := hback_rel v_back hback
    simp only [hwait, ↓reduceIte] at hback'
    isplitl []; · dsimp only [LLBCSharp.RegionAbs.rewriteWaitsOn]; iexact Hag
    iexists (remapMergedChildOutBackCore A.absId A₀.absId A₀.absId 0
      (C.allInSlotData ctx.childTys) (C_after.allInSlotData ctx'.childTys) v_back),
      rawHeld, [], projShrHeld, projMutHeld, resHeld
    isplitl []
    · ipureintro
      refine ⟨hback', hqreq, fun _ h => False.elim (List.not_mem_nil h), fun p' hp' => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
      have hpw := hin_w p hp
      simp only [remapParentExtraIn, LLBCSharp.RegionAbs.rewriteWaitsOn, List.mem_map]
      exact ⟨p.1, hpw, by split <;> rfl⟩
    iframe Hraw Hpsh Hpmut Hres
    irevert Hinter; dsimp only [InterpAbsNested]; iintro ⟨%hfout, Hboth⟩
    isplitl []; · ipureintro; exact hfout
    isplit
    · icases BI.and_elim_l $$ Hboth with Hrel
      iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s
      irevert Hpsi Hpend_s Hch_s; dsimp only [C_after, LLBCSharp.RegionAbs.rewriteWaitsOn]; iintro Hpsi Hpend_s Hch_s
      ihave Hpend0 := (absPendingProjShrInputs_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ => .rfl) $$ Hpend_s
      ihave Hch0 := absChildOutShrInputs_rewriteParent $$ Hch_s
      imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend0 Hch0 with ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so⟩
      imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
      iframe Hshr_out Hpso
      iapply (absPendingProjShrOutputs_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ _ => .rfl) $$ Hpend_so
    · icases BI.and_elim_r $$ Hboth with Hfun
      iintro %remIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd, %hcov⟩
        Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn Hshr Hraw Hpsh Hpsi
      let newSlots := C_after.allInSlotData ctx'.childTys
      let origSlots := C.allInSlotData ctx.childTys
      let newTable := newSlots.zip remIns
      let origIns := origSlots.map (fun (k, τ) =>
        lookupSlotDataVal newTable (remapParentSlotKey A.absId A₀.absId k, τ))
      have hlen_new : remIns.length = newSlots.length := hlen_rem
      have hlen_orig : origIns.length = origSlots.length := List.length_map _
      have hnew_split : newSlots = (C.inSlotData ++ C.pendingProjLoansData) ++ C_after.childOutSlotData ctx'.childTys := by
        dsimp only [newSlots]; rw [allIn_split]; rfl
      have horig_split : origSlots = (C.inSlotData ++ C.pendingProjLoansData) ++ C.childOutSlotData ctx.childTys :=
        allIn_split ctx.childTys C
      have hnd_orig : origSlots.Nodup := by
        rw [horig_split]
        exact List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd_in, hnd_ppl, fun p hp1 q hp2 heq =>
            pendingProjLoansData_not_inSlotData_local C (heq ▸ hp2) hp1⟩,
          nodup_childOutSlotData ctx.childTys hnd_w,
          fun p hp1 q hp2 heq => childOutSlotData_not_pre_local ctx.childTys C (heq ▸ hp2) hp1⟩
      have hnd_new : (newTable.map Prod.fst).Nodup := by
        rw [List.map_fst_zip (Nat.le_of_eq hlen_new.symm), hnew_split]
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd_in, hnd_ppl, fun p hp1 q hp2 heq =>
            pendingProjLoansData_not_inSlotData_local C (heq ▸ hp2) hp1⟩,
          nodup_childOutSlotData ctx'.childTys (nodup_rewriteWaitsOn_parent A.absId A₀.absId hnd_w hnotA),
          fun p hp1 q hp2 heq => childOutSlotData_not_pre_local ctx'.childTys C_after (heq ▸ hp2) hp1⟩
      have hpre_len : (C.inSlotData ++ C.pendingProjLoansData).length = C.numInSlots + C.pendingProjLoansData.length := by
        dsimp only [LLBCSharp.RegionAbs.numInSlots, LLBCSharp.RegionAbs.numLoansMut]
        rw [List.length_append, LLBCSharp.RegionAbs.inSlotData_length]
      have htake_pre : origIns.take (C.numInSlots + C.pendingProjLoansData.length) =
          remIns.take (C.numInSlots + C.pendingProjLoansData.length) := by
        have hp_le : (C.inSlotData ++ C.pendingProjLoansData).length ≤ newSlots.length := by
          rw [hnew_split]
          calc (C.inSlotData ++ C.pendingProjLoansData).length
              ≤ (C.inSlotData ++ C.pendingProjLoansData).length + (C_after.childOutSlotData ctx'.childTys).length := Nat.le_add_right _ _
            _ = _ := (List.length_append ..).symm
        have hlen_tk : (remIns.take (C.inSlotData ++ C.pendingProjLoansData).length).length =
            (C.inSlotData ++ C.pendingProjLoansData).length := List.length_take_of_le (hlen_new.symm ▸ hp_le)
        dsimp only [origIns]; rw [horig_split, List.map_append, ← hpre_len, List.take_left' (by rw [List.length_map])]
        have hsub_pre : newTable = (C.inSlotData ++ C.pendingProjLoansData).zip
              (remIns.take (C.inSlotData ++ C.pendingProjLoansData).length) ++
            (C_after.childOutSlotData ctx'.childTys).zip
              (remIns.drop (C.inSlotData ++ C.pendingProjLoansData).length) := by
          dsimp only [newTable]; rw [hnew_split]
          conv => lhs; rhs; rw [← List.take_append_drop (C.inSlotData ++ C.pendingProjLoansData).length remIns]
          exact List.zip_append hlen_tk.symm
        apply List.ext_getElem
        · rw [List.length_map, List.length_take_of_le (hlen_new.symm ▸ hp_le)]
        · intro idx hi₁ _
          simp only [List.getElem_map]
          have hni : idx < (C.inSlotData ++ C.pendingProjLoansData).length := by simpa using hi₁
          have hmem_p := List.getElem_mem hni
          rw [remapParentSlotKey_not_childOut _ _ (inSlotData_not_childOut_local C hmem_p)]
          have hmem_z := List.getElem_mem (l := (C.inSlotData ++ C.pendingProjLoansData).zip
            (remIns.take (C.inSlotData ++ C.pendingProjLoansData).length)) (n := idx)
            (by rw [List.length_zip, hlen_tk, Nat.min_self]; exact hni)
          rw [List.getElem_zip] at hmem_z
          exact (lookupSlotDataVal_of_mem_nodup hnd_new (hsub_pre ▸ List.mem_append_left _ hmem_z)).trans (by simp)
      have hnin_eq : C.numInSlots = C.numLoansMut + C.projLoansData.length := by
        dsimp only [LLBCSharp.RegionAbs.numInSlots, LLBCSharp.RegionAbs.numLoansMut]; rw [LLBCSharp.RegionAbs.inSlotData_length]
      have htk_lm : origIns.take C.numLoansMut = remIns.take C.numLoansMut := by
        have hle : C.numLoansMut ≤ C.numInSlots + C.pendingProjLoansData.length := by omega
        rw [← Nat.min_eq_left hle, ← List.take_take, htake_pre, List.take_take, Nat.min_eq_left hle]
      have htk_pl : (origIns.drop C.numLoansMut).take C.projLoansData.length =
          (remIns.drop C.numLoansMut).take C.projLoansData.length := by
        have hle : C.numLoansMut + C.projLoansData.length ≤ C.numInSlots + C.pendingProjLoansData.length := by omega
        rw [List.take_drop, ← Nat.min_eq_left hle, ← List.take_take, htake_pre, List.take_take, Nat.min_eq_left hle, ← List.take_drop]
      have htk_ppl : (origIns.drop C.numInSlots).take C.pendingProjLoansData.length =
          (remIns.drop C.numInSlots).take C.pendingProjLoansData.length := by
        rw [List.take_drop, htake_pre, ← List.take_drop]
      have hdrop_ch : origIns.drop (C.numInSlots + C.pendingProjLoansData.length) =
          (C.childOutSlotData ctx.childTys).map (fun p =>
            lookupSlotDataVal newTable (remapParentSlotKey A.absId A₀.absId p.1, p.2)) := by
        dsimp only [origIns]; rw [horig_split, List.map_append, List.drop_left' (by rw [List.length_map, hpre_len])]
      have hsub_ch : ∀ cid dty idx dv,
          ((LLBCSharp.SlotKey.childOut cid idx, dty), dv) ∈
            (C_after.childOutSlotData ctx'.childTys).zip (remIns.drop (C.numInSlots + C.pendingProjLoansData.length)) →
          ((LLBCSharp.SlotKey.childOut cid idx, dty), dv) ∈ newTable := fun cid dty idx dv hm => by
        have hp_le : (C.inSlotData ++ C.pendingProjLoansData).length ≤ remIns.length := by
          rw [hlen_new, hnew_split]
          calc (C.inSlotData ++ C.pendingProjLoansData).length
              ≤ (C.inSlotData ++ C.pendingProjLoansData).length + (C_after.childOutSlotData ctx'.childTys).length := Nat.le_add_right _ _
            _ = _ := (List.length_append ..).symm
        have hlen_tk : (remIns.take (C.inSlotData ++ C.pendingProjLoansData).length).length =
            (C.inSlotData ++ C.pendingProjLoansData).length := List.length_take_of_le hp_le
        have hsub_pre : newTable = (C.inSlotData ++ C.pendingProjLoansData).zip
              (remIns.take (C.inSlotData ++ C.pendingProjLoansData).length) ++
            (C_after.childOutSlotData ctx'.childTys).zip
              (remIns.drop (C.inSlotData ++ C.pendingProjLoansData).length) := by
          dsimp only [newTable]; rw [hnew_split]
          conv => lhs; rhs; rw [← List.take_append_drop (C.inSlotData ++ C.pendingProjLoansData).length remIns]
          exact List.zip_append hlen_tk.symm
        rw [hsub_pre]; apply List.mem_append_right; rw [hpre_len]; exact hm
      ihave Hch_orig : absChildOutInputs ctx C.waitsOn (origIns.drop (C.numInSlots + C.pendingProjLoansData.length)) $$ [Hch]
      · rw [hdrop_ch]; dsimp only [LLBCSharp.RegionAbs.childOutSlotData]
        iapply (absChildOutInputs_rewriteParentWaits (A₀ := A₀) (A₁ := A₁) (A := A) hnd_new hnotA)
        · intro cid dty idx dv hm
          exact hsub_ch cid dty idx dv (by dsimp only [LLBCSharp.RegionAbs.childOutSlotData]; exact hm)
        · irevert Hch; rw [hC_numIn, hC_ppl]; dsimp only [C_after, LLBCSharp.RegionAbs.rewriteWaitsOn]
          iintro Hch; iexact Hch
      have hC_vals : C_after.vals = C.vals := rfl
      have hC_projs : C_after.projs = C.projs := rfl
      have hC_id : C_after.absId = C.absId := rfl
      have hC_aos : C_after.allOutSlotData = C.allOutSlotData := rfl
      have hC_nos : C_after.numOutSlots = C.numOutSlots := rfl
      have hC_nbm : C_after.numBorrowsMut = C.numBorrowsMut := rfl
      have hC_rlm : regionAbsLoanMutTys C_after = regionAbsLoanMutTys C := by simp [regionAbsLoanMutTys, hC_vals]
      have hC_rbm : regionAbsBorrowMutTys C_after = regionAbsBorrowMutTys C := by simp [regionAbsBorrowMutTys, hC_vals]
      have hexIn_eq : extraInsEval (GF := GF) ctx'
          (extraIn.map (remapParentExtraIn A.absId A₀.absId)) ([] ++ newTable) =
          extraInsEval ctx extraIn (appliedTable ++ (C.allInSlotData ctx.childTys).zip origIns) :=
        extraInsEval_remapParentExtraIn hnotA hin_w hdisj_tbl rfl hnd_orig
      irevert Hwp Hmut Hpmut Hpend HexIn Hpsi
      rw [hC_lm, hC_pl, hC_numIn, hC_ppl, hC_rlm, hC_projs, ← htk_lm, ← htk_pl, ← htk_ppl, hexIn_eq]
      iintro Hwp Hmut Hpmut Hpend HexIn Hpsi
      ihave Hpend0 := (absPendingProjInputs_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ => .rfl) $$ Hpend
      have hwp_eq : (remapMergedChildOutBackCore A.absId A₀.absId A₀.absId 0
          origSlots newSlots v_back remIns) = v_back origIns := by
        dsimp only [remapMergedChildOutBackCore, origSlots, newSlots, newTable, origIns]
        congr 1; refine List.map_congr_left fun (k, τ) _ => ?_
        cases k with
        | childOut cid idx => by_cases hc : cid = A₀.absId <;> simp [remapParentSlotKey, hc]
        | loan _ | symProj _ _ | pending _ _ => simp [remapParentSlotKey]
      irevert Hwp; rw [hwp_eq]; iintro Hwp
      imod Hfun $$ %origIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen_orig, hnd, hcov⟩
        Hwp Hmut Hpmut Hpend0 Hch_orig Hpm Hres HexIn Hshr Hraw Hpsh Hpsi with
        ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, Hshr_out, Hpso, Hextra⟩
      imodintro; iexists allOuts, ls_out
      have hct_C : ctx'.childTys C.absId = ctx.childTys C.absId := by simp [ctx', mergeParentChildCtx, hCA]
      isplitl []; · ipureintro; rw [hC_aos, hC_id, hct_C]; exact hout
      rw [hC_aos, hC_nbm, hC_rbm, hC_nos, hC_id]
      iframe HΨ Hpout Hshr_out Hpso Hextra
      isplitl [Hbm]; · iapply (absMutBorrowOutputsWithKPNested_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ => .rfl) $$ Hbm
      isplitl [Hpend_out]
      · iapply (absPendingProjOutputs_congr_ctx_of_indep (ctx₀ := ctx) (ctx₁ := mergeParentChildCtx ctx A₀ A₁ A)
          fun ℓ v shr hv₁ hv₂ => by dsimp only [mergeParentChildCtx]; exact hresLoan_indep ℓ v shr hv₁ hv₂)
        iexact Hpend_out
      isplitl [HresLoan]; · iapply (absNestedLoanResiduals_congr_ctx (c₀ := ctx) (c₁ := ctx') fun _ _ _ _ _ _ => .rfl) $$ HresLoan
      · simp only [mergeParentChildCtx, beq_false_of_ne hCA, Bool.false_eq_true, ↓reduceIte]; iexact Hrem
  · have hno₀ : A₀.absId ∉ C.waitsOn := fun h => hwait (List.contains_iff_mem.mpr h)
    have hC_eq : C.rewriteWaitsOn A.absId A₀.absId = C := by
      simp only [LLBCSharp.RegionAbs.rewriteWaitsOn]
      congr 1; exact (List.map_congr_left fun w hw => by
        have hne0 : w ≠ A₀.absId := fun he => hno₀ (he ▸ hw)
        simp [beq_false_of_ne hne0]).trans (List.map_id _)
    rw [hC_eq]
    dsimp only [OwnAbsEntryNested]
    iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hback, %hqreq, %hdisj_tbl, %hin_w⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
    have hexIn_id : extraIn.map (remapParentExtraIn A.absId A₀.absId) = extraIn :=
      (List.map_congr_left fun p hp => by
        have hp0 : p.1 ≠ A₀.absId := fun h => hno₀ (h ▸ hin_w p hp)
        simp [remapParentExtraIn, hp0]).trans (List.map_id _)
    rw [hexIn_id]
    have hback' := hback_rel v_back hback
    simp only [hwait, Bool.false_eq_true, ↓reduceIte] at hback'
    isplitl []; · iexact Hag
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []; · ipureintro; exact ⟨hback', hqreq, hdisj_tbl, hin_w⟩
    iframe Hraw Hpsh Hpmut Hres
    iapply (InterpAbsNested.congr_ctx_on_indep
      (c₀ := ctx) (c₁ := ctx')
      (by simp [ctx', mergeParentChildCtx, hCA])
      (fun outs => by simp [ctx', mergeParentChildCtx, hCA])
      (fun cid hcid => ⟨by
        have hcA : cid ≠ A.absId := hnotA cid hcid (fun he => hno₀ (he ▸ hcid))
        simp [ctx', mergeParentChildCtx, hcA],
        fun outs => by
        have hcA : cid ≠ A.absId := hnotA cid hcid (fun he => hno₀ (he ▸ hcid))
        simp [ctx', mergeParentChildCtx, hcA]⟩)
      (fun _ _ _ _ _ => .rfl) (fun _ _ _ _ _ _ => .rfl)
      (fun _ _ _ _ _ _ => .rfl) (fun _ _ _ _ v shr hv₁ hv₂ => by
        dsimp only [ctx', mergeParentChildCtx]; exact hresLoan_indep _ v shr hv₁ hv₂)
      (extraOuts := extraOuts) hin_w)
    iexact Hinter

theorem OwnAbsListNested.remapParentWaitingBacksCore {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap} {A₀ A₁ A : RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    (hresLoan_indep : ∀ ℓ v shr hv₁ hv₂, ctx.resLoan ℓ v shr hv₁ ⊢ ctx.resLoan ℓ v shr hv₂)
    {absRem : List RegionAbs}
    (h : ∀ C ∈ absRem, C.absId ≠ A.absId ∧
      (∀ w ∈ C.waitsOn, w ≠ A₀.absId → w ≠ A.absId) ∧
      C.inSlotData.Nodup ∧ C.pendingProjLoansData.Nodup ∧ C.waitsOn.Nodup ∧
      A₁.absId ∉ C.waitsOn ∧
      (∀ v_back, ρ.getBack C.absId = some v_back →
        if C.waitsOn.contains A₀.absId then
          let C_after := C.rewriteWaitsOn A.absId A₀.absId
          ρ'.getBack C.absId = some (remapMergedChildOutBackCore A.absId A₀.absId A₀.absId 0
            (C.allInSlotData ctx.childTys)
            (C_after.allInSlotData (mergeParentChildCtx ctx A₀ A₁ A).childTys) v_back)
        else ρ'.getBack C.absId = some v_back)) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut absRem extraOutsOf extraInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ' (mergeParentChildCtx ctx A₀ A₁ A) fracsReq fracsOut
        (absRem.map (·.rewriteWaitsOn A.absId A₀.absId))
        extraOutsOf
        (fun cid => (extraInOf cid).map (remapParentExtraIn A.absId A₀.absId)) := by
  dsimp only [OwnAbsListNested]
  rw [BI.BigSepL.bigSepL_map]
  refine BI.BigSepL.bigSepL_mono fun {_ C} hk => ?_
  have hCmem := List.mem_of_getElem? hk
  obtain ⟨hCA, hnotA, hnd_in, hnd_ppl, hnd_w, hnoA1, hback⟩ := h C hCmem
  exact OwnAbsEntryNested.remapParentMergedChildOut
    hCA hnotA hnd_in hnd_ppl hnd_w hnoA1 hresLoan_indep hback

end MergeParentChildBase

end LeanDev.LLBCSharp.IrisWP
