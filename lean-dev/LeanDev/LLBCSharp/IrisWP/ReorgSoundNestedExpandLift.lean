import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift

/-!
# Stage 1b Nested Lifting of Symbol-Expansion `ReorgITreeM` Rules (`ReorgSoundNestedExpandLift`)

Companion module to `ReorgSoundNestedLift` proving soundness of `ReorgITreeM.expandSymPair`
directly over `OwnStateNestedBaseFrameAt` / `NestedReorgBaseWF`:
- `reorg_expandSymPair_nested_sound`
(with `reorg_expandSymRefMut_nested_sound` and `reorg_expandSymRef_nested_sound` in
`ReorgSoundNestedExpandRefLift`, and temporary `hnoTail : B.waitsOn = [] ∧ B.pendingProjLoansData = []`
on abstractions whose `back` is wrapped by `SemanticsITree.lean`, until Batch 2 Fix #10
generalizes `wrapBack`, and `hloanChild` on `ctx`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: Pure, Pending-Proj, and `OwnAbsEntryNested` Helpers -/

section ExpandLiftHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutLoanInputsNested_split_last {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {ℓ : Loan} {τ : Ty} {dv : DataVal} (hnon : isNestedMutSlot τ = Bool.false) :
    ∀ {xs : List (Loan × Ty)} {hvs : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      xs.length = hvs.length →
      absMutLoanInputsNested (GF := GF) γt L (xs ++ [(ℓ, τ)]) (hvs ++ [dv]) nestedIns ⊢
        absMutLoanInputsNested γt L xs hvs nestedIns ∗
        (∃ v_in_llbc : LLBC.Val, (L ℓ ↦mut[γt] v_in_llbc) ∗ ⌜OwnPlainValTy τ v_in_llbc dv⌝)
  | [], [], [], _ => by
    simp only [List.nil_append, absMutLoanInputsNested, hnon, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨Hhead, _⟩; isplitl []; · exact .rfl
    · iexact Hhead
  | [], [], _ :: _, _ => by
    simp only [List.nil_append, absMutLoanInputsNested, hnon, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨_, Hfalse⟩; iexfalso; iexact Hfalse
  | [], _ :: _, _, hlen | _ :: _, [], _, hlen => by cases hlen
  | (ℓ₁, τ₁) :: xs, hv₁ :: hvs, nestedIns, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.cons_append]
    dsimp only [absMutLoanInputsNested]
    by_cases hnest : isNestedMutSlot τ₁ = Bool.true
    · simp only [hnest, ↓reduceIte]
      cases nestedIns with
      | nil => exact BI.false_elim
      | cons nr resRest =>
        rcases nr with ⟨v_gb, shr_gb⟩
        iintro ⟨Hhead, Hrest⟩
        icases absMutLoanInputsNested_split_last (xs := xs) (hvs := hvs) hnon hlen $$ Hrest with ⟨H₁, Hlast⟩
        isplitl [Hhead H₁]
        · isplitl [Hhead]; · iexact Hhead
          · iexact H₁
        · iexact Hlast
    · have hnf : isNestedMutSlot τ₁ = Bool.false := Bool.eq_false_iff.mpr hnest
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhead, Hrest⟩
      icases absMutLoanInputsNested_split_last (xs := xs) (hvs := hvs) hnon hlen $$ Hrest with ⟨H₁, Hlast⟩
      isplitl [Hhead H₁]
      · isplitl [Hhead]; · iexact Hhead
        · iexact H₁
      · iexact Hlast

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absNestedLoanResiduals_append_plain {ctx : NestedResCtx GF}
    {ℓ : Loan} {τ : Ty} {dv : DataVal} (hnon : isNestedMutSlot τ = Bool.false) :
    ∀ {xs : List (Loan × Ty)} {hvs : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      xs.length = hvs.length →
      absNestedLoanResiduals ctx xs hvs nestedIns ⊢
        absNestedLoanResiduals ctx (xs ++ [(ℓ, τ)]) (hvs ++ [dv]) nestedIns
  | [], [], [], _ => by
    simp only [List.nil_append, absNestedLoanResiduals, hnon, Bool.false_eq_true, ↓reduceIte]
    exact .rfl
  | [], [], _ :: _, _ => by
    dsimp only [absNestedLoanResiduals]; exact BI.false_elim
  | [], _ :: _, _, hlen | _ :: _, [], _, hlen => by cases hlen
  | (ℓ₁, τ₁) :: xs, hv₁ :: hvs, nestedIns, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.cons_append]
    dsimp only [absNestedLoanResiduals]
    by_cases hnest : isNestedMutSlot τ₁ = Bool.true
    · simp only [hnest, ↓reduceIte]
      cases nestedIns with
      | nil => exact BI.false_elim
      | cons nr resRest =>
        rcases nr with ⟨v_gb, shr_gb⟩
        exact BI.sep_mono_right (absNestedLoanResiduals_append_plain hnon hlen)
    · have hnf : isNestedMutSlot τ₁ = Bool.false := Bool.eq_false_iff.mpr hnest
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact absNestedLoanResiduals_append_plain hnon hlen

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupSlotDataVal_append_childOut' {pid cid : AbsId} {i : Nat} {dty : DataTy}
    {applied pfx₀ pfx₁ sfx : List ((SlotKey × DataTy) × DataVal)}
    (hp₀ : ∀ e ∈ pfx₀, e.1.1 ≠ SlotKey.childOut pid cid i)
    (hp₁ : ∀ e ∈ pfx₁, e.1.1 ≠ SlotKey.childOut pid cid i) :
    lookupSlotDataVal (applied ++ (pfx₀ ++ sfx)) (SlotKey.childOut pid cid i, dty) =
      lookupSlotDataVal (applied ++ (pfx₁ ++ sfx)) (SlotKey.childOut pid cid i, dty) := by
  have hnone : ∀ l : List ((SlotKey × DataTy) × DataVal), (∀ e ∈ l, e.1.1 ≠ SlotKey.childOut pid cid i) →
      l.findSome? (fun x => if (x.1 == (SlotKey.childOut pid cid i, dty)) = Bool.true then some x.2 else none) = none := by
    intro l hl; rw [List.findSome?_eq_none_iff]; rintro ⟨⟨k', d'⟩, v'⟩ hm
    have hne : k' ≠ SlotKey.childOut pid cid i := hl _ hm
    have hb : ((k', d') == (SlotKey.childOut pid cid i, dty)) = Bool.false :=
      beq_false_of_ne (fun he => hne (congrArg Prod.fst he))
    simp [hb]
  dsimp only [lookupSlotDataVal]
  simp only [List.findSome?_append, hnone pfx₀ hp₀, hnone pfx₁ hp₁, Option.none_or]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem inSlotData_no_childOut' (A : RegionAbs) (hvs : List DataVal) (pid cid : AbsId) (i : Nat) :
    ∀ e ∈ A.inSlotData.zip hvs, e.1.1 ≠ SlotKey.childOut pid cid i := by
  intro e he heq
  have he1 := (List.of_mem_zip he).1
  simp only [RegionAbs.inSlotData, List.mem_append, List.mem_map] at he1
  rcases he1 with ⟨p, _, hp_eq⟩ | hm
  · rw [← hp_eq] at heq; cases heq
  · simp only [RegionAbs.projLoansData, List.mem_filterMap] at hm
    obtain ⟨p, _, hp_p⟩ := hm
    cases p <;> simp [AbsProj.projLoansSlotData?] at hp_p
    obtain ⟨_, _, hp_eq⟩ := hp_p; rw [← hp_eq] at heq; cases heq

private theorem zip_eq_zip_take_left {α β : Type} :
    ∀ (xs : List α) (ys : List β), xs.zip ys = xs.zip (ys.take xs.length)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: xs, _ :: ys => by simp only [List.length_cons, List.take_succ_cons, List.zip_cons_cons,
      zip_eq_zip_take_left xs ys]

private theorem countP_waitsOn_removeAbs_map (f : RegionAbs → RegionAbs)
    (hf_id : ∀ B, (f B).absId = B.absId) (hf_w : ∀ B, (f B).waitsOn = B.waitsOn)
    (aid : AbsId) : ∀ xs : List RegionAbs,
    ((xs.map f).filter (fun C => C.absId != aid)).countP (fun C => C.waitsOn.contains aid) =
      (xs.filter (fun C => C.absId != aid)).countP (fun C => C.waitsOn.contains aid)
  | [] => rfl
  | B :: xs => by
    rw [List.map_cons, List.filter_cons, List.filter_cons, hf_id]
    cases C_ne : (B.absId != aid)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact countP_waitsOn_removeAbs_map f hf_id hf_w aid xs
    · simp only [↓reduceIte, List.countP_cons, hf_w, countP_waitsOn_removeAbs_map f hf_id hf_w aid xs]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProj_flatMap_slotData_eq {α : Type}
    (slot : AbsProj → Option α) {f : AbsProj → List AbsProj}
    (hf_loans : ∀ s t R, ∀ q ∈ f (.projLoans s t R), slot q = none)
    (hf_pb : ∀ s t R, f (.projBorrows s t R) = [.projBorrows s t R])
    (hf_ppl : ∀ ℓ t R, f (.pendingProjLoans ℓ t R) = [.pendingProjLoans ℓ t R])
    (hf_ppb : ∀ ℓ t R, f (.pendingProjBorrows ℓ t R) = [.pendingProjBorrows ℓ t R])
    (hslot_pb : ∀ s t R, slot (.projBorrows s t R) = none)
    (hslot_pl : ∀ s t R, slot (.projLoans s t R) = none) :
    ∀ ps : List AbsProj, (ps.flatMap f).filterMap slot = ps.filterMap slot
  | [] => rfl
  | p :: ps => by
    have ih := absPendingProj_flatMap_slotData_eq slot hf_loans hf_pb hf_ppl hf_ppb
      hslot_pb hslot_pl ps
    rw [List.flatMap_cons]
    cases p with
    | projLoans s t R =>
      have hnone : ∀ {qs : List AbsProj}, (∀ q ∈ qs, slot q = none) →
          (qs ++ ps.flatMap f).filterMap slot = (ps.flatMap f).filterMap slot := by
        intro qs hqs; induction qs with
        | nil => rfl
        | cons q qs' ihq =>
          simp only [List.cons_append, List.filterMap_cons, hqs q (.head _)]
          exact ihq (fun r hr => hqs r (.tail _ hr))
      rw [hnone (hf_loans s t R), ih, List.filterMap_cons, hslot_pl]
    | projBorrows s t R =>
      rw [hf_pb, List.singleton_append, List.filterMap_cons, hslot_pb, List.filterMap_cons, hslot_pb]; exact ih
    | pendingProjLoans ℓ t R =>
      rw [hf_ppl, List.singleton_append, List.filterMap_cons, List.filterMap_cons]
      cases slot (.pendingProjLoans ℓ t R) <;> simp [ih]
    | pendingProjBorrows ℓ t R =>
      rw [hf_ppb, List.singleton_append, List.filterMap_cons, List.filterMap_cons]
      cases slot (.pendingProjBorrows ℓ t R) <;> simp [ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrInputs_flatMap_eq {γt : LLBC.ThreadId} {ctx : NestedResCtx GF}
    {f : AbsProj → List AbsProj}
    (hf_loans : ∀ s t R, ∀ q ∈ f (.projLoans s t R), q.isPendingProjLoans = Bool.false)
    (hf_pb : ∀ s t R, f (.projBorrows s t R) = [.projBorrows s t R])
    (hf_ppl : ∀ ℓ t R, f (.pendingProjLoans ℓ t R) = [.pendingProjLoans ℓ t R])
    (hf_ppb : ∀ ℓ t R, f (.pendingProjBorrows ℓ t R) = [.pendingProjBorrows ℓ t R]) :
    ∀ ps : List AbsProj, absPendingProjShrInputs (GF := GF) γt ctx (ps.flatMap f) =
      absPendingProjShrInputs γt ctx ps
  | [] => rfl
  | p :: ps => by
    have ih := absPendingProjShrInputs_flatMap_eq (γt := γt) (ctx := ctx) hf_loans hf_pb hf_ppl hf_ppb ps
    rw [List.flatMap_cons]
    cases p with
    | projLoans s t R =>
      have hskip : ∀ {qs : List AbsProj}, (∀ q ∈ qs, q.isPendingProjLoans = Bool.false) →
          absPendingProjShrInputs (GF := GF) γt ctx (qs ++ ps.flatMap f) =
            absPendingProjShrInputs γt ctx (ps.flatMap f) := by
        intro qs hqs; induction qs with
        | nil => rfl
        | cons q qs' ihq =>
          have hq := hqs q (.head _)
          cases q with
          | pendingProjLoans _ _ _ => cases hq
          | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
            exact ihq (fun r hr => hqs r (.tail _ hr))
      exact (hskip (hf_loans s t R)).trans ih
    | projBorrows s t R => rw [hf_pb]; exact ih
    | pendingProjBorrows ℓ t R => rw [hf_ppb]; exact ih
    | pendingProjLoans ℓ t R =>
      rw [hf_ppl, List.singleton_append]; dsimp only [absPendingProjShrInputs]; rw [ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_flatMap_eq {γt : LLBC.ThreadId} {ctx : NestedResCtx GF}
    {f : AbsProj → List AbsProj}
    (hf_loans : ∀ s t R, ∀ q ∈ f (.projLoans s t R), q.isPendingProjLoans = Bool.false)
    (hf_pb : ∀ s t R, f (.projBorrows s t R) = [.projBorrows s t R])
    (hf_ppl : ∀ ℓ t R, f (.pendingProjLoans ℓ t R) = [.pendingProjLoans ℓ t R])
    (hf_ppb : ∀ ℓ t R, f (.pendingProjBorrows ℓ t R) = [.pendingProjBorrows ℓ t R]) :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absPendingProjInputs (GF := GF) γt ctx (ps.flatMap f) hvs =
        absPendingProjInputs γt ctx ps hvs
  | [], _ => rfl
  | p :: ps, hvs => by
    rw [List.flatMap_cons]
    cases p with
    | projLoans s t R =>
      have hskip : ∀ {qs : List AbsProj}, (∀ q ∈ qs, q.isPendingProjLoans = Bool.false) →
          absPendingProjInputs (GF := GF) γt ctx (qs ++ ps.flatMap f) hvs =
            absPendingProjInputs γt ctx (ps.flatMap f) hvs := by
        intro qs hqs; induction qs with
        | nil => rfl
        | cons q qs' ihq =>
          have hq := hqs q (.head _)
          cases q with
          | pendingProjLoans _ _ _ => cases hq
          | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
            exact ihq (fun r hr => hqs r (.tail _ hr))
      exact (hskip (hf_loans s t R)).trans
        (absPendingProjInputs_flatMap_eq hf_loans hf_pb hf_ppl hf_ppb ps hvs)
    | projBorrows s t R =>
      rw [hf_pb]; exact absPendingProjInputs_flatMap_eq hf_loans hf_pb hf_ppl hf_ppb ps hvs
    | pendingProjBorrows ℓ t R =>
      rw [hf_ppb]; exact absPendingProjInputs_flatMap_eq hf_loans hf_pb hf_ppl hf_ppb ps hvs
    | pendingProjLoans ℓ t R =>
      rw [hf_ppl, List.singleton_append]; dsimp only [absPendingProjInputs]
      cases hgb : giveBackDataTy? R t with
      | none =>
        dsimp only; rw [absPendingProjInputs_flatMap_eq hf_loans hf_pb hf_ppl hf_ppb ps hvs]
      | some _ =>
        dsimp only; cases hvs with
        | nil => rfl
        | cons _ hvs' =>
          dsimp only; rw [absPendingProjInputs_flatMap_eq hf_loans hf_pb hf_ppl hf_ppb ps hvs']

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_flatMap_eq {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {f : AbsProj → List AbsProj}
    (hf_loans : ∀ s t R, ∀ q ∈ f (.projLoans s t R), q.isPendingProjBorrows = Bool.false)
    (hf_pb : ∀ s t R, f (.projBorrows s t R) = [.projBorrows s t R])
    (hf_ppl : ∀ ℓ t R, f (.pendingProjLoans ℓ t R) = [.pendingProjLoans ℓ t R])
    (hf_ppb : ∀ ℓ t R, f (.pendingProjBorrows ℓ t R) = [.pendingProjBorrows ℓ t R]) :
    ∀ ps : List AbsProj, absPendingProjShrOutputs (GF := GF) γt M ctx (ps.flatMap f) =
      absPendingProjShrOutputs γt M ctx ps
  | [] => rfl
  | p :: ps => by
    have ih := absPendingProjShrOutputs_flatMap_eq (γt := γt) (M := M) (ctx := ctx)
      hf_loans hf_pb hf_ppl hf_ppb ps
    rw [List.flatMap_cons]
    cases p with
    | projLoans s t R =>
      have hskip : ∀ {qs : List AbsProj}, (∀ q ∈ qs, q.isPendingProjBorrows = Bool.false) →
          absPendingProjShrOutputs (GF := GF) γt M ctx (qs ++ ps.flatMap f) =
            absPendingProjShrOutputs γt M ctx (ps.flatMap f) := by
        intro qs hqs; induction qs with
        | nil => rfl
        | cons q qs' ihq =>
          have hq := hqs q (.head _)
          cases q with
          | pendingProjBorrows _ _ _ => cases hq
          | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
            exact ihq (fun r hr => hqs r (.tail _ hr))
      exact (hskip (hf_loans s t R)).trans ih
    | projBorrows s t R => rw [hf_pb]; exact ih
    | pendingProjLoans ℓ t R => rw [hf_ppl]; exact ih
    | pendingProjBorrows ℓ t R =>
      rw [hf_ppb, List.singleton_append]; dsimp only [absPendingProjShrOutputs]; rw [ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_flatMap_eq {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {tbl : List ((SlotKey × DataTy) × DataVal)} {f : AbsProj → List AbsProj}
    (hf_loans : ∀ s t R, ∀ q ∈ f (.projLoans s t R), q.isPendingProjBorrows = Bool.false)
    (hf_pb : ∀ s t R, f (.projBorrows s t R) = [.projBorrows s t R])
    (hf_ppl : ∀ ℓ t R, f (.pendingProjLoans ℓ t R) = [.pendingProjLoans ℓ t R])
    (hf_ppb : ∀ ℓ t R, f (.pendingProjBorrows ℓ t R) = [.pendingProjBorrows ℓ t R]) :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absPendingProjOutputs (GF := GF) γt M ctx tbl (ps.flatMap f) hvs =
        absPendingProjOutputs γt M ctx tbl ps hvs
  | [], _ => rfl
  | p :: ps, hvs => by
    rw [List.flatMap_cons]
    cases p with
    | projLoans s t R =>
      have hskip : ∀ {qs : List AbsProj}, (∀ q ∈ qs, q.isPendingProjBorrows = Bool.false) →
          absPendingProjOutputs (GF := GF) γt M ctx tbl (qs ++ ps.flatMap f) hvs =
            absPendingProjOutputs γt M ctx tbl (ps.flatMap f) hvs := by
        intro qs hqs; induction qs with
        | nil => rfl
        | cons q qs' ihq =>
          have hq := hqs q (.head _)
          cases q with
          | pendingProjBorrows _ _ _ => cases hq
          | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
            exact ihq (fun r hr => hqs r (.tail _ hr))
      exact (hskip (hf_loans s t R)).trans
        (absPendingProjOutputs_flatMap_eq hf_loans hf_pb hf_ppl hf_ppb ps hvs)
    | projBorrows s t R =>
      rw [hf_pb]; exact absPendingProjOutputs_flatMap_eq hf_loans hf_pb hf_ppl hf_ppb ps hvs
    | pendingProjLoans ℓ t R =>
      rw [hf_ppl]; exact absPendingProjOutputs_flatMap_eq hf_loans hf_pb hf_ppl hf_ppb ps hvs
    | pendingProjBorrows ℓ t R =>
      rw [hf_ppb, List.singleton_append]; dsimp only [absPendingProjOutputs]
      cases hgb : giveBackDataTy? R t with
      | none =>
        dsimp only; rw [absPendingProjOutputs_flatMap_eq hf_loans hf_pb hf_ppl hf_ppb ps hvs]
      | some _ =>
        dsimp only; cases hvs with
        | nil => rfl
        | cons _ hvs' =>
          dsimp only; rw [absPendingProjOutputs_flatMap_eq hf_loans hf_pb hf_ppl hf_ppb ps hvs']

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrInputs_remove_projLoans' {γt : LLBC.ThreadId} {ctx : NestedResCtx GF}
    (σ : SymId) (τ' : Ty) (R' : List RegionVar) (pre suf : List AbsProj) :
    absPendingProjShrInputs (GF := GF) γt ctx (pre ++ [.projLoans σ τ' R'] ++ suf) =
      absPendingProjShrInputs γt ctx (pre ++ suf) := by
  induction pre with
  | nil => rfl
  | cons q _ ih =>
    cases q with
    | pendingProjLoans _ _ _ => dsimp only [List.cons_append, absPendingProjShrInputs]; rw [ih]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_remove_projLoans' {γt : LLBC.ThreadId} {ctx : NestedResCtx GF}
    (σ : SymId) (τ' : Ty) (R' : List RegionVar) :
    ∀ (pre suf : List AbsProj) (hvs : List DataVal),
      absPendingProjInputs (GF := GF) γt ctx (pre ++ [.projLoans σ τ' R'] ++ suf) hvs =
        absPendingProjInputs γt ctx (pre ++ suf) hvs
  | [], _, _ => rfl
  | .pendingProjLoans _ τq Rq :: pre, suf, hvs => by
    dsimp only [List.cons_append, absPendingProjInputs]
    cases hgb : giveBackDataTy? Rq τq with
    | none =>
      dsimp only; rw [absPendingProjInputs_remove_projLoans' σ τ' R' pre suf hvs]
    | some _ =>
      dsimp only; cases hvs with
      | nil => rfl
      | cons _ hvs' => dsimp only; rw [absPendingProjInputs_remove_projLoans' σ τ' R' pre suf hvs']
  | .projLoans _ _ _ :: pre, suf, hvs | .projBorrows _ _ _ :: pre, suf, hvs
  | .pendingProjBorrows _ _ _ :: pre, suf, hvs =>
    absPendingProjInputs_remove_projLoans' σ τ' R' pre suf hvs

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_remove_projLoans' {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    (σ : SymId) (τ' : Ty) (R' : List RegionVar) (pre suf : List AbsProj) :
    absPendingProjShrOutputs (GF := GF) γt M ctx (pre ++ [.projLoans σ τ' R'] ++ suf) =
      absPendingProjShrOutputs γt M ctx (pre ++ suf) := by
  induction pre with
  | nil => rfl
  | cons q _ ih =>
    cases q with
    | pendingProjBorrows _ _ _ => dsimp only [List.cons_append, absPendingProjShrOutputs]; rw [ih]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ => exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_remove_projLoans' {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    (tbl : List ((SlotKey × DataTy) × DataVal)) (σ : SymId) (τ' : Ty) (R' : List RegionVar) :
    ∀ (pre suf : List AbsProj) (hvs : List DataVal),
      absPendingProjOutputs (GF := GF) γt M ctx tbl (pre ++ [.projLoans σ τ' R'] ++ suf) hvs =
        absPendingProjOutputs γt M ctx tbl (pre ++ suf) hvs
  | [], _, _ => rfl
  | .pendingProjBorrows _ τq Rq :: pre, suf, hvs => by
    dsimp only [List.cons_append, absPendingProjOutputs]
    cases hgb : giveBackDataTy? Rq τq with
    | none =>
      dsimp only; rw [absPendingProjOutputs_remove_projLoans' tbl σ τ' R' pre suf hvs]
    | some _ =>
      dsimp only; cases hvs with
      | nil => rfl
      | cons _ hvs' => dsimp only; rw [absPendingProjOutputs_remove_projLoans' tbl σ τ' R' pre suf hvs']
  | .projLoans _ _ _ :: pre, suf, hvs | .projBorrows _ _ _ :: pre, suf, hvs
  | .pendingProjLoans _ _ _ :: pre, suf, hvs =>
    absPendingProjOutputs_remove_projLoans' tbl σ τ' R' pre suf hvs

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjShrInputs_congr_symCtx_lv_shr' {γt : LLBC.ThreadId} {S_sym S_sym' : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ σ τ R, AbsProj.projLoans σ τ R ∈ ps →
        (S_sym' σ).map (fun r => (r.lv, r.shrOrig)) = (S_sym σ).map (fun r => (r.lv, r.shrOrig))) →
      absProjShrInputs (GF := GF) γt S_sym ps ⊢ absProjShrInputs γt S_sym' ps
  | [], _ => .rfl
  | .projLoans σ τ R :: ps, h => by
    dsimp only [absProjShrInputs, projShrAtom]
    have htl := absProjShrInputs_congr_symCtx_lv_shr' (γt := γt) (ps := ps) fun s t r hm => h s t r (.tail _ hm)
    have hm := h σ τ R (.head _)
    cases h0 : S_sym σ <;> cases h1 : S_sym' σ <;>
      simp only [h0, h1, Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
    · exact BI.sep_mono .rfl htl
    · cases hm
    · cases hm
    · rcases hm with ⟨hlv, hshr⟩; dsimp only; rw [hlv, hshr]; exact BI.sep_mono .rfl htl
  | .projBorrows _ _ _ :: ps, h | .pendingProjLoans _ _ _ :: ps, h
  | .pendingProjBorrows _ _ _ :: ps, h =>
    absProjShrInputs_congr_symCtx_lv_shr' (ps := ps) fun s t r hm => h s t r (.tail _ hm)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjShrOutputs_congr_symCtx_lv_shr' {γt : LLBC.ThreadId} {S_sym S_sym' : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ σ τ R, AbsProj.projBorrows σ τ R ∈ ps →
        (S_sym' σ).map (fun r => (r.lv, r.shrOrig)) = (S_sym σ).map (fun r => (r.lv, r.shrOrig))) →
      absProjShrOutputs (GF := GF) γt S_sym ps ⊢ absProjShrOutputs γt S_sym' ps
  | [], _ => .rfl
  | .projBorrows σ τ R :: ps, h => by
    dsimp only [absProjShrOutputs, projShrAtom]
    have htl := absProjShrOutputs_congr_symCtx_lv_shr' (γt := γt) (ps := ps) fun s t r hm => h s t r (.tail _ hm)
    have hm := h σ τ R (.head _)
    cases h0 : S_sym σ <;> cases h1 : S_sym' σ <;>
      simp only [h0, h1, Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
    · exact BI.sep_mono .rfl htl
    · cases hm
    · cases hm
    · rcases hm with ⟨hlv, hshr⟩; dsimp only; rw [hlv, hshr]; exact BI.sep_mono .rfl htl
  | .projLoans _ _ _ :: ps, h | .pendingProjLoans _ _ _ :: ps, h
  | .pendingProjBorrows _ _ _ :: ps, h =>
    absProjShrOutputs_congr_symCtx_lv_shr' (ps := ps) fun s t r hm => h s t r (.tail _ hm)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMutInputs_congr_symCtx_lv_shr' {γt : LLBC.ThreadId} {S_sym S_sym' : SymCtx} :
    ∀ {ps : List AbsProj} {gbs : List DataVal},
      (∀ σ τ R, AbsProj.projLoans σ τ R ∈ ps →
        (S_sym' σ).map (fun r => (r.lv, r.shrOrig)) = (S_sym σ).map (fun r => (r.lv, r.shrOrig))) →
      absProjMutInputs (GF := GF) γt S_sym ps gbs ⊢ absProjMutInputs γt S_sym' ps gbs
  | [], [], _ | [], _ :: _, _ => .rfl
  | p :: ps, gbs, h => by
    have htl := fun {gbs' : List DataVal} =>
      absProjMutInputs_congr_symCtx_lv_shr' (γt := γt) (ps := ps) (gbs := gbs') fun s t r hm => h s t r (.tail _ hm)
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact htl
    | projLoans σ τ R =>
      dsimp only [absProjMutInputs]
      cases giveBackDataTy? R τ with
      | none => exact htl
      | some _ =>
        cases gbs with
        | nil => exact .rfl
        | cons gb gbs' =>
          dsimp only [projMutAtom]
          have hm := h σ τ R (.head _)
          cases h0 : S_sym σ <;> cases h1 : S_sym' σ <;>
            simp only [h0, h1, Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
          · exact BI.sep_mono .rfl htl
          · cases hm
          · cases hm
          · rcases hm with ⟨hlv, _⟩; dsimp only; rw [hlv]; exact BI.sep_mono .rfl htl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMutOutputs_congr_symCtx_lv_shr' {γt : LLBC.ThreadId} {S_sym S_sym' : SymCtx} :
    ∀ {ps : List AbsProj} {gbs : List DataVal},
      (∀ σ τ R, AbsProj.projBorrows σ τ R ∈ ps →
        (S_sym' σ).map (fun r => (r.lv, r.shrOrig)) = (S_sym σ).map (fun r => (r.lv, r.shrOrig))) →
      absProjMutOutputs (GF := GF) γt S_sym ps gbs ⊢ absProjMutOutputs γt S_sym' ps gbs
  | [], [], _ | [], _ :: _, _ => .rfl
  | p :: ps, gbs, h => by
    have htl := fun {gbs' : List DataVal} =>
      absProjMutOutputs_congr_symCtx_lv_shr' (γt := γt) (ps := ps) (gbs := gbs') fun s t r hm => h s t r (.tail _ hm)
    cases p with
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact htl
    | projBorrows σ τ R =>
      dsimp only [absProjMutOutputs]
      cases giveBackDataTy? R τ with
      | none => exact htl
      | some _ =>
        cases gbs with
        | nil => exact .rfl
        | cons gb gbs' =>
          dsimp only [projMutAtom]
          have hm := h σ τ R (.head _)
          cases h0 : S_sym σ <;> cases h1 : S_sym' σ <;>
            simp only [h0, h1, Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
          · exact BI.sep_mono .rfl htl
          · cases hm
          · cases hm
          · rcases hm with ⟨hlv, _⟩; dsimp only; rw [hlv]; exact BI.sep_mono .rfl htl

theorem OwnAbsEntryNested.congr_symCtx_lv_shr {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hsym : ∀ σ, A.containsProjsSym σ = Bool.true →
      (S_sym' σ).map (fun r => (r.lv, r.shrOrig)) = (S_sym σ).map (fun r => (r.lv, r.shrOrig))) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym' ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn := by
  have hmem_sym : ∀ p ∈ A.projs, p.isPending = Bool.false →
      (S_sym' p.symId).map (fun r => (r.lv, r.shrOrig)) = (S_sym p.symId).map (fun r => (r.lv, r.shrOrig)) :=
    fun p hp hnp => hsym p.symId (by
      simp only [RegionAbs.containsProjsSym, List.any_eq_true]
      exact ⟨p, hp, (AbsProj.containsSym_iff_symId_of_not_pending hnp).mpr rfl⟩)
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld, %hmeta,
      Hraw, Hpsh, Hpmh, Hres, %hfout, Hboth⟩
    isplitl []; · iexact Hag
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []; · ipureintro; exact hmeta
    iframe Hraw Hpsh Hpmh Hres
    isplitl []; · ipureintro; exact hfout
    isplit
    · icases BI.and_elim_l $$ Hboth with Hrel
      iintro %hp %ls_in %hnd Hshr Hraw0 Hpsh0 Hpsi Hpend_s Hch_s HexShrIn
      ihave Hpsi0 := absProjShrInputs_congr_symCtx_lv_shr' (fun σ τ R hm => (hmem_sym (.projLoans σ τ R) hm rfl).symm) $$ Hpsi
      imod Hrel $$ %hp %ls_in %hnd Hshr Hraw0 Hpsh0 Hpsi0 Hpend_s Hch_s HexShrIn with
        ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_out, HexShrOut⟩
      imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
      iframe Hshr_out Hpend_so Hch_out HexShrOut
      iapply (absProjShrOutputs_congr_symCtx_lv_shr' fun σ τ R hm => hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpso
    · icases BI.and_elim_r $$ Hboth with Hfun
      iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
        Hwp Hmut Hpmut Hpend Hch HchShr Hpm Hres0 HexIn HexShrIn Hshr Hraw0 Hpsh0 Hpsi
      ihave Hpmut0 := absProjMutInputs_congr_symCtx_lv_shr' (fun σ τ R hm => (hmem_sym (.projLoans σ τ R) hm rfl).symm) $$ Hpmut
      ihave Hpsi0 := absProjShrInputs_congr_symCtx_lv_shr' (fun σ τ R hm => (hmem_sym (.projLoans σ τ R) hm rfl).symm) $$ Hpsi
      imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
        Hwp Hmut Hpmut0 Hpend Hch HchShr Hpm Hres0 HexIn HexShrIn Hshr Hraw0 Hpsh0 Hpsi0 with
        ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, HchShrOut, Hshr_out, Hpso, Hextra, HexShrOut⟩
      imodintro; iexists allOuts, ls_out; isplitl []; · ipureintro; exact hout
      iframe HΨ Hpend_out HresLoan Hrem HchShrOut Hshr_out Hextra HexShrOut
      isplitl [Hbm]; · iexact Hbm
      isplitl [Hpout]; · iapply (absProjMutOutputs_congr_symCtx_lv_shr' fun σ τ R hm => hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpout
      · iapply (absProjShrOutputs_congr_symCtx_lv_shr' fun σ τ R hm => hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpso
  · exact .rfl

theorem not_isStaticAbsVal_of_lookup_symB {v : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hlk : v.lookup vh = some (.symB σ τ)) (hst : v.isStaticAbsVal = Bool.true) : False := by
  have hpay : ∀ {u : Val} {vh' : ValHole},
      u.lookup vh' = some (.symB σ τ) → u.isStaticShrPayload = Bool.true → False := by
    intro u; induction u with
    | pair a b iha ihb =>
      intro vh' h hp; simp only [LLBCSharp.Val.isStaticShrPayload, Bool.and_eq_true] at hp
      rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ, vh'', rfl⟩
      · cases h
      · rw [Val.lookup_prepend] at h; cases δ <;> try contradiction
        · exact iha h hp.1
        · exact ihb h hp.2
    | left a _ ih | right a _ ih =>
      intro vh' h hp; rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ, vh'', rfl⟩
      · cases h
      · rw [Val.lookup_prepend] at h; cases δ <;> try contradiction
        exact ih h hp
    | loanShr _ a ih =>
      intro vh' h hp; simp only [LLBCSharp.Val.isStaticShrPayload, Bool.and_eq_true] at hp
      rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ, vh'', rfl⟩
      · cases h
      · rw [Val.lookup_prepend] at h; cases δ <;> try contradiction
        exact ih h hp.2
    | lit _ | rawPtr _ _ _ | sym _ _ =>
      intro vh' h _; rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ, _, rfl⟩
      · cases h
      · rw [Val.lookup_prepend] at h; cases δ <;> cases h
    | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
      intro _ _ hp; cases hp
  cases v with
  | loanMut _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ <;> cases hlk
  | loanShr _ v_s =>
    simp only [Val.isStaticAbsVal, Bool.and_eq_true] at hst
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · cases hlk
    · rw [Val.lookup_prepend] at hlk; cases δ <;> try contradiction
      exact hpay hlk hst.2
  | _ => cases hst

theorem OwnAbsEntryNested.update_insideSharedValue_eq {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs} {vals' : List Val}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hL : ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hS : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ)
    (hS_sym : ∀ p ∈ A.projs, p.isPending = Bool.false → S_sym' p.symId = S_sym p.symId)
    (hback : ρ'.getBack A.absId = ρ.getBack A.absId)
    (hmut : regionAbsLoanMutTys { A with vals := vals' } = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys { A with vals := vals' } = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ', ({ A with vals := vals' } : RegionAbs).containsTopBorrowShrRes ℓ' = A.containsTopBorrowShrRes ℓ')
    (hlshr : ∀ ℓ', ({ A with vals := vals' } : RegionAbs).containsLoanShr ℓ' = A.containsLoanShr ℓ')
    (htrip : ∀ ℓ_s p ℓ', NestedShrTriple vals' ℓ_s p ℓ' → NestedShrTriple A.vals ℓ_s p ℓ')
    (hstaticWF : A.isStatic = Bool.true → RegionAbs.staticWFExt A = Bool.true →
      RegionAbs.staticWFExt { A with vals := vals' } = Bool.true) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L' S' S_sym' ρ' ctx q_req f_out { A with vals := vals' } extraOuts extraIn extraShrOuts extraShrIn := by
  have hS_sym' : ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ := fun σ hc => by
    simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
    obtain ⟨p, hp, hps⟩ := hc
    have hnp : p.isPending = Bool.false := by
      cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans,
        AbsProj.isPendingProjBorrows, AbsProj.containsSym]
    have heq : p.symId = σ := ((AbsProj.containsSym_iff_symId_of_not_pending hnp).mp hps).symm
    subst heq; exact hS_sym p hp hnp
  iintro HA
  icases OwnAbsEntryNested.extract_dom $$ HA with ⟨HA, ⟨%hq, _⟩⟩
  ihave HA₁ := (OwnAbsEntryNested.congr_loanMap (GF := GF) (A := A) (L' := L') (fun ℓ hc => hL ℓ hc)).trans
    ((OwnAbsEntryNested.congr_shrCtx (GF := GF) (A := A) (S' := S') (fun ℓ hc => hS ℓ hc)).trans
      ((OwnAbsEntryNested.congr_symCtx (GF := GF) (A := A) hS_sym').trans
        (OwnAbsEntryNested.congr_env (GF := GF) (A := A) hback))) $$ HA
  iapply (OwnAbsEntryNested.congr_abs (GF := GF) (A := A) (A' := { A with vals := vals' })
    rfl hmut hbor hbshr (fun ℓ' hs => (hlshr ℓ').symm ▸ hq ℓ' hs) rfl rfl htrip
    (hstaticWF := hstaticWF)) $$ HA₁

theorem OwnAbsEntryNested.update_insideSharedValue_addBorShr {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs} {vals' : List Val}
    {ℓ_new : Loan} {q_new : ShrFrac}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hL : ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hS : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ)
    (hS_sym : ∀ p ∈ A.projs, p.isPending = Bool.false → S_sym' p.symId = S_sym p.symId)
    (hback : ρ'.getBack A.absId = ρ.getBack A.absId)
    (hmut : regionAbsLoanMutTys { A with vals := vals' } = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys { A with vals := vals' } = regionAbsBorrowMutTys A)
    (hbr_old_f : A.containsTopBorrowShrRes ℓ_new = Bool.false)
    (hbr_new_t : ({ A with vals := vals' } : RegionAbs).containsTopBorrowShrRes ℓ_new = Bool.true)
    (hbshr : ∀ ℓ', ℓ' ≠ ℓ_new → ({ A with vals := vals' } : RegionAbs).containsTopBorrowShrRes ℓ' = A.containsTopBorrowShrRes ℓ')
    (hlshr : ∀ ℓ', ({ A with vals := vals' } : RegionAbs).containsLoanShr ℓ' = A.containsLoanShr ℓ')
    (htrip : ∀ ℓ_s p ℓ', NestedShrTriple vals' ℓ_s p ℓ' → NestedShrTriple A.vals ℓ_s p ℓ')
    (hnotStatic : A.isStatic = Bool.false) :
    let f_out' : FracMap := fun ℓ' => if ℓ' == ℓ_new then some q_new else f_out ℓ'
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ∗
      optShrTok γt L' S' ℓ_new (some q_new) ⊢
      OwnAbsEntryNested γt M L' S' S_sym' ρ' ctx q_req f_out' { A with vals := vals' } extraOuts extraIn extraShrOuts extraShrIn := by
  intro f_out'
  let A' : RegionAbs := { A with vals := vals' }
  have hS_sym' : ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ := fun σ hc => by
    simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
    obtain ⟨p, hp, hps⟩ := hc
    have hnp : p.isPending = Bool.false := by
      cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans,
        AbsProj.isPendingProjBorrows, AbsProj.containsSym]
    have heq : p.symId = σ := ((AbsProj.containsSym_iff_symId_of_not_pending hnp).mp hps).symm
    subst heq; exact hS_sym p hp hnp
  have hcl_of_br : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → A.containsLoan ℓ = Bool.true := fun ℓ hc =>
    regionAbs_containsLoan_of_containsBorrowShrRes hc
  have hnlm : A'.numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A', hmut, regionAbsLoanMutTys_length A]
  have hnbm : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', hbor, regionAbsBorrowMutTys_length A]
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp [RegionAbs.numOutSlots_eq, hnbm, A']
  have hallOut : A'.allOutSlotData = A.allOutSlotData := by
    have hbm_d : A'.borrowsMutData = A.borrowsMutData := by
      dsimp only [RegionAbs.borrowsMutData, A']
      have h1 : (A'.vals.flatMap Val.activeBorrowsMutData) = (regionAbsBorrowMutTys A').map (fun p => (p.1, eraseTyData p.2)) := by
        dsimp only [regionAbsBorrowMutTys]; rw [List.map_flatMap]; congr 1; funext v
        induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, *]
      have h2 : (A.vals.flatMap Val.activeBorrowsMutData) = (regionAbsBorrowMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
        dsimp only [regionAbsBorrowMutTys]; rw [List.map_flatMap]; congr 1; funext v
        induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, *]
      rw [h1, h2, hbor]
    simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.projBorrowsData,
      RegionAbs.pendingProjBorrowsData, hbm_d, A']
  have hallIn : A'.allInSlotData ctx.edgeChildTys = A.allInSlotData ctx.edgeChildTys := by
    have hlm_d : A'.loansMutData = A.loansMutData := by
      dsimp only [RegionAbs.loansMutData, A']
      have h1 : (A'.vals.flatMap Val.activeLoansMutData) = (regionAbsLoanMutTys A').map (fun p => (p.1, eraseTyData p.2)) := by
        dsimp only [regionAbsLoanMutTys]; rw [List.map_flatMap]; congr 1; funext v
        induction v <;> simp [Val.activeLoansMutData, activeLoanMutTys, *]
      have h2 : (A.vals.flatMap Val.activeLoansMutData) = (regionAbsLoanMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
        dsimp only [regionAbsLoanMutTys]; rw [List.map_flatMap]; congr 1; funext v
        induction v <;> simp [Val.activeLoansMutData, activeLoanMutTys, *]
      rw [h1, h2, hmut]
    simp [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.projLoansData,
      RegionAbs.pendingProjLoansData, RegionAbs.childOutSlotData, hlm_d, A']
  iintro ⟨HA, Hnew_tok⟩
  ihave HA₁ := (OwnAbsEntryNested.congr_loanMap (GF := GF) (A := A) (L' := L') hL).trans
    ((OwnAbsEntryNested.congr_shrCtx (GF := GF) (A := A) (S' := S') hS).trans
      ((OwnAbsEntryNested.congr_symCtx (GF := GF) (A := A) hS_sym').trans
        (OwnAbsEntryNested.congr_env (GF := GF) (A := A) hback))) $$ HA
  irevert HA₁
  dsimp only [OwnAbsEntryNested]
  have hA'_notStatic : A'.isStatic = Bool.false := hnotStatic
  rw [hnotStatic, hA'_notStatic]; simp only [Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hlook, %hq, %hdisj, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
  isplitl []
  · iapply (TriplesAddrAgree.mono htrip) $$ Hag
  iexists v_back, rawHeld, appliedTable, iprop(projShrHeld ∗ optShrTok γt L' S' ℓ_new (some q_new)), projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hlook, fun ℓ hs => (hlshr ℓ).symm ▸ hq ℓ hs, hdisj, hex⟩
  isplitl [Hraw]; · iexact Hraw
  isplitl [Hpsh Hnew_tok]; · iframe Hpsh Hnew_tok
  isplitl [Hpmh]; · iexact Hpmh
  isplitl [Hres]; · iexact Hres
  irevert Hinterp; dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  have hfout_ℓ : f_out ℓ_new = none := by
    cases h : f_out ℓ_new with
    | none => rfl
    | some _ => have h1 := hfout ℓ_new; simp [h, hbr_old_f] at h1
  have hdep_eq : (fun ℓ' => if ℓ' == ℓ_new then none else f_out' ℓ') = f_out :=
    funext fun ℓ' => by by_cases he : ℓ' = ℓ_new <;> simp [f_out', he, hfout_ℓ]
  have hfout' : ∀ ℓ, (f_out' ℓ).isSome = A'.containsTopBorrowShrRes ℓ := fun ℓ => by
    dsimp only [A']
    by_cases he : ℓ = ℓ_new
    · subst he; simp [f_out', hbr_new_t]
    · simp only [f_out', beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, hbshr ℓ he, hfout ℓ]
  isplitl []; · ipureintro; exact hfout'
  have hdep_tok : ∀ (ls_out : List Loan), ls_out.Nodup → (∀ ℓ', (f_out ℓ').isSome = Bool.true → ℓ' ∈ ls_out) →
      (optShrTok (GF := GF) γt L' S' ℓ_new (some q_new) ∗ shrTokBag γt L' S' f_out ls_out) ⊢
        ∃ ls_out', ⌜ls_out'.Nodup ∧ ∀ ℓ', (f_out' ℓ').isSome = Bool.true → ℓ' ∈ ls_out'⌝ ∗
          shrTokBag γt L' S' f_out' ls_out' := by
    intro ls_out hnd_out hcov_out
    have hcov_dep : ∀ ℓ', ℓ' ≠ ℓ_new → (f_out' ℓ').isSome = Bool.true → ℓ' ∈ ls_out := fun ℓ' hne hs =>
      hcov_out ℓ' (by simpa [f_out', hne] using hs)
    iintro ⟨Htok0, Hshr_out⟩
    icases (shrTokBag_deposit_opt γt L' S' ℓ_new (f := f_out') hnd_out hcov_dep) $$ [Htok0 Hshr_out] with
      ⟨%hnc_dep, Hbag'⟩
    · simp only [f_out', beq_self_eq_true, ↓reduceIte]; rw [hdep_eq]; iframe Htok0 Hshr_out
    · iexists _; isplitl []; · ipureintro; exact hnc_dep
      · iexact Hbag'
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnc Hshr Hraw0 ⟨Hpsh0, Htok0⟩ Hpsi Hpend_s Hch_s HexShrIn
    imod Hrel $$ %hp %ls_in %hnc Hshr Hraw0 Hpsh0 Hpsi Hpend_s Hch_s HexShrIn with
      ⟨%ls_out, ⟨%hnd_out, %hcov_out⟩, Hshr_out, Hpso, Hpend_so, Hch_out, HexShrOut⟩
    icases (hdep_tok ls_out hnd_out hcov_out) $$ [Htok0 Hshr_out] with ⟨%ls_out', %hnc', Hbag'⟩
    · iframe Htok0 Hshr_out
    imodintro; iexists ls_out'; isplitl []; · ipureintro; exact hnc'
    iframe Hbag' Hpso Hpend_so Hch_out HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch HchShr Hpm Hres0 HexIn HexShrIn Hshr Hraw0 ⟨Hpsh0, Htok0⟩ Hpsi
    have hlen_eq : (A'.allInSlotData ctx.edgeChildTys).length = (A.allInSlotData ctx.edgeChildTys).length := by rw [hallIn]
    have hprojL_eq : A'.projLoansData.length = A.projLoansData.length := rfl
    have hpendL_eq : A'.pendingProjLoansData.length = A.pendingProjLoansData.length := rfl
    have hnin_eq : A'.numInSlots = A.numInSlots := by
      simp [RegionAbs.numInSlots_eq, hnlm, A']
    rw [hlen_eq] at hpre
    irevert Hmut Hpmut Hpend Hch HexIn
    rw [hnlm, hmut, hprojL_eq, hpendL_eq, hnin_eq, hallIn]
    iintro Hmut Hpmut Hpend Hch HexIn
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch HchShr Hpm Hres0 HexIn HexShrIn Hshr Hraw0 Hpsh0 Hpsi with
      ⟨%allOuts, %ls_out, ⟨%hret, %hnd_out, %hcov_out⟩, HΨ, Hout, Hpout, Hpend_out, HresLoan, Hrem, HchShrOut, Hshr_out, Hpso, Hextra, HexShrOut⟩
    icases (hdep_tok ls_out hnd_out hcov_out) $$ [Htok0 Hshr_out] with ⟨%ls_out', %hnc', Hbag'⟩
    · iframe Htok0 Hshr_out
    imodintro; iexists allOuts, ls_out'
    isplitl []; · ipureintro; exact ⟨by rw [hallOut]; exact hret, hnc'⟩
    irevert Hout Hpout Hpend_out Hrem
    rw [hallOut, hnout, hnbm, hbor]
    iintro Hout Hpout Hpend_out Hrem
    iframe HΨ Hout Hpout Hpend_out HresLoan Hrem HchShrOut Hbag' Hpso Hextra HexShrOut

private theorem AbsProj.expandSymPair_isPending {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} (p : AbsProj)
    (hp : p.isPending = Bool.false) :
    ∀ q ∈ AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁ p, q.isPending = Bool.false := by
  intro q hq
  cases p with
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
  | projBorrows _ _ _ =>
    simp only [AbsProj.expandSymPair, List.mem_singleton] at hq; subst hq; rfl
  | projLoans s t R =>
    cases t <;> simp only [AbsProj.expandSymPair] at hq
    case pair a b =>
      split at hq
      · rcases List.mem_append.mp hq with h0 | h1
        · split at h0 <;> simp only [List.mem_singleton, List.not_mem_nil] at h0; subst h0; rfl
        · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1; subst h1; rfl
      · simp only [List.mem_singleton] at hq; subst hq; rfl
    all_goals (simp only [List.mem_singleton] at hq; subst hq; rfl)

private theorem AbsProj.expandSymRef_isPending {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} (p : AbsProj)
    (hp : p.isPending = Bool.false) :
    ∀ q ∈ AbsProj.expandSymRef σ σ₀ r τ₀ p, q.isPending = Bool.false := by
  intro q hq
  cases p with
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
  | projBorrows _ _ _ =>
    simp only [AbsProj.expandSymRef, List.mem_singleton] at hq; subst hq; rfl
  | projLoans s t R =>
    cases t <;> simp only [AbsProj.expandSymRef] at hq
    case ref ρ' τ' =>
      split at hq
      · split at hq <;> simp only [List.mem_singleton, List.not_mem_nil] at hq; subst hq; rfl
      · simp only [List.mem_singleton] at hq; subst hq; rfl
    all_goals (simp only [List.mem_singleton] at hq; subst hq; rfl)

private theorem absProj_expandSymPair_pending_loans_only (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) :
    ∀ s t R, ∀ q ∈ AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁ (.projLoans s t R),
      q.isPendingProjLoans = Bool.false ∧ q.isPendingProjBorrows = Bool.false := by
  intro s t R q hq
  have hp := AbsProj.expandSymPair_isPending (σ := σ) (σ₀ := σ₀) (σ₁ := σ₁) (τ₀ := τ₀) (τ₁ := τ₁)
    (.projLoans s t R) rfl q hq
  cases q <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]

private theorem absProj_expandSymRef_pending_loans_only (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) :
    ∀ s t R, ∀ q ∈ AbsProj.expandSymRef σ σ₀ r τ₀ (.projLoans s t R),
      q.isPendingProjLoans = Bool.false ∧ q.isPendingProjBorrows = Bool.false := by
  intro s t R q hq
  have hp := AbsProj.expandSymRef_isPending (σ := σ) (σ₀ := σ₀) (r := r) (τ₀ := τ₀)
    (.projLoans s t R) rfl q hq
  cases q <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]

theorem OwnAbsEntryNested.expandSymPair {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {v₀ v₁ : LLBC.Val} {shr₀ shr₁ : ShrList} {isOwn : Bool} {backA : BackClosure Eff}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hS_old : S_sym σ = some (if isOwn then .owned (.pair v₀ v₁) (shr₀ ++ shr₁)
      else .shared (.pair v₀ v₁) (shr₀ ++ shr₁)))
    (hc₀ : splitShrFor τ₀ v₀ (shr₀ ++ shr₁) = some (shr₀, shr₁))
    (hS₀ : ∃ r₀ : SymReal, S_sym' σ₀ = some r₀ ∧ r₀.lv = v₀ ∧ r₀.shrOrig = shr₀)
    (hS₁ : ∃ r₁ : SymReal, S_sym' σ₁ = some r₁ ∧ r₁.lv = v₁ ∧ r₁.shrOrig = shr₁)
    (hS_other : ∀ p ∈ A.projs, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hproj_pair : ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → EqUpToRegions τ' (.pair τ₀ τ₁))
    (hno_pb : ∀ τ' R, AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hnd_in : A.inSlotData.Nodup)
    (hnd_in' : (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).inSlotData.Nodup)
    (hne₀ : σ₀ ≠ σ) (hne₁ : σ₁ ≠ σ)
    (hshr_none₀ : ∀ τ₀' τ₁' R, AbsProj.projLoans σ (.pair τ₀' τ₁') R ∈ A.projs →
      τ₀'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₀ τ₀' v₀)
    (hshr_none₁ : ∀ τ₀' τ₁' R, AbsProj.projLoans σ (.pair τ₀' τ₁') R ∈ A.projs →
      τ₁'.containsAnyRegion R = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R shr₁ τ₁' v₁)
    (hloanChild : ∀ ℓ₁ k₁, ctx.loanChildSlot? ℓ₁ = some k₁ → ∃ pid cid i, k₁ = .childOut pid cid i)
    (hback_old : ρ.getBack A.absId = some backA)
    (hback_new : ρ'.getBack A.absId = some (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A backA)) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym' ρ' ctx q_req f_out (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁) extraOuts extraIn extraShrOuts extraShrIn := by
  let A' := A.expandSymPair σ σ₀ σ₁ τ₀ τ₁
  obtain ⟨r₀, hS₀_eq, hlv₀, hshr₀_eq⟩ := hS₀
  obtain ⟨r₁, hS₁_eq, hlv₁, hshr₁_eq⟩ := hS₁
  have hS_old' : ∃ r_old : SymReal, S_sym σ = some r_old ∧ r_old.lv = .pair v₀ v₁ ∧ r_old.shrOrig = shr₀ ++ shr₁ := by
    rw [hS_old]; cases isOwn <;> exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨r_old, hS_old_eq, hlv_old, hshr_old⟩ := hS_old'
  let f := AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁
  have hf_loans_only : ∀ s t r, AbsProj.projLoans s t r ∈ A.projs →
      ∀ q ∈ f (.projLoans s t r), q.isProjBorrows = Bool.false := by
    intro s t r _ q hq; dsimp only [f, AbsProj.expandSymPair] at hq
    cases t with
    | pair a b =>
      dsimp only at hq; split at hq
      · rcases List.mem_append.mp hq with h0 | h1
        · split at h0 <;> simp only [List.mem_singleton, List.not_mem_nil] at h0; subst h0; rfl
        · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1; subst h1; rfl
      · simp only [List.mem_singleton] at hq; subst hq; rfl
    | _ => simp only [List.mem_singleton] at hq; subst hq; rfl
  have hf_pb : ∀ s t r, AbsProj.projBorrows s t r ∈ A.projs →
      f (.projBorrows s t r) = [.projBorrows s t r] ∧ S_sym' s = S_sym s := fun s t r hm =>
    ⟨rfl, hS_other _ hm rfl (fun heq => hno_pb t r (heq ▸ hm))⟩
  have hppj_eq : A'.pendingProjLoansData = A.pendingProjLoansData := by
    dsimp only [A', RegionAbs.pendingProjLoansData, RegionAbs.expandSymPair]
    exact absPendingProj_flatMap_slotData_eq AbsProj.pendingProjLoansSlotData?
      (fun s t R q hq => by
        have h := (absProj_expandSymPair_pending_loans_only σ σ₀ σ₁ τ₀ τ₁ s t R q hq).1
        cases q <;> simp_all [AbsProj.isPendingProjLoans, AbsProj.pendingProjLoansSlotData?])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpbd_A' : A'.pendingProjBorrowsData = A.pendingProjBorrowsData := by
    dsimp only [A', RegionAbs.pendingProjBorrowsData, RegionAbs.expandSymPair]
    exact absPendingProj_flatMap_slotData_eq AbsProj.pendingProjBorrowsSlotData?
      (fun s t R q hq => by
        have h := (absProj_expandSymPair_pending_loans_only σ σ₀ σ₁ τ₀ τ₁ s t R q hq).2
        cases q <;> simp_all [AbsProj.isPendingProjBorrows, AbsProj.pendingProjBorrowsSlotData?])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hch_eq : A'.childOutSlotData ctx.edgeChildTys = A.childOutSlotData ctx.edgeChildTys := rfl
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length]
    change (regionAbsBorrowMutTys A').length + ((A.projs.flatMap f).filterMap AbsProj.projBorrowsSlotData?).length = _
    have hbv : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
    rw [hbv, filterMap_projBorrows_flatMap_eq_of_projLoans_only
      hf_loans_only (fun s t r hm => (hf_pb s t r hm).1)]
  have hallOut : A'.allOutSlotData = A.allOutSlotData := by
    have hpj : A'.projBorrowsData = A.projBorrowsData := by
      dsimp only [A', RegionAbs.projBorrowsData, RegionAbs.expandSymPair]
      exact filterMap_projBorrows_flatMap_eq_of_projLoans_only
        hf_loans_only (fun s t r hm => (hf_pb s t r hm).1)
    simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData, A', hpj, hpbd_A']
  have hpso_same : absProjShrOutputs (GF := GF) γt S_sym A.projs = absProjShrOutputs γt S_sym' A'.projs :=
    absProjShrOutputs_flatMap_eq_of_projLoans_only (GF := GF) (γt := γt)
      hf_loans_only hf_pb
  have hpout_same : ∀ hvs, absProjMutOutputs (GF := GF) γt S_sym A.projs hvs =
      absProjMutOutputs γt S_sym' A'.projs hvs := fun hvs =>
    absProjMutOutputs_flatMap_eq_of_projLoans_only
      hf_loans_only hf_pb
  have hpend_si : absPendingProjShrInputs (GF := GF) γt ctx A'.projs = absPendingProjShrInputs γt ctx A.projs :=
    absPendingProjShrInputs_flatMap_eq (fun s t R q hq => (absProj_expandSymPair_pending_loans_only σ σ₀ σ₁ τ₀ τ₁ s t R q hq).1)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpend_in : ∀ hvs, absPendingProjInputs (GF := GF) γt ctx A'.projs hvs = absPendingProjInputs γt ctx A.projs hvs :=
    absPendingProjInputs_flatMap_eq (fun s t R q hq => (absProj_expandSymPair_pending_loans_only σ σ₀ σ₁ τ₀ τ₁ s t R q hq).1)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpend_so : absPendingProjShrOutputs (GF := GF) γt M ctx A'.projs = absPendingProjShrOutputs γt M ctx A.projs :=
    absPendingProjShrOutputs_flatMap_eq (fun s t R q hq => (absProj_expandSymPair_pending_loans_only σ σ₀ σ₁ τ₀ τ₁ s t R q hq).2)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpend_out : ∀ tbl hvs, absPendingProjOutputs (GF := GF) γt M ctx tbl A'.projs hvs =
      absPendingProjOutputs γt M ctx tbl A.projs hvs := fun tbl hvs =>
    absPendingProjOutputs_flatMap_eq (fun s t R q hq => (absProj_expandSymPair_pending_loans_only σ σ₀ σ₁ τ₀ τ₁ s t R q hq).2)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs hvs
  dsimp only [OwnAbsEntryNested]
  have hisStatic_pair : (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).isStatic = A.isStatic := rfl
  rw [hisStatic_pair]
  by_cases hs_pair : A.isStatic = Bool.true
  · simp only [hs_pair, ↓reduceIte]
    iintro ⟨#Hag, %_, %_, %hq, %hf, %hwf, %heo, %hei, %heso, %hesi⟩
    have hp := ((RegionAbs.staticWFExt_iff A).mp hwf).1
    have hA_eq : A.expandSymPair σ σ₀ σ₁ τ₀ τ₁ = A := by
      cases A; dsimp only [RegionAbs.expandSymPair] at hp ⊢; subst hp; rfl
    isplitl []; · dsimp only [RegionAbs.expandSymPair]; iexact Hag
    iexists (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A backA)
    ipureintro
    exact ⟨hback_new, hq, hf, by rwa [hA_eq], heo, hei, heso, hesi⟩
  have hns_pair : A.isStatic = Bool.false := Bool.eq_false_iff.mpr hs_pair
  simp only [hns_pair, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hlook, %hq, %hdisj, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
  have hvb : v_back = backA := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  isplitl []; · dsimp only [RegionAbs.expandSymPair]; iexact Hag
  iexists (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A backA), rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hback_new, hq, hdisj, hex⟩
  iframe Hraw Hpsh Hpmh Hres
  -- Transport `InterpAbsNested`
  have hpsi_step : absProjShrInputs (GF := GF) γt S_sym' A'.projs ⊢ absProjShrInputs γt S_sym A.projs := by
    dsimp only [A', RegionAbs.expandSymPair]
    suffices h : ∀ ps : List AbsProj, (∀ p ∈ ps, p ∈ A.projs) →
        absProjShrInputs (GF := GF) γt S_sym' (ps.flatMap f) ⊢ absProjShrInputs γt S_sym ps from
      h A.projs fun _ h => h
    intro ps hsub
    induction ps with
    | nil => exact .rfl
    | cons p ps ih =>
      have ih' := ih fun q hq => hsub q (.tail _ hq)
      have hpA := hsub p (.head _)
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.flatMap_cons]; exact ih'
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]
        by_cases heq : σ' = σ
        · subst σ'
          dsimp only [f, AbsProj.expandSymPair]
          cases hproj_pair τ' R' hpA with | @pair τ₀' τ₁' _ _ heq₀ heq₁ =>
          simp only [beq_self_eq_true, ↓reduceIte]
          iintro Hfull
          icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ Hfull with ⟨H01, Htl⟩
          icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H01 with ⟨H0, H1⟩
          dsimp only [absProjShrInputs, projShrAtom]
          rw [hS_old_eq]; dsimp only; rw [hlv_old, hshr_old]
          have hc₀' : splitShrFor τ₀' v₀ (shr₀ ++ shr₁) = some (shr₀, shr₁) :=
            (splitShrListFor_eq_of_eqUpToRegions _ heq₀ v₀ (shr₀ ++ shr₁)).trans hc₀
          have hL0 : absProjShrInputs (GF := GF) γt S_sym'
              (if τ₀'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₀ τ₀' R'] else []) ⊢
              ProjResShr γt R' shr₀ τ₀' v₀ := by
            cases hnc : τ₀'.containsAnyRegion R' with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hshr_none₀ τ₀' τ₁' R' hpA hnc
            | true => simp only [↓reduceIte, absProjShrInputs, projShrAtom, hS₀_eq, hlv₀, hshr₀_eq]; iintro ⟨H, _⟩; iexact H
          have hL1 : absProjShrInputs (GF := GF) γt S_sym'
              (if τ₁'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₁ τ₁' R'] else []) ⊢
              ProjResShr γt R' shr₁ τ₁' v₁ := by
            cases hnc : τ₁'.containsAnyRegion R' with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hshr_none₁ τ₀' τ₁' R' hpA hnc
            | true => simp only [↓reduceIte, absProjShrInputs, projShrAtom, hS₁_eq, hlv₁, hshr₁_eq]; iintro ⟨H, _⟩; iexact H
          isplitl [H0 H1]
          · iapply (ProjResShr.expandSymPair hc₀').mpr
            isplitl [H0]; · iapply hL0 $$ H0
            · iapply hL1 $$ H1
          · iapply ih' $$ Htl
        · have hstep : f (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [f, AbsProj.expandSymPair, beq_false_of_ne heq]
          rw [hstep, List.singleton_append]
          dsimp only [absProjShrInputs, projShrAtom]
          have hS := hS_other (.projLoans σ' τ' R') hpA rfl heq
          dsimp only [AbsProj.symId] at hS; rw [hS]
          exact BI.sep_mono .rfl ih'
  irevert Hinterp; dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw0 Hpsh0 Hpsi Hpend_s Hch_s HexShrIn
    ihave Hpsi0 : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi]
    · iapply hpsi_step; iexact Hpsi
    irevert Hpend_s Hch_s
    rw [hpend_si, show A'.absId = A.absId from rfl, show A'.waitsOn = A.waitsOn from rfl]
    iintro Hpend_s Hch_s
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw0 Hpsh0 Hpsi0 Hpend_s Hch_s HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_out, HexShrOut⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out
    rw [← hpso_same, hpend_so]; iframe Hpso Hpend_so Hch_out HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in_ls, %hcov_in⟩
      Hwp Hmut Hpmut Hpend Hch HchShr Hpm Hres0 HexIn HexShrIn Hshr Hraw0 Hpsh0 Hpsi
    let inVals := allIns.take A'.inSlotData.length
    let tailVals := allIns.drop A'.inSlotData.length
    have hlen_in_le : A'.inSlotData.length ≤ allIns.length := by
      rw [hlen_rem]; conv => rhs; dsimp only [RegionAbs.allInSlotData]; rw [List.length_append, List.length_append]
      exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
    have hlen_inVals : inVals.length = A'.inSlotData.length := List.length_take_of_le hlen_in_le
    have hlen_tailVals : tailVals.length = A.pendingProjLoansData.length + (A.childOutSlotData ctx.edgeChildTys).length := by
      dsimp only [tailVals]; rw [List.length_drop, hlen_rem]
      conv => lhs; lhs; dsimp only [RegionAbs.allInSlotData]; rw [hppj_eq, hch_eq, List.length_append, List.length_append, Nat.add_assoc]
      exact Nat.add_sub_cancel_left _ _
    let remTable := A'.inSlotData.zip allIns
    let extraTable := A.projs.flatMap (expandSymPairEntry σ σ₀ σ₁ τ₀ τ₁ remTable)
    let fullArgs := A.inSlotData.map (lookupSlotDataVal (extraTable ++ remTable))
    let fullIns := fullArgs ++ tailVals
    have hrem_eq_inVals : remTable = A'.inSlotData.zip inVals := zip_eq_zip_take_left A'.inSlotData allIns
    have hrem_nd : (remTable.map Prod.fst).Nodup := by
      rw [hrem_eq_inVals, List.map_fst_zip (Nat.le_of_eq hlen_inVals.symm)]; exact hnd_in'
    have hextra_disj : ∀ e ∈ extraTable, ∀ k ∈ remTable, e.1 ≠ k.1 := by
      intro e he k hk heq
      obtain ⟨p, hp₀A, hep⟩ := List.mem_flatMap.mp he
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [expandSymPairEntry] at hep
      | projLoans σ' τ' R' =>
        cases τ' with
        | pair τ₀' τ₁' =>
          dsimp only [expandSymPairEntry] at hep; split at hep
          · have hex : ∃ d dv, e = ((SlotKey.symProj σ R', d), dv) := by
              cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;>
                simp only [h0, h1, List.mem_singleton, List.not_mem_nil] at hep
              · exact ⟨_, _, hep⟩
              · exact ⟨_, _, hep⟩
              · exact ⟨_, _, hep⟩
            obtain ⟨d, dv, rfl⟩ := hex
            have hkmem : k.1 ∈ A'.inSlotData := (List.of_mem_zip hk).1
            rw [← heq] at hkmem
            simp only [A', RegionAbs.expandSymPair, RegionAbs.inSlotData, RegionAbs.projLoansData,
              List.mem_append, List.mem_map, List.mem_filterMap] at hkmem
            rcases hkmem with ⟨⟨_, _⟩, _, hkeq⟩ | ⟨q, hq, hqslot⟩
            · cases hkeq
            · obtain ⟨p₀, hp₀, hqp₀⟩ := List.mem_flatMap.mp hq
              cases p₀ with
              | projLoans s₀ t₀ r₀ =>
                cases t₀ with
                | pair a₀ b₀ =>
                  dsimp only [AbsProj.expandSymPair] at hqp₀; split at hqp₀
                  · rcases List.mem_append.mp hqp₀ with h0 | h1
                    · split at h0
                      · simp only [List.mem_singleton] at h0; subst h0
                        simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                        obtain ⟨_, _, hse⟩ := hqslot; cases hse; exact hne₀ rfl
                      · cases h0
                    · split at h1
                      · simp only [List.mem_singleton] at h1; subst h1
                        simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                        obtain ⟨_, _, hse⟩ := hqslot; cases hse; exact hne₁ rfl
                      · cases h1
                  · rename_i hne_s
                    simp only [List.mem_singleton] at hqp₀; subst hqp₀
                    simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                    obtain ⟨_, _, hse⟩ := hqslot; cases hse; exact hne_s (beq_self_eq_true σ)
                | _ =>
                  dsimp only [AbsProj.expandSymPair] at hqp₀
                  simp only [List.mem_singleton] at hqp₀; subst hqp₀
                  simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqslot
                  obtain ⟨_, _, hse⟩ := hqslot; have hs₀ : s₀ = σ := by cases hse; rfl
                  subst hs₀; cases hproj_pair _ r₀ hp₀
              | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                simp only [AbsProj.expandSymPair, List.mem_singleton] at hqp₀; subst hqp₀
                simp [AbsProj.projLoansSlotData?] at hqslot
          · cases hep
        | _ => simp [expandSymPairEntry] at hep
    have hextra_nd : (extraTable.map Prod.fst).Nodup := by
      refine nodup_map_fst_flatMap_single_of_filterMap_nodup (List.nodup_append.mp hnd_in).2.1 ?_ ?_
      · intro p hp e he
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp [expandSymPairEntry] at he
        | projLoans σ' τ' R' =>
          by_cases hs : (σ' == σ) = true
          · have hsc : σ' = σ := beq_iff_eq.mp hs; subst hsc
            cases hproj_pair τ' R' hp with | @pair τ₀' τ₁' _ _ _ _ =>
            dsimp only [expandSymPairEntry] at he; simp only [hs, ↓reduceIte] at he
            dsimp only [AbsProj.projLoansSlotData?]
            cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;>
              simp only [h0, h1, List.mem_singleton, List.not_mem_nil] at he
            · subst he; simp [giveBackDataTy?, h0, h1, combinePairBackTy]
            · subst he; simp [giveBackDataTy?, h0, h1, combinePairBackTy]
            · subst he; simp [giveBackDataTy?, h0, h1, combinePairBackTy]
          · cases τ' with
            | pair _ _ => simp [expandSymPairEntry, hs] at he
            | _ => simp [expandSymPairEntry] at he
      · intro p _
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp [expandSymPairEntry]
        | projLoans σ' τ' R' =>
          cases τ' with
          | pair a b =>
            dsimp only [expandSymPairEntry]
            by_cases hs : (σ' == σ) = true
            · simp only [hs, ↓reduceIte]; cases giveBackDataTy? R' a <;> cases giveBackDataTy? R' b <;> simp
            · simp [hs]
          | _ => simp [expandSymPairEntry]
    have hcomb_nd : ((extraTable ++ remTable).map Prod.fst).Nodup := by
      rw [List.map_append]; exact List.nodup_append.mpr ⟨hextra_nd, hrem_nd, fun k₁ hk₁ k₂ hk₂ heq => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk₁; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hk₂
        exact hextra_disj e he k hk heq⟩
    have hloans_map : (A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).map
        (lookupSlotDataVal (extraTable ++ remTable)) = allIns.take A.numLoansMut := by
      let loans := A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))
      have hlen_l : loans.length = A.numLoansMut := by simp [loans, RegionAbs.loansMutData_length, RegionAbs.numLoansMut]
      have hdisj_l : ∀ x ∈ loans, ∀ e ∈ extraTable, e.1 ≠ x := by
        intro x hx e he heq; obtain ⟨⟨ℓ, _⟩, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨p, _, hep⟩ := List.mem_flatMap.mp he
        cases p with
        | projLoans _ τ' R' =>
          cases τ' with
          | pair τ₀' τ₁' =>
            dsimp only [expandSymPairEntry] at hep; split at hep
            · cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁' <;> simp [h0, h1] at hep
              all_goals (rw [hep] at heq; cases heq)
            · simp at hep
          | _ => simp [expandSymPairEntry] at hep
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp [expandSymPairEntry] at hep
      have h1 : (allIns.take A.numLoansMut).length = loans.length := by
        rw [hlen_l, List.length_take_of_le]
        exact Nat.le_trans (by rw [RegionAbs.inSlotData_length]; exact Nat.le_add_right _ _) hlen_in_le
      have htake_inVals : inVals.take A.numLoansMut = allIns.take A.numLoansMut := by
        dsimp only [inVals]; rw [List.take_take, Nat.min_eq_left (by rw [RegionAbs.inSlotData_length]; exact Nat.le_add_right _ _)]
      have hdrop_inVals : inVals.drop A.numLoansMut = (allIns.drop A.numLoansMut).take A'.projLoansData.length := by
        dsimp only [inVals]; rw [List.drop_take, RegionAbs.inSlotData_length]
        change (allIns.drop A.numLoansMut).take (A'.numLoansMutI + A'.projLoansData.length - A.numLoansMut) = _
        have hnl : A'.numLoansMutI = A.numLoansMut := rfl
        rw [hnl, Nat.add_sub_cancel_left]
      have hrem_split : remTable = loans.zip (allIns.take A.numLoansMut) ++
          A'.projLoansData.zip (inVals.drop A.numLoansMut) := by
        have hzip_lhs : remTable = (loans ++ A'.projLoansData).zip (inVals.take A.numLoansMut ++ inVals.drop A.numLoansMut) := by
          rw [hrem_eq_inVals, List.take_append_drop]; rfl
        rw [hzip_lhs, htake_inVals, List.zip_append h1.symm]
      rw [hrem_split, ← List.append_assoc]
      exact map_lookupSlotDataVal_pfx_zip_append extraTable loans (allIns.take A.numLoansMut)
        (A'.projLoansData.zip (inVals.drop A.numLoansMut)) hdisj_l (List.nodup_append.mp hnd_in).1 h1
    have hdrop_rem : (allIns.drop A.numLoansMut).take A'.projLoansData.length = A'.projLoansData.map (lookupSlotDataVal remTable) := by
      let loans := A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))
      have h1 : (allIns.take A.numLoansMut).length = loans.length := by
        simp only [loans, List.length_map, RegionAbs.loansMutData_length, RegionAbs.numLoansMut]
        rw [List.length_take_of_le (Nat.le_trans (by rw [RegionAbs.inSlotData_length]; exact Nat.le_add_right _ _) hlen_in_le)]
      have htake_inVals : inVals.take A.numLoansMut = allIns.take A.numLoansMut := by
        dsimp only [inVals]; rw [List.take_take, Nat.min_eq_left (by rw [RegionAbs.inSlotData_length]; exact Nat.le_add_right _ _)]
      have hdrop_inVals : inVals.drop A.numLoansMut = (allIns.drop A.numLoansMut).take A'.projLoansData.length := by
        dsimp only [inVals]; rw [List.drop_take, RegionAbs.inSlotData_length]
        change (allIns.drop A.numLoansMut).take (A'.numLoansMutI + A'.projLoansData.length - A.numLoansMut) = _
        have hnl : A'.numLoansMutI = A.numLoansMut := rfl
        rw [hnl, Nat.add_sub_cancel_left]
      have h2 : (inVals.drop A.numLoansMut).length = A'.projLoansData.length := by
        rw [List.length_drop, hlen_inVals, RegionAbs.inSlotData_length]
        change A'.numLoansMutI + A'.projLoansData.length - A.numLoansMut = _
        have hnl : A'.numLoansMutI = A.numLoansMut := rfl
        rw [hnl, Nat.add_sub_cancel_left]
      have hrem_split : remTable = loans.zip (allIns.take A.numLoansMut) ++
          A'.projLoansData.zip (inVals.drop A.numLoansMut) := by
        have hzip_lhs : remTable = (loans ++ A'.projLoansData).zip (inVals.take A.numLoansMut ++ inVals.drop A.numLoansMut) := by
          rw [hrem_eq_inVals, List.take_append_drop]; rfl
        rw [hzip_lhs, htake_inVals, List.zip_append h1.symm]
      rw [hrem_split, ← hdrop_inVals]
      simpa [List.append_nil] using (map_lookupSlotDataVal_pfx_zip_append
        (loans.zip (allIns.take A.numLoansMut)) A'.projLoansData (inVals.drop A.numLoansMut) []
        (fun x hx q hq heq => (List.nodup_append.mp hnd_in').2.2 q.1 (List.of_mem_zip hq).1 x hx heq)
        (List.nodup_append.mp hnd_in').2.1 h2).symm
    have hpmut_step : ∀ ps : List AbsProj, (∀ p ∈ ps, p ∈ A.projs) →
        absProjMutInputs (GF := GF) γt S_sym' (ps.flatMap f)
          ((ps.flatMap f).filterMap AbsProj.projLoansSlotData? |>.map (lookupSlotDataVal remTable)) ⊢
        absProjMutInputs γt S_sym ps
          ((ps.filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable))) := by
      intro ps hsub
      induction ps with
      | nil => exact .rfl
      | cons p ps ih =>
        have ih' := ih fun q hq => hsub q (.tail _ hq)
        have hpA := hsub p (.head _)
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih'
        | projLoans σ' τ' R' =>
          rw [List.flatMap_cons]
          by_cases heq : σ' = σ
          · subst σ'; dsimp only [f, AbsProj.expandSymPair]
            cases hproj_pair τ' R' hpA with | @pair τ₀' τ₁' _ _ _ _ =>
            simp only [beq_self_eq_true, ↓reduceIte]
            cases h0 : giveBackDataTy? R' τ₀' <;> cases h1 : giveBackDataTy? R' τ₁'
            · have hgb : giveBackDataTy? R' (.pair τ₀' τ₁') = none := by simp [giveBackDataTy?, h0, h1, combinePairBackTy]
              simp only [absProjMutInputs, List.filterMap_cons, AbsProj.projLoansSlotData?, hgb, Option.map_none]
              have hsplit_pm : absProjMutInputs (GF := GF) γt S_sym'
                  (((if τ₀'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                    (if τ₁'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₁ τ₁' R'] else [])) ++ ps.flatMap f)
                  (((((if τ₀'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                      (if τ₁'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₁ τ₁' R'] else [])) ++
                      ps.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) =
                  absProjMutInputs γt S_sym' (ps.flatMap f)
                    (((ps.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) := by
                by_cases hc0 : τ₀'.containsAnyRegion R' = Bool.true <;>
                  by_cases hc1 : τ₁'.containsAnyRegion R' = Bool.true <;>
                  simp [hc0, hc1, absProjMutInputs, AbsProj.projLoansSlotData?, h0, h1]
              rw [hsplit_pm]; exact ih'
            · rename_i d₁
              have hc1 := containsAnyRegion_of_giveBackDataTy?_some h1
              have hgb : giveBackDataTy? R' (.pair τ₀' τ₁') = some d₁ := by simp [giveBackDataTy?, h0, h1, combinePairBackTy]
              have hmem_ex : ((SlotKey.symProj σ R', d₁), lookupSlotDataVal remTable (.symProj σ₁ R', d₁)) ∈ extraTable :=
                List.mem_flatMap.mpr ⟨.projLoans σ (.pair τ₀' τ₁') R', hpA, by simp [expandSymPairEntry, h0, h1]⟩
              have hlu := lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)
              have hlhs : absProjMutInputs (GF := GF) γt S_sym'
                  (((if τ₀'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                    (if τ₁'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₁ τ₁' R'] else [])) ++ ps.flatMap f)
                  (((((if τ₀'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                      (if τ₁'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₁ τ₁' R'] else [])) ++
                      ps.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) =
                  iprop(projMutAtom γt S_sym' σ₁ τ₁' R' (lookupSlotDataVal remTable (.symProj σ₁ R', d₁)) ∗
                    absProjMutInputs γt S_sym' (ps.flatMap f)
                      (((ps.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable))) := by
                by_cases hc0 : τ₀'.containsAnyRegion R' = Bool.true <;>
                  simp [hc0, hc1, absProjMutInputs, AbsProj.projLoansSlotData?, h0, h1]
              rw [hlhs]; simp only [absProjMutInputs, List.filterMap_cons, List.map_cons, AbsProj.projLoansSlotData?, hgb, Option.map_some]
              rw [hlu]; dsimp only [projMutAtom]; rw [hS₁_eq]; dsimp only; rw [hlv₁, hS_old_eq]; dsimp only; rw [hlv_old, ProjResMut.expandSymPair_none_some h0 h1]
              exact BI.sep_mono .rfl ih'
            · rename_i d₀
              have hc0 := containsAnyRegion_of_giveBackDataTy?_some h0
              have hgb : giveBackDataTy? R' (.pair τ₀' τ₁') = some d₀ := by simp [giveBackDataTy?, h0, h1, combinePairBackTy]
              have hmem_ex : ((SlotKey.symProj σ R', d₀), lookupSlotDataVal remTable (.symProj σ₀ R', d₀)) ∈ extraTable :=
                List.mem_flatMap.mpr ⟨.projLoans σ (.pair τ₀' τ₁') R', hpA, by simp [expandSymPairEntry, h0, h1]⟩
              have hlu := lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)
              have hlhs : absProjMutInputs (GF := GF) γt S_sym'
                  (((if τ₀'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                    (if τ₁'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₁ τ₁' R'] else [])) ++ ps.flatMap f)
                  (((((if τ₀'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₀ τ₀' R'] else []) ++
                      (if τ₁'.containsAnyRegion R' = Bool.true then [AbsProj.projLoans σ₁ τ₁' R'] else [])) ++
                      ps.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable)) =
                  iprop(projMutAtom γt S_sym' σ₀ τ₀' R' (lookupSlotDataVal remTable (.symProj σ₀ R', d₀)) ∗
                    absProjMutInputs γt S_sym' (ps.flatMap f)
                      (((ps.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable))) := by
                by_cases hc1 : τ₁'.containsAnyRegion R' = Bool.true <;>
                  simp [hc0, hc1, absProjMutInputs, AbsProj.projLoansSlotData?, h0, h1]
              rw [hlhs]; simp only [absProjMutInputs, List.filterMap_cons, List.map_cons, AbsProj.projLoansSlotData?, hgb, Option.map_some]
              rw [hlu]; dsimp only [projMutAtom]; rw [hS₀_eq]; dsimp only; rw [hlv₀, hS_old_eq]; dsimp only; rw [hlv_old, ProjResMut.expandSymPair_some_none h0 h1]
              exact BI.sep_mono .rfl ih'
            · rename_i d₀ d₁
              have hc0 := containsAnyRegion_of_giveBackDataTy?_some h0
              have hc1 := containsAnyRegion_of_giveBackDataTy?_some h1
              have hgb : giveBackDataTy? R' (.pair τ₀' τ₁') = some (.pair d₀ d₁) := by simp [giveBackDataTy?, h0, h1, combinePairBackTy]
              simp only [hc0, hc1, ↓reduceIte, List.cons_append, List.nil_append, List.filterMap_cons, List.map_cons,
                AbsProj.projLoansSlotData?, Option.map_some, absProjMutInputs, h0, h1, hgb]
              have hmem_ex : ((SlotKey.symProj σ R', DataTy.pair d₀ d₁), DataVal.pair
                  (lookupSlotDataVal remTable (.symProj σ₀ R', d₀))
                  (lookupSlotDataVal remTable (.symProj σ₁ R', d₁))) ∈ extraTable :=
                List.mem_flatMap.mpr ⟨.projLoans σ (.pair τ₀' τ₁') R', hpA, by simp [expandSymPairEntry, h0, h1]⟩
              rw [lookupSlotDataVal_of_mem_nodup hcomb_nd (List.mem_append_left _ hmem_ex)]
              dsimp only [projMutAtom]; rw [hS₀_eq]; dsimp only; rw [hlv₀, hS₁_eq]; dsimp only; rw [hlv₁, hS_old_eq]; dsimp only; rw [hlv_old, ProjResMut.expandSymPair_some_some h0 h1]
              exact BI.sep_assoc.2.trans (BI.sep_mono .rfl ih')
          · have hstep : f (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
              cases τ' <;> simp [f, AbsProj.expandSymPair, beq_false_of_ne heq]
            rw [hstep, List.singleton_append]
            dsimp only [List.filterMap_cons, AbsProj.projLoansSlotData?, absProjMutInputs]
            cases hgb : giveBackDataTy? R' τ' with
            | none => simp only [Option.map_none]; exact ih'
            | some d' =>
              simp only [Option.map_some, List.map_cons, projMutAtom]
              have hdisj_ex : ∀ e ∈ extraTable, e.1 ≠ (SlotKey.symProj σ' R', d') := by
                intro e he heq_k; obtain ⟨q, _, hqe⟩ := List.mem_flatMap.mp he
                cases q with
                | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [expandSymPairEntry] at hqe
                | projLoans _ t₀ r₀ =>
                  cases t₀ with
                  | pair a₀ b₀ =>
                    dsimp only [expandSymPairEntry] at hqe; split at hqe
                    · cases h0 : giveBackDataTy? r₀ a₀ <;> cases h1 : giveBackDataTy? r₀ b₀ <;>
                        simp only [h0, h1, List.mem_singleton, List.not_mem_nil] at hqe
                      all_goals (subst hqe; exact heq (by cases heq_k; rfl))
                    · simp at hqe
                  | _ => simp [expandSymPairEntry] at hqe
              rw [lookupSlotDataVal_append_left extraTable remTable _ hdisj_ex]
              have hS := hS_other (.projLoans σ' τ' R') hpA rfl heq
              dsimp only [AbsProj.symId] at hS; rw [hS]
              exact BI.sep_mono .rfl ih'
    have hlen_fullArgs : fullArgs.length = A.inSlotData.length := by simp [fullArgs, RegionAbs.inSlotData]
    have hlen_full : fullIns.length = (A.allInSlotData ctx.edgeChildTys).length := by
      dsimp only [fullIns]; rw [List.length_append, hlen_fullArgs, hlen_tailVals]
      conv => rhs; dsimp only [RegionAbs.allInSlotData]; rw [List.length_append, List.length_append, Nat.add_assoc]
    have htake_full : fullIns.take A.numLoansMut = allIns.take A.numLoansMut := by
      dsimp only [fullIns]
      rw [List.take_append_of_le_length (by rw [hlen_fullArgs, RegionAbs.inSlotData_length]; exact Nat.le_add_right _ _)]
      simp only [fullArgs, List.map_append]
      rw [List.take_append_of_le_length (by simp [List.length_map, RegionAbs.loansMutData_length, RegionAbs.numLoansMut]),
        List.take_of_length_le (by simp [List.length_map, RegionAbs.loansMutData_length, RegionAbs.numLoansMut])]
      exact hloans_map
    have hdrop_full : (fullIns.drop A.numLoansMut).take A.projLoansData.length =
        (A.projs.filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal (extraTable ++ remTable)) := by
      have hl : (fullArgs.drop A.numLoansMut).length = A.projLoansData.length := by
        rw [List.length_drop, hlen_fullArgs, RegionAbs.inSlotData_length]
        change A.numLoansMutI + A.projLoansData.length - A.numLoansMutI = _; exact Nat.add_sub_cancel_left _ _
      dsimp only [fullIns]
      rw [List.drop_append_of_le_length (by rw [hlen_fullArgs, RegionAbs.inSlotData_length]; exact Nat.le_add_right _ _),
        List.take_append_of_le_length (Nat.le_of_eq hl.symm), List.take_of_length_le (Nat.le_of_eq hl)]
      simp only [fullArgs, List.map_append]
      rw [List.drop_append_of_le_length (by simp [List.length_map, RegionAbs.loansMutData_length, RegionAbs.numLoansMut]),
        List.drop_of_length_le (by simp [List.length_map, RegionAbs.loansMutData_length, RegionAbs.numLoansMut]), List.nil_append]
      rfl
    have hwp' : wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A backA allIns = backA fullIns := rfl
    irevert Hwp; rw [hwp']; iintro Hwp
    have hmut_eq : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A') (allIns.take A'.numLoansMut) nestedIns =
        absMutLoanInputsNested γt L (regionAbsLoanMutTys A) (fullIns.take A.numLoansMut) nestedIns := by
      have hnl : A'.numLoansMut = A.numLoansMut := rfl
      have hml : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := rfl
      rw [hnl, hml, htake_full]
    irevert Hmut; rw [hmut_eq]; iintro Hmut0
    have hA'_nlm : A'.numLoansMut = A.numLoansMut := rfl
    have hdrop_rem' : (allIns.drop A.numLoansMut).take A'.projLoansData.length =
        ((A.projs.flatMap f).filterMap AbsProj.projLoansSlotData?).map (lookupSlotDataVal remTable) :=
      hdrop_rem
    irevert Hpmut; rw [hA'_nlm, hdrop_rem']
    dsimp only [A', RegionAbs.expandSymPair]
    iintro Hpmut_in
    ihave Hpmut0 := (hpmut_step A.projs fun _ h => h) $$ Hpmut_in
    irevert Hpmut0; rw [← hdrop_full]; iintro Hpmut0
    ihave Hpsi0 : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi]
    · dsimp only [A', RegionAbs.expandSymPair] at hpsi_step
      iapply hpsi_step; iexact Hpsi
    have hdrop_in_A : fullIns.drop A.numInSlots = tailVals := by
      dsimp only [fullIns]
      rw [show A.numInSlots = fullArgs.length by rw [hlen_fullArgs, RegionAbs.inSlotData_length, RegionAbs.numInSlots_eq]; rfl,
        List.drop_left]
    have hdrop_in_A' : allIns.drop A'.numInSlots = tailVals := by
      dsimp only [tailVals]; rw [RegionAbs.inSlotData_length, RegionAbs.numInSlots_eq]; rfl
    have hppj' := hppj_eq
    have hpend_in' := hpend_in
    have hdrop_in_A'_unfold := hdrop_in_A'
    dsimp only [A', RegionAbs.expandSymPair] at hppj' hpend_in' hdrop_in_A'_unfold
    have hdrop_tail_A : fullIns.drop (A.numInSlots + A.pendingProjLoansData.length) = tailVals.drop A.pendingProjLoansData.length := by
      have h := congrArg (List.drop A.pendingProjLoansData.length) hdrop_in_A
      rw [List.drop_drop] at h; exact h
    have hdrop_tail_A' : allIns.drop ((A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).numInSlots + (A.expandSymPair σ σ₀ σ₁ τ₀ τ₁).pendingProjLoansData.length) =
        tailVals.drop A.pendingProjLoansData.length := by
      have h := congrArg (List.drop A'.pendingProjLoansData.length) hdrop_in_A'
      rw [List.drop_drop] at h; rw [← hppj_eq]; exact h
    dsimp only [RegionAbs.expandSymPair] at hdrop_tail_A'
    ihave Hpend0 : absPendingProjInputs (GF := GF) γt ctx A.projs ((fullIns.drop A.numInSlots).take A.pendingProjLoansData.length) $$ [Hpend]
    · rw [hdrop_in_A]; irevert Hpend
      rw [hdrop_in_A'_unfold, hppj', hpend_in']; iintro Hpend; iexact Hpend
    ihave Hch0 : absChildOutInputs ctx A.absId A.waitsOn (fullIns.drop (A.numInSlots + A.pendingProjLoansData.length)) $$ [Hch]
    · rw [hdrop_tail_A]; irevert Hch; rw [hdrop_tail_A']; iintro Hch; iexact Hch
    have hzip_tail_A' : (A'.allInSlotData ctx.edgeChildTys).zip allIns =
        A'.inSlotData.zip inVals ++ (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).zip tailVals := by
      dsimp only [RegionAbs.allInSlotData]
      rw [hppj_eq, hch_eq, List.append_assoc, show allIns = inVals ++ tailVals from (List.take_append_drop _ _).symm,
        List.zip_append hlen_inVals.symm]
    have hzip_tail_A : (A.allInSlotData ctx.edgeChildTys).zip fullIns =
        A.inSlotData.zip fullArgs ++ (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).zip tailVals := by
      dsimp only [RegionAbs.allInSlotData, fullIns]
      rw [List.append_assoc, List.zip_append hlen_fullArgs.symm]
    have hcongr_ex : extraInsEval ctx A.absId extraIn (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) =
        extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip fullIns) := by
      refine extraInsEval_congr_table ctx A.absId fun p _ => ?_
      dsimp only [extractChildVals]; refine List.map_congr_left fun x hx => ?_
      rw [List.mem_mapIdx] at hx; obtain ⟨i, _, _, rfl⟩ := hx
      rw [hzip_tail_A', hzip_tail_A]
      exact lookupSlotDataVal_append_childOut'
        (inSlotData_no_childOut' A' inVals p.1 A.absId i) (inSlotData_no_childOut' A fullArgs p.1 A.absId i)
    dsimp only [A', RegionAbs.expandSymPair] at hcongr_ex
    irevert HexIn; rw [hcongr_ex]; iintro HexIn0
    imod Hfun $$ %fullIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen_full, hnd_in_ls, hcov_in⟩
      Hwp Hmut0 Hpmut0 Hpend0 Hch0 HchShr Hpm Hres0 HexIn0 HexShrIn Hshr Hraw0 Hpsh0 Hpsi0 with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hkp, Hpout, Hpend_out, HresLoan, Hrem, HchShrOut, Hshr_out, Hpso, Hextra, HexShrOut⟩
    imodintro; iexists allOuts, ls_out
    have hchild_id : (ctx.childTys A'.absId).length = (ctx.childTys A.absId).length := rfl
    have hbor_tys_eq : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
    have hnb_eq : A'.numBorrowsMut = A.numBorrowsMut := rfl
    have hmut_tys_eq : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := rfl
    have hnl_eq : A'.numLoansMut = A.numLoansMut := rfl
    have hallOut' := hallOut
    have hnout' := hnout
    have hpend_out' := hpend_out
    have hpout_same' := hpout_same
    have hpso_same' := hpso_same
    dsimp only [A', RegionAbs.expandSymPair] at hallOut' hnout' hbor_tys_eq hnb_eq hmut_tys_eq hpend_out' hpout_same' hpso_same'
    isplitl []; · ipureintro; rw [hallOut']; exact hout
    have hpend_tbl : absPendingProjOutputs (GF := GF) γt M ctx
        (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip fullIns) A.projs
        ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) =
        absPendingProjOutputs γt M ctx
        (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) A.projs
        ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) := by
      refine absPendingProjOutputs_congr_inTable fun _ _ _ k_s _ hk => ?_
      obtain ⟨pid, cid, i, rfl⟩ := hloanChild _ _ hk
      rw [hzip_tail_A, hzip_tail_A']
      exact lookupSlotDataVal_append_childOut'
        (inSlotData_no_childOut' A' inVals pid cid i) (inSlotData_no_childOut' A fullArgs pid cid i)
    dsimp only [A', RegionAbs.expandSymPair] at hpend_tbl
    rw [hallOut', hnout', hnb_eq, hmut_tys_eq, htake_full]
    iframe HΨ HresLoan Hrem HchShrOut Hshr_out Hextra HexShrOut
    isplitl [Hkp]
    · rw [hbor_tys_eq]; iexact Hkp
    isplitl [Hpout]; · rw [← hpout_same']; iexact Hpout
    isplitl [Hpend_out]; · rw [hpend_out', hpend_tbl]; iexact Hpend_out
    · rw [← hpso_same']; iexact Hpso

theorem OwnAbsEntryNested.expandSymRefMut {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {pre suf : List AbsProj} {σ : SymId} {r : RegionVar} {τ₀ : Ty} {R_reg : List RegionVar}
    {ℓ : Loan} {ℓ_pl : LLBC.Loan} {v_in : LLBC.Val} {r_sym : SymReal} {backA : BackClosure Eff}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hprojs : A.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf)
    (hmemReg : r ∈ R_reg)
    (hnoBor : τ₀.hasBorrows = Bool.false)
    (hS_old : S_sym σ = some r_sym)
    (hlv : r_sym.lv = .borrowMut ℓ_pl v_in)
    (hL_new : L' ℓ = ℓ_pl)
    (hL_old : ∀ ℓ', A.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ')
    (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R_reg))
    (hnd_in' : ({ A with vals := A.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf }).inSlotData.Nodup)
    (hloanChild : ∀ ℓ₁ k₁, ctx.loanChildSlot? ℓ₁ = some k₁ → ∃ pid cid i, k₁ = .childOut pid cid i)
    (hback_old : ρ.getBack A.absId = some backA)
    (hback_new : ρ'.getBack A.absId =
      some (wrapBackExpandRefMut σ R_reg ℓ τ₀ A { A with vals := A.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf } backA)) :
    let A' := { A with vals := A.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf }
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L' S S_sym ρ' ctx q_req f_out A' extraOuts extraIn extraShrOuts extraShrIn := by
  intro A'
  have hnon : isNestedMutSlot τ₀ = Bool.false := by simp [isNestedMutSlot, hnoBor]
  have hnoRef : τ₀.hasRef = Bool.false := Ty.hasRef_eq_false_of_hasBorrows_false hnoBor
  have hmut_tys_A' : regionAbsLoanMutTys A' = regionAbsLoanMutTys A ++ [(ℓ, τ₀)] := by
    simp [A', regionAbsLoanMutTys, List.flatMap_append, activeLoanMutTys]
  have hbor_tys_A' : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := by
    simp [A', regionAbsBorrowMutTys, List.flatMap_append, activeBorrowMutTys]
  have hnlm_A' : A'.numLoansMut = A.numLoansMut + 1 := by
    rw [← regionAbsLoanMutTys_length A', hmut_tys_A', List.length_append, List.length_singleton, regionAbsLoanMutTys_length A]
  have hnbm_A' : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', hbor_tys_A', regionAbsBorrowMutTys_length A]
  have hbshr_A' : ∀ ℓ', A'.containsTopBorrowShrRes ℓ' = A.containsTopBorrowShrRes ℓ' := fun ℓ' => by
    simp [A', RegionAbs.containsTopBorrowShrRes, List.any_append, Val.containsTopBorrowShrRes]
  have hgb : giveBackDataTy? R_reg (.refMut r τ₀) = some (eraseTyData τ₀) := by
    simp [giveBackDataTy?, hmemReg]
  have hppj_eq : A'.pendingProjLoansData = A.pendingProjLoansData := by
    simp only [RegionAbs.pendingProjLoansData, A', hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.pendingProjLoansSlotData?, List.filterMap_nil, List.append_nil]
  have hch_eq : A'.childOutSlotData ctx.edgeChildTys = A.childOutSlotData ctx.edgeChildTys := rfl
  have hpb_A' : A'.projBorrowsData = A.projBorrowsData := by
    simp only [RegionAbs.projBorrowsData, A', hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.projBorrowsSlotData?, List.filterMap_nil, List.append_nil]
  have hpbd_A' : A'.pendingProjBorrowsData = A.pendingProjBorrowsData := by
    simp only [RegionAbs.pendingProjBorrowsData, A', hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.pendingProjBorrowsSlotData?, List.filterMap_nil, List.append_nil]
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, hnbm_A']; dsimp only [RegionAbs.projBorrowsData] at hpb_A' ⊢; rw [hpb_A']
  have hallOut : A'.allOutSlotData = A.allOutSlotData := by
    have hbm : A'.borrowsMutData = A.borrowsMutData := by
      simp [A', RegionAbs.borrowsMutData, List.flatMap_append, Val.activeBorrowsMutData]
    simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, hbm, hpb_A', hpbd_A']
  dsimp only [OwnAbsEntryNested]
  have hisStatic_mut : A'.isStatic = A.isStatic := rfl
  rw [hisStatic_mut]
  by_cases hs_mut : A.isStatic = Bool.true
  · simp only [hs_mut, ↓reduceIte]
    iintro ⟨_, %_, _, _, _, %hwf, _⟩
    have hp := ((RegionAbs.staticWFExt_iff A).mp hwf).1
    rw [hprojs] at hp; simp at hp
  have hns_mut : A.isStatic = Bool.false := Bool.eq_false_iff.mpr hs_mut
  simp only [hns_mut, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hlook, %hq, %hdisj, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
  have hvb : v_back = backA := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  isplitl []
  · iapply (TriplesAddrAgree.transfer fun ℓ_s p ℓ' hT => by
      have hnt : NestedShrTriple A.vals ℓ_s p ℓ' := by
        rcases hT with ⟨v, hv, htv⟩; simp only [A', List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl; exact ⟨v, hv, htv⟩; simp [valShrTriples] at htv
      exact ⟨ℓ_s, ℓ', hnt, hL_old ℓ_s (NestedShrTriple.regionAbs_containsLoan hnt).1,
        hL_old ℓ' (NestedShrTriple.regionAbs_containsLoan hnt).2, rfl⟩) $$ Hag
  iexists (wrapBackExpandRefMut σ R_reg ℓ τ₀ A A' backA), rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []
  · ipureintro; refine ⟨hback_new, fun ℓ' hs => ?_, hdisj, hex⟩
    have hq_mem := hq ℓ' hs; dsimp only [RegionAbs.containsLoanShr] at hq_mem
    simp [A', RegionAbs.containsLoanShr, List.any_append, hq_mem]
  iframe Hraw Hpsh Hpmh Hres
  -- Transport `InterpAbsNested`
  let loansA := A.loansMutData.map (fun (ℓ', τ') => (SlotKey.loan ℓ', τ'))
  let preSlots := pre.filterMap AbsProj.projLoansSlotData?
  let sufSlots := suf.filterMap AbsProj.projLoansSlotData?
  have hlen_loansA : loansA.length = A.numLoansMut := by simp [loansA, RegionAbs.loansMutData_length, RegionAbs.numLoansMut]
  have hin_A : A.inSlotData = loansA ++ preSlots ++ [(SlotKey.symProj σ R_reg, eraseTyData τ₀)] ++ sufSlots := by
    simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.projLoansSlotData?, hgb, Option.map_some, List.filterMap_nil, loansA, preSlots, sufSlots, List.append_assoc]
  have hin_A' : A'.inSlotData = loansA ++ [(SlotKey.loan ℓ, eraseTyData τ₀)] ++ (preSlots ++ sufSlots) := by
    simp only [A', RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData, List.flatMap_append,
      List.flatMap_cons, Val.activeLoansMutData, List.flatMap_nil,
      List.map_append, List.map_cons, List.map_nil, List.filterMap_append, List.nil_append, loansA, preSlots, sufSlots, List.append_assoc]
  have hnot_slot : (SlotKey.symProj σ R_reg, eraseTyData τ₀) ∉ loansA ++ (preSlots ++ sufSlots) := by
    intro hm; simp only [List.mem_append] at hm
    rcases hm with h1 | h2 | h2
    · obtain ⟨⟨_, _⟩, _, he⟩ := List.mem_map.mp h1; cases he
    · obtain ⟨p, hp, hsp⟩ := List.mem_filterMap.mp h2
      cases p with
      | projLoans σ₁ τ₁ R₁ =>
        simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsp
        obtain ⟨_, _, he⟩ := hsp; have hk := SlotKey.symProj.inj (congrArg Prod.fst he)
        exact huniqSlot (.projLoans σ₁ τ₁ R₁) (List.mem_append_left _ hp) ⟨rfl, hk.1, hk.2⟩
      | _ => simp [AbsProj.projLoansSlotData?] at hsp
    · obtain ⟨p, hp, hsp⟩ := List.mem_filterMap.mp h2
      cases p with
      | projLoans σ₁ τ₁ R₁ =>
        simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsp
        obtain ⟨_, _, he⟩ := hsp; have hk := SlotKey.symProj.inj (congrArg Prod.fst he)
        exact huniqSlot (.projLoans σ₁ τ₁ R₁) (List.mem_append_right _ hp) ⟨rfl, hk.1, hk.2⟩
      | _ => simp [AbsProj.projLoansSlotData?] at hsp
  irevert Hinterp; dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; intro ℓ'; rw [hbshr_A']; exact hfout ℓ'
  have hbag_in : ∀ ls_in, shrTokBag (GF := GF) γt L' S q_req ls_in ⊢ shrTokBag γt L S q_req ls_in := fun ls_in =>
    shrTokBag_congr_loanMap fun ℓ' _ hs => hL_old ℓ' (RegionAbs.containsLoan_of_containsLoanShr (hq ℓ' hs))
  have hbag_out : ∀ ls_out, shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L' S f_out ls_out := fun ls_out =>
    shrTokBag_congr_loanMap fun ℓ' _ hs =>
      (hL_old ℓ' (regionAbs_containsLoan_of_containsBorrowShrRes
        (RegionAbs.containsBorrowShrRes_of_containsTopBorrowShrRes ((hfout ℓ') ▸ hs)))).symm
  have hpso_same : absProjShrOutputs (GF := GF) γt S_sym A'.projs = absProjShrOutputs γt S_sym A.projs := by
    have h1 : ∀ p1 p2, absProjShrOutputs (GF := GF) γt S_sym (p1 ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ p2) =
        absProjShrOutputs γt S_sym (p1 ++ p2) := by
      intro p1 p2; induction p1 with
      | nil => rfl
      | cons q _ ih => cases q <;> simp only [List.cons_append, absProjShrOutputs] <;> first | rw [ih] | exact ih
    dsimp only [A']; rw [hprojs, h1 pre suf]
  have hpout_same : ∀ hvs, absProjMutOutputs (GF := GF) γt S_sym A'.projs hvs = absProjMutOutputs γt S_sym A.projs hvs := fun hvs => by
    dsimp only [A']; rw [hprojs]
    suffices h : ∀ p1 p2 hvs, absProjMutOutputs (GF := GF) γt S_sym (p1 ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ p2) hvs =
        absProjMutOutputs γt S_sym (p1 ++ p2) hvs from (h pre suf hvs).symm
    clear hprojs hnot_slot
    intro p1 p2 hvs; induction p1 generalizing hvs with
    | nil => rfl
    | cons q _ ih =>
      cases q with
      | projBorrows _ τq Rq =>
        dsimp only [List.cons_append, absProjMutOutputs]
        cases hgbq : giveBackDataTy? Rq τq with
        | none => dsimp only; exact ih hvs
        | some _ => dsimp only; cases hvs with | nil => rfl | cons _ hvs' => dsimp only; exact congrArg _ (ih hvs')
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih hvs
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnc Hshr' Hraw0 Hpsh0 Hpsi' Hpend_s Hch_s
    ihave Hshr := hbag_in ls_in $$ Hshr'
    ihave Hpsi : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi']
    · irevert Hpsi'; rw [hprojs, List.append_assoc]; iintro Hpsi'
      icases (absProjShrInputs_append pre suf).1 $$ Hpsi' with ⟨Hpre, Hsuf⟩
      iapply (absProjShrInputs_append pre ([.projLoans σ (.refMut r τ₀) R_reg] ++ suf)).2
      isplitl [Hpre]; · iexact Hpre
      · dsimp only [List.singleton_append, absProjShrInputs, projShrAtom]
        rw [hS_old]; dsimp only; rw [ProjResShr_refMut]; simp only [hnoRef, Bool.false_eq_true, ↓reduceIte]
        isplitl []; · ipureintro; trivial
        · iexact Hsuf
    irevert Hpend_s Hch_s
    dsimp only [A']; rw [← absPendingProjShrInputs_remove_projLoans' σ (.refMut r τ₀) R_reg pre suf, ← hprojs]
    iintro Hpend_s Hch_s HexShrIn
    imod Hrel $$ %hp %ls_in %hnc Hshr Hraw0 Hpsh0 Hpsi Hpend_s Hch_s HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_out, HexShrOut⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iapply hbag_out ls_out $$ Hshr_out
    isplitl [Hpso]; · rw [hpso_same]; iexact Hpso
    isplitl [Hpend_so]; · irevert Hpend_so; rw [hprojs, ← absPendingProjShrOutputs_remove_projLoans' σ (.refMut r τ₀) R_reg pre suf]; iintro Hpend_so; iexact Hpend_so
    · iframe Hch_out HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in_ls, %hcov_in⟩
      Hwp Hmut' Hpmut' Hpend' Hch' HchShr Hpm Hres0 HexIn HexShrIn Hshr' Hraw0 Hpsh0 Hpsi'
    let inVals := allIns.take A'.inSlotData.length
    let tailVals := allIns.drop A'.inSlotData.length
    have hlen_in_le : A'.inSlotData.length ≤ allIns.length := by
      rw [hlen_rem]; conv => rhs; dsimp only [RegionAbs.allInSlotData]; rw [List.length_append, List.length_append]
      exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
    have hlen_rem' : inVals.length = A'.inSlotData.length := List.length_take_of_le hlen_in_le
    have hlen_tailVals : tailVals.length = A.pendingProjLoansData.length + (A.childOutSlotData ctx.edgeChildTys).length := by
      dsimp only [tailVals]; rw [List.length_drop, hlen_rem]
      conv => lhs; lhs; dsimp only [RegionAbs.allInSlotData]; rw [hppj_eq, hch_eq, List.length_append, List.length_append, Nat.add_assoc]
      exact Nat.add_sub_cancel_left _ _
    have hlen_loansA_le : A.numLoansMut + 1 ≤ inVals.length := by
      rw [hlen_rem', hin_A', List.length_append, List.length_append, List.length_singleton, hlen_loansA]; omega
    let dv_ℓ := inVals[A.numLoansMut]'(by omega)
    let remTable := A'.inSlotData.zip allIns
    have hrem_eq_inVals : remTable = A'.inSlotData.zip inVals := zip_eq_zip_take_left A'.inSlotData allIns
    have hrem_split : inVals = inVals.take A.numLoansMut ++ [dv_ℓ] ++ inVals.drop (A.numLoansMut + 1) := by
      conv => lhs; rw [← List.take_append_drop A.numLoansMut inVals]
      rw [List.append_assoc]; congr 1
      rw [List.drop_eq_getElem_cons (by omega), List.singleton_append]
    have hdv_lookup : lookupSlotDataVal remTable (.loan ℓ, eraseTyData τ₀) = dv_ℓ := by
      have hnd_rem : (remTable.map Prod.fst).Nodup := by
        rw [hrem_eq_inVals, List.map_fst_zip (Nat.le_of_eq hlen_rem'.symm)]; exact hnd_in'
      refine lookupSlotDataVal_of_mem_nodup hnd_rem ?_
      have hidx_slot : A'.inSlotData[A.numLoansMut]'(by rw [hin_A', List.length_append, List.length_append, List.length_singleton, hlen_loansA]; omega) = (.loan ℓ, eraseTyData τ₀) := by
        simp only [hin_A', List.append_assoc]; rw [List.getElem_append_right (by omega)]; simp only [hlen_loansA, Nat.sub_self]; rfl
      have hmem_zip : (A'.inSlotData[A.numLoansMut]'(by rw [hin_A', List.length_append, List.length_append, List.length_singleton, hlen_loansA]; omega),
          inVals[A.numLoansMut]'(by omega)) ∈ remTable := by
        rw [hrem_eq_inVals]
        have hz : (A'.inSlotData[A.numLoansMut]'(by rw [hin_A', List.length_append, List.length_append, List.length_singleton, hlen_loansA]; omega),
            inVals[A.numLoansMut]'(by omega)) =
            (A'.inSlotData.zip inVals)[A.numLoansMut]'(by simp only [List.length_zip, hlen_rem']; omega) :=
          (List.getElem_zip (l := A'.inSlotData) (l' := inVals)).symm
        rw [hz]; exact List.getElem_mem _
      rwa [hidx_slot] at hmem_zip
    have hmap_rem : A.inSlotData.map (lookupSlotDataVal (((SlotKey.symProj σ R_reg, eraseTyData τ₀), dv_ℓ) :: remTable)) =
        (inVals.take A.numLoansMut ++ preSlots.map (lookupSlotDataVal remTable)) ++ [dv_ℓ] ++ sufSlots.map (lookupSlotDataVal remTable) := by
      let k0 := (SlotKey.symProj σ R_reg, eraseTyData τ₀)
      have hl_eq : loansA.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) = inVals.take A.numLoansMut := by
        have hlen1 : (inVals.take A.numLoansMut).length = loansA.length := by rw [List.length_take_of_le (by omega), hlen_loansA]
        have hrem_zip : remTable = loansA.zip (inVals.take A.numLoansMut) ++
            ([(SlotKey.loan ℓ, eraseTyData τ₀)] ++ (preSlots ++ sufSlots)).zip (dv_ℓ :: inVals.drop (A.numLoansMut + 1)) := by
          rw [hrem_eq_inVals, hin_A', List.append_assoc]
          conv => lhs; rw [hrem_split, List.append_assoc, List.singleton_append]
          rw [List.zip_append hlen1.symm]; rfl
        rw [hrem_zip, ← List.append_assoc]
        have hnd_A'_slots : (loansA ++ [(SlotKey.loan ℓ, eraseTyData τ₀)] ++ (preSlots ++ sufSlots)).Nodup := by
          rwa [← hin_A']
        have hdisj1 : ∀ x ∈ loansA, ∀ q ∈ ([(k0, dv_ℓ)] : List ((SlotKey × DataTy) × DataVal)), q.1 ≠ x :=
          fun x hx q hq heq => by
            simp only [List.mem_singleton] at hq; subst hq; dsimp only [k0] at heq
            exact hnot_slot (List.mem_append_left _ (by rwa [heq]))
        exact map_lookupSlotDataVal_pfx_zip_append [(k0, dv_ℓ)] loansA (inVals.take A.numLoansMut) _
          hdisj1 (List.nodup_append.mp (List.nodup_append.mp hnd_A'_slots).1).1 hlen1
      have hp_eq : preSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) = preSlots.map (lookupSlotDataVal remTable) := by
        apply List.map_congr_left; intro p hp; dsimp only [lookupSlotDataVal, List.findSome?_cons]
        have hne : (k0 == p) = Bool.false := beq_false_of_ne fun he => by
          dsimp only [k0] at he; exact hnot_slot (List.mem_append_right _ (List.mem_append_left _ (by rwa [he])))
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hs_eq : sufSlots.map (lookupSlotDataVal ((k0, dv_ℓ) :: remTable)) = sufSlots.map (lookupSlotDataVal remTable) := by
        apply List.map_congr_left; intro p hp; dsimp only [lookupSlotDataVal, List.findSome?_cons]
        have hne : (k0 == p) = Bool.false := beq_false_of_ne fun he => by
          dsimp only [k0] at he; exact hnot_slot (List.mem_append_right _ (List.mem_append_right _ (by rwa [he])))
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hk0 : lookupSlotDataVal ((k0, dv_ℓ) :: remTable) k0 = dv_ℓ := by simp [lookupSlotDataVal]
      rw [hin_A, List.map_append, List.map_append, List.map_append, List.map_singleton, hl_eq, hp_eq, hs_eq, hk0]
    have hrem_proj : inVals.drop (A.numLoansMut + 1) = (preSlots ++ sufSlots).map (lookupSlotDataVal remTable) := by
      let headSlots := loansA ++ [(SlotKey.loan ℓ, eraseTyData τ₀)]
      have hlen_head : (inVals.take A.numLoansMut ++ [dv_ℓ]).length = headSlots.length := by simp [headSlots, hlen_loansA]; omega
      have hlen_tail : (inVals.drop (A.numLoansMut + 1)).length = (preSlots ++ sufSlots).length := by
        simp only [List.length_drop, hlen_rem', hin_A', List.length_append, List.length_singleton, hlen_loansA]; omega
      have hrem_zip : remTable = headSlots.zip (inVals.take A.numLoansMut ++ [dv_ℓ]) ++ (preSlots ++ sufSlots).zip (inVals.drop (A.numLoansMut + 1)) := by
        rw [hrem_eq_inVals, hin_A']; conv => lhs; rw [hrem_split]; rw [List.zip_append hlen_head.symm]
      have hnd_slots' : (headSlots ++ (preSlots ++ sufSlots)).Nodup := by dsimp only [headSlots]; rwa [← hin_A']
      rw [hrem_zip]
      simpa [List.append_nil] using (map_lookupSlotDataVal_pfx_zip_append
        (headSlots.zip (inVals.take A.numLoansMut ++ [dv_ℓ])) (preSlots ++ sufSlots) (inVals.drop (A.numLoansMut + 1)) []
        (fun x hx q hq heq => (List.nodup_append.mp hnd_slots').2.2 q.1 (List.of_mem_zip hq).1 x hx heq)
        (List.nodup_append.mp hnd_slots').2.1 hlen_tail).symm
    let fullArgs := A.inSlotData.map (lookupSlotDataVal (((SlotKey.symProj σ R_reg, eraseTyData τ₀), dv_ℓ) :: remTable))
    let fullIns := fullArgs ++ tailVals
    have hwp' : wrapBackExpandRefMut σ R_reg ℓ τ₀ A A' backA allIns = backA fullIns := by
      dsimp only [wrapBackExpandRefMut]; rw [hdv_lookup]
    irevert Hwp; rw [hwp']; iintro Hwp
    have htake_all_eq : allIns.take (A.numLoansMut + 1) = inVals.take A.numLoansMut ++ [dv_ℓ] := by
      have htake_in : inVals.take (A.numLoansMut + 1) = allIns.take (A.numLoansMut + 1) := by
        dsimp only [inVals]; rw [List.take_take, Nat.min_eq_left (by rw [hin_A', List.length_append, List.length_append, List.length_singleton, hlen_loansA]; omega)]
      rw [← htake_in, ← List.take_append_drop A.numLoansMut (inVals.take (A.numLoansMut + 1)), List.take_take, Nat.min_eq_left (Nat.le_succ _)]
      congr 1; rw [List.drop_take]; simpa [Nat.add_sub_cancel_left] using (by rw [List.drop_eq_getElem_cons (by omega)]; rfl : (inVals.drop A.numLoansMut).take 1 = [dv_ℓ])
    have htake_in_eq : allIns.take A.numLoansMut = inVals.take A.numLoansMut := by
      dsimp only [inVals]; rw [List.take_take, Nat.min_eq_left (by omega)]
    have hlen_take_in : (inVals.take A.numLoansMut).length = (regionAbsLoanMutTys A).length := by
      rw [List.length_take_of_le (by omega), regionAbsLoanMutTys_length]
    irevert Hmut'; rw [hnlm_A', hmut_tys_A', htake_all_eq]; iintro Hmut'
    icases (absMutLoanInputsNested_split_last hnon hlen_take_in.symm) $$ Hmut' with ⟨Hmut0, Hloan_new⟩
    have hpm_len' : (allIns.drop (A.numLoansMut + 1)).take A'.projLoansData.length = inVals.drop (A.numLoansMut + 1) := by
      dsimp only [inVals]
      rw [List.drop_take, hin_A', List.length_append, List.length_append, List.length_singleton, hlen_loansA]
      have hpj : A'.projLoansData.length = (preSlots ++ sufSlots).length := by
        simp only [A', RegionAbs.projLoansData, List.filterMap_append]; rfl
      rw [hpj]; congr 1; omega
    have hdrop_rem_eq : inVals.drop (A.numLoansMut + 1) = preSlots.map (lookupSlotDataVal remTable) ++ sufSlots.map (lookupSlotDataVal remTable) := by
      rw [hrem_proj, List.map_append]
    have hlen_pre_p : (preSlots.map (lookupSlotDataVal remTable)).length = (pre.filterMap AbsProj.projLoansSlotData?).length := by simp [preSlots]
    irevert Hpmut'; rw [hpm_len', hdrop_rem_eq]; iintro Hpmut'
    icases (absProjMutInputs_append hlen_pre_p).mp $$ Hpmut' with ⟨Hpm_pre, Hpm_suf⟩
    ihave Hloan_proj : projMutAtom (GF := GF) γt S_sym σ (.refMut r τ₀) R_reg dv_ℓ $$ [Hloan_new]
    · dsimp only [projMutAtom]; rw [hS_old]; dsimp only; rw [hlv]
      iapply (ProjResMut.expandSymRefMut (List.contains_iff_mem.mpr hmemReg) hnoBor).mpr
      irevert Hloan_new; rw [hL_new]; iintro ⟨%v_in_llbc, Hpt, %Hop⟩
      iexists v_in_llbc; iframe Hpt; ipureintro; exact ⟨hnoBor, Hop⟩
    have hlen_fullArgs : fullArgs.length = A.inSlotData.length := by simp [fullArgs, RegionAbs.inSlotData]
    have hlen_full : fullIns.length = (A.allInSlotData ctx.edgeChildTys).length := by
      dsimp only [fullIns]; rw [List.length_append, hlen_fullArgs, hlen_tailVals]
      conv => rhs; dsimp only [RegionAbs.allInSlotData]; rw [List.length_append, List.length_append, Nat.add_assoc]
    have htake_full : fullIns.take A.numLoansMut = inVals.take A.numLoansMut := by
      dsimp only [fullIns]
      rw [List.take_append_of_le_length (by rw [hlen_fullArgs, RegionAbs.inSlotData_length]; exact Nat.le_add_right _ _)]
      dsimp only [fullArgs]; rw [hmap_rem, List.append_assoc,
        List.take_append_of_le_length (by rw [List.length_append, List.length_take_of_le (by omega)]; exact Nat.le_add_right _ _)]
      exact List.take_left' (List.length_take_of_le (by omega))
    have hdrop_full : (fullIns.drop A.numLoansMut).take A.projLoansData.length =
        preSlots.map (lookupSlotDataVal remTable) ++ dv_ℓ :: sufSlots.map (lookupSlotDataVal remTable) := by
      have hl : (fullArgs.drop A.numLoansMut).length = A.projLoansData.length := by
        rw [List.length_drop, hlen_fullArgs, RegionAbs.inSlotData_length]
        change A.numLoansMutI + A.projLoansData.length - A.numLoansMutI = _; exact Nat.add_sub_cancel_left _ _
      dsimp only [fullIns]
      rw [List.drop_append_of_le_length (by rw [hlen_fullArgs, RegionAbs.inSlotData_length]; exact Nat.le_add_right _ _),
        List.take_append_of_le_length (Nat.le_of_eq hl.symm), List.take_of_length_le (Nat.le_of_eq hl)]
      dsimp only [fullArgs]; rw [hmap_rem, List.append_assoc,
        List.drop_append_of_le_length (by rw [List.length_append, List.length_take_of_le (by omega)]; exact Nat.le_add_right _ _),
        List.drop_append_of_le_length (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _),
        List.drop_of_length_le (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _),
        List.nil_append, List.singleton_append]
    ihave Hmut0' : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A) (fullIns.take A.numLoansMut) nestedIns $$ [Hmut0]
    · rw [htake_full]
      iapply (absMutLoanInputsNested_congr_loanMap fun p hp =>
        (hL_old p.1 (mem_regionAbsLoanMutTys_containsLoan hp)).symm) $$ Hmut0
    ihave Hpmut0 : absProjMutInputs (GF := GF) γt S_sym A.projs ((fullIns.drop A.numLoansMut).take A.projLoansData.length) $$
        [Hpm_pre Hloan_proj Hpm_suf]
    · rw [hdrop_full, hprojs, List.append_assoc]
      iapply (absProjMutInputs_append hlen_pre_p).mpr
      isplitl [Hpm_pre]; · iexact Hpm_pre
      dsimp only [List.singleton_append, absProjMutInputs]; rw [hgb]; dsimp only
      iframe Hloan_proj Hpm_suf
    ihave Hpsi : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi']
    · irevert Hpsi'; rw [hprojs, List.append_assoc]; iintro Hpsi'
      icases (absProjShrInputs_append pre suf).1 $$ Hpsi' with ⟨Hpre, Hsuf⟩
      iapply (absProjShrInputs_append pre ([.projLoans σ (.refMut r τ₀) R_reg] ++ suf)).2
      isplitl [Hpre]; · iexact Hpre
      · dsimp only [List.singleton_append, absProjShrInputs, projShrAtom]
        rw [hS_old]; dsimp only; rw [ProjResShr_refMut]; simp only [hnoRef, Bool.false_eq_true, ↓reduceIte]
        isplitl []; · ipureintro; trivial
        · iexact Hsuf
    have hdrop_in_A : fullIns.drop A.numInSlots = tailVals := by
      dsimp only [fullIns]
      rw [show A.numInSlots = fullArgs.length by rw [hlen_fullArgs, RegionAbs.inSlotData_length, RegionAbs.numInSlots_eq]; rfl,
        List.drop_left]
    have hdrop_in_A' : allIns.drop A'.numInSlots = tailVals := by
      dsimp only [tailVals]; rw [RegionAbs.inSlotData_length, RegionAbs.numInSlots_eq]; rfl
    have hdrop_tail_A : fullIns.drop (A.numInSlots + A.pendingProjLoansData.length) = tailVals.drop A.pendingProjLoansData.length := by
      have h := congrArg (List.drop A.pendingProjLoansData.length) hdrop_in_A
      rw [List.drop_drop] at h; exact h
    have hdrop_tail_A' : allIns.drop (A'.numInSlots + A'.pendingProjLoansData.length) =
        tailVals.drop A.pendingProjLoansData.length := by
      have h := congrArg (List.drop A'.pendingProjLoansData.length) hdrop_in_A'
      rw [List.drop_drop] at h; exact h.trans (congrArg (fun p => tailVals.drop p.length) hppj_eq)
    ihave Hpend0 : absPendingProjInputs (GF := GF) γt ctx A.projs ((fullIns.drop A.numInSlots).take A.pendingProjLoansData.length) $$ [Hpend']
    · rw [hdrop_in_A]; irevert Hpend'; rw [hdrop_in_A', hppj_eq]
      dsimp only [A']; rw [← absPendingProjInputs_remove_projLoans' σ (.refMut r τ₀) R_reg pre suf, ← hprojs]; iintro Hpend'; iexact Hpend'
    ihave Hch0 : absChildOutInputs ctx A.absId A.waitsOn (fullIns.drop (A.numInSlots + A.pendingProjLoansData.length)) $$ [Hch']
    · rw [hdrop_tail_A]; irevert Hch'; rw [hdrop_tail_A']; iintro Hch'; iexact Hch'
    have hzip_tail_A' : (A'.allInSlotData ctx.edgeChildTys).zip allIns =
        A'.inSlotData.zip inVals ++ (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).zip tailVals := by
      dsimp only [RegionAbs.allInSlotData]
      rw [hppj_eq, hch_eq, List.append_assoc, show allIns = inVals ++ tailVals from (List.take_append_drop _ _).symm,
        List.zip_append hlen_rem'.symm]
    have hzip_tail_A : (A.allInSlotData ctx.edgeChildTys).zip fullIns =
        A.inSlotData.zip fullArgs ++ (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).zip tailVals := by
      dsimp only [RegionAbs.allInSlotData, fullIns]
      rw [List.append_assoc, List.zip_append hlen_fullArgs.symm]
    have hcongr_ex : extraInsEval ctx A.absId extraIn (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) =
        extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip fullIns) := by
      refine extraInsEval_congr_table ctx A.absId fun p _ => ?_
      dsimp only [extractChildVals]; refine List.map_congr_left fun x hx => ?_
      rw [List.mem_mapIdx] at hx; obtain ⟨i, _, _, rfl⟩ := hx
      rw [hzip_tail_A', hzip_tail_A]
      exact lookupSlotDataVal_append_childOut'
        (inSlotData_no_childOut' A' inVals p.1 A.absId i) (inSlotData_no_childOut' A fullArgs p.1 A.absId i)
    irevert HexIn; rw [hcongr_ex]; iintro HexIn0
    ihave Hshr := hbag_in ls_in $$ Hshr'
    imod Hfun $$ %fullIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen_full, hnd_in_ls, hcov_in⟩
      Hwp Hmut0' Hpmut0 Hpend0 Hch0 HchShr Hpm Hres0 HexIn0 HexShrIn Hshr Hraw0 Hpsh0 Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hkp, Hpout, Hpend_out, HresLoan, Hrem, HchShrOut, Hshr_out, Hpso, Hextra, HexShrOut⟩
    imodintro; iexists allOuts, ls_out
    have hchild_id : (ctx.childTys A'.absId).length = (ctx.childTys A.absId).length := rfl
    isplitl []; · ipureintro; rw [hallOut, hchild_id]; exact hout
    have hpend_tbl : absPendingProjOutputs (GF := GF) γt M ctx
        (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip fullIns) A.projs
        ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) =
        absPendingProjOutputs γt M ctx
        (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) A.projs
        ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) := by
      refine absPendingProjOutputs_congr_inTable fun _ _ _ k_s _ hk => ?_
      obtain ⟨pid, cid, i, rfl⟩ := hloanChild _ _ hk
      rw [hzip_tail_A, hzip_tail_A']
      exact lookupSlotDataVal_append_childOut'
        (inSlotData_no_childOut' A' inVals pid cid i) (inSlotData_no_childOut' A fullArgs pid cid i)
    have hbor_tys' := hbor_tys_A'
    have hnbm' := hnbm_A'
    dsimp only [A'] at hbor_tys' hnbm'
    rw [hallOut, hnout, hnbm', htake_full, ← htake_in_eq]
    iframe HΨ Hrem HchShrOut Hextra HexShrOut
    isplitl [Hkp]
    · rw [hbor_tys']
      iapply (absMutBorrowOutputsNested_congr_loanMap fun p hp =>
        hL_old p.1 (mem_regionAbsBorrowMutTys_containsLoan hp)) $$ Hkp
    isplitl [Hpout]; · rw [← hpout_same]; iexact Hpout
    isplitl [Hpend_out]; · rw [hpend_tbl, hprojs, absPendingProjOutputs_remove_projLoans']; dsimp only [A']; iexact Hpend_out
    isplitl [HresLoan]; · iapply (absNestedLoanResiduals_append_plain hnon (by rw [htake_in_eq]; exact hlen_take_in.symm)) $$ HresLoan
    isplitl [Hshr_out]; · iapply hbag_out ls_out $$ Hshr_out
    · rw [hpso_same]; iexact Hpso

theorem OwnAbsEntryNested.expandSymRef {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {backA : BackClosure Eff}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hno_pb : ∀ τ' R, AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hS_other : ∀ p ∈ A.projs, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hproj_ref : ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → EqUpToRegions τ' (.ref r τ₀))
    (hnd_in' : (A.expandSymRef σ σ₀ r τ₀).inSlotData.Nodup)
    (hgb_τ₀ : ∀ τ' R, EqUpToRegions τ' τ₀ → giveBackDataTy? R τ' = none)
    (hpsi_rel : ∀ projShrHeld : IProp GF,
      absProjShrInputs (GF := GF) γt S_sym' (A.expandSymRef σ σ₀ r τ₀).projs ∗ projShrHeld ⊢
        absProjShrInputs γt S_sym A.projs ∗ projShrHeld)
    (hback_old : ρ.getBack A.absId = some backA)
    (hback_new : ρ'.getBack A.absId = some (wrapBackExpandRef σ σ₀ r τ₀ A backA)) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym' ρ' ctx q_req f_out (A.expandSymRef σ σ₀ r τ₀) extraOuts extraIn extraShrOuts extraShrIn := by
  let A' := A.expandSymRef σ σ₀ r τ₀
  let f := AbsProj.expandSymRef σ σ₀ r τ₀
  have hf_loans : ∀ s t r', AbsProj.projLoans s t r' ∈ A.projs →
      ∀ q ∈ f (.projLoans s t r'), q.isProjBorrows = Bool.false := by
    intro s t r' _ q hq; dsimp only [f, AbsProj.expandSymRef] at hq
    cases t with
    | ref _ _ =>
      dsimp only at hq; split at hq
      · split at hq
        · simp only [List.mem_singleton] at hq; subst hq; rfl
        · cases hq
      · simp only [List.mem_singleton] at hq; subst hq; rfl
    | _ => simp only [List.mem_singleton] at hq; subst hq; rfl
  have hf_pb : ∀ s t r', AbsProj.projBorrows s t r' ∈ A.projs →
      f (.projBorrows s t r') = [.projBorrows s t r'] ∧ S_sym' s = S_sym s := fun s t r' hm =>
    ⟨rfl, hS_other _ hm rfl (fun heq => hno_pb t r' (heq ▸ hm))⟩
  have hppj_eq : A'.pendingProjLoansData = A.pendingProjLoansData := by
    dsimp only [A', RegionAbs.pendingProjLoansData, RegionAbs.expandSymRef]
    exact absPendingProj_flatMap_slotData_eq AbsProj.pendingProjLoansSlotData?
      (fun s t R q hq => by
        have h := (absProj_expandSymRef_pending_loans_only σ σ₀ r τ₀ s t R q hq).1
        cases q <;> simp_all [AbsProj.isPendingProjLoans, AbsProj.pendingProjLoansSlotData?])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpbd_A' : A'.pendingProjBorrowsData = A.pendingProjBorrowsData := by
    dsimp only [A', RegionAbs.pendingProjBorrowsData, RegionAbs.expandSymRef]
    exact absPendingProj_flatMap_slotData_eq AbsProj.pendingProjBorrowsSlotData?
      (fun s t R q hq => by
        have h := (absProj_expandSymRef_pending_loans_only σ σ₀ r τ₀ s t R q hq).2
        cases q <;> simp_all [AbsProj.isPendingProjBorrows, AbsProj.pendingProjBorrowsSlotData?])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hch_eq : A'.childOutSlotData ctx.edgeChildTys = A.childOutSlotData ctx.edgeChildTys := rfl
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length]
    change (regionAbsBorrowMutTys A').length + ((A.projs.flatMap f).filterMap AbsProj.projBorrowsSlotData?).length = _
    have hbv : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
    rw [hbv, filterMap_projBorrows_flatMap_eq_of_projLoans_only
      hf_loans (fun s t r' hm => (hf_pb s t r' hm).1)]
  have hallOut : A'.allOutSlotData = A.allOutSlotData := by
    have hpj : A'.projBorrowsData = A.projBorrowsData := by
      dsimp only [A', RegionAbs.projBorrowsData, RegionAbs.expandSymRef]
      exact filterMap_projBorrows_flatMap_eq_of_projLoans_only
        hf_loans (fun s t r' hm => (hf_pb s t r' hm).1)
    simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData, A', hpj, hpbd_A']
  have hin_eq : A'.inSlotData = A.inSlotData := by
    simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, A', RegionAbs.expandSymRef]
    congr 1
    suffices h : ∀ ps : List AbsProj,
        (∀ τ' R, AbsProj.projLoans σ τ' R ∈ ps → EqUpToRegions τ' (.ref r τ₀)) →
        (ps.flatMap f).filterMap AbsProj.projLoansSlotData? = ps.filterMap AbsProj.projLoansSlotData? from
      h A.projs hproj_ref
    intro ps hpr; induction ps with
    | nil => rfl
    | cons p ps ih =>
      have ih' := ih fun t r' hm => hpr t r' (.tail _ hm)
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.flatMap_cons]; simp only [f, AbsProj.expandSymRef, List.singleton_append, List.filterMap_cons,
          AbsProj.projLoansSlotData?]; exact ih'
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]
        by_cases heq : σ' = σ
        · subst heq; dsimp only [f, AbsProj.expandSymRef]
          cases hpr τ' R' (.head _) with | @ref ρ' _ τ₀' _ heq₀ =>
          simp only [beq_self_eq_true, ↓reduceIte, List.filterMap_append, List.filterMap_cons,
            AbsProj.projLoansSlotData?, giveBackDataTy?, Option.map_none]
          split <;> simp only [List.filterMap_nil, List.filterMap_cons, AbsProj.projLoansSlotData?,
            hgb_τ₀ τ₀' _ heq₀, Option.map_none, List.nil_append] <;> exact ih'
        · have hstep : f (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [f, AbsProj.expandSymRef, beq_false_of_ne heq]
          rw [hstep, List.singleton_append]
          cases hgb : giveBackDataTy? R' τ' <;> simp [AbsProj.projLoansSlotData?, hgb, ih']
  have hpso_same : absProjShrOutputs (GF := GF) γt S_sym A.projs = absProjShrOutputs γt S_sym' A'.projs :=
    absProjShrOutputs_flatMap_eq_of_projLoans_only (GF := GF) (γt := γt)
      hf_loans hf_pb
  have hpout_same : ∀ hvs, absProjMutOutputs (GF := GF) γt S_sym A.projs hvs =
      absProjMutOutputs γt S_sym' A'.projs hvs := fun hvs =>
    absProjMutOutputs_flatMap_eq_of_projLoans_only hf_loans hf_pb
  have hpmut_eq : ∀ hvs, absProjMutInputs (GF := GF) γt S_sym' A'.projs hvs = absProjMutInputs γt S_sym A.projs hvs := fun hvs => by
    dsimp only [A', RegionAbs.expandSymRef]
    suffices h : ∀ (ps : List AbsProj) (hvs : List DataVal),
        (∀ q ∈ ps, q.isPending = Bool.false → q.symId ≠ σ → S_sym' q.symId = S_sym q.symId) →
        (∀ τ' R, AbsProj.projLoans σ τ' R ∈ ps → EqUpToRegions τ' (.ref r τ₀)) →
        absProjMutInputs (GF := GF) γt S_sym' (ps.flatMap f) hvs = absProjMutInputs γt S_sym ps hvs from
      h A.projs hvs hS_other hproj_ref
    intro ps hvs hSo hpr; induction ps generalizing hvs with
    | nil => cases hvs <;> rfl
    | cons p ps ih =>
      have ih' := fun hvs' => ih hvs' (fun q hq => hSo q (.tail _ hq)) (fun t r' hm => hpr t r' (.tail _ hm))
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.flatMap_cons]; exact ih' hvs
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]
        by_cases heq : σ' = σ
        · subst heq; dsimp only [f, AbsProj.expandSymRef]
          cases hpr τ' R' (.head _) with | @ref ρ' _ τ₀' _ heq₀ =>
          simp only [beq_self_eq_true, ↓reduceIte, absProjMutInputs, giveBackDataTy?]
          split
          · simp only [List.singleton_append, absProjMutInputs, hgb_τ₀ τ₀' _ heq₀]; exact ih' hvs
          · exact ih' hvs
        · have hstep : f (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [f, AbsProj.expandSymRef, beq_false_of_ne heq]
          rw [hstep, List.singleton_append]; dsimp only [absProjMutInputs]
          cases hgb : giveBackDataTy? R' τ' with
          | none => dsimp only; exact ih' hvs
          | some _ =>
            dsimp only; cases hvs with
            | nil => rfl
            | cons _ hvs' =>
              dsimp only [projMutAtom]
              have hS := hSo (.projLoans σ' τ' R') (.head _) rfl heq
              dsimp only [AbsProj.symId] at hS; rw [hS, ih' hvs']
  have hpend_si : absPendingProjShrInputs (GF := GF) γt ctx A'.projs = absPendingProjShrInputs γt ctx A.projs :=
    absPendingProjShrInputs_flatMap_eq (fun s t R q hq => (absProj_expandSymRef_pending_loans_only σ σ₀ r τ₀ s t R q hq).1)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpend_in : ∀ hvs, absPendingProjInputs (GF := GF) γt ctx A'.projs hvs = absPendingProjInputs γt ctx A.projs hvs :=
    absPendingProjInputs_flatMap_eq (fun s t R q hq => (absProj_expandSymRef_pending_loans_only σ σ₀ r τ₀ s t R q hq).1)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpend_so : absPendingProjShrOutputs (GF := GF) γt M ctx A'.projs = absPendingProjShrOutputs γt M ctx A.projs :=
    absPendingProjShrOutputs_flatMap_eq (fun s t R q hq => (absProj_expandSymRef_pending_loans_only σ σ₀ r τ₀ s t R q hq).2)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpend_out : ∀ tbl hvs, absPendingProjOutputs (GF := GF) γt M ctx tbl A'.projs hvs =
      absPendingProjOutputs γt M ctx tbl A.projs hvs := fun tbl hvs =>
    absPendingProjOutputs_flatMap_eq (fun s t R q hq => (absProj_expandSymRef_pending_loans_only σ σ₀ r τ₀ s t R q hq).2)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs hvs
  dsimp only [OwnAbsEntryNested]
  have hisStatic_ref : (A.expandSymRef σ σ₀ r τ₀).isStatic = A.isStatic := rfl
  rw [hisStatic_ref]
  by_cases hs_ref : A.isStatic = Bool.true
  · simp only [hs_ref, ↓reduceIte]
    iintro ⟨#Hag, %_, %_, %hq, %hf, %hwf, %heo, %hei, %heso, %hesi⟩
    have hp := ((RegionAbs.staticWFExt_iff A).mp hwf).1
    have hA_eq : A.expandSymRef σ σ₀ r τ₀ = A := by
      cases A; dsimp only [RegionAbs.expandSymRef] at hp ⊢; subst hp; rfl
    isplitl []; · dsimp only [RegionAbs.expandSymRef]; iexact Hag
    iexists (wrapBackExpandRef σ σ₀ r τ₀ A backA)
    ipureintro
    exact ⟨hback_new, hq, hf, by rwa [hA_eq], heo, hei, heso, hesi⟩
  have hns_ref : A.isStatic = Bool.false := Bool.eq_false_iff.mpr hs_ref
  simp only [hns_ref, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hlook, %hq, %hdisj, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
  have hvb : v_back = backA := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  isplitl []; · dsimp only [RegionAbs.expandSymRef]; iexact Hag
  iexists (wrapBackExpandRef σ σ₀ r τ₀ A backA), rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hback_new, hq, hdisj, hex⟩
  iframe Hraw Hpsh Hpmh Hres
  irevert Hinterp; dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw0 Hpsh0 Hpsi' Hpend_s Hch_s HexShrIn
    icases hpsi_rel projShrHeld $$ [Hpsi' Hpsh0] with ⟨Hpsi, Hpsh'⟩; · iframe Hpsi' Hpsh0
    irevert Hpend_s Hch_s; rw [hpend_si, show A'.absId = A.absId from rfl, show A'.waitsOn = A.waitsOn from rfl]; iintro Hpend_s Hch_s
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw0 Hpsh' Hpsi Hpend_s Hch_s HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_out, HexShrOut⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out; rw [← hpso_same, hpend_so]; iframe Hpso Hpend_so Hch_out HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in_ls, %hcov_in⟩
      Hwp Hmut Hpmut' Hpend Hch HchShr Hpm Hres0 HexIn HexShrIn Hshr Hraw0 Hpsh0 Hpsi'
    have hallIn_eq : A'.allInSlotData ctx.edgeChildTys = A.allInSlotData ctx.edgeChildTys := by
      dsimp only [RegionAbs.allInSlotData]; rw [hin_eq, hppj_eq, hch_eq]
    have hwrap_eq : wrapBackExpandRef σ σ₀ r τ₀ A backA allIns = backA allIns := by
      dsimp only [wrapBackExpandRef]; rw [← hin_eq]
      let inVals := allIns.take A'.inSlotData.length
      have hlen_in_le : A'.inSlotData.length ≤ allIns.length := by
        rw [hlen_rem]; conv => rhs; dsimp only [RegionAbs.allInSlotData]; rw [List.length_append, List.length_append]
        exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
      have hlen_rem' : inVals.length = A'.inSlotData.length := List.length_take_of_le hlen_in_le
      have hmap_id : A'.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip allIns)) = inVals := by
        rw [zip_eq_zip_take_left A'.inSlotData allIns]
        have h := map_lookupSlotDataVal_pfx_zip_append [] A'.inSlotData inVals []
          (fun _ _ _ hq => by cases hq) hnd_in' hlen_rem'
        rw [List.nil_append, List.append_nil] at h; exact h
      rw [hmap_id, List.take_append_drop]
    irevert Hwp; rw [hwrap_eq]; iintro Hwp
    icases hpsi_rel projShrHeld $$ [Hpsi' Hpsh0] with ⟨Hpsi, Hpsh'⟩; · iframe Hpsi' Hpsh0
    have hmut_tys_eq : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := rfl
    have hnl_eq : A'.numLoansMut = A.numLoansMut := rfl
    have hprojl_eq : A'.projLoansData.length = A.projLoansData.length := by
      have h1 := congrArg List.length hin_eq; simp [RegionAbs.inSlotData, RegionAbs.loansMutData, A'] at h1; exact h1
    have hnin_eq : A'.numInSlots = A.numInSlots := by
      rw [RegionAbs.numInSlots_eq, RegionAbs.numInSlots_eq, hnl_eq]
      exact congrArg (A.numLoansMut + ·) hprojl_eq
    have hlen_rem_in : allIns.length = (A.allInSlotData ctx.edgeChildTys).length := by rw [← hallIn_eq]; exact hlen_rem
    irevert Hmut Hpmut' Hpend Hch HchShr HexIn
    rw [hmut_tys_eq, hnl_eq, hprojl_eq, hpmut_eq, hpend_in, hppj_eq, hnin_eq,
      show A'.absId = A.absId from rfl, show A'.waitsOn = A.waitsOn from rfl, hallIn_eq]
    iintro Hmut0 Hpmut0 Hpend0 Hch0 HchShr0 HexIn0
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen_rem_in, hnd_in_ls, hcov_in⟩
      Hwp Hmut0 Hpmut0 Hpend0 Hch0 HchShr0 Hpm Hres0 HexIn0 HexShrIn Hshr Hraw0 Hpsh' Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hkp, Hpout, Hpend_out, HresLoan, Hrem, HchShrOut, Hshr_out, Hpso, Hextra, HexShrOut⟩
    imodintro; iexists allOuts, ls_out; isplitl []; · ipureintro; rw [hallOut]; exact hout
    have hpend_tbl : absPendingProjOutputs (GF := GF) γt M ctx
        (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns) A.projs
        ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) =
        absPendingProjOutputs γt M ctx
        (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) A.projs
        ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) := by
      rw [hallIn_eq]
    rw [hallOut, hnout]
    iframe HΨ HresLoan Hrem HchShrOut Hshr_out Hextra HexShrOut
    isplitl [Hkp]
    · rw [show regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A from rfl, show A'.numBorrowsMut = A.numBorrowsMut from rfl]
      iexact Hkp
    isplitl [Hpout]; · rw [show A'.numBorrowsMut = A.numBorrowsMut from rfl, ← hpout_same]; iexact Hpout
    isplitl [Hpend_out]; · rw [hpend_out]; iexact Hpend_out
    · rw [← hpso_same]; iexact Hpso

theorem OwnAbsEntryNested.expandSymRef_owner_any {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {pre suf : List AbsProj} {σ σ₀ : SymId} {r ρ_p : RegionVar} {τ₀ τ₀' : Ty} {R_own : List RegionVar}
    {ℓ : Loan} {ℓ_pl : LLBC.Loan} {q : PosFrac} {u_pl : LLBC.Val} {hv_s : DataVal}
    {r_sym : SymReal} {backA : BackClosure Eff}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hL_new : L' ℓ = ℓ_pl)
    (hS_new : S' ℓ = some (u_pl, hv_s))
    (hL_old : ∀ ℓ', A.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ')
    (hS_old : ∀ ℓ', A.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ')
    (hS_sym_σ : S_sym σ = some r_sym)
    (hlv : r_sym.lv = .borrowShr ℓ_pl)
    (hshr : r_sym.shrOrig = [(ℓ_pl, q, u_pl)])
    (hprojs : A.projs = pre ++ [.projLoans σ (.ref ρ_p τ₀') R_own] ++ suf)
    (hmem_ρp : R_own.contains ρ_p = Bool.true)
    (hno_other_own : ∀ p ∈ pre ++ suf, p.isProjLoans = Bool.true → p.symId = σ →
      ∃ ρ₁ τ₁ R₁, p = .projLoans σ (.ref ρ₁ τ₁) R₁ ∧ R₁.contains ρ₁ = Bool.false ∧ EqUpToRegions τ₁ τ₀)
    (heq_τ₀' : EqUpToRegions τ₀' τ₀)
    (hnoRef : τ₀.hasRef = Bool.false)
    (hno_pb : ∀ τ' R, AbsProj.projBorrows σ τ' R ∈ A.projs → False)
    (hS_other : ∀ p ∈ A.projs, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym p.symId)
    (hgb_τ₀ : ∀ τ' R, EqUpToRegions τ' τ₀ → giveBackDataTy? R τ' = none)
    (hnd_in' : ({ A.expandSymRef σ σ₀ r τ₀ with vals := A.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] }).inSlotData.Nodup)
    (hfresh_q : q_req ℓ = none)
    (hback_old : ρ.getBack A.absId = some backA)
    (hback_new : ρ'.getBack A.absId = some (wrapBackExpandRef σ σ₀ r τ₀ A backA)) :
    let A' := { A.expandSymRef σ σ₀ r τ₀ with vals := A.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] }
    let q_req' : FracMap := fun ℓ' => if ℓ' == ℓ then some q.toShrFrac else q_req ℓ'
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L' S' S_sym' ρ' ctx q_req' f_out A' extraOuts extraIn extraShrOuts extraShrIn := by
  intro A' q_req'
  let S_sym_tmp : SymCtx := S_sym.put σ (.owned (.borrowShr ℓ_pl) [(ℓ_pl, q, u_pl)])
  have hS_tmp_other : ∀ p ∈ A.projs, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym_tmp p.symId :=
    fun p hp hnp hne => (hS_other p hp hnp hne).trans (SymCtx.put_ne S_sym hne _).symm
  iintro HA
  ihave HA_tmp : OwnAbsEntryNested (GF := GF) γt M L S S_sym_tmp ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn $$ [HA]
  · iapply (OwnAbsEntryNested.congr_symCtx_lv_shr
      (fun σ' _ => by
        by_cases he : σ' = σ
        · rw [he]; simp only [S_sym_tmp, SymCtx.put_self, hS_sym_σ, Option.map_some, hlv, hshr]; rfl
        · simp only [S_sym_tmp, SymCtx.put_ne S_sym he])) $$ HA
  let A_exp := A.expandSymRef σ σ₀ r τ₀
  have hproj_ref : ∀ τ' R, AbsProj.projLoans σ τ' R ∈ A.projs → EqUpToRegions τ' (.ref r τ₀) := by
    intro τ' R hm; rw [hprojs] at hm; simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (hp | hmid) | hs
    · obtain ⟨ρ₁, τ₁, R₁, hpeq, _, heq₁⟩ := hno_other_own (.projLoans σ τ' R) (List.mem_append_left _ hp) rfl rfl
      cases hpeq; exact .ref ρ₁ r heq₁
    · cases hmid; exact .ref ρ_p r heq_τ₀'
    · obtain ⟨ρ₁, τ₁, R₁, hpeq, _, heq₁⟩ := hno_other_own (.projLoans σ τ' R) (List.mem_append_right _ hs) rfl rfl
      cases hpeq; exact .ref ρ₁ r heq₁
  irevert HA_tmp; dsimp only [OwnAbsEntryNested]
  have hisStatic_own : A'.isStatic = A.isStatic := rfl
  rw [hisStatic_own]
  by_cases hs_own : A.isStatic = Bool.true
  · simp only [hs_own, ↓reduceIte]
    iintro ⟨_, %_, _, _, _, %hwf, _⟩
    have hp := ((RegionAbs.staticWFExt_iff A).mp hwf).1
    rw [hprojs] at hp; simp at hp
  have hns_own : A.isStatic = Bool.false := Bool.eq_false_iff.mpr hs_own
  simp only [hns_own, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hlook, %hq_dom, %hdisj, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
  have hvb : v_back = backA := by rw [hback_old] at hlook; cases hlook; rfl
  subst v_back
  have hq'_dom : ∀ ℓ', (q_req' ℓ').isSome = Bool.true → A'.containsLoanShr ℓ' = Bool.true := by
    intro ℓ' hs; by_cases he : ℓ' = ℓ
    · subst he; simp only [RegionAbs.containsLoanShr, A', List.any_eq_true, List.mem_append, List.mem_singleton]
      exact ⟨.loanShr ℓ' (.mkSym σ₀ τ₀), .inr rfl, by simp [Val.containsLoanShr]⟩
    · have hs₀ : (q_req ℓ').isSome = Bool.true := by simp only [q_req', beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hs; exact hs
      obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp (hq_dom ℓ' hs₀)
      exact List.any_eq_true.mpr ⟨z, List.mem_append.mpr (.inl hz), hzc⟩
  isplitl []; · iapply (TriplesAddrAgree.expandSymRef_owner (GF := GF) hL_old hS_old) $$ Hag
  iexists (wrapBackExpandRef σ σ₀ r τ₀ A backA), rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hback_new, hq'_dom, hdisj, hex⟩
  iframe Hraw Hpsh Hpmh Hres
  -- Slot and pending-proj metadata
  let f := AbsProj.expandSymRef σ σ₀ r τ₀
  have hf_loans : ∀ s t r', AbsProj.projLoans s t r' ∈ A.projs →
      ∀ p ∈ f (.projLoans s t r'), p.isProjBorrows = Bool.false := by
    intro s t r' _ p hp; dsimp only [f, AbsProj.expandSymRef] at hp
    cases t with
    | ref _ _ =>
      dsimp only at hp; split at hp
      · split at hp
        · simp only [List.mem_singleton] at hp; subst hp; rfl
        · cases hp
      · simp only [List.mem_singleton] at hp; subst hp; rfl
    | _ => simp only [List.mem_singleton] at hp; subst hp; rfl
  have hf_pb : ∀ s t r', AbsProj.projBorrows s t r' ∈ A.projs →
      f (.projBorrows s t r') = [.projBorrows s t r'] ∧ S_sym' s = S_sym_tmp s := fun s t r' hm =>
    ⟨rfl, hS_tmp_other _ hm rfl (fun heq => hno_pb t r' (heq ▸ hm))⟩
  have hmut_tys_A' : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := by
    have hmut_v : activeLoanMutTys (.loanShr ℓ (.mkSym σ₀ τ₀)) = [] := by
      cases h : τ₀.hasBorrows <;> simp [Val.mkSym, h, activeLoanMutTys]
    simp [regionAbsLoanMutTys, A', List.flatMap_append, hmut_v]
  have hbor_tys_A' : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := by
    have hbor_v : activeBorrowMutTys (.loanShr ℓ (.mkSym σ₀ τ₀)) = [] := by
      cases h : τ₀.hasBorrows <;> simp [Val.mkSym, h, activeBorrowMutTys]
    simp [regionAbsBorrowMutTys, A', List.flatMap_append, hbor_v]
  have hbshr_A' : ∀ ℓ', A'.containsTopBorrowShrRes ℓ' = A.containsTopBorrowShrRes ℓ' := fun ℓ' => by
    simp [RegionAbs.containsTopBorrowShrRes, A', List.any_append, Val.containsTopBorrowShrRes]
  have hnl_eq : A'.numLoansMut = A.numLoansMut := by simpa [regionAbsLoanMutTys_length] using congrArg List.length hmut_tys_A'
  have hnb_eq : A'.numBorrowsMut = A.numBorrowsMut := by simpa [regionAbsBorrowMutTys_length] using congrArg List.length hbor_tys_A'
  have hin_slot_A' : A'.inSlotData = A_exp.inSlotData := RegionAbs.inSlotData_append_loanShr_mkSym A_exp ℓ σ₀ τ₀
  have hnd_exp : A_exp.inSlotData.Nodup := hin_slot_A' ▸ hnd_in'
  have hin_eq : A_exp.inSlotData = A.inSlotData := by
    simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, A_exp, RegionAbs.expandSymRef]
    congr 1
    suffices h : ∀ ps : List AbsProj, (∀ τ' R, AbsProj.projLoans σ τ' R ∈ ps → EqUpToRegions τ' (.ref r τ₀)) →
        (ps.flatMap f).filterMap AbsProj.projLoansSlotData? = ps.filterMap AbsProj.projLoansSlotData? from
      h A.projs hproj_ref
    intro ps hpr; induction ps with
    | nil => rfl
    | cons p ps ih =>
      have ih' := ih fun t r' hm => hpr t r' (.tail _ hm)
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.flatMap_cons]; simp only [f, AbsProj.expandSymRef, List.singleton_append,
          List.filterMap_cons, AbsProj.projLoansSlotData?]; exact ih'
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]
        by_cases heq : σ' = σ
        · subst heq; dsimp only [f, AbsProj.expandSymRef]
          cases hpr τ' R' (.head _) with | @ref ρ' _ τ₀' _ heq₀ =>
          simp only [beq_self_eq_true, ↓reduceIte, List.filterMap_append, List.filterMap_cons,
            AbsProj.projLoansSlotData?, giveBackDataTy?, Option.map_none]
          split <;> simp only [List.filterMap_nil, List.filterMap_cons, AbsProj.projLoansSlotData?,
            hgb_τ₀ τ₀' _ heq₀, Option.map_none, List.nil_append] <;> exact ih'
        · have hstep : f (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [f, AbsProj.expandSymRef, beq_false_of_ne heq]
          rw [hstep, List.singleton_append]
          cases hgb : giveBackDataTy? R' τ' <;> simp [AbsProj.projLoansSlotData?, hgb, ih']
  have hppj_eq : A'.pendingProjLoansData = A.pendingProjLoansData := by
    dsimp only [A', A_exp, RegionAbs.pendingProjLoansData, RegionAbs.expandSymRef]
    exact absPendingProj_flatMap_slotData_eq AbsProj.pendingProjLoansSlotData?
      (fun s t R q hq => by
        have h := (absProj_expandSymRef_pending_loans_only σ σ₀ r τ₀ s t R q hq).1
        cases q <;> simp_all [AbsProj.isPendingProjLoans, AbsProj.pendingProjLoansSlotData?])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpbd_A' : A'.pendingProjBorrowsData = A.pendingProjBorrowsData := by
    dsimp only [A', A_exp, RegionAbs.pendingProjBorrowsData, RegionAbs.expandSymRef]
    exact absPendingProj_flatMap_slotData_eq AbsProj.pendingProjBorrowsSlotData?
      (fun s t R q hq => by
        have h := (absProj_expandSymRef_pending_loans_only σ σ₀ r τ₀ s t R q hq).2
        cases q <;> simp_all [AbsProj.isPendingProjBorrows, AbsProj.pendingProjBorrowsSlotData?])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hch_eq : A'.childOutSlotData ctx.edgeChildTys = A.childOutSlotData ctx.edgeChildTys := rfl
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, hnb_eq, ← regionAbsBorrowMutTys_length]
    change (regionAbsBorrowMutTys A).length + (A_exp.projs.filterMap AbsProj.projBorrowsSlotData?).length = _
    dsimp only [A_exp, RegionAbs.expandSymRef]
    rw [filterMap_projBorrows_flatMap_eq_of_projLoans_only
      hf_loans (fun s t r' hm => (hf_pb s t r' hm).1)]
  have hallOut : A'.allOutSlotData = A.allOutSlotData := by
    have hbm_d : A'.borrowsMutData = A.borrowsMutData := by
      have h1 : A'.borrowsMutData = (regionAbsBorrowMutTys A').map (fun p => (p.1, eraseTyData p.2)) := by
        dsimp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]; rw [List.map_flatMap]; congr 1; funext v
        induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, *]
      have h2 : A.borrowsMutData = (regionAbsBorrowMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
        dsimp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]; rw [List.map_flatMap]; congr 1; funext v
        induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, *]
      rw [h1, h2, hbor_tys_A']
    have hpj : A'.projBorrowsData = A.projBorrowsData := by
      dsimp only [A', A_exp, RegionAbs.projBorrowsData, RegionAbs.expandSymRef]
      exact filterMap_projBorrows_flatMap_eq_of_projLoans_only
        hf_loans (fun s t r' hm => (hf_pb s t r' hm).1)
    simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, hbm_d, hpj, hpbd_A']
  have hpso_same : absProjShrOutputs (GF := GF) γt S_sym_tmp A.projs = absProjShrOutputs γt S_sym' A'.projs :=
    absProjShrOutputs_flatMap_eq_of_projLoans_only (GF := GF) (γt := γt)
      hf_loans hf_pb
  have hpout_same : ∀ hvs, absProjMutOutputs (GF := GF) γt S_sym_tmp A.projs hvs =
      absProjMutOutputs γt S_sym' A'.projs hvs := fun hvs =>
    absProjMutOutputs_flatMap_eq_of_projLoans_only hf_loans hf_pb
  have hpmut_eq : ∀ hvs, absProjMutInputs (GF := GF) γt S_sym' A'.projs hvs =
      absProjMutInputs γt S_sym_tmp A.projs hvs := fun hvs => by
    dsimp only [A', A_exp, RegionAbs.expandSymRef]
    suffices h : ∀ (ps : List AbsProj) (hvs : List DataVal),
        (∀ q ∈ ps, q.isPending = Bool.false → q.symId ≠ σ → S_sym' q.symId = S_sym_tmp q.symId) →
        (∀ τ' R, AbsProj.projLoans σ τ' R ∈ ps → EqUpToRegions τ' (.ref r τ₀)) →
        absProjMutInputs (GF := GF) γt S_sym' (ps.flatMap f) hvs = absProjMutInputs γt S_sym_tmp ps hvs from
      h A.projs hvs hS_tmp_other hproj_ref
    intro ps hvs hSo hpr; induction ps generalizing hvs with
    | nil => cases hvs <;> rfl
    | cons p ps ih =>
      have ih' := fun hvs' => ih hvs' (fun q hq => hSo q (.tail _ hq)) (fun t r' hm => hpr t r' (.tail _ hm))
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        rw [List.flatMap_cons]; exact ih' hvs
      | projLoans σ' τ' R' =>
        rw [List.flatMap_cons]
        by_cases heq : σ' = σ
        · subst heq; dsimp only [f, AbsProj.expandSymRef]
          cases hpr τ' R' (.head _) with | @ref ρ' _ τ₀' _ heq₀ =>
          simp only [beq_self_eq_true, ↓reduceIte, absProjMutInputs, giveBackDataTy?]
          split
          · simp only [List.singleton_append, absProjMutInputs, hgb_τ₀ τ₀' _ heq₀]; exact ih' hvs
          · exact ih' hvs
        · have hstep : f (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
            cases τ' <;> simp [f, AbsProj.expandSymRef, beq_false_of_ne heq]
          rw [hstep, List.singleton_append]; dsimp only [absProjMutInputs]
          cases hgb : giveBackDataTy? R' τ' with
          | none => dsimp only; exact ih' hvs
          | some _ =>
            dsimp only; cases hvs with
            | nil => rfl
            | cons _ hvs' =>
              dsimp only [projMutAtom]
              have hS := hSo (.projLoans σ' τ' R') (.head _) rfl heq
              dsimp only [AbsProj.symId] at hS; rw [hS, ih' hvs']
  have hpend_si : absPendingProjShrInputs (GF := GF) γt ctx A'.projs = absPendingProjShrInputs γt ctx A.projs :=
    absPendingProjShrInputs_flatMap_eq (fun s t R q hq => (absProj_expandSymRef_pending_loans_only σ σ₀ r τ₀ s t R q hq).1)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpend_in : ∀ hvs, absPendingProjInputs (GF := GF) γt ctx A'.projs hvs = absPendingProjInputs γt ctx A.projs hvs :=
    absPendingProjInputs_flatMap_eq (fun s t R q hq => (absProj_expandSymRef_pending_loans_only σ σ₀ r τ₀ s t R q hq).1)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpend_so : absPendingProjShrOutputs (GF := GF) γt M ctx A'.projs = absPendingProjShrOutputs γt M ctx A.projs :=
    absPendingProjShrOutputs_flatMap_eq (fun s t R q hq => (absProj_expandSymRef_pending_loans_only σ σ₀ r τ₀ s t R q hq).2)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs
  have hpend_out : ∀ tbl hvs, absPendingProjOutputs (GF := GF) γt M ctx tbl A'.projs hvs =
      absPendingProjOutputs γt M ctx tbl A.projs hvs := fun tbl hvs =>
    absPendingProjOutputs_flatMap_eq (fun s t R q hq => (absProj_expandSymRef_pending_loans_only σ σ₀ r τ₀ s t R q hq).2)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A.projs hvs
  have hshr_split : ∀ (ls_in : List Loan), ls_in.Nodup → (∀ ℓ', (q_req' ℓ').isSome = Bool.true → ℓ' ∈ ls_in) →
      shrTokBag (GF := GF) γt L' S' q_req' ls_in ⊢ symRawShrTok γt ℓ_pl q u_pl ∗ shrTokBag γt L S q_req ls_in := by
    intro ls_in hnd_in hcov_in; iintro Hbag
    icases shrTokBag_extract_opt γt L' S' (f := q_req') ℓ hnd_in hcov_in $$ Hbag with ⟨Htok_new, Hbag_rest⟩
    have hq'_ℓ : q_req' ℓ = some q.toShrFrac := by simp [q_req']
    have hno_ℓ : (fun ℓ' => if ℓ' == ℓ then none else q_req' ℓ') = q_req := funext fun ℓ' => by
      by_cases he : ℓ' = ℓ <;> simp [q_req', he, hfresh_q]
    rw [hq'_ℓ, hno_ℓ]
    isplitl [Htok_new]; · iapply (symRawShrTok_of_optShrTok (GF := GF) hL_new hS_new) $$ Htok_new
    · iapply ((shrTokBag_congr_loanMap fun ℓ' _ hs => hL_old ℓ' (RegionAbs.containsLoan_of_containsLoanShr (hq_dom ℓ' hs))).trans
        (shrTokBag_congr_shrCtx fun ℓ' _ hs => hS_old ℓ' (RegionAbs.containsLoan_of_containsLoanShr (hq_dom ℓ' hs)))) $$ Hbag_rest
  have hpsi_step :
      absProjShrInputs (GF := GF) γt S_sym' A'.projs ∗ symRawShrTok γt ℓ_pl q u_pl ⊢
        absProjShrInputs γt S_sym_tmp A.projs := by
    have hpsi_filter : ∀ (Sc : SymCtx) (ps : List AbsProj),
        absProjShrInputs (GF := GF) γt Sc ps = absProjShrInputs γt Sc (ps.filter AbsProj.isProjLoans) := by
      intro Sc ps; induction ps with
      | nil => rfl
      | cons q _ ih => cases q <;> simp only [List.filter_cons, AbsProj.isProjLoans, Bool.false_eq_true, ↓reduceIte, absProjShrInputs, ih]
    have hflat_filter : ∀ ps : List AbsProj,
        (ps.flatMap f).filter AbsProj.isProjLoans = (ps.filter AbsProj.isProjLoans).flatMap f := by
      intro ps; induction ps with
      | nil => rfl
      | cons q _ ih =>
        cases q with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp [f, AbsProj.expandSymRef, AbsProj.isProjLoans, ih]
        | projLoans sq tq Rq =>
          simp only [List.flatMap_cons, List.filter_append, List.filter_cons, AbsProj.isProjLoans, ↓reduceIte, ih]
          congr 1; cases tq with
          | ref ρq τq =>
            dsimp only [f, AbsProj.expandSymRef]; split
            · split <;> simp [AbsProj.isProjLoans]
            · simp [AbsProj.isProjLoans]
          | _ => simp [f, AbsProj.expandSymRef, AbsProj.isProjLoans]
    let pre' := pre.filter AbsProj.isProjLoans
    let suf' := suf.filter AbsProj.isProjLoans
    have hfilter_A : A.projs.filter AbsProj.isProjLoans = pre' ++ [.projLoans σ (.ref ρ_p τ₀') R_own] ++ suf' := by
      rw [hprojs]; simp only [pre', suf', List.append_assoc, List.filter_append, List.filter_cons, AbsProj.isProjLoans, ↓reduceIte]; rfl
    have hno_other_own' : ∀ p ∈ pre' ++ suf', p.isProjLoans = Bool.true → p.symId = σ →
        ∃ ρ₁ τ₁ R₁, p = .projLoans σ (.ref ρ₁ τ₁) R₁ ∧ R₁.contains ρ₁ = Bool.false ∧
          τ₁.hasRef = Bool.false := by
      intro p hp hpl hs
      have hp' : p ∈ pre ++ suf := by
        simp only [List.mem_append, List.mem_filter, pre', suf'] at hp
        rcases hp with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ h2
      obtain ⟨ρ₁, τ₁, R₁, hp_eq, hR₁, heq₁⟩ := hno_other_own p hp' hpl hs
      exact ⟨ρ₁, τ₁, R₁, hp_eq, hR₁, (Ty.hasRef_eq_of_eqUpToRegions heq₁).trans hnoRef⟩
    have hS_other' : ∀ p ∈ pre' ++ [.projLoans σ (.ref ρ_p τ₀') R_own] ++ suf', p.symId ≠ σ →
        S_sym' p.symId = S_sym_tmp p.symId := by
      intro p hp hne
      have hpA : p ∈ A.projs ∧ p.isProjLoans = Bool.true := by
        rw [← hfilter_A, List.mem_filter] at hp; exact hp
      exact hS_tmp_other p hpA.1 (by cases p <;> simp_all [AbsProj.isProjLoans]; rfl) hne
    iintro ⟨Hpsi', Htok⟩
    irevert Hpsi'
    dsimp only [A', A_exp, RegionAbs.expandSymRef]
    rw [hpsi_filter S_sym' (A.projs.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀))]
    dsimp only [f] at hflat_filter
    rw [hflat_filter, hfilter_A]
    iintro Hpsi''
    rw [hpsi_filter S_sym_tmp A.projs, hfilter_A]
    iapply (absProjShrInputs_expandSymRef_owner (GF := GF)
      (SymCtx.put_self S_sym σ (.owned (.borrowShr ℓ_pl) [(ℓ_pl, q, u_pl)]))
      ((Ty.hasRef_eq_of_eqUpToRegions heq_τ₀').trans hnoRef)
      hmem_ρp hno_other_own' hS_other')
    iframe Hpsi'' Htok
  irevert Hinterp; dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; intro ℓ'; rw [hbshr_A']; exact hfout ℓ'
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in ⟨%hnd_in, %hcov_in⟩ Hshr' Hraw0 Hpsh0 Hpsi' Hpend_s Hch_s HexShrIn
    have hcov_old : ∀ ℓ', (q_req ℓ').isSome = Bool.true → ℓ' ∈ ls_in := fun ℓ' hs => by
      by_cases he : ℓ' = ℓ
      · subst he; rw [hfresh_q] at hs; cases hs
      · exact hcov_in ℓ' (by simp [q_req', he, hs])
    icases (hshr_split ls_in hnd_in hcov_in) $$ Hshr' with ⟨Htok, Hshr⟩
    ihave Hpsi := hpsi_step $$ [Hpsi' Htok]
    · iframe Hpsi' Htok
    irevert Hpend_s Hch_s; rw [hpend_si, show A'.absId = A.absId from rfl, show A'.waitsOn = A.waitsOn from rfl]; iintro Hpend_s Hch_s
    imod Hrel $$ %hp %ls_in %⟨hnd_in, hcov_old⟩ Hshr Hraw0 Hpsh0 Hpsi Hpend_s Hch_s HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_out, HexShrOut⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]
    · iapply ((shrTokBag_congr_loanMap fun ℓ' _ hs =>
          (hL_old ℓ' (regionAbs_containsLoan_of_containsBorrowShrRes
            (RegionAbs.containsBorrowShrRes_of_containsTopBorrowShrRes (hfout ℓ' ▸ hs)))).symm).trans
        (shrTokBag_congr_shrCtx fun ℓ' _ hs =>
          (hS_old ℓ' (regionAbs_containsLoan_of_containsBorrowShrRes
            (RegionAbs.containsBorrowShrRes_of_containsTopBorrowShrRes (hfout ℓ' ▸ hs)))).symm)) $$ Hshr_out
    rw [← hpso_same, hpend_so]; iframe Hpso Hpend_so Hch_out HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in, %hcov_in⟩
      Hwp Hmut' Hpmut' Hpend Hch HchShr Hpm Hres0 HexIn HexShrIn Hshr' Hraw0 Hpsh0 Hpsi'
    have hallIn_eq : A'.allInSlotData ctx.edgeChildTys = A.allInSlotData ctx.edgeChildTys := by
      dsimp only [RegionAbs.allInSlotData]; rw [hin_slot_A', hin_eq, hppj_eq, hch_eq]
    have hcov_old : ∀ ℓ', (q_req ℓ').isSome = Bool.true → ℓ' ∈ ls_in := fun ℓ' hs => by
      by_cases he : ℓ' = ℓ
      · subst he; rw [hfresh_q] at hs; cases hs
      · exact hcov_in ℓ' (by simp [q_req', he, hs])
    have hwrap_eq : wrapBackExpandRef σ σ₀ r τ₀ A backA allIns = backA allIns := by
      dsimp only [wrapBackExpandRef]; rw [← hin_eq]
      let inVals := allIns.take A_exp.inSlotData.length
      have hlen_in_le : A_exp.inSlotData.length ≤ allIns.length := by
        rw [hlen_rem]; conv => rhs; dsimp only [RegionAbs.allInSlotData]; rw [hin_slot_A', List.length_append, List.length_append]
        exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
      have hlen_exp : inVals.length = A_exp.inSlotData.length := List.length_take_of_le hlen_in_le
      have hmap_id : A_exp.inSlotData.map (lookupSlotDataVal (A_exp.inSlotData.zip allIns)) = inVals := by
        rw [zip_eq_zip_take_left A_exp.inSlotData allIns]
        have h := map_lookupSlotDataVal_pfx_zip_append [] A_exp.inSlotData inVals []
          (fun _ _ _ hq => by cases hq) hnd_exp hlen_exp
        rw [List.nil_append, List.append_nil] at h; exact h
      rw [hmap_id, List.take_append_drop]
    irevert Hwp; rw [hwrap_eq]; iintro Hwp
    icases (hshr_split ls_in hnd_in hcov_in) $$ Hshr' with ⟨Htok, Hshr⟩
    ihave Hpsi := hpsi_step $$ [Hpsi' Htok]
    · iframe Hpsi' Htok
    ihave Hmut : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A) (allIns.take A.numLoansMut) nestedIns $$ [Hmut']
    · irevert Hmut'; rw [hmut_tys_A', hnl_eq]; iintro Hmut'
      iapply (absMutLoanInputsNested_congr_loanMap fun p hp =>
        (hL_old p.1 (mem_regionAbsLoanMutTys_containsLoan hp)).symm) $$ Hmut'
    have hprojl_eq : A'.projLoansData.length = A.projLoansData.length := by
      have h1 := congrArg List.length hin_eq
      simp only [RegionAbs.inSlotData, List.length_append] at h1
      change A'.projLoansData.length = A.projLoansData.length
      exact Nat.add_left_cancel h1
    have hnin_eq : A'.numInSlots = A.numInSlots := by
      rw [RegionAbs.numInSlots_eq, RegionAbs.numInSlots_eq, hnl_eq]
      exact congrArg (A.numLoansMut + ·) hprojl_eq
    have hlen_rem_in : allIns.length = (A.allInSlotData ctx.edgeChildTys).length := by rw [← hallIn_eq]; exact hlen_rem
    irevert Hpmut' Hpend Hch HchShr HexIn
    rw [hnl_eq, hprojl_eq, hpmut_eq, hpend_in, hppj_eq, hnin_eq,
      show A'.absId = A.absId from rfl, show A'.waitsOn = A.waitsOn from rfl, hallIn_eq]
    iintro Hpmut0 Hpend0 Hch0 HchShr0 HexIn0
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen_rem_in, hnd_in, hcov_old⟩
      Hwp Hmut Hpmut0 Hpend0 Hch0 HchShr0 Hpm Hres0 HexIn0 HexShrIn Hshr Hraw0 Hpsh0 Hpsi with
      ⟨%allOuts, %ls_out, ⟨%hout, %hnd_out, %hcov_out⟩, HΨ, Hkp, Hpout, Hpend_out, HresLoan, Hrem, HchShrOut, Hshr_out, Hpso, Hextra, HexShrOut⟩
    imodintro; iexists allOuts, ls_out
    isplitl []; · ipureintro; exact ⟨by rw [hallOut]; exact hout, hnd_out, hcov_out⟩
    have hpend_tbl : absPendingProjOutputs (GF := GF) γt M ctx
        (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns) A.projs
        ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) =
        absPendingProjOutputs γt M ctx
        (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) A.projs
        ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) := by
      rw [hallIn_eq]
    rw [hallOut, hnout, hmut_tys_A']
    iframe HΨ HresLoan Hrem HchShrOut Hextra HexShrOut
    isplitl [Hkp]
    · rw [hbor_tys_A', hnb_eq]
      iapply (absMutBorrowOutputsNested_congr_loanMap fun p hp =>
        hL_old p.1 (mem_regionAbsBorrowMutTys_containsLoan hp)) $$ Hkp
    isplitl [Hpout]; · rw [hnb_eq, ← hpout_same]; iexact Hpout
    isplitl [Hpend_out]; · rw [hpend_out]; iexact Hpend_out
    isplitl [Hshr_out]
    · iapply ((shrTokBag_congr_loanMap fun ℓ' _ hs =>
          (hL_old ℓ' (regionAbs_containsLoan_of_containsBorrowShrRes
            (RegionAbs.containsBorrowShrRes_of_containsTopBorrowShrRes (hfout ℓ' ▸ hs)))).symm).trans
        (shrTokBag_congr_shrCtx fun ℓ' _ hs =>
          (hS_old ℓ' (regionAbs_containsLoan_of_containsBorrowShrRes
            (RegionAbs.containsBorrowShrRes_of_containsTopBorrowShrRes (hfout ℓ' ▸ hs)))).symm)) $$ Hshr_out
    · rw [← hpso_same]; iexact Hpso

theorem OwnAbsListNested.extract_hasBack {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)} :
    ∀ {abs : List RegionAbs},
      OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
        ⌜∀ A ∈ abs, (ρ.getBack A.absId).isSome = Bool.true⌝ ∗
        OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf extraShrOutsOf extraShrInOf
  | [] => by
    iintro H; isplitl []
    · ipureintro; intro _ h; cases h
    · iexact H
  | A :: As => by
    dsimp only [OwnAbsListNested]; iintro Hcons
    icases BI.BigSepL.bigSepL_cons.mp $$ Hcons with ⟨HA, HAs⟩
    ihave ⟨%hbk, HA'⟩ : (⌜(ρ.getBack A.absId).isSome = Bool.true⌝ ∗
        OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
          (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId)) $$ [HA]
    · irevert HA; dsimp only [OwnAbsEntryNested]
      cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld, %hmeta, Hrest⟩
        isplitl []; · ipureintro; simp [hmeta.1]
        isplitl []; · iexact Hag
        iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
        isplitl []; · ipureintro; exact hmeta
        · iexact Hrest
      · iintro ⟨#Hag, %v_back, %hback, %hrest⟩
        isplitl []; · ipureintro; simp [hback]
        isplitl []; · iexact Hag
        iexists v_back; ipureintro; exact ⟨hback, hrest⟩
    ihave ⟨%hAs, HAs'⟩ : (⌜∀ B ∈ As, (ρ.getBack B.absId).isSome = Bool.true⌝ ∗
        OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut As extraOutsOf extraInOf extraShrOutsOf extraShrInOf) $$ [HAs]
    · iapply (OwnAbsListNested.extract_hasBack (abs := As)); dsimp only [OwnAbsListNested]; iexact HAs
    isplitl []
    · ipureintro; intro B hB; rcases List.mem_cons.mp hB with rfl | hB'; exact hbk; exact hAs B hB'
    · iapply BI.BigSepL.bigSepL_cons.mpr; irevert HAs'; dsimp only [OwnAbsListNested]; iintro HAs'; iframe HA' HAs'

theorem OwnAbsListNested.extract_qReq_dom {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)} :
    ∀ {abs : List RegionAbs},
      OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
        ⌜∀ A ∈ abs, ∀ ℓ, (fracsReq A.absId ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true⌝ ∗
        OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf extraShrOutsOf extraShrInOf
  | [] => by
    iintro H; isplitl []
    · ipureintro; intro _ h; cases h
    · iexact H
  | A :: As => by
    dsimp only [OwnAbsListNested]; iintro Hcons
    icases BI.BigSepL.bigSepL_cons.mp $$ Hcons with ⟨HA, HAs⟩
    ihave ⟨HA', %hdom⟩ := OwnAbsEntryNested.extract_dom $$ HA
    ihave ⟨%hAs, HAs'⟩ : (⌜∀ B ∈ As, ∀ ℓ, (fracsReq B.absId ℓ).isSome = Bool.true → B.containsLoanShr ℓ = Bool.true⌝ ∗
        OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut As extraOutsOf extraInOf extraShrOutsOf extraShrInOf) $$ [HAs]
    · iapply (OwnAbsListNested.extract_qReq_dom (abs := As)); dsimp only [OwnAbsListNested]; iexact HAs
    isplitl []
    · ipureintro; intro B hB; rcases List.mem_cons.mp hB with rfl | hB'; exact hdom.1; exact hAs B hB'
    · iapply BI.BigSepL.bigSepL_cons.mpr; irevert HAs'; dsimp only [OwnAbsListNested]; iintro HAs'; iframe HA' HAs'

theorem OwnAbsListNested.bigSepL_frac_eq_none {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    {abs : List RegionAbs} {ℓ : Loan}
    (hn : ∀ A ∈ abs, A.containsBorrowShrRes ℓ = Bool.false) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      ⌜∀ A ∈ abs, fracsOut A.absId ℓ = none⌝ ∗
        OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  induction abs with
  | nil =>
    iintro H; isplitl []
    · ipureintro; intro _ h; cases h
    · iexact H
  | cons A As ih =>
    dsimp only [OwnAbsListNested]; iintro Hcons
    icases BI.BigSepL.bigSepL_cons.mp $$ Hcons with ⟨HA, HAs⟩
    ihave ⟨HA', %hdom⟩ := OwnAbsEntryNested.extract_dom $$ HA
    have hnoneA : fracsOut A.absId ℓ = none := by
      cases hf : fracsOut A.absId ℓ with
      | none => rfl
      | some _ =>
        have htop := RegionAbs.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false (hn A (.head _))
        have := hdom.2 ℓ; simp [hf, htop] at this
    ihave ⟨%hAs, HAs'⟩ : (⌜∀ B ∈ As, fracsOut B.absId ℓ = none⌝ ∗
        OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut As extraOutsOf extraInOf extraShrOutsOf extraShrInOf) $$ [HAs]
    · iapply (ih fun B hB => hn B (.tail _ hB)); dsimp only [OwnAbsListNested]; iexact HAs
    isplitl []
    · ipureintro; intro B hB; rcases List.mem_cons.mp hB with rfl | hB'; exact hnoneA; exact hAs B hB'
    · iapply BI.BigSepL.bigSepL_cons.mpr; irevert HAs'; dsimp only [OwnAbsListNested]; iintro HAs'; iframe HA' HAs'

end ExpandLiftHelpers

/-! ## Section 2: Shared Pure Helpers & `reorg_expandSymPair_nested_sound` -/

theorem HandoffEdgesWF.of_map {GF : BundledGFunctors} {Ω Ω' : State} {edges : List (HandoffEdge GF)}
    (hedges : HandoffEdgesWF Ω edges)
    (hmap : ∀ B ∈ Ω.abs, ∃ B' ∈ Ω'.abs, B'.absId = B.absId ∧ B'.waitsOn = B.waitsOn) :
    HandoffEdgesWF Ω' edges := fun e he => by
  obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hw⟩⟩ := hedges e he
  obtain ⟨P', hP', hP'id, _⟩ := hmap P hP
  obtain ⟨C', hC', hC'id, hC'w⟩ := hmap C hC
  exact ⟨⟨P', hP', hP'id.trans hPid⟩, ⟨C', hC', hC'id.trans hCid, hC'w ▸ hw⟩⟩

theorem val_ty_update_eq {u w : Val} (hty : w.ty = u.ty) :
    ∀ {v v' : Val} {vh : ValHole},
      v.lookup vh = some u → v.update vh w = some v' → v'.ty = v.ty := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup; exact hty
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair a b iha ihb =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup; exact hty
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', rfl⟩ := hup; simp [Val.ty, iha hlk ha']
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨b', hb', rfl⟩ := hup; simp [Val.ty, ihb hlk hb']
  | left a _ iha | right a _ iha | borrowMut _ a iha | loanShr _ a iha =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup; exact hty
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', rfl⟩ := hup; simp [Val.ty, iha hlk ha']

theorem val_mutLists_update_of_ty_eq {u w : Val} (hty : w.ty = u.ty)
    (hu_lm : activeLoanMutTys u = []) (hw_lm : activeLoanMutTys w = [])
    (hu_bm : activeBorrowMutTys u = []) (hw_bm : activeBorrowMutTys w = [])
    (hu_lmd : u.activeLoansMutData = []) (hw_lmd : w.activeLoansMutData = [])
    (hu_bmd : u.activeBorrowsMutData = []) (hw_bmd : w.activeBorrowsMutData = []) :
    ∀ {v v' : Val} {vh : ValHole},
      v.lookup vh = some u → v.update vh w = some v' →
      activeLoanMutTys v' = activeLoanMutTys v ∧
      activeBorrowMutTys v' = activeBorrowMutTys v ∧
      v'.activeLoansMutData = v.activeLoansMutData ∧
      v'.activeBorrowsMutData = v.activeBorrowsMutData := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      exact ⟨hw_lm.trans hu_lm.symm, hw_bm.trans hu_bm.symm, hw_lmd.trans hu_lmd.symm, hw_bmd.trans hu_bmd.symm⟩
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair a b iha ihb =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      exact ⟨hw_lm.trans hu_lm.symm, hw_bm.trans hu_bm.symm, hw_lmd.trans hu_lmd.symm, hw_bmd.trans hu_bmd.symm⟩
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', rfl⟩ := hup
        obtain ⟨h1, h2, h3, h4⟩ := iha hlk ha'
        exact ⟨by simp [activeLoanMutTys, h1], by simp [activeBorrowMutTys, h2],
          by simp [Val.activeLoansMutData, h3], by simp [Val.activeBorrowsMutData, h4]⟩
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨b', hb', rfl⟩ := hup
        obtain ⟨h1, h2, h3, h4⟩ := ihb hlk hb'
        exact ⟨by simp [activeLoanMutTys, h1], by simp [activeBorrowMutTys, h2],
          by simp [Val.activeLoansMutData, h3], by simp [Val.activeBorrowsMutData, h4]⟩
  | left a _ iha | right a _ iha | loanShr _ a iha =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      exact ⟨hw_lm.trans hu_lm.symm, hw_bm.trans hu_bm.symm, hw_lmd.trans hu_lmd.symm, hw_bmd.trans hu_bmd.symm⟩
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', rfl⟩ := hup
      obtain ⟨h1, h2, h3, h4⟩ := iha hlk ha'
      exact ⟨h1, h2, h3, h4⟩
  | borrowMut ℓ' a iha =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      exact ⟨hw_lm.trans hu_lm.symm, hw_bm.trans hu_bm.symm, hw_lmd.trans hu_lmd.symm, hw_bmd.trans hu_bmd.symm⟩
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', rfl⟩ := hup
      obtain ⟨h1, _, h3, _⟩ := iha hlk ha'
      have htya := val_ty_update_eq hty hlk ha'
      exact ⟨h1, by simp [activeBorrowMutTys, htya], h3, by simp [Val.activeBorrowsMutData, htya]⟩

private theorem val_containsTopBorrowShrRes_update_self_eq {u u₀ w u' : Val} {vh : ValHole}
    (hvl : u.lookup vh = some u₀) (hvu : u.update vh w = some u')
    (hu₀ : ∀ ℓ', u₀.containsTopBorrowShrRes ℓ' = Bool.false)
    (hw : ∀ ℓ', w.containsTopBorrowShrRes ℓ' = Bool.false) :
    ∀ ℓ', u'.containsTopBorrowShrRes ℓ' = u.containsTopBorrowShrRes ℓ' := by
  induction u generalizing vh u' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; intro ℓ'; simp [Val.containsTopBorrowShrRes, ih hvl ha ℓ']
  | loanShr _ a _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; intro ℓ'; rfl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; intro ℓ'; simp [Val.containsTopBorrowShrRes, iha hvl ha ℓ']
      · cases hb : b.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu; intro ℓ'; simp [Val.containsTopBorrowShrRes, ihb hvl hb ℓ']

theorem val_contains_or_of_lookup_update {v u w v' : Val} {vh : ValHole}
    (hlk : v.lookup vh = some u) (hup : v.update vh w = some v') :
    (∀ ℓ, u.containsBorrowShrRes ℓ = Bool.false →
      v'.containsBorrowShrRes ℓ = (v.containsBorrowShrRes ℓ || w.containsBorrowShrRes ℓ)) ∧
    (∀ ℓ, u.containsLoanShr ℓ = Bool.false →
      v'.containsLoanShr ℓ = (v.containsLoanShr ℓ || w.containsLoanShr ℓ)) ∧
    (∀ ℓ, u.containsLoanMut ℓ = Bool.false →
      v'.containsLoanMut ℓ = (v.containsLoanMut ℓ || w.containsLoanMut ℓ)) ∧
    (∀ ℓ, u.containsLoan ℓ = Bool.false →
      v'.containsLoan ℓ = (v.containsLoan ℓ || w.containsLoan ℓ)) := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk
      simp only [Val.update, Option.some.injEq] at hup; subst hup
      exact ⟨fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h]⟩
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk
      simp only [Val.update, Option.some.injEq] at hup; subst hup
      exact ⟨fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h]⟩
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      · cases ha : a.update vh' w with
        | none => simp [ha] at hup
        | some a' =>
          simp only [ha, Option.map_some, Option.some.injEq] at hup; subst hup
          have ih := iha hlk ha
          exact ⟨fun ℓ h => by simp [Val.containsBorrowShrRes, ih.1 ℓ h, Bool.or_assoc, Bool.or_comm],
            fun ℓ h => by simp [Val.containsLoanShr, ih.2.1 ℓ h, Bool.or_assoc, Bool.or_comm],
            fun ℓ h => by simp [Val.containsLoanMut, ih.2.2.1 ℓ h, Bool.or_assoc, Bool.or_comm],
            fun ℓ h => by simp [Val.containsLoan, ih.2.2.2 ℓ h, Bool.or_assoc, Bool.or_comm]⟩
      · cases hb : b.update vh' w with
        | none => simp [hb] at hup
        | some b' =>
          simp only [hb, Option.map_some, Option.some.injEq] at hup; subst hup
          have ih := ihb hlk hb
          exact ⟨fun ℓ h => by simp [Val.containsBorrowShrRes, ih.1 ℓ h, Bool.or_assoc],
            fun ℓ h => by simp [Val.containsLoanShr, ih.2.1 ℓ h, Bool.or_assoc],
            fun ℓ h => by simp [Val.containsLoanMut, ih.2.2.1 ℓ h, Bool.or_assoc],
            fun ℓ h => by simp [Val.containsLoan, ih.2.2.2 ℓ h, Bool.or_assoc]⟩
  | left a _ iha | right a _ iha | borrowMut _ a iha | loanShr _ a iha =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk
      simp only [Val.update, Option.some.injEq] at hup; subst hup
      exact ⟨fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h], fun _ h => by simp [h]⟩
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      cases ha : a.update vh' w with
      | none => simp [ha] at hup
      | some a' =>
        simp only [ha, Option.map_some, Option.some.injEq] at hup; subst hup
        have ih := iha hlk ha
        exact ⟨fun ℓ h => by simp [Val.containsBorrowShrRes, ih.1 ℓ h],
          fun ℓ h => by simp [Val.containsLoanShr, ih.2.1 ℓ h, Bool.or_assoc],
          fun ℓ h => by simp [Val.containsLoanMut, ih.2.2.1 ℓ h],
          fun ℓ h => by simp [Val.containsLoan, ih.2.2.2 ℓ h, Bool.or_assoc]⟩

private theorem valShrNodes_false_of_noLoanShr {w : Val} (hw : ∀ ℓ, w.containsLoanShr ℓ = Bool.false) :
    ∀ {ℓ p}, ¬ valShrNodes w ℓ p := by
  intro ℓ p hn
  induction w generalizing p with
  | loanShr ℓ' y ih =>
    rcases hn with ⟨rfl, _⟩ | hy
    · have := hw ℓ; simp [Val.containsLoanShr] at this
    · exact ih (fun ℓ₁ => by have := hw ℓ₁; simp [Val.containsLoanShr] at this; exact this.2) hy
  | pair a b iha ihb =>
    rcases hn with ⟨q, _, ha⟩ | ⟨q, _, hb⟩
    · exact iha (fun ℓ₁ => by have := hw ℓ₁; simp [Val.containsLoanShr] at this; exact this.1) ha
    · exact ihb (fun ℓ₁ => by have := hw ℓ₁; simp [Val.containsLoanShr] at this; exact this.2) hb
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    obtain ⟨q, _, ha⟩ := hn
    exact ih (fun ℓ₁ => by simpa [Val.containsLoanShr] using hw ℓ₁) ha
  | _ => cases hn

theorem val_update_noLoanShr_triples {u w : Val} (hw_ls : ∀ ℓ, w.containsLoanShr ℓ = Bool.false)
    {v v' : Val} {vh : ValHole} (hlk : v.lookup vh = some u) (hup : v.update vh w = some v') :
    ∀ ℓ_s p ℓ', valShrTriples v' ℓ_s p ℓ' → valShrTriples v ℓ_s p ℓ' := by
  intro ℓ_s p ℓ' hT
  rcases valShrTriples_update hlk hup ℓ_s p ℓ' hT with h | h | ⟨_, _, _, _, _, _, hn, _⟩
  · exact h
  · have hc := (valShrTriples_containsLoanShr h).1; rw [hw_ls] at hc; cases hc
  · exact False.elim (valShrNodes_false_of_noLoanShr hw_ls hn)

theorem flatMap_list_set_eq' {α β : Type} {f : α → List β} {xs : List α} {idx : Nat}
    {x x' : α} (hidx : xs[idx]? = some x) (hf : f x' = f x) :
    (xs.set idx x').flatMap f = xs.flatMap f := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons y ys ih =>
    cases idx with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx; subst hidx; simp [List.set_cons_zero, hf]
    | succ n => simp only [List.getElem?_cons_succ] at hidx; simp [List.set_cons_succ, ih hidx]

private theorem absProj_expandSymPair_containsLoan' (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
    (ℓ : Loan) (p : AbsProj) :
    ((AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁ p).any (·.containsLoan ℓ)) = p.containsLoan ℓ := by
  cases p with
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    simp [AbsProj.expandSymPair]
  | projLoans s t r' =>
    cases t <;> simp only [AbsProj.expandSymPair]
    case pair =>
      by_cases hs : s = σ
      · simp only [hs, beq_self_eq_true, ↓reduceIte]
        split <;> split <;> simp [AbsProj.containsLoan]
      · simp [hs, AbsProj.containsLoan]
    all_goals
      (by_cases hs : s = σ <;> simp [hs, AbsProj.containsLoan])

theorem valAllSymBs_imp_containsSym' {σ : SymId} {v : Val} (hm : σ ∈ valAllSymBs v) :
    v.containsSym σ = Bool.true :=
  valContainsSym_of_valContainsSymB (mem_valAllSymBs_iff.mp hm)

theorem State.abs_map_projs_update' {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  induction h generalizing Ω Ω' w with
  | id id₀ => cases hupd; rfl
  | abs absId idx =>
    dsimp only [State.update] at hupd
    cases hf : Ω.findAbs? absId with
    | none => rw [hf] at hupd; cases hupd
    | some A =>
      rw [hf] at hupd
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd
        subst hupd; dsimp only [State.updateAbsVals]; rw [List.map_map]; congr 1
        funext B; dsimp only [Function.comp]; split <;> rfl
      · simp only [hlt, ↓reduceIte] at hupd; cases hupd
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

theorem stateContainsSym_of_mem_stateValSymBs' {Ω : State} {σ : SymId}
    (hm : σ ∈ stateValSymBs Ω) : Ω.containsSym σ := by
  dsimp only [stateValSymBs] at hm
  rcases List.mem_append.mp hm with he | ha
  · obtain ⟨id', u', hg, hcs⟩ := mem_stateEnvSymBs_iff.mp he
    exact .inl ⟨id', u', hg, valContainsSym_of_valContainsSymB hcs⟩
  · rw [List.mem_flatMap] at ha; obtain ⟨A, hA, ha'⟩ := ha
    rw [List.mem_flatMap] at ha'; obtain ⟨w, hw, hwa⟩ := ha'
    refine .inr ⟨A, hA, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
    exact .inl ⟨w, hw, valAllSymBs_imp_containsSym' hwa⟩

theorem State.containsSym_of_projBorrows' {Ω : State} {A : RegionAbs} {σ : SymId}
    {τ : Ty} {R : List RegionVar} (hA : A ∈ Ω.abs) (hp : AbsProj.projBorrows σ τ R ∈ A.projs) :
    Ω.containsSym σ :=
  .inr ⟨A, hA, by
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨.projBorrows σ τ R, hp, by simp [AbsProj.containsSym]⟩⟩

theorem val_isBot_false_of_lookup_ne_bot' {v u : Val} {vh : ValHole}
    (hlk : v.lookup vh = some u) (hu : u.isBot = Bool.false) : v.isBot = Bool.false := by
  cases v with
  | bot _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact hu
    · rw [Val.lookup_prepend] at hlk; cases δ <;> cases hlk
  | _ => rfl

theorem val_isBot_false_of_update_ne_bot' {v w v' : Val} {vh : ValHole}
    (hup : v.update vh w = some v') (hw : w.isBot = Bool.false) : v'.isBot = Bool.false := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hup; subst hup; exact hw
    · rw [Val.update_prepend] at hup; cases δ <;> cases hup
  | pair a b _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hup; subst hup; exact hw
    · rw [Val.update_prepend] at hup; cases δ <;> simp only at hup <;> try contradiction
      · cases ha : a.update vh' w with | none => simp [ha] at hup | some a' => simp only [ha, Option.map_some, Option.some.injEq] at hup; subst hup; rfl
      · cases hb : b.update vh' w with | none => simp [hb] at hup | some b' => simp only [hb, Option.map_some, Option.some.injEq] at hup; subst hup; rfl
  | left a _ _ | right a _ _ | borrowMut _ a _ | loanShr _ a _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hup; subst hup; exact hw
    · rw [Val.update_prepend] at hup; cases δ <;> simp only at hup <;> try contradiction
      cases ha : a.update vh' w with | none => simp [ha] at hup | some a' => simp only [ha, Option.map_some, Option.some.injEq] at hup; subst hup; rfl

theorem valMatchesLLBCShr_lookup' {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx} :
    ∀ {v u : Val} {vh : ValHole} {v_llbc : LLBC.Val} {hv : DataVal},
      v.lookup vh = some u → ValMatchesLLBCShr L S ρ v v_llbc hv S_sym →
      ∃ u_llbc hu, ValMatchesLLBCShr L S ρ u u_llbc hu S_sym := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro u vh v_llbc hv hlk hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact ⟨v_llbc, hv, hvm⟩
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair _ _ ih₀ ih₁ =>
    intro u vh v_llbc hv hlk hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact ⟨v_llbc, hv, hvm⟩
    · rw [Val.lookup_prepend] at hlk; rcases hvm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      · exact ih₀ hlk hm₀
      · exact ih₁ hlk hm₁
  | left _ _ ih | right _ _ ih =>
    intro u vh v_llbc hv hlk hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact ⟨v_llbc, hv, hvm⟩
    · rw [Val.lookup_prepend] at hlk; rcases hvm with ⟨u₀, τ', h₀, rfl, _, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      exact ih hlk hm₀
  | borrowMut _ _ ih =>
    intro u vh v_llbc hv hlk hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact ⟨v_llbc, hv, hvm⟩
    · rw [Val.lookup_prepend] at hlk; rcases hvm with ⟨u₀, rfl, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      exact ih hlk hm₀
  | loanShr _ _ ih =>
    intro u vh v_llbc hv hlk hvm
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact ⟨v_llbc, hv, hvm⟩
    · rw [Val.lookup_prepend] at hlk; rcases hvm with ⟨_, hm₀⟩
      cases δ₀ <;> simp only [Val.lookup] at hlk <;> try contradiction
      exact ih hlk hm₀

theorem wrapBackExpandPair_congr_inSlotData' {Eff : LeanDev.ITree.Effect}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {A₁ A₂ : RegionAbs} {back : BackClosure Eff}
    (hin : A₁.inSlotData = A₂.inSlotData) (hpr : A₁.projs = A₂.projs) :
    wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A₁ back = wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ A₂ back := by
  funext remVals
  have hin_exp : (A₁.expandSymPair σ σ₀ σ₁ τ₀ τ₁).inSlotData = (A₂.expandSymPair σ σ₀ σ₁ τ₀ τ₁).inSlotData := by
    have hmap : A₁.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)) = A₂.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)) := by
      dsimp only [RegionAbs.inSlotData] at hin
      rw [show A₁.projLoansData = A₂.projLoansData by simp [RegionAbs.projLoansData, hpr]] at hin
      exact List.append_cancel_right hin
    simp only [RegionAbs.inSlotData, RegionAbs.expandSymPair, RegionAbs.loansMutData, RegionAbs.projLoansData, hpr]
    dsimp only [RegionAbs.loansMutData] at hmap; exact congrArg (· ++ _) hmap
  rw [wrapBackExpandPair_eq, wrapBackExpandPair_eq, hin, hpr]; dsimp only; rw [hin_exp]

theorem State.findSharedLoanVal?_update_of_countZero' {Ω Ω₁ : State} {h : Hole} {u w : Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hu₁ : Ω₁.UniqueLoanShr)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω₁)
    (hu_no : ∀ ℓ', u.countLoanShr ℓ' = 0) (hw_no : ∀ ℓ', w.countLoanShr ℓ' = 0)
    {ℓ : Loan} {v_shr : Val} (hf : Ω.findSharedLoanVal? ℓ = some v_shr) :
    ∃ v_shr', Ω₁.findSharedLoanVal? ℓ = some v_shr' ∧
      (v_shr' = v_shr ∨ ∃ vh_v, v_shr.lookup vh_v = some u ∧ v_shr.update vh_v w = some v_shr') := by
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    exact State.findSharedLoanVal?_set_of_countZero hu hu₁ hget hvl hvu (hu_no ℓ) (hw_no ℓ) hf
  | true =>
    obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, rfl⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
    exact State.findSharedLoanVal?_updateAbsVals_of_countZero hall hu hu₁ hfA hidx hvl hvu (hu_no ℓ) (hw_no ℓ) hf

theorem State.containsLoanShr_of_findSharedLoanVal?_self' {Ω : State} {ℓ : Loan} {w : Val}
    (hu : Ω.UniqueLoanShr) (hf : Ω.findSharedLoanVal? ℓ = some w) : Ω.containsLoanShr ℓ := by
  rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ)).mp hf with ⟨id, z, hg, hfz⟩ | ⟨A, hA, z, hz, hfz⟩
  · exact .inl ⟨id, z, hg, Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩
  · exact .inr ⟨A, hA, List.any_eq_true.mpr ⟨z, hz,
      Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩⟩

private theorem ExtSymCtxPin.of_expandSymPair' {S_sym_ext S_sym S_sym' : SymCtx}
    {Ω Ω₁ : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hExt : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (hupd : Ω.update h (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)) = some Ω₁)
    (hS : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ') :
    ExtSymCtxPin S_sym_ext S_sym' (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) := by
  intro σ_e sr hs
  obtain ⟨⟨B, hB, τ_b, R_b, hpB⟩, hnl, hnv, hss⟩ := hExt σ_e sr hs
  have hcs := State.containsSym_of_projBorrows' hB hpB
  have hne₀ : σ₀ ≠ σ_e := fun he => hfresh₀ (he ▸ hcs)
  have hne₁ : σ₁ ≠ σ_e := fun he => hfresh₁ (he ▸ hcs)
  have hprojs₁ := State.abs_map_projs_update' hupd
  obtain ⟨B₁, hB₁, hpeq₁⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem (f := RegionAbs.projs) hB)
  have hmk_sym : ∀ {s t}, (Val.mkSym s t).containsSym σ_e = Bool.true → s = σ_e := fun {s t} hc => by
    cases hb : t.hasBorrows <;> simp [Val.mkSym, hb, Val.containsSym] at hc <;> exact hc.symm
  refine ⟨?_, ?_, ?_, (hS σ_e (fun hfr => hfr hcs)).trans hss⟩
  · refine ⟨B₁.expandSymPair σ σ₀ σ₁ τ₀ τ₁, List.mem_map_of_mem hB₁, τ_b, R_b, ?_⟩
    exact List.mem_flatMap.mpr ⟨.projBorrows σ_e τ_b R_b, hpeq₁ ▸ hpB, by simp [AbsProj.expandSymPair]⟩
  · intro B' hB' p hp hpl hpid
    dsimp only [State.expandSymPairProjs] at hB'
    obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
    obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp
    obtain ⟨C₀, hC₀, hpeq₀⟩ := List.mem_map.mp (hprojs₁.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hC₁)
    cases q with
    | projLoans s t R_q =>
      cases t with
      | pair a b =>
        dsimp only [AbsProj.expandSymPair] at hpq
        split at hpq
        · rcases List.mem_append.mp hpq with h0 | h1
          · split at h0 <;> simp only [List.mem_singleton, List.not_mem_nil] at h0 <;> try contradiction
            subst h0; exact hne₀ hpid
          · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1 <;> try contradiction
            subst h1; exact hne₁ hpid
        · simp only [List.mem_singleton] at hpq; subst hpq
          exact hnl C₀ hC₀ (.projLoans s (.pair a b) R_q) (hpeq₀ ▸ hq) rfl hpid
      | _ =>
        simp only [AbsProj.expandSymPair, List.mem_singleton] at hpq; subst hpq
        exact hnl C₀ hC₀ (.projLoans s _ _) (hpeq₀ ▸ hq) rfl hpid
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [AbsProj.expandSymPair, List.mem_singleton] at hpq; subst hpq; cases hpl
  · intro hc
    have hc₁ : Ω₁.containsValsSym σ_e := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', hv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · dsimp only [State.expandSymPairProjs] at hB'
        obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
        exact .inr ⟨C₁, hC₁, hv⟩
    rcases EnvStateITree.containsValsSym_of_update hupd hc₁ with hwc | hΩc
    · simp only [Val.containsSym, Bool.or_eq_true] at hwc
      rcases hwc with h0 | h1
      · exact hne₀ (hmk_sym h0)
      · exact hne₁ (hmk_sym h1)
    · exact hnv hΩc

theorem shrSpineOK_eq_of_eqUpToRegions {τ τ' : Ty} (h : EqUpToRegions τ τ') (v : LLBC.Val) :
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

/-- Soundness of `Reorg-Expand-SymPair` on `OwnStateNestedBaseFrameAt` and `applyReorgExpandSymPairITree`. -/
theorem reorg_expandSymPair_nested_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF}
    {m : SymMode} {Ω Ω₁ : State} {ρ : SemEnv Eff}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {R : Type} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁) (hne : σ₀ ≠ σ₁)
    (hupd : Ω.update h (.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true)
    (hctx : UniversalNestedCtxWF ctx) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (applyReorgExpandSymPairITree Ω h σ σ₀ σ₁ τ₀ τ₁ k ρ) Φ ={M}=∗
      ∃ ρ', ⌜NestedReorgBaseWF (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ := by
  let w_new := Val.pair (Val.mkSym σ₀ τ₀) (Val.mkSym σ₁ τ₁)
  let Ω' := Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁
  have hσ_mem : σ ∈ stateValSymBs Ω :=
    mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB])
  have hne₀_σ : σ₀ ≠ σ := fun he => hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs' hσ_mem)
  have hne₁_σ : σ₁ ≠ σ := fun he => hfresh₁ (he ▸ stateContainsSym_of_mem_stateValSymBs' hσ_mem)
  have hsymB_τ : StateSymBType Ω σ (.pair τ₀ τ₁) :=
    stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])
  have hw_nls : ∀ ℓ, w_new.containsLoanShr ℓ = Bool.false := fun ℓ => by
    have hmk : ∀ s t, (Val.mkSym s t).containsLoanShr ℓ = Bool.false := fun s t => by
      dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, Val.containsLoanShr, hmk]
  have hw_nbr : ∀ ℓ, w_new.containsBorrowShrRes ℓ = Bool.false := fun ℓ => by
    have hmk : ∀ s t, (Val.mkSym s t).containsBorrowShrRes ℓ = Bool.false := fun s t => by
      dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, Val.containsBorrowShrRes, hmk]
  have hw_nlm : ∀ ℓ, w_new.containsLoanMut ℓ = Bool.false := fun ℓ => by
    have hmk : ∀ s t, (Val.mkSym s t).containsLoanMut ℓ = Bool.false := fun s t => by
      dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, Val.containsLoanMut, hmk]
  have hw_nln : ∀ ℓ, w_new.containsLoan ℓ = Bool.false := fun ℓ => by
    have hmk : ∀ s t, (Val.mkSym s t).containsLoan ℓ = Bool.false := fun s t => by
      dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, Val.containsLoan, hmk]
  have hw_lm : activeLoanMutTys w_new = [] := by
    have hmk : ∀ s t, activeLoanMutTys (Val.mkSym s t) = [] := fun s t => by dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, activeLoanMutTys, hmk]
  have hw_bm : activeBorrowMutTys w_new = [] := by
    have hmk : ∀ s t, activeBorrowMutTys (Val.mkSym s t) = [] := fun s t => by dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, activeBorrowMutTys, hmk]
  have hw_lmd : w_new.activeLoansMutData = [] := by
    have hmk : ∀ s t, (Val.mkSym s t).activeLoansMutData = [] := fun s t => by dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, Val.activeLoansMutData, hmk]
  have hw_bmd : w_new.activeBorrowsMutData = [] := by
    have hmk : ∀ s t, (Val.mkSym s t).activeBorrowsMutData = [] := fun s t => by dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, Val.activeBorrowsMutData, hmk]
  have hw_ty : w_new.ty = (Val.symB σ (.pair τ₀ τ₁)).ty := by
    have hmk : ∀ s t, (Val.mkSym s t).ty = t := fun s t => by dsimp only [Val.mkSym]; split <;> rfl
    simp [w_new, Val.ty, hmk]
  iintro Hframe Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %edges,
      %hExt, ⟨⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
       %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  icases OwnAbsListNested.extract_hasBack $$ Habs with ⟨%hbacks, Habs⟩
  have habs_expand : ∀ {v₀ v₁ : LLBC.Val} {shr₀ shr₁ : ShrList} {isOwn : Bool}
      {S_sym' : SymCtx} {ρ₂ : SemEnv Eff} {As : List RegionAbs},
      S_sym σ = some (if isOwn then .owned (.pair v₀ v₁) (shr₀ ++ shr₁)
        else .shared (.pair v₀ v₁) (shr₀ ++ shr₁)) →
      splitShrFor τ₀ v₀ (shr₀ ++ shr₁) = some (shr₀, shr₁) →
      S_sym' σ₀ = some (if isOwn then .owned v₀ shr₀ else .shared v₀ shr₀) →
      S_sym' σ₁ = some (if isOwn then .owned v₁ shr₁ else .shared v₁ shr₁) →
      (∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ') →
      (∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
        τ₀'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₀ τ₀' v₀) →
      (∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
        τ₁'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₁ τ₁' v₁) →
      (∀ B ∈ Ω.abs, ρ₂.getBack B.absId =
        if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
        then match ρ.getBack B.absId with
          | some backB => some (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ B backB)
          | none => none
        else ρ.getBack B.absId) →
      (∀ B ∈ As, ∃ B₀ ∈ Ω.abs, B.absId = B₀.absId ∧ B.projs = B₀.projs ∧
        B.inSlotData = B₀.inSlotData ∧ B.waitsOn = B₀.waitsOn ∧ B.pendingProjLoansData = B₀.pendingProjLoansData) →
      (∀ B ∈ As, (B.expandSymPair σ σ₀ σ₁ τ₀ τ₁).inSlotData.Nodup) →
      OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut As
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ⊢
        OwnAbsListNested γt M L S S_sym' ρ₂ ctx fracsReq fracsOut
          (As.map (RegionAbs.expandSymPair σ σ₀ σ₁ τ₀ τ₁))
          (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) := by
    intro v₀ v₁ shr₀ shr₁ isOwn S_sym' ρ₂ As hS_old_eq hc₀ hS₀ hS₁ hS_old_all
      hshr_none₀ hshr_none₁ hρ₂_back hAs hnd_exp
    dsimp only [OwnAbsListNested]; rw [BI.BigSepL.bigSepL_map]
    refine BI.BigSepL.bigSepL_mono fun {k B} hgetB => ?_
    have hB := List.mem_of_getElem? hgetB
    obtain ⟨B₀, hB₀, hBid, hBprojs, hBin, hBwaits, hBppj⟩ := hAs B hB
    have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B.projs → False := fun τ' R_p hp =>
      hwf.projWF.noProjBorrowsInValSymBs B₀ hB₀ σ τ' R_p (hBprojs ▸ hp) hσ_mem
    have hS_other : ∀ p ∈ B.projs, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym p.symId :=
      fun p hp hp_np _ => hS_old_all p.symId (fun hfr => hfr (Or.inr ⟨B₀, hB₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨p, hBprojs ▸ hp, (AbsProj.containsSym_iff_symId_of_not_pending hp_np).mpr rfl⟩⟩))
    by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
    · have hany₀ : B₀.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true := hBprojs ▸ hany
      obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B₀ hB₀)
      have hbk₀ : ρ.getBack B.absId = some backB := hBid ▸ hbk
      have hbk' : ρ₂.getBack B.absId = some (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ B backB) := by
        have hb2 := hBid ▸ hρ₂_back B₀ hB₀
        simp only [hany₀, ↓reduceIte] at hb2
        rw [hbk₀] at hb2
        rwa [wrapBackExpandPair_congr_inSlotData' hBin hBprojs]
      exact OwnAbsEntryNested.expandSymPair (shr₀ := shr₀) (shr₁ := shr₁) (isOwn := isOwn)
        hS_old_eq hc₀ ⟨_, hS₀, by cases isOwn <;> rfl, by cases isOwn <;> rfl⟩
        ⟨_, hS₁, by cases isOwn <;> rfl, by cases isOwn <;> rfl⟩ hS_other
        (fun τ' R_p hp => hwf.projWF.projLoansEqUpToRegions B₀ hB₀ σ (.pair τ₀ τ₁) hsymB_τ τ' R_p (hBprojs ▸ hp))
        hno_pb (hBin ▸ hwf.projWF.inSlotNodup B₀ hB₀) (hnd_exp B hB) hne₀_σ hne₁_σ
        (fun τ₀' τ₁' R_p hp hnc => hshr_none₀ τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B₀, hB₀, hBprojs ▸ hp⟩) hnc)
        (fun τ₀' τ₁' R_p hp hnc => hshr_none₁ τ₀' τ₁' R_p (List.mem_flatMap.mpr ⟨B₀, hB₀, hBprojs ▸ hp⟩) hnc)
        hctx.loanChildSlot_isChildOut hbk₀ hbk'
    · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
        Bool.eq_false_iff.mpr hany
      have hany_f₀ : B₀.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false := hBprojs ▸ hany_f
      rw [RegionAbs.expandSymPair_eq_self_of_no_projLoans B σ σ₀ σ₁ τ₀ τ₁ hany_f]
      have hbk_eq : ρ₂.getBack B.absId = ρ.getBack B.absId := by
        have hb2 := hBid ▸ hρ₂_back B₀ hB₀; simp only [hany_f₀, Bool.false_eq_true, ↓reduceIte] at hb2; exact hb2
      refine (OwnAbsEntryNested.congr_env hbk_eq).trans (OwnAbsEntryNested.congr_symCtx fun σ' hc => ?_)
      simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
      obtain ⟨p, hp, hps⟩ := hc
      have hps_id : p.symId = σ' := by cases p <;> simp_all [AbsProj.symId, AbsProj.containsSym]
      subst hps_id
      have hnp : p.isPending = Bool.false := by
        cases p with
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.containsSym] at hps
        | _ => rfl
      have hne_σ : p.symId ≠ σ := fun he => by
        cases p with
        | projLoans s t r' =>
          simp only [AbsProj.symId] at he
          have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
          simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
        | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.containsSym] at hps
      exact hS_other p hp hnp hne_σ
  ihave Hprep : iprop(∃ (v₀ v₁ : LLBC.Val) (hv₀ hv₁ : DataVal) (shr₀ shr₁ : ShrList) (isOwn : Bool),
      ⌜DataValHasTy hv₀ (eraseTyData τ₀) ∧ DataValHasTy hv₁ (eraseTyData τ₁) ∧
       splitShrFor τ₀ v₀ (shr₀ ++ shr₁) = some (shr₀, shr₁) ∧
       (∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
         τ₀'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₀ τ₀' v₀) ∧
       (∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
         τ₁'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₁ τ₁' v₁) ∧
       (τ₀.hasShrBorrows = Bool.false → ShrSpineOK τ₀ v₀ = Bool.true) ∧
       (τ₁.hasShrBorrows = Bool.false → ShrSpineOK τ₁ v₁ = Bool.true) ∧
       S_sym σ = some (if isOwn then .owned (.pair v₀ v₁) (shr₀ ++ shr₁)
         else .shared (.pair v₀ v₁) (shr₀ ++ shr₁)) ∧
       ρ.vars.lookup? (.sym σ) = some (.pair hv₀ hv₁) ∧
       (h.insideSharedValue = Bool.true →
         isOwn = Bool.false ∧ SymTyMatchesShr τ₀ v₀ hv₀ ∧ SymTyMatchesShr τ₁ v₁ hv₁ ∧
         SymShrTokMatch shr₀ (symShrLeaves τ₀ v₀ hv₀) ∧ SymShrTokMatch shr₁ (symShrLeaves τ₁ v₁ hv₁))⌝ ∗
      let S_sym' := (S_sym.put σ₀ (if isOwn then .owned v₀ shr₀ else .shared v₀ shr₀)).put σ₁
        (if isOwn then .owned v₁ shr₁ else .shared v₁ shr₁)
      let ρ₁ := (ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁
      iprop(∀ (ρ₂ : SemEnv Eff), ⌜ρ₂.vars = ρ₁.vars ∧ ∀ B ∈ Ω.abs,
          ρ₂.getBack B.absId =
            if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
            then match ρ.getBack B.absId with
              | some backB => some (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ B backB)
              | none => none
            else ρ.getBack B.absId⌝ -∗
        ([∗map] id' ↦ w' ∈ Ω₁.env, OwnIdEntry γt L S S_sym' ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') ∗
        OwnAbsListNested γt M L S S_sym' ρ₂ ctx fracsReq fracsOut Ω'.abs
          (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
        symRawShrBagOf γt S_sym' (stateValSymBs Ω'))) $$ [Henv Habs Hsb]
  · cases h_inShr : h.insideSharedValue with
    | false =>
      have hna : h.insideAbs = Bool.false := by
        cases hia : h.insideAbs
        · rfl
        · rw [habsShr hia] at h_inShr; cases h_inShr
      obtain ⟨id₀, v_r, v_r', hr, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
      have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
        rw [holeToValHole_insideSharedValue]; exact h_inShr
      have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
      icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
        ⟨Hid, Hrest⟩
      icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%hloc, %hvar, %hρ_r, %hno_r⟩, Hpt, Hvf, Hclose_id⟩
      icases (OwnValLoanFrac.lookup_update_acc_sym hvl hvh_ns) $$ Hvf with
        ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_l, %hhl_l, %hfb_e, %hfl_e, _⟩, Hsub, Hclose_vf⟩
      have Hρ_σ : OwnValLoanFrac (GF := GF) γt L S ρ.vars fb_u fl_u (.symB σ (.pair τ₀ τ₁)) u_llbc hu S_sym ⊢
          ⌜ρ.vars.lookup? (.sym σ) = some hu⌝ ∗
          OwnValLoanFrac γt L S ρ.vars fb_u fl_u (.symB σ (.pair τ₀ τ₁)) u_llbc hu S_sym := by
        dsimp only [OwnValLoanFrac]; iintro ⟨%shr', %hp⟩; isplitl []; · ipureintro; exact hp.1
        · iexists shr'; ipureintro; exact hp
      icases Hρ_σ $$ Hsub with ⟨%hρ_σ, Hsub⟩
      icases (OwnValLoanFrac.expandSymPair hne) $$ Hsub with
        ⟨%v₀, %v₁, %hv₀, %hv₁, %shrOrig, %shr₀, %shr₁,
          ⟨%rfl, %rfl, %hS_σ, %hshr_eq, %hc₀, %hfb_u, %hfl_u, %hm₀, %hm₁, %htok₀, %htok₁⟩, Hpair_vf⟩
      have hmem_σ_r : S_sym σ = some (.owned (.pair v₀ v₁) (shr₀ ++ shr₁)) := by rw [← hshr_eq]; exact hS_σ
      have hsb_split := symRawShrBagOf_erase_acc (GF := GF) (γt := γt) hσ_mem hsb_nd hmem_σ_r
      icases hsb_split.mp $$ Hsb with ⟨Htok_σ, Hsb_rem⟩
      ihave Htok₀₁ : symRawShrTokBag γt (shr₀ ++ shr₁) $$ [Htok_σ]
      · istop; dsimp only [SymReal.shrOrig]; exact .rfl
      icases (symRawShrTokBag_append γt shr₀ shr₁).mp $$ Htok₀₁ with ⟨Htok₀, Htok₁⟩
      have hshr_none₀ : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
          τ₀'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₀ τ₀' v₀ := by
        intro τ₀' τ₁' R_p hm_p hnc
        rw [List.mem_flatMap] at hm_p; obtain ⟨A_p, hA_p, hp_in⟩ := hm_p
        have heq_p := hwf.projWF.projLoansEqUpToRegions A_p hA_p σ (.pair τ₀ τ₁) hsymB_τ (.pair τ₀' τ₁') R_p hp_in
        cases heq_p with | pair heq₀ _ => exact ProjResShr_of_not_containsAnyRegion_own hm₀ heq₀ hnc shr₀ htok₀
      have hshr_none₁ : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
          τ₁'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₁ τ₁' v₁ := by
        intro τ₀' τ₁' R_p hm_p hnc
        rw [List.mem_flatMap] at hm_p; obtain ⟨A_p, hA_p, hp_in⟩ := hm_p
        have heq_p := hwf.projWF.projLoansEqUpToRegions A_p hA_p σ (.pair τ₀ τ₁) hsymB_τ (.pair τ₀' τ₁') R_p hp_in
        cases heq_p with | pair _ heq₁ => exact ProjResShr_of_not_containsAnyRegion_own hm₁ heq₁ hnc shr₁ htok₁
      iexists v₀, v₁, hv₀, hv₁, shr₀, shr₁, Bool.true
      isplitl []; · ipureintro; exact ⟨hm₀.valHasType, hm₁.valHasType, (hshr_eq ▸ hc₀), hshr_none₀, hshr_none₁,
        fun hno => ShrSpineOK_of_SymTyMatchesOwn hm₀ hno,
        fun hno => ShrSpineOK_of_SymTyMatchesOwn hm₁ hno,
        hmem_σ_r, hρ_σ, fun h_eq => by cases h_eq⟩
      iintro %ρ₂ ⟨%hρ₂_vars, %hρ₂_back⟩
      let S_sym' : SymCtx := (S_sym.put σ₀ (.owned v₀ shr₀)).put σ₁ (.owned v₁ shr₁)
      have hS₀ : S_sym' σ₀ = some (.owned v₀ shr₀) := by simp [S_sym', hne]
      have hS₁ : S_sym' σ₁ = some (.owned v₁ shr₁) := by simp [S_sym']
      have hS_old_all : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ' := fun σ' hnf => by
        have hns₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
        have hns₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
        simp [S_sym', SymCtx.put, hns₀, hns₁]
      have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
          ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
        have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀]
      have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc => by
        have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        simp [S_sym', SymCtx.put, hne₀, hne₁]
      have hρ_pair_vars : ρ₂.vars = (ρ.vars.set (.sym σ₀) hv₀).set (.sym σ₁) hv₁ := by rw [hρ₂_vars]; rfl
      irevert Hpair_vf; rw [← hρ_pair_vars]; iintro Hpair_vf
      icases Hclose_vf $$ %L %S %ρ₂.vars %S_sym' %w_new %(.pair v₀ v₁) %(.pair hv₀ hv₁) %FracMap.empty %FracMap.empty %v_r'
          %⟨hvu, (fun _ _ => rfl), (fun _ _ => rfl), hρ_id_vars, hS_id_sym⟩ Hpair_vf with
        ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hvf'⟩
      have hv'_eq : hv' = hv_r := (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h) hhl_l).symm.trans hh_upd')).symm
      subst hv'
      rw [LLBC.Val.update_self_of_lookup hvl_l] at hv_upd'; injection hv_upd' with hveq; subst hveq
      have hfb_id : FracMap.add FracMap.empty fb_ctx = fracsEnv id₀ := by rw [hfb_e, hfb_u, FracMap.empty_add]
      have hfl_id : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id₀ := by rw [hfl_e, hfl_u, FracMap.empty_add]
      ihave Hvf'' : OwnValLoanFrac γt L S ρ₂.vars (fracsEnv id₀) (loanFracsEnv id₀) v_r' v_llbc hv_r
          ((S_sym.put σ₀ (.owned v₀ shr₀)).put σ₁ (.owned v₁ shr₁)) $$ [Hvf']
      · rw [← hfb_id, ← hfl_id]; iexact Hvf'
      ihave Hid' : OwnIdEntry (GF := GF) γt L S ((S_sym.put σ₀ (.owned v₀ shr₀)).put σ₁ (.owned v₁ shr₁))
          ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hpt Hvf'']
      · iapply (OwnIdEntry_equiv id₀ v_r').mpr
        iexists v_llbc, hv_r
        isplitl []
        · ipureintro
          refine ⟨hloc ▸ hvar, fun hn => False.elim (by
            have hnv := valHasNoBorrowMutAndLoans_of_lookup (hno_r (hloc ▸ hn)) hvl
            simp [valHasNoBorrowMutAndLoans] at hnv), fun _ => ?_⟩
          rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hρ_r (val_isBot_false_of_lookup_ne_bot' hvl rfl)]
        · isplitl [Hpt]; · rw [hloc]; iexact Hpt
          · iexact Hvf''
      ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
          OwnIdEntry (GF := GF) γt L S ((S_sym.put σ₀ (.owned v₀ shr₀)).put σ₁ (.owned v₁ shr₁))
            ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
      · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
          by_cases hne_id : id' = id₀
          · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
          · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            have hg' : Ω id' = some w' := by
              show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
            refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
              (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀])).trans ?_
            exact OwnIdEntry.congr_symCtx fun σ' hc => by
              have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
              have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
              simp [SymCtx.put, hne₀, hne₁]) $$ Hrest
      isplitl [Hid' Hrest']
      · rw [hΩ₁]; dsimp only [State.expandSymPairProjs, State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
        simp only [↓reduceIte]; iframe Hid' Hrest'
      isplitl [Habs]
      · dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]; dsimp only [State.set]
        have hwf_p := hwf.projWF.preserves_expandSymPair hwf.wf.allUniqueAbs hwf.wf.uniqueSym
          hlook hfresh₀ hfresh₁ hne hupd huniq
        simp only [↓reduceIte]
        iapply (habs_expand (isOwn := Bool.true) hmem_σ_r (hshr_eq ▸ hc₀) hS₀ hS₁ hS_old_all hshr_none₀ hshr_none₁ hρ₂_back
          (fun B hB => ⟨B, hB, rfl, rfl, rfl, rfl, rfl⟩)
          (fun B hB => hwf_p.inSlotNodup _ (by
            dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]; exact List.mem_map_of_mem hB)))
        iexact Habs
      · rw [stateValSymBs_expandSymPairProjs, hΩ₁]
        have hperm : (stateValSymBs (Ω.set id₀ v_r')).Perm
            ((valAllSymBs (Val.mkSym σ₀ τ₀) ++ valAllSymBs (Val.mkSym σ₁ τ₁)) ++ (stateValSymBs Ω).erase σ) := by
          have h1 := stateValSymBs_set_perm_diff hget hvl hvu
          have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by simpa using (List.perm_cons_erase hσ_mem)
          rw [List.perm_iff_count]; intro s
          have hc1 := List.perm_iff_count.mp h1 s
          have hc3 := List.perm_iff_count.mp h3 s
          simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢; omega
        iapply (symRawShrBagOf_perm hperm.symm)
        iapply (symRawShrBagOf_append _ _).mpr
        simp only [eq_self, ↓reduceIte]
        isplitl [Htok₀ Htok₁]
        · iapply (symRawShrBagOf_append _ _).mpr
          isplitl [Htok₀]
          · iapply (symRawShrBagOf_mkSym (γt := γt) τ₀ hS₀); dsimp only [SymReal.shrOrig]; iexact Htok₀
          · iapply (symRawShrBagOf_mkSym (γt := γt) τ₁ hS₁); dsimp only [SymReal.shrOrig]; iexact Htok₁
        · iapply (symRawShrBagOf_congr_symCtx (γt := γt) (fun σ' hm' =>
            hS_old_all σ' (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' (List.mem_of_mem_erase hm'))))); iexact Hsb_rem
    | true =>
      obtain ⟨ℓ_shr, v_shr, vh_sub, hfind, hvl_s⟩ :=
        State.exists_findSharedLoanVal?_of_lookup hwf.wf.allUniqueAbs hwf.uniqueLoanShr hlook h_inShr
      obtain ⟨u_pl, hv_s, _, _, hvm⟩ := hval ℓ_shr v_shr hfind
      obtain ⟨u_llbc, hu_shr, hvm_u⟩ := valMatchesLLBCShr_lookup' hvl_s hvm
      dsimp only [ValMatchesLLBCShr] at hvm_u
      rcases hvm_u with ⟨shrOrig, hρ_σ, hS_σ, hm_shr, htok_shr, _⟩
      cases hm_shr with | @pair _ _ v₀ v₁ hv₀ hv₁ hm₀ hm₁ =>
      obtain ⟨shr₀, shr₁, hshr_eq, htok₀, htok₁⟩ :=
        symShrTokMatch_append_iff.mp (by simpa [symShrLeaves] using htok_shr)
      have hS_σ' : S_sym σ = some (.shared (.pair v₀ v₁) (shr₀ ++ shr₁)) := by rw [← hshr_eq]; exact hS_σ
      have hc₀ : splitShrFor τ₀ v₀ (shr₀ ++ shr₁) = some (shr₀, shr₁) :=
        splitShrListFor_append_right _ (SymShrTokMatch_splitShrFor_eq_some_of_shr hm₀ htok₀)
      have hsb_split := symRawShrBagOf_erase_acc (GF := GF) (γt := γt) hσ_mem hsb_nd hS_σ'
      icases hsb_split.mp $$ Hsb with ⟨Htok_σ, Hsb_rem⟩
      ihave Htok₀₁ : symRawShrTokBag γt (shr₀ ++ shr₁) $$ [Htok_σ]
      · istop; dsimp only [SymReal.shrOrig]; exact .rfl
      icases (symRawShrTokBag_append γt shr₀ shr₁).mp $$ Htok₀₁ with ⟨Htok₀, Htok₁⟩
      have hshr_none₀ : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
          τ₀'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₀ τ₀' v₀ := by
        intro τ₀' τ₁' R_p hm_p hnc
        rw [List.mem_flatMap] at hm_p; obtain ⟨A_p, hA_p, hp_in⟩ := hm_p
        have heq_p := hwf.projWF.projLoansEqUpToRegions A_p hA_p σ (.pair τ₀ τ₁) hsymB_τ (.pair τ₀' τ₁') R_p hp_in
        cases heq_p with | pair heq₀ _ => exact ProjResShr_of_not_containsAnyRegion_shr hm₀ heq₀ hnc shr₀ htok₀
      have hshr_none₁ : ∀ τ₀' τ₁' R_p, AbsProj.projLoans σ (.pair τ₀' τ₁') R_p ∈ Ω.abs.flatMap RegionAbs.projs →
          τ₁'.containsAnyRegion R_p = Bool.false → (emp : IProp GF) ⊢ ProjResShr γt R_p shr₁ τ₁' v₁ := by
        intro τ₀' τ₁' R_p hm_p hnc
        rw [List.mem_flatMap] at hm_p; obtain ⟨A_p, hA_p, hp_in⟩ := hm_p
        have heq_p := hwf.projWF.projLoansEqUpToRegions A_p hA_p σ (.pair τ₀ τ₁) hsymB_τ (.pair τ₀' τ₁') R_p hp_in
        cases heq_p with | pair _ heq₁ => exact ProjResShr_of_not_containsAnyRegion_shr hm₁ heq₁ hnc shr₁ htok₁
      iexists v₀, v₁, hv₀, hv₁, shr₀, shr₁, Bool.false
      isplitl []; · ipureintro; exact ⟨hm₀.valHasType, hm₁.valHasType, hc₀, hshr_none₀, hshr_none₁,
        fun hno => ShrSpineOK_of_SymTyMatchesShr hm₀ hno,
        fun hno => ShrSpineOK_of_SymTyMatchesShr hm₁ hno,
        hS_σ', hρ_σ, fun _ => ⟨rfl, hm₀, hm₁, htok₀, htok₁⟩⟩
      iintro %ρ₂ ⟨%hρ₂_vars, %hρ₂_back⟩
      let S_sym' : SymCtx := (S_sym.put σ₀ (.shared v₀ shr₀)).put σ₁ (.shared v₁ shr₁)
      have hS₀ : S_sym' σ₀ = some (.shared v₀ shr₀) := by simp [S_sym', hne]
      have hS₁ : S_sym' σ₁ = some (.shared v₁ shr₁) := by simp [S_sym']
      have hS_old_all : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ' := fun σ' hnf => by
        have hns₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
        have hns₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
        simp [S_sym', SymCtx.put, hns₀, hns₁]
      have hwf_p := hwf.projWF.preserves_expandSymPair hwf.wf.allUniqueAbs hwf.wf.uniqueSym
        hlook hfresh₀ hfresh₁ hne hupd huniq
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨id₀, v_r, v_r', hr, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        have hvh_in : (holeToValHole h).insideSharedValue = Bool.true := by rw [holeToValHole_insideSharedValue]; exact h_inShr
        have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
        icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
          ⟨Hid, Hrest⟩
        have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
            ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
          have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀]
        have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc => by
          have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          simp [S_sym', SymCtx.put, hne₀, hne₁]
        ihave Hid' : OwnIdEntry (GF := GF) γt L S ((S_sym.put σ₀ (.shared v₀ shr₀)).put σ₁ (.shared v₁ shr₁))
            ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hid]
        · have hfe_id : fracsEnv id₀ = (if id₀ == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id₀) := by
            simp [FracMap.empty_add]
          iapply (OwnIdEntry.congr_frac (fracs := fun id' => if id' == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id') hfe_id rfl)
          iapply (OwnIdEntry.update_at_shared_hole (P_tok := (emp : IProp GF)) (f_w := FracMap.empty)
            hvl hvu hvh_in (by rw [val_isBot_false_of_update_ne_bot' hvu rfl, val_isBot_false_of_lookup_ne_bot' hvl rfl])
            (fun hno => False.elim (by have hnv := valHasNoBorrowMutAndLoans_of_lookup hno hvl; simp [valHasNoBorrowMutAndLoans] at hnv))
            (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
            (fun _ _ => rfl) (fun _ _ => rfl) hρ_id_vars hS_id_sym
            (fun {q_amb a f_b f_l u_llbc hu} => by
              iintro ⟨Hsp, _⟩
              iapply (OwnShrPayload.expandSymPair hρ_σ hS_σ hm₀ hm₁ htok₀ htok₁
                (by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne])
                (by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
                hS₀ hS₁) $$ Hsp))
          · isplitl [Hid]; · iexact Hid
            · ipureintro; trivial
        ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
            OwnIdEntry (GF := GF) γt L S ((S_sym.put σ₀ (.shared v₀ shr₀)).put σ₁ (.shared v₁ shr₁))
              ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
        · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
            by_cases hne_id : id' = id₀
            · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
              have hg' : Ω id' = some w' := by show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
              refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
                (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
                (fun σ' hc => by
                  have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                  have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                  rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀])).trans ?_
              exact OwnIdEntry.congr_symCtx fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                simp [SymCtx.put, hne₀, hne₁]) $$ Hrest
        isplitl [Hid' Hrest']
        · rw [hΩ₁]; dsimp only [State.expandSymPairProjs, State.set]
          iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
          simp only [Bool.false_eq_true, ↓reduceIte]; iframe Hid' Hrest'
        isplitl [Habs]
        · dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]; dsimp only [State.set]
          simp only [Bool.false_eq_true, ↓reduceIte]
          iapply (habs_expand (isOwn := Bool.false) hS_σ' hc₀ hS₀ hS₁ hS_old_all hshr_none₀ hshr_none₁ hρ₂_back
            (fun B hB => ⟨B, hB, rfl, rfl, rfl, rfl, rfl⟩)
            (fun B hB => hwf_p.inSlotNodup _ (by
              dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]; exact List.mem_map_of_mem hB)))
          iexact Habs
        · rw [stateValSymBs_expandSymPairProjs, hΩ₁]
          have hperm : (stateValSymBs (Ω.set id₀ v_r')).Perm
              ((valAllSymBs (Val.mkSym σ₀ τ₀) ++ valAllSymBs (Val.mkSym σ₁ τ₁)) ++ (stateValSymBs Ω).erase σ) := by
            have h1 := stateValSymBs_set_perm_diff hget hvl hvu
            have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by simpa using (List.perm_cons_erase hσ_mem)
            rw [List.perm_iff_count]; intro s
            have hc1 := List.perm_iff_count.mp h1 s
            have hc3 := List.perm_iff_count.mp h3 s
            simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢; omega
          iapply (symRawShrBagOf_perm hperm.symm)
          iapply (symRawShrBagOf_append _ _).mpr
          simp only [Bool.false_eq_true, ↓reduceIte]
          isplitl [Htok₀ Htok₁]
          · iapply (symRawShrBagOf_append _ _).mpr
            isplitl [Htok₀]
            · iapply (symRawShrBagOf_mkSym (γt := γt) τ₀ hS₀); dsimp only [SymReal.shrOrig]; iexact Htok₀
            · iapply (symRawShrBagOf_mkSym (γt := γt) τ₁ hS₁); dsimp only [SymReal.shrOrig]; iexact Htok₁
          · iapply (symRawShrBagOf_congr_symCtx (γt := γt) (fun σ' hm' =>
              hS_old_all σ' (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' (List.mem_of_mem_erase hm'))))); iexact Hsb_rem
      | true =>
        obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
          abs_lookup_update_of_insideAbs_true hia hlook hupd
        have hA_h : A_h ∈ Ω.abs := List.mem_of_find?_eq_some hfA
        have hAid_h : A_h.absId = absId :=
          beq_iff_eq.mp (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfA)
        obtain ⟨hbr_v, hls_v, hlm_v_or, hln_v⟩ := val_contains_or_of_lookup_update hvl hvu
        obtain ⟨hlm_v, hbm_v, hlmd_v, hbmd_v⟩ := val_mutLists_update_of_ty_eq hw_ty rfl hw_lm rfl hw_bm rfl hw_lmd rfl hw_bmd hvl hvu
        have hset_any_eq : ∀ (P : Val → Bool), (∀ _ : Unit, P v_r' = P v_r) →
            (A_h.vals.set idx v_r').any P = A_h.vals.any P := fun P hP => by
          apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]; constructor
          · rintro ⟨z, hz, hpz⟩; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
            by_cases hj : j = idx
            · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
              exact ⟨v_r, List.mem_of_getElem? hidx, by simpa [hP ()] using hpz⟩
            · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
              exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hpz⟩
          · rintro ⟨z, hz, hpz⟩; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
            by_cases hj : j = idx
            · subst hj; have : z = v_r := by
                have hg : A_h.vals[j]? = some z := List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩
                rw [hidx] at hg; cases hg; rfl
              subst this
              exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩,
                by simpa [hP ()] using hpz⟩
            · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hpz⟩
        have hbr_A : ∀ ℓ, ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsTopBorrowShrRes ℓ =
            A_h.containsTopBorrowShrRes ℓ := fun ℓ => by
          have htop_v : ∀ ℓ', v_r'.containsTopBorrowShrRes ℓ' = v_r.containsTopBorrowShrRes ℓ' :=
            val_containsTopBorrowShrRes_update_self_eq hvl hvu (fun _ => rfl) fun ℓ' =>
              Bool.eq_false_iff.mpr fun ht => by
                have hcb := Val.containsBorrowShrRes_of_containsTopBorrowShrRes ht
                rw [hw_nbr ℓ'] at hcb; cases hcb
          exact hset_any_eq (·.containsTopBorrowShrRes ℓ) (fun _ => htop_v ℓ)
        have hls_A : ∀ ℓ, ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsLoanShr ℓ =
            A_h.containsLoanShr ℓ := fun ℓ =>
          hset_any_eq (·.containsLoanShr ℓ) (fun _ => by rw [hls_v ℓ rfl, hw_nls ℓ, Bool.or_false])
        have hmut_A : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).loansMutData = A_h.loansMutData ∧
            regionAbsLoanMutTys { A_h with vals := A_h.vals.set idx v_r' } = regionAbsLoanMutTys A_h :=
          ⟨flatMap_list_set_eq' hidx hlmd_v, flatMap_list_set_eq' hidx hlm_v⟩
        have hbor_A : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).borrowsMutData = A_h.borrowsMutData ∧
            regionAbsBorrowMutTys { A_h with vals := A_h.vals.set idx v_r' } = regionAbsBorrowMutTys A_h :=
          ⟨flatMap_list_set_eq' hidx hbmd_v, flatMap_list_set_eq' hidx hbm_v⟩
        have htrip_A : ∀ ℓ_s p ℓ', NestedShrTriple (A_h.vals.set idx v_r') ℓ_s p ℓ' → NestedShrTriple A_h.vals ℓ_s p ℓ' := by
          intro ℓ_s p ℓ' ⟨z, hz, hzt⟩; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          by_cases hj : j = idx
          · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
            exact ⟨v_r, List.mem_of_getElem? hidx, val_update_noLoanShr_triples hw_nls hvl hvu ℓ_s p ℓ' hzt⟩
          · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
            exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hzt⟩
        have hin_A_eq : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).inSlotData = A_h.inSlotData := by
          simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, hmut_A.1]
        isplitl [Henv]
        · rw [hΩ₁]; dsimp only [State.updateAbsVals]
          iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
            have hg' : Ω id' = some w' := hg
            refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
              (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀])).trans ?_
            exact OwnIdEntry.congr_symCtx fun σ' hc => by
              have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
              have hne₁ : σ' ≠ σ₁ := fun he => hfresh₁ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
              simp [SymCtx.put, hne₀, hne₁]) $$ Henv
        isplitl [Habs]
        · dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]; dsimp only [State.updateAbsVals]
          ihave Habs_mid : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut
              (Ω.abs.map fun B => if B.absId == absId then { B with vals := A_h.vals.set idx v_r' } else B)
              (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs]
          · dsimp only [OwnAbsListNested]; rw [BI.BigSepL.bigSepL_map]
            iapply (BI.BigSepL.bigSepL_mono
              (Φ := fun _ B => OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq B.absId) (fracsOut B.absId)
                B (edgesExtraOuts edges B.absId) (edgesExtraIns edges B.absId)
                (edgesExtraShrOuts edges B.absId) (edgesExtraShrIns edges B.absId))
              fun {k B} hgetB => by
              have hB := List.mem_of_getElem? hgetB
              by_cases hBid : B.absId = absId
              · have hBA : B = A_h := abs_eq_of_nodup_absId habs_nodup hB hA_h (hBid.trans hAid_h.symm)
                subst B; simp only [beq_iff_eq.mpr hBid, ↓reduceIte]
                exact OwnAbsEntryNested.update_insideSharedValue_eq (GF := GF) (Eff := Eff) (ρ := ρ)
                  (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) rfl hmut_A.2 hbor_A.2 hbr_A hls_A htrip_A
                  (fun _ hwfA => False.elim (not_isStaticAbsVal_of_lookup_symB hvl
                    (((RegionAbs.staticWFExt_iff A_h).mp hwfA).2.2.2.2 v_r (List.mem_of_getElem? hidx))))
              · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]; exact .rfl)
            iexact Habs
          simp only [Bool.false_eq_true, ↓reduceIte]
          iapply (habs_expand (isOwn := Bool.false) hS_σ' hc₀ hS₀ hS₁ hS_old_all hshr_none₀ hshr_none₁ hρ₂_back ?_ ?_)
          · intro B hB; rw [List.mem_map] at hB; obtain ⟨B₀, hB₀, rfl⟩ := hB
            by_cases hBid : B₀.absId = absId
            · have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (hBid.trans hAid_h.symm); subst B₀
              simp only [hBid, beq_self_eq_true, ↓reduceIte]
              exact ⟨A_h, hB₀, hBid.symm, rfl, hin_A_eq, rfl, rfl⟩
            · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]
              exact ⟨B₀, hB₀, rfl, rfl, rfl, rfl, rfl⟩
          · intro B hB
            exact hwf_p.inSlotNodup _ (by
              dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]; exact List.mem_map_of_mem hB)
          · iexact Habs_mid
        · rw [stateValSymBs_expandSymPairProjs, hΩ₁]
          have hperm : (stateValSymBs (Ω.updateAbsVals absId (A_h.vals.set idx v_r'))).Perm
              ((valAllSymBs (Val.mkSym σ₀ τ₀) ++ valAllSymBs (Val.mkSym σ₁ τ₁)) ++ (stateValSymBs Ω).erase σ) := by
            have h1 := stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu
            have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by simpa using (List.perm_cons_erase hσ_mem)
            rw [List.perm_iff_count]; intro s
            have hc1 := List.perm_iff_count.mp h1 s
            have hc3 := List.perm_iff_count.mp h3 s
            simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢; omega
          iapply (symRawShrBagOf_perm hperm.symm)
          iapply (symRawShrBagOf_append _ _).mpr
          simp only [Bool.false_eq_true, ↓reduceIte]
          isplitl [Htok₀ Htok₁]
          · iapply (symRawShrBagOf_append _ _).mpr
            isplitl [Htok₀]
            · iapply (symRawShrBagOf_mkSym (γt := γt) τ₀ hS₀); dsimp only [SymReal.shrOrig]; iexact Htok₀
            · iapply (symRawShrBagOf_mkSym (γt := γt) τ₁ hS₁); dsimp only [SymReal.shrOrig]; iexact Htok₁
          · iapply (symRawShrBagOf_congr_symCtx (γt := γt) (fun σ' hm' =>
              hS_old_all σ' (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' (List.mem_of_mem_erase hm'))))); iexact Hsb_rem
  icases Hprep with ⟨%v₀, %v₁, %hv₀, %hv₁, %shr₀, %shr₁, %isOwn,
      ⟨%hwt₀, %hwt₁, %hc₀, %hshr_none₀, %hshr_none₁, %hsp₀, %hsp₁, %hS_σ, %hρ_σ, %hshr_info⟩, Hcont⟩
  have hrd : readHoleStateData? Ω ρ.vars h = some (.pair hv₀ hv₁) := by
    have hmap : (Ω.lookup h).map Val.stripLoans = some (.symB σ (.pair τ₀ τ₁)) := by simp [hlook, Val.stripLoans]
    simpa [readHoleStateData?, hmap] using hρ_σ
  obtain ⟨f_h, hf_h⟩ := holeToITreeState_isSome_of_readHoleStateData (E := Eff) hrd
  have hfρ := holeToITreeState_eq_ret hf_h hrd
  let ρ₁ := (ρ.setVar (.sym σ₀) hv₀).setVar (.sym σ₁) hv₁
  obtain ⟨ρ₂, hwrap⟩ := applyAbsBackWrap?_exists_of_all_backs σ
    (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁) Ω.abs ρ₁ (fun B hB => hbacks B hB)
  have hρ₂_vars : ρ₂.vars = ρ₁.vars := applyAbsBackWrap?_vars hwrap
  have hρ₂_back : ∀ B ∈ Ω.abs, ρ₂.getBack B.absId =
      if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
      then match ρ.getBack B.absId with
        | some backB => some (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁ B backB)
        | none => none
      else ρ.getBack B.absId := fun B hB => by
    by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
    · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
      have hbk1 : ρ₁.getBack B.absId = some backB := hbk
      simp only [hany, ↓reduceIte, hbk]
      exact getBack_applyAbsBackWrap?_of_nodup hwrap habs_nodup hB hany hbk1
    · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false := Bool.eq_false_iff.mpr hany
      simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
      exact getBack_applyAbsBackWrap?_of_no_projLoans hwrap fun A hA he => by
        have hEq := abs_eq_of_nodup_absId habs_nodup hA hB he; subst hEq; exact hany_f
  have hρ_old_sym : ∀ σ', ¬ Ω.FreshSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hnf => by
    have hne₀' : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
    have hne₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
    change ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ')
    rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set, hne₁, hne₀']
  have hρ_old_cs : ∀ σ', Ω.containsSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hc =>
    hρ_old_sym σ' (fun hfr => hfr hc)
  have hρ₀_get : ρ₂.getVar (.sym σ₀) = some hv₀ := by
    change ρ₂.vars.lookup? (.sym σ₀) = some hv₀; rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hρ₁_get : ρ₂.getVar (.sym σ₁) = some hv₁ := by
    change ρ₂.vars.lookup? (.sym σ₁) = some hv₁; rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set]
  have hwf' := hwf.preserves_expandSymPair hm hlook hfresh₀ hfresh₁ hne hupd huniq habsShr
    hρ_old_cs ⟨hv₀, hρ₀_get, hwt₀⟩ ⟨hv₁, hρ₁_get, hwt₁⟩
  irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWithFail]
  rw [wpWithFail_applyReorgExpandSymPairITree _ M Φ_fail Ω h σ σ₀ σ₁ τ₀ τ₁ k ρ hf_h hfρ hwrap]
  iintro Hwp
  icases Hcont $$ %ρ₂ %⟨hρ₂_vars, hρ₂_back⟩ with ⟨Henv', Habs', Hsb'⟩
  imodintro; iexists ρ₂
  isplitl []; · ipureintro; exact hwf'
  isplitl [Henv' Habs' Hpool Hsb']
  · let S_sym' := (S_sym.put σ₀ (if isOwn then .owned v₀ shr₀ else .shared v₀ shr₀)).put σ₁
      (if isOwn then .owned v₁ shr₁ else .shared v₁ shr₁)
    dsimp only [OwnStateNestedBaseFrameAt]
    iexists L, S, S_sym', uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []
    · ipureintro
      exact ExtSymCtxPin.of_expandSymPair' hExt hfresh₀ hfresh₁ hupd fun σ' hnf => by
        have hns₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
        have hns₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
        simp [S_sym', SymCtx.put, hns₀, hns₁]
    unfold OwnStateNested
    iexists edges
    isplitl []
    · ipureintro
      have hmap_ids : Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
        dsimp only [Ω', State.expandSymPairProjs]; rw [List.map_map]
        have hcomp : List.map (RegionAbs.absId ∘ RegionAbs.expandSymPair σ σ₀ σ₁ τ₀ τ₁) Ω₁.abs =
            Ω₁.abs.map RegionAbs.absId := List.map_congr_left (fun B _ => rfl)
        rw [hcomp, State.abs_map_absId_update hupd]
      have hfold_abs : foldAbsFrac Ω'.abs fracsOut = foldAbsFrac Ω.abs fracsOut :=
        foldAbsFrac_congr_absId hmap_ids fun _ _ => rfl
      have hfold_env : foldEnvFrac Ω'.env fracsEnv = foldEnvFrac Ω.env fracsEnv ∧
          foldEnvFrac Ω'.env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
        cases hia : h.insideAbs with
        | true =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
          have henv_eq : Ω'.env = Ω.env := by dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]; rfl
          rw [henv_eq]; exact ⟨rfl, rfl⟩
        | false =>
          obtain ⟨id₀, v_r, v_r', _, hget, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
          have henv_eq : Ω'.env = (Ω.set id₀ v_r').env := by dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]
          rw [henv_eq]
          have hfe : (fun id' => if id' == id₀ then fracsEnv id₀ else fracsEnv id') = fracsEnv :=
            funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
          have hfl : (fun id' => if id' == id₀ then loanFracsEnv id₀ else loanFracsEnv id') = loanFracsEnv :=
            funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
          constructor
          · dsimp only [State.set]
            have h1 := foldEnvFrac_set_of_some fracsEnv (fracsEnv id₀) hget (w := v_r')
            rw [hfe] at h1; exact h1.trans (foldEnvFrac_delete fracsEnv hget).symm
          · dsimp only [State.set]
            have h1 := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id₀) hget (w := v_r')
            rw [hfl] at h1; exact h1.trans (foldEnvFrac_delete loanFracsEnv hget).symm
      have hval_eqs : ∀ {v_r v_r' : Val} {vh : ValHole},
          v_r.lookup vh = some (.symB σ (.pair τ₀ τ₁)) → v_r.update vh w_new = some v_r' →
          (∀ ℓ, v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ) ∧
          (∀ ℓ, v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ) ∧
          (∀ ℓ, v_r'.containsLoanMut ℓ = v_r.containsLoanMut ℓ) ∧
          (∀ ℓ, v_r'.containsLoan ℓ = v_r.containsLoan ℓ) := fun {v_r v_r' vh} hvl hvu => by
        obtain ⟨h1, h2, h3, h4⟩ := val_contains_or_of_lookup_update hvl hvu
        exact ⟨fun ℓ => by simpa [Val.containsBorrowShrRes, hw_nbr ℓ] using h1 ℓ rfl,
          fun ℓ => by simpa [Val.containsLoanShr, hw_nls ℓ] using h2 ℓ rfl,
          fun ℓ => by simpa [Val.containsLoanMut, hw_nlm ℓ] using h3 ℓ rfl,
          fun ℓ => by simpa [Val.containsLoan, hw_nln ℓ] using h4 ℓ rfl⟩
      have hstate_props :
          (∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ) ∧
          (∀ ℓ, Ω'.containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ) ∧
          (∀ ℓ, Ω'.containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ) ∧
          (∀ ℓ, Ω'.containsLoan ℓ ↔ Ω.containsLoan ℓ) ∧
          (∀ ℓ, (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) ↔
            (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true)) ∧
          (∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ = Bool.true) ↔
            (∃ B ∈ Ω.abs, B.containsLoanShr ℓ = Bool.true)) := by
        cases hia : h.insideAbs with
        | false =>
          obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
          obtain ⟨hbr, hls, hlm, hln⟩ := hval_eqs hvl hvu
          have henv_eq : ∀ id', Ω'.get? id' = (Ω.set id₀ v_r').get? id' := fun id' => by
            dsimp only [Ω', State.expandSymPairProjs, State.get?]; rw [hΩ₁]
          have habs_eq : Ω'.abs = Ω.abs.map (RegionAbs.expandSymPair σ σ₀ σ₁ τ₀ τ₁) := by
            dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]; rfl
          have h_env_ls : ∀ ℓ, (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) ↔
              (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) := fun ℓ => by
            constructor
            · rintro ⟨id', u', hg', hcu'⟩; rw [henv_eq] at hg'
              by_cases he : id' = id₀
              · subst he; rw [State.set_self] at hg'; cases hg'; exact ⟨id', v_r, hget, by rwa [← hls ℓ]⟩
              · rw [State.set_ne _ _ he] at hg'; exact ⟨id', u', hg', hcu'⟩
            · rintro ⟨id', u', hg, hcu⟩
              by_cases he : id' = id₀
              · subst he; rw [hget] at hg; cases hg; exact ⟨id', v_r', by rw [henv_eq, State.set_self], by rwa [hls ℓ]⟩
              · exact ⟨id', u', by rw [henv_eq, State.set_ne _ _ he]; exact hg, hcu⟩
          have h_abs_ls : ∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ = Bool.true) ↔
              (∃ B ∈ Ω.abs, B.containsLoanShr ℓ = Bool.true) := fun ℓ => by
            constructor
            · rintro ⟨B', hB', hc'⟩; rw [habs_eq, List.mem_map] at hB'; obtain ⟨B, hB, rfl⟩ := hB'; exact ⟨B, hB, hc'⟩
            · rintro ⟨B, hB, hc⟩; exact ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, by rw [habs_eq]; exact List.mem_map_of_mem hB, hc⟩
          have hexp_ln : ∀ B : RegionAbs, ∀ ℓ, (B.expandSymPair σ σ₀ σ₁ τ₀ τ₁).containsLoan ℓ = B.containsLoan ℓ := fun B ℓ => by
            simp only [RegionAbs.containsLoan, RegionAbs.containsProjsLoan, RegionAbs.expandSymPair]
            congr 1; induction B.projs with
            | nil => rfl
            | cons p ps ih => rw [List.flatMap_cons, List.any_append, absProj_expandSymPair_containsLoan', List.any_cons, ih]
          refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, h_env_ls, h_abs_ls⟩
          · simp only [State.containsLoanShr]; exact or_congr (h_env_ls ℓ) (h_abs_ls ℓ)
          · simp only [State.containsBorrowShrRes, habs_eq, List.mem_map]; constructor
            · rintro (⟨id', u', hg', hc'⟩ | ⟨B', ⟨B, hB, rfl⟩, hc'⟩)
              · rw [henv_eq] at hg'; by_cases he : id' = id₀
                · subst he; rw [State.set_self] at hg'; cases hg'; exact .inl ⟨id', v_r, hget, by rwa [← hbr ℓ]⟩
                · rw [State.set_ne _ _ he] at hg'; exact .inl ⟨id', u', hg', hc'⟩
              · exact .inr ⟨B, hB, hc'⟩
            · rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
              · by_cases he : id' = id₀
                · subst he; rw [hget] at hg; cases hg; exact .inl ⟨id', v_r', by rw [henv_eq, State.set_self], by rwa [hbr ℓ]⟩
                · exact .inl ⟨id', u', by rw [henv_eq, State.set_ne _ _ he]; exact hg, hc⟩
              · exact .inr ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, ⟨B, hB, rfl⟩, hc⟩
          · simp only [State.containsLoanMut, habs_eq, List.mem_map]; constructor
            · rintro (⟨id', u', hg', hc'⟩ | ⟨B', ⟨B, hB, rfl⟩, hc'⟩)
              · rw [henv_eq] at hg'; by_cases he : id' = id₀
                · subst he; rw [State.set_self] at hg'; cases hg'; exact .inl ⟨id', v_r, hget, by rwa [← hlm ℓ]⟩
                · rw [State.set_ne _ _ he] at hg'; exact .inl ⟨id', u', hg', hc'⟩
              · exact .inr ⟨B, hB, hc'⟩
            · rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
              · by_cases he : id' = id₀
                · subst he; rw [hget] at hg; cases hg; exact .inl ⟨id', v_r', by rw [henv_eq, State.set_self], by rwa [hlm ℓ]⟩
                · exact .inl ⟨id', u', by rw [henv_eq, State.set_ne _ _ he]; exact hg, hc⟩
              · exact .inr ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, ⟨B, hB, rfl⟩, hc⟩
          · simp only [State.containsLoan, habs_eq, List.mem_map]; constructor
            · rintro (⟨id', u', hg', hc'⟩ | ⟨B', ⟨B, hB, rfl⟩, hc'⟩)
              · rw [henv_eq] at hg'; by_cases he : id' = id₀
                · subst he; rw [State.set_self] at hg'; cases hg'; exact .inl ⟨id', v_r, hget, by rwa [← hln ℓ]⟩
                · rw [State.set_ne _ _ he] at hg'; exact .inl ⟨id', u', hg', hc'⟩
              · exact .inr ⟨B, hB, by rwa [hexp_ln] at hc'⟩
            · rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
              · by_cases he : id' = id₀
                · subst he; rw [hget] at hg; cases hg; exact .inl ⟨id', v_r', by rw [henv_eq, State.set_self], by rwa [hln ℓ]⟩
                · exact .inl ⟨id', u', by rw [henv_eq, State.set_ne _ _ he]; exact hg, hc⟩
              · exact .inr ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, ⟨B, hB, rfl⟩, by rwa [hexp_ln]⟩
        | true =>
          obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
            abs_lookup_update_of_insideAbs_true hia hlook hupd
          obtain ⟨hbr, hls, hlm, hln⟩ := hval_eqs hvl hvu
          have hA_h := List.mem_of_find?_eq_some hfA
          have hAid_h : A_h.absId = absId := beq_iff_eq.mp (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfA)
          have henv_eq : ∀ id', Ω'.get? id' = Ω.get? id' := fun id' => by dsimp only [Ω', State.expandSymPairProjs, State.get?]; rw [hΩ₁]; rfl
          have habs_eq : Ω'.abs = (Ω.updateAbsVals absId (A_h.vals.set idx v_r')).abs.map (RegionAbs.expandSymPair σ σ₀ σ₁ τ₀ τ₁) := by
            dsimp only [Ω', State.expandSymPairProjs]; rw [hΩ₁]
          have hset_any : ∀ (P : Val → Bool), P v_r' = P v_r → (A_h.vals.set idx v_r').any P = A_h.vals.any P := fun P hP => by
            apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]; constructor
            · rintro ⟨z, hz, hpz⟩; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              by_cases hj : j = idx
              · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq; exact ⟨v_r, List.mem_of_getElem? hidx, by simpa [hP] using hpz⟩
              · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq; exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hpz⟩
            · rintro ⟨z, hz, hpz⟩; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              by_cases hj : j = idx
              · subst hj; have : z = v_r := by have hg : A_h.vals[j]? = some z := List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩; rw [hidx] at hg; cases hg; rfl
                subst this; exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩, by simpa [hP] using hpz⟩
              · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hpz⟩
          have h_env_ls : ∀ ℓ, (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) ↔
              (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) := fun ℓ => by simp only [henv_eq]
          have h_abs_pred : ∀ (P : RegionAbs → Bool) (Pv : Val → Bool),
              (∀ B : RegionAbs, (B.expandSymPair σ σ₀ σ₁ τ₀ τ₁).vals = B.vals) →
              (∀ B : RegionAbs, P B = B.vals.any Pv) → Pv v_r' = Pv v_r →
              ((∃ B' ∈ Ω'.abs, P B' = Bool.true) ↔ (∃ B ∈ Ω.abs, P B = Bool.true)) := fun P Pv hexp hP hPv => by
            rw [habs_eq]; dsimp only [State.updateAbsVals]; simp only [List.mem_map]; constructor
            · rintro ⟨B', ⟨B₁, ⟨B₀, hB₀, rfl⟩, rfl⟩, hc'⟩; rw [hP, hexp] at hc'
              by_cases he : B₀.absId = absId
              · have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm); subst B₀
                simp only [he, beq_self_eq_true, ↓reduceIte] at hc'; rw [hset_any Pv hPv] at hc'; exact ⟨A_h, hB₀, by rw [hP]; exact hc'⟩
              · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc'; exact ⟨B₀, hB₀, by rw [hP]; exact hc'⟩
            · rintro ⟨B₀, hB₀, hc⟩; rw [hP] at hc
              by_cases he : B₀.absId = absId
              · have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm); subst B₀
                refine ⟨({ A_h with vals := A_h.vals.set idx v_r' }).expandSymPair σ σ₀ σ₁ τ₀ τ₁,
                  ⟨{ A_h with vals := A_h.vals.set idx v_r' }, ⟨A_h, hB₀, by simp [he]⟩, rfl⟩, ?_⟩
                rw [hP, hexp, hset_any Pv hPv]; exact hc
              · refine ⟨B₀.expandSymPair σ σ₀ σ₁ τ₀ τ₁, ⟨B₀, ⟨B₀, hB₀, by simp [beq_false_of_ne he]⟩, rfl⟩, ?_⟩; rw [hP, hexp]; exact hc
          have h_ls := fun ℓ => h_abs_pred (·.containsLoanShr ℓ) (·.containsLoanShr ℓ) (fun _ => rfl) (fun _ => rfl) (hls ℓ)
          have h_br := fun ℓ => h_abs_pred (·.containsBorrowShrRes ℓ) (·.containsBorrowShrRes ℓ) (fun _ => rfl) (fun _ => rfl) (hbr ℓ)
          have h_lm := fun ℓ => h_abs_pred (·.containsLoanMut ℓ) (·.containsLoanMut ℓ) (fun _ => rfl) (fun _ => rfl) (hlm ℓ)
          have h_ln : ∀ ℓ, (∃ B' ∈ Ω'.abs, B'.containsLoan ℓ = Bool.true) ↔ (∃ B ∈ Ω.abs, B.containsLoan ℓ = Bool.true) := fun ℓ => by
            have h_vln := h_abs_pred (·.containsValsLoan ℓ) (·.containsLoan ℓ) (fun _ => rfl) (fun _ => rfl) (hln ℓ)
            have hexp_kp : ∀ B : RegionAbs, (B.expandSymPair σ σ₀ σ₁ τ₀ τ₁).containsProjsLoan ℓ = B.containsProjsLoan ℓ := fun B => by
              dsimp only [RegionAbs.containsProjsLoan, RegionAbs.expandSymPair]
              induction B.projs with | nil => rfl | cons p ps ih => rw [List.flatMap_cons, List.any_append, absProj_expandSymPair_containsLoan', List.any_cons, ih]
            have h_kpln : (∃ B' ∈ Ω'.abs, B'.containsProjsLoan ℓ = Bool.true) ↔ (∃ B ∈ Ω.abs, B.containsProjsLoan ℓ = Bool.true) := by
              rw [habs_eq]; dsimp only [State.updateAbsVals]; simp only [List.mem_map]; constructor
              · rintro ⟨B', ⟨B₁, ⟨B₀, hB₀, rfl⟩, rfl⟩, hc'⟩; rw [hexp_kp] at hc'
                by_cases he : B₀.absId = absId
                · simp only [he, beq_self_eq_true, ↓reduceIte] at hc'; exact ⟨B₀, hB₀, hc'⟩
                · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc'; exact ⟨B₀, hB₀, hc'⟩
              · rintro ⟨B₀, hB₀, hc⟩
                by_cases he : B₀.absId = absId
                · refine ⟨({ B₀ with vals := A_h.vals.set idx v_r' }).expandSymPair σ σ₀ σ₁ τ₀ τ₁,
                    ⟨{ B₀ with vals := A_h.vals.set idx v_r' }, ⟨B₀, hB₀, by simp [he]⟩, rfl⟩, ?_⟩; rw [hexp_kp]; exact hc
                · refine ⟨B₀.expandSymPair σ σ₀ σ₁ τ₀ τ₁, ⟨B₀, ⟨B₀, hB₀, by simp [beq_false_of_ne he]⟩, rfl⟩, ?_⟩; rw [hexp_kp]; exact hc
            simp only [RegionAbs.containsLoan, Bool.or_eq_true]; constructor
            · rintro ⟨B', hB', h1 | h2⟩
              · obtain ⟨B, hB, hBv⟩ := h_vln.mp ⟨B', hB', h1⟩; exact ⟨B, hB, .inl hBv⟩
              · obtain ⟨B, hB, hBk⟩ := h_kpln.mp ⟨B', hB', h2⟩; exact ⟨B, hB, .inr hBk⟩
            · rintro ⟨B, hB, h1 | h2⟩
              · obtain ⟨B', hB', hBv⟩ := h_vln.mpr ⟨B, hB, h1⟩; exact ⟨B', hB', .inl hBv⟩
              · obtain ⟨B', hB', hBk⟩ := h_kpln.mpr ⟨B, hB, h2⟩; exact ⟨B', hB', .inr hBk⟩
          exact ⟨fun ℓ => by simp only [State.containsLoanShr, henv_eq, h_ls ℓ],
            fun ℓ => by simp only [State.containsBorrowShrRes, henv_eq, h_br ℓ],
            fun ℓ => by simp only [State.containsLoanMut, henv_eq, h_lm ℓ],
            fun ℓ => by simp only [State.containsLoan, henv_eq, h_ln ℓ], h_env_ls, h_ls⟩
      have hsb_dom' : ∀ σ' ∈ stateValSymBs Ω', (S_sym' σ').isSome = Bool.true := fun σ' hm' => by
        rw [stateValSymBs_expandSymPairProjs] at hm'
        have hor : σ' = σ₀ ∨ σ' = σ₁ ∨ σ' ∈ stateValSymBs Ω := by
          have hmk : ∀ s₀ t₀, σ' ∈ valAllSymBs (Val.mkSym s₀ t₀) → σ' = s₀ := fun s₀ t₀ hmem => by
            cases hb : t₀.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs] at hmem; exact hmem
          cases hia : h.insideAbs with
          | false =>
            obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
            rw [hΩ₁] at hm'
            have h1 := (stateValSymBs_set_perm_diff hget hvl hvu).mem_iff.mp (List.mem_append.mpr (.inl hm'))
            rcases List.mem_append.mp h1 with hm_Ω | hm_w
            · exact .inr (.inr hm_Ω)
            · simp only [valAllSymBs, List.mem_append] at hm_w
              rcases hm_w with h0 | h1'; exact .inl (hmk σ₀ τ₀ h0); exact .inr (.inl (hmk σ₁ τ₁ h1'))
          | true =>
            obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
            rw [hΩ₁] at hm'
            have h1 := (stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu).mem_iff.mp (List.mem_append.mpr (.inl hm'))
            rcases List.mem_append.mp h1 with hm_Ω | hm_w
            · exact .inr (.inr hm_Ω)
            · simp only [valAllSymBs, List.mem_append] at hm_w
              rcases hm_w with h0 | h1'; exact .inl (hmk σ₀ τ₀ h0); exact .inr (.inl (hmk σ₁ τ₁ h1'))
        rcases hor with rfl | rfl | hm_Ω
        · simp [S_sym', SymCtx.put, hne]
        · simp [S_sym']
        · have hns₀ : σ' ≠ σ₀ := fun he => hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs' hm_Ω)
          have hns₁ : σ' ≠ σ₁ := fun he => hfresh₁ (he ▸ stateContainsSym_of_mem_stateValSymBs' hm_Ω)
          simpa [S_sym', SymCtx.put, hns₀, hns₁] using hsb_dom σ' hm_Ω
      have hproj_dom' : ∀ B' ∈ Ω'.abs, ∀ p ∈ B'.projs, p.isPending = Bool.false →
          ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
        intro B' hB' p hp hnp
        dsimp only [Ω', State.expandSymPairProjs] at hB'; rw [List.mem_map] at hB'; obtain ⟨B₁, hB₁, rfl⟩ := hB'
        have hB₀_projs : ∃ B₀ ∈ Ω.abs, B₁.projs = B₀.projs := by
          cases hia : h.insideAbs with
          | false => obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd; rw [hΩ₁] at hB₁; exact ⟨B₁, hB₁, rfl⟩
          | true =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
            rw [hΩ₁] at hB₁; dsimp only [State.updateAbsVals] at hB₁; rw [List.mem_map] at hB₁; obtain ⟨B₀, hB₀, rfl⟩ := hB₁
            exact ⟨B₀, hB₀, by split <;> rfl⟩
        obtain ⟨B₀, hB₀, hpeq⟩ := hB₀_projs
        simp only [RegionAbs.expandSymPair, hpeq, List.mem_flatMap] at hp; obtain ⟨p₀, hp₀, hp_in⟩ := hp
        have hp₀_ne : ∀ (hp₀_np : p₀.isPending = Bool.false), p₀.symId ≠ σ₀ ∧ p₀.symId ≠ σ₁ := fun hp₀_np =>
          ⟨fun he => hfresh₀ (Or.inr ⟨B₀, hB₀, by
            simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨p₀, hp₀, (AbsProj.containsSym_iff_symId_of_not_pending hp₀_np).mpr he.symm⟩⟩),
           fun he => hfresh₁ (Or.inr ⟨B₀, hB₀, by
            simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨p₀, hp₀, (AbsProj.containsSym_iff_symId_of_not_pending hp₀_np).mpr he.symm⟩⟩)⟩
        cases p₀ with
        | projLoans s t R_p =>
          have ⟨hp₀_ne₀, hp₀_ne₁⟩ := hp₀_ne rfl
          cases t with
          | pair a b =>
            simp only [AbsProj.expandSymPair] at hp_in; split at hp_in
            · rename_i hs_eq
              simp only [beq_iff_eq] at hs_eq; subst hs_eq
              have heq_ab := hwf.projWF.projLoansEqUpToRegions B₀ hB₀ s (.pair τ₀ τ₁) hsymB_τ (.pair a b) R_p hp₀
              cases heq_ab with | pair heq₀ heq₁ =>
              simp only [List.mem_append] at hp_in
              rcases hp_in with h0 | h1
              · split at h0 <;> simp only [List.mem_singleton, List.not_mem_nil] at h0 <;> try contradiction
                subst h0; simp [AbsProj.symId, AbsProj.ty, S_sym', SymCtx.put, hne]
                intro hno
                rw [shrSpineOK_eq_of_eqUpToRegions heq₀]
                have hno' : τ₀.hasShrBorrows = Bool.false := by rw [← hasShrBorrows_eq_of_eqUpToRegions heq₀]; exact hno
                cases isOwn <;> exact hsp₀ hno'
              · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1 <;> try contradiction
                subst h1; simp [AbsProj.symId, AbsProj.ty, S_sym']
                intro hno
                rw [shrSpineOK_eq_of_eqUpToRegions heq₁]
                have hno' : τ₁.hasShrBorrows = Bool.false := by rw [← hasShrBorrows_eq_of_eqUpToRegions heq₁]; exact hno
                cases isOwn <;> exact hsp₁ hno'
            · simp only [List.mem_singleton] at hp_in; subst hp_in
              simp only [S_sym', SymCtx.put, hp₀_ne₀, hp₀_ne₁, beq_iff_eq, ↓reduceIte]
              exact hproj_dom B₀ hB₀ _ hp₀ rfl
          | _ =>
            simp only [AbsProj.expandSymPair, List.mem_singleton] at hp_in; subst hp_in
            simp only [S_sym', SymCtx.put, hp₀_ne₀, hp₀_ne₁, beq_iff_eq, ↓reduceIte]
            exact hproj_dom B₀ hB₀ _ hp₀ rfl
        | projBorrows _ _ _ =>
          have ⟨hp₀_ne₀, hp₀_ne₁⟩ := hp₀_ne rfl
          simp only [AbsProj.expandSymPair, List.mem_singleton] at hp_in; subst hp_in
          simp only [S_sym', SymCtx.put, hp₀_ne₀, hp₀_ne₁, beq_iff_eq, ↓reduceIte]
          exact hproj_dom B₀ hB₀ _ hp₀ rfl
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp only [AbsProj.expandSymPair, List.mem_singleton] at hp_in; subst hp_in
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hnp
      have hw_nls_cnt : ∀ ℓ', w_new.countLoanShr ℓ' = 0 := fun ℓ' => Val.countLoanShr_eq_zero_of_containsLoanShr_false (hw_nls ℓ')
      have huniq₁ : Ω₁.UniqueLoanShr := fun ℓ' => by
        have h := hwf'.uniqueLoanShr ℓ'
        have habs : absSumCnt (Val.countLoanShr ℓ') Ω'.abs = absSumCnt (Val.countLoanShr ℓ') Ω₁.abs := by
          dsimp only [Ω', State.expandSymPairProjs, absSumCnt]; congr 1; simp [List.map_map]
        rcases h with ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by rw [← habs]; exact h3, by rw [← habs]; exact h4⟩
      have hfind_rel : ∀ ℓ' w₀, Ω.findSharedLoanVal? ℓ' = some w₀ →
          ∃ w₁, Ω'.findSharedLoanVal? ℓ' = some w₁ ∧
            (w₁ = w₀ ∨ ∃ vh_w, w₀.lookup vh_w = some (.symB σ (.pair τ₀ τ₁)) ∧ w₀.update vh_w w_new = some w₁) := fun ℓ' w₀ hfw => by
        rw [State.findSharedLoanVal?_expandSymPairProjs]
        exact State.findSharedLoanVal?_update_of_countZero' hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
      have hval' : ∀ ℓ v_shr, Ω'.findSharedLoanVal? ℓ = some v_shr →
          ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
            ValMatchesLLBCShr L S ρ₂.vars v_shr u_pl hv_s S_sym' := by
        intro ℓ' v_shr hf'
        have hf₁ : Ω₁.findSharedLoanVal? ℓ' = some v_shr := by simpa [Ω', State.findSharedLoanVal?_expandSymPairProjs] using hf'
        have hS_old_all : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ' := fun σ' hnf => by
          have hns₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
          have hns₁ : σ' ≠ σ₁ := fun he => hnf (he.symm ▸ hfresh₁)
          simp [S_sym', SymCtx.put, hns₀, hns₁]
        cases h_inShr' : h.insideSharedValue with
        | false =>
          have hf₀ : Ω.findSharedLoanVal? ℓ' = some v_shr := by
            rwa [← findSharedLoanVal?_eq_of_update_no_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr h_inShr' hlook hupd (fun _ => rfl) hw_nls ℓ']
          obtain ⟨u_pl, hv_s, hSℓ, hnls, hvm⟩ := hval ℓ' v_shr hf₀
          refine ⟨u_pl, hv_s, hSℓ, hnls, ValMatchesLLBCShr.congr_env
            (fun σ' hc => (hρ_old_sym σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hf₀ σ' hc)).symm)
            (ValMatchesLLBCShr.congr_symCtx
              (fun σ' hc => (hS_old_all σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hf₀ σ' (valContainsSym_of_valContainsSymB hc))).symm) hvm)⟩
        | true =>
          obtain ⟨hisOwn_f, hm₀, hm₁, htok₀, htok₁⟩ := hshr_info h_inShr'
          have hc_Ω : Ω.containsLoanShr ℓ' := (hstate_props.1 ℓ').mp (State.containsLoanShr_of_findSharedLoanVal?_self' hwf'.uniqueLoanShr hf')
          obtain ⟨w, hfw⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ') hc_Ω
          obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_update_of_countZero' hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
          rw [hf₁] at hfw'; cases hfw'
          obtain ⟨u_pl, hv_s, hSℓ, hnls_w, hvm⟩ := hval ℓ' w hfw
          have hvm' : ValMatchesLLBCShr L S ρ₂.vars w u_pl hv_s S_sym' := ValMatchesLLBCShr.congr_env
            (fun σ' hc => (hρ_old_sym σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' hc)).symm)
            (ValMatchesLLBCShr.congr_symCtx
              (fun σ' hc => (hS_old_all σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' (valContainsSym_of_valContainsSymB hc))).symm) hvm)
          rcases hrel with rfl | ⟨vh_w, hlk_w, hup_w⟩
          · exact ⟨u_pl, hv_s, hSℓ, hnls_w, hvm'⟩
          · refine ⟨u_pl, hv_s, hSℓ, hnls_w, ?_⟩
            have hρ_σ' : ρ₂.vars.lookup? (.sym σ) = some (.pair hv₀ hv₁) :=
              (hρ_old_sym σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' hσ_mem))).trans hρ_σ
            have hS_σ' : S_sym' σ = some (.shared (.pair v₀ v₁) (shr₀ ++ shr₁)) := by
              rw [hS_old_all σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' hσ_mem)), hS_σ, hisOwn_f]; rfl
            have hS₀' : S_sym' σ₀ = some (.shared v₀ shr₀) := by
              simp [S_sym', SymCtx.put, hne, hisOwn_f]
            have hS₁' : S_sym' σ₁ = some (.shared v₁ shr₁) := by
              simp [S_sym', hisOwn_f]
            exact ValMatchesLLBCShr.update_at_hole (fun hvm_u =>
              ValMatchesLLBCShr.expandSymPair hρ_σ' hS_σ' hm₀ hm₁ htok₀ htok₁
                (by simpa [SemEnv.getVar] using hρ₀_get) (by simpa [SemEnv.getVar] using hρ₁_get) hS₀' hS₁' hvm_u) hlk_w hup_w hvm'
      have hw_eval : EvalValData Ω' ρ₂.vars w_new (some (.pair hv₀ hv₁)) := by
        have hev_mk : ∀ s t hv, ρ₂.vars.lookup? (.sym s) = some hv → EvalValData Ω' ρ₂.vars (Val.mkSym s t) (some hv) := fun s t hv hlk => by
          cases hb : t.hasBorrows <;> dsimp only [Val.mkSym] <;> simp only [hb, Bool.false_eq_true, ↓reduceIte]
          · rw [← hlk]; exact .sym s t
          · rw [← hlk]; exact .symB s t
        exact .pair (hev_mk σ₀ τ₀ hv₀ (by simpa [SemEnv.getVar] using hρ₀_get)) (hev_mk σ₁ τ₁ hv₁ (by simpa [SemEnv.getVar] using hρ₁_get))
      have hagree' : ShrCtxLocalEvalAgree qTargets Ω' ρ₂.vars S :=
        ShrCtxLocalEvalAgree.update_sym_hole hwf.uniqueLoanShr hagree hρ_σ (fun σ' hnf => hρ_old_sym σ' hnf) hw_eval hfind_rel
      have hshr_abs' : ∀ ℓ B', B' ∈ Ω'.abs → B'.containsLoanShr ℓ = Bool.true →
          optQpLe (fracsReq B'.absId ℓ) (f_pool.add ((foldEnvFrac Ω'.env fracsEnv).add (foldAbsFrac Ω'.abs fracsOut)) ℓ) := by
        intro ℓ B' hB' hc'; rw [hfold_env.1, hfold_abs]
        have horig : ∃ B ∈ Ω.abs, B.absId = B'.absId ∧ B.containsLoanShr ℓ = Bool.true := by
          dsimp only [Ω', State.expandSymPairProjs] at hB'; rw [List.mem_map] at hB'; obtain ⟨B₁, hB₁, rfl⟩ := hB'
          cases hia : h.insideAbs with
          | false => obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd; rw [hΩ₁] at hB₁; exact ⟨B₁, hB₁, rfl, hc'⟩
          | true =>
            obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
            have hls := (hval_eqs hvl hvu).2.1 ℓ
            rw [hΩ₁] at hB₁; dsimp only [State.updateAbsVals] at hB₁; rw [List.mem_map] at hB₁; obtain ⟨B₀, hB₀, rfl⟩ := hB₁
            by_cases he : B₀.absId = absId
            · have hA_h := List.mem_of_find?_eq_some hfA
              have hAid_h : A_h.absId = absId := beq_iff_eq.mp (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfA)
              have hBA := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm); subst B₀
              simp only [he, beq_self_eq_true, ↓reduceIte, RegionAbs.expandSymPair, RegionAbs.containsLoanShr, List.any_eq_true] at hc' ⊢
              obtain ⟨z, hz, hzc⟩ := hc'; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              by_cases hj : j = idx
              · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq; exact ⟨A_h, hA_h, hAid_h, ⟨v_r, List.mem_of_getElem? hidx, hls ▸ hzc⟩⟩
              · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq; exact ⟨A_h, hA_h, hAid_h, ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hzc⟩⟩
            · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc' ⊢; exact ⟨B₀, hB₀, rfl, hc'⟩
        obtain ⟨B, hB, hBid, hc⟩ := horig; rw [← hBid]; exact hshr_abs ℓ B hB hc
      have hsb_nd' : (stateValSymBs Ω').Nodup := by
        have hperm_sb : (stateValSymBs Ω').Perm
            ((valAllSymBs (Val.mkSym σ₀ τ₀) ++ valAllSymBs (Val.mkSym σ₁ τ₁)) ++ (stateValSymBs Ω).erase σ) := by
          rw [stateValSymBs_expandSymPairProjs]
          have h3 : (stateValSymBs Ω).Perm ([σ] ++ (stateValSymBs Ω).erase σ) := by simpa using (List.perm_cons_erase hσ_mem)
          have h1 : (stateValSymBs Ω₁).Perm ((valAllSymBs (Val.mkSym σ₀ τ₀) ++ valAllSymBs (Val.mkSym σ₁ τ₁)) ++ (stateValSymBs Ω).erase σ) := by
            have hd : ∀ {Ωx : State},
                (stateValSymBs Ωx ++ valAllSymBs (.symB σ (.pair τ₀ τ₁))).Perm
                  (stateValSymBs Ω ++ valAllSymBs ((Val.mkSym σ₀ τ₀).pair (Val.mkSym σ₁ τ₁))) →
                (stateValSymBs Ωx).Perm ((valAllSymBs (Val.mkSym σ₀ τ₀) ++ valAllSymBs (Val.mkSym σ₁ τ₁)) ++ (stateValSymBs Ω).erase σ) := by
              intro Ωx hp1; rw [List.perm_iff_count]; intro s
              have hc1 := List.perm_iff_count.mp hp1 s; have hc3 := List.perm_iff_count.mp h3 s
              simp only [List.count_append, List.count_cons, List.count_nil, valAllSymBs] at hc1 hc3 ⊢; omega
            cases hia : h.insideAbs with
            | false =>
              obtain ⟨_, _, _, _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
              rw [hΩ₁]; exact hd (stateValSymBs_set_perm_diff hget hvl hvu)
            | true =>
              obtain ⟨_, _, _, _, _, _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
              rw [hΩ₁]; exact hd (stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu)
          exact h1
        refine hperm_sb.nodup_iff.mpr (List.nodup_append.mpr ⟨?_, hsb_nd.erase σ, ?_⟩)
        · have hmk : ∀ s₀ t₀, (valAllSymBs (Val.mkSym s₀ t₀)).Nodup ∧ ∀ x ∈ valAllSymBs (Val.mkSym s₀ t₀), x = s₀ := fun s₀ t₀ => by
            cases hb : t₀.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs]
          exact List.nodup_append.mpr ⟨(hmk σ₀ τ₀).1, (hmk σ₁ τ₁).1, fun a ha b hb hab =>
            hne ((hmk σ₀ τ₀).2 a ha ▸ (hmk σ₁ τ₁).2 b hb ▸ hab)⟩
        · intro s hs1 t hs2 hst
          subst hst
          have hm_Ω := List.mem_of_mem_erase hs2
          have hmk : ∀ s₀ t₀, s ∈ valAllSymBs (Val.mkSym s₀ t₀) → s = s₀ := fun s₀ t₀ hm => by
            cases hb : t₀.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs] at hm; exact hm
          rcases List.mem_append.mp hs1 with h0 | h1
          · exact hfresh₀ (hmk σ₀ τ₀ h0 ▸ stateContainsSym_of_mem_stateValSymBs' hm_Ω)
          · exact hfresh₁ (hmk σ₁ τ₁ h1 ▸ stateContainsSym_of_mem_stateValSymBs' hm_Ω)
      have hedges' : HandoffEdgesWF Ω' edges := hedges.of_map fun B hB => by
        dsimp only [Ω', State.expandSymPairProjs]
        cases hia : h.insideAbs with
        | false =>
          obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
          rw [hΩ₁]; exact ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, List.mem_map_of_mem hB, rfl, rfl⟩
        | true =>
          obtain ⟨absId, idx, A_h, v_r, v_r', _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
          rw [hΩ₁]; dsimp only [State.updateAbsVals]
          refine ⟨(if B.absId == absId then { B with vals := A_h.vals.set idx v_r' } else B).expandSymPair σ σ₀ σ₁ τ₀ τ₁,
            List.mem_map_of_mem (List.mem_map_of_mem hB), ?_, ?_⟩ <;> (split <;> rfl)
      have hdag' : ∀ P ∈ Ω'.abs,
          (ctx.consumers P.absId).Nodup ∧
          (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω'.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
          (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
          ctx.consumers P.absId = P.consumers := by
        have hmap_Ω' : ∀ B ∈ Ω.abs, ∃ B' ∈ Ω'.abs,
            B'.absId = B.absId ∧ B'.waitsOn = B.waitsOn ∧ B'.edgeOutTys = B.edgeOutTys := by
          intro B hB
          dsimp only [Ω', State.expandSymPairProjs]
          cases hia : h.insideAbs with
          | false =>
            obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
            rw [hΩ₁]; exact ⟨B.expandSymPair σ σ₀ σ₁ τ₀ τ₁, List.mem_map_of_mem hB, rfl, rfl, rfl⟩
          | true =>
            obtain ⟨absId, idx, A_h, v_r, v_r', _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
            rw [hΩ₁]; dsimp only [State.updateAbsVals]
            refine ⟨(if B.absId == absId then { B with vals := A_h.vals.set idx v_r' } else B).expandSymPair σ σ₀ σ₁ τ₀ τ₁,
              List.mem_map_of_mem (List.mem_map_of_mem hB), ?_, ?_, ?_⟩ <;> (split <;> rfl)
        have hbwd_Ω' : ∀ B' ∈ Ω'.abs, ∃ B ∈ Ω.abs,
            B'.absId = B.absId ∧ B'.waitsOn = B.waitsOn ∧ B'.edgeOutTys = B.edgeOutTys := by
          intro B' hB'
          dsimp only [Ω', State.expandSymPairProjs] at hB'
          obtain ⟨B₁, hB₁, rfl⟩ := List.mem_map.mp hB'
          cases hia : h.insideAbs with
          | false =>
            obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
            rw [hΩ₁] at hB₁; exact ⟨B₁, hB₁, rfl, rfl, rfl⟩
          | true =>
            obtain ⟨absId, idx, A_h, v_r, v_r', _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
            rw [hΩ₁] at hB₁; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB₁
            refine ⟨B₀, hB₀, ?_, ?_, ?_⟩ <;> (split <;> rfl)
        intro P' hP'
        obtain ⟨P, hP, hPid, _, hPeot⟩ := hbwd_Ω' P' hP'
        obtain ⟨hnd_p, hmem_p, hct_p, hcons_p⟩ := hdag P hP
        have hpeot_for : ∀ cid, P'.edgeOutTysFor cid = P.edgeOutTysFor cid := fun cid => by
          simp [RegionAbs.edgeOutTysFor, hPeot]
        have hpcons : P'.consumers = P.consumers := by simp [RegionAbs.consumers, hPeot]
        refine ⟨hPid ▸ hnd_p, fun cid => ?_, fun cid => ?_, ?_⟩
        · rw [hPid, hmem_p cid]
          constructor
          · rintro ⟨C, hC, hCid, hCw⟩
            obtain ⟨C', hC', hC'id, hC'w, _⟩ := hmap_Ω' C hC
            exact ⟨C', hC', hC'id.trans hCid, hC'w ▸ hCw⟩
          · rintro ⟨C', hC', hC'id, hC'w⟩
            obtain ⟨C, hC, hCid, hCw, _⟩ := hbwd_Ω' C' hC'
            exact ⟨C, hC, hCid.symm.trans hC'id, hCw ▸ hC'w⟩
        · rw [hPid, hct_p cid, hpeot_for cid]
        · rw [hPid, hcons_p, hpcons]
      refine ⟨⟨by rw [hmap_ids]; exact habs_nodup,
        hsb_nd', hsb_dom', hproj_dom', hls_nodup, hpool_mem,
        fun ℓ hc' => hpool_res ℓ ((hstate_props.1 ℓ).mp hc'),
        fun ℓ hex => by rw [hfold_env.1, hfold_env.2, hfold_abs]; exact hshr_env ℓ ((hstate_props.2.2.2.2.1 ℓ).mp hex),
        hshr_abs',
        fun ℓ q hqf => ⟨(hstate_props.2.1 ℓ).mpr (hqt ℓ q hqf).1, fun hc => (hqt ℓ q hqf).2.1 ((hstate_props.1 ℓ).mp hc),
          by rw [hfold_env.1, hfold_abs]; exact (hqt ℓ q hqf).2.2⟩,
        fun ℓ hs => by rw [hfold_env.1, hfold_abs] at hs; exact hS ℓ hs,
        hval', hagree',
        fun ℓ ℓ_pl hLe => ⟨(hstate_props.2.2.2.1 ℓ).mpr (hL_ext ℓ ℓ_pl hLe).1,
          fun hc => (hL_ext ℓ ℓ_pl hLe).2.1 ((hstate_props.1 ℓ).mp hc),
          fun hc => (hL_ext ℓ ℓ_pl hLe).2.2.1 ((hstate_props.2.2.1 ℓ).mp hc), (hL_ext ℓ ℓ_pl hLe).2.2.2⟩,
        hS_ext, hdag'⟩, hedges'⟩
    · dsimp only [Ω', State.expandSymPairProjs]; iframe Henv' Habs' Hpool Hsb'
  · iexact Hwp

end LeanDev.LLBCSharp.IrisWP
