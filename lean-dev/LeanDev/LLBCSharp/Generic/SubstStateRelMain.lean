import LeanDev.LLBCSharp.Generic.SubstStateRel

/-!
# Generic State Refinement & Join Simulation — Main Top-Level Theorems (`Generic/SubstStateRelMain.lean`)

Companion module to `Generic/SubstStateRel.lean` completing:
1. `MergeAbs*` lowering (`substGStateWith_mergeAbsWaits_eq`, `stateRelGen_mergeAbs_substWith`,
   `stateRelGen_mergeAbsWaits_substWith`, `stateRelGen_mergeAbsParentChild_substWith`).
2. Computable continuation synthesis (`synthStateRelGenITree`) across all 16 `StateRelGen` constructors.
3. Plain-`Prop` `StateRelGen.validForConcrete`, `stateRelGen_erasedAbsEmptyVals`,
   `stateRelGen_substWith`, `stateRelGen_subst`, `joinStateGen_substWith`, and `joinStateGen_subst`.
4. 2-step lowering helper (`synthPostSplitPendingClearITree`, `postSplitPendingAndClear_erasedAbsEmptyVals`,
   `postSplitPendingAndClear_subst_itree`) for `SymEvalStmtGen.postSplitPendingAndClear` across both
   borrowing (`hasBorrows = true`) and borrow-free (`hasBorrows = false`) instantiations.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree (Effect ITree BaseE)

/-! ## Section 1: `MergeAbs*` State Equality & Lowering -/

private theorem list_erase_filter_comm {α : Type} [BEq α] [LawfulBEq α]
    (p : α → Bool) (x : α) (hpx : p x = true) (xs : List α) :
    (xs.filter p).erase x = (xs.erase x).filter p := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.filter_cons, List.erase_cons]
    by_cases hyx : y = x
    · subst hyx
      rw [beq_self_eq_true y, hpx]; simp only [↓reduceIte, List.erase_cons, beq_self_eq_true]
    · have hne : (y == x) = false := beq_false_of_ne hyx
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hpy : p y
      · rw [List.filter_cons, hpy]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte, List.erase_cons, hne, Bool.false_eq_true, List.filter_cons, hpy, ih]

private theorem list_nodup_map_rewrite {α : Type} (a_new a₀ a₁ : α) [BEq α] [LawfulBEq α]
    (ws : List α) (hnd : ws.Nodup) (hne_new : a_new ∉ ws)
    (hno_both : ¬ (a₀ ∈ ws ∧ a₁ ∈ ws)) :
    ((ws.map (fun w => if w == a₀ then a_new else w)).map
      (fun w => if w == a₁ then a_new else w)).Nodup := by
  rw [List.map_map]
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    simp only [List.nodup_cons] at hnd
    have hnd' : ws.Nodup := hnd.2
    have hne_new' : a_new ∉ ws := fun hm => hne_new (List.mem_cons_of_mem w hm)
    have hno_both' : ¬ (a₀ ∈ ws ∧ a₁ ∈ ws) := fun ⟨h0, h1⟩ =>
      hno_both ⟨List.mem_cons_of_mem w h0, List.mem_cons_of_mem w h1⟩
    have ih' := ih hnd' hne_new' hno_both'
    simp only [List.map_cons, Function.comp_def, List.nodup_cons]
    refine ⟨?_, ih'⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨y, hy, heq⟩ := hm
    have hyne : y ≠ w := fun h => hnd.1 (h ▸ hy)
    by_cases hy0 : y = a₀
    · have hyt : (y == a₀) = true := hy0 ▸ beq_self_eq_true y
      rw [hyt] at heq; simp only [↓reduceIte] at heq
      by_cases hw0 : w = a₀
      · exact hyne (hy0.trans hw0.symm)
      · have hwf0 : (w == a₀) = false := beq_false_of_ne hw0
        rw [hwf0] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
        by_cases hw1 : w = a₁
        · have hwt1 : (w == a₁) = true := hw1 ▸ beq_self_eq_true w
          rw [hwt1] at heq; simp only [↓reduceIte] at heq
          exact hno_both ⟨hy0 ▸ List.mem_cons_of_mem w hy, hw1 ▸ List.mem_cons_self⟩
        · have hwf1 : (w == a₁) = false := beq_false_of_ne hw1
          simp only [hwf1, Bool.false_eq_true, ↓reduceIte] at heq
          have hnew_y : (if a_new == a₁ then a_new else a_new) = a_new := by split <;> rfl
          rw [hnew_y] at heq
          exact hne_new (heq ▸ List.mem_cons_self)
    · have hyf0 : (y == a₀) = false := beq_false_of_ne hy0
      rw [hyf0] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
      by_cases hy1 : y = a₁
      · have hyt1 : (y == a₁) = true := hy1 ▸ beq_self_eq_true y
        rw [hyt1] at heq; simp only [↓reduceIte] at heq
        by_cases hw0 : w = a₀
        · exact hno_both ⟨hw0 ▸ List.mem_cons_self, hy1 ▸ List.mem_cons_of_mem w hy⟩
        · by_cases hw1 : w = a₁
          · exact hyne (hy1.trans hw1.symm)
          · have hf0 : (w == a₀) = false := beq_false_of_ne hw0
            have hf1 : (w == a₁) = false := beq_false_of_ne hw1
            simp only [hf0, hf1, Bool.false_eq_true, ↓reduceIte] at heq
            exact hne_new (heq ▸ List.mem_cons_self)
      · have hyf1 : (y == a₁) = false := beq_false_of_ne hy1
        rw [hyf1] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
        by_cases hw0 : w = a₀
        · have hwt0 : (w == a₀) = true := hw0 ▸ beq_self_eq_true w
          rw [hwt0] at heq; simp only [↓reduceIte] at heq
          have hnew_y : (if a_new == a₁ then a_new else a_new) = a_new := by split <;> rfl
          rw [hnew_y] at heq
          exact hne_new (heq.symm ▸ List.mem_cons_of_mem w hy)
        · by_cases hw1 : w = a₁
          · have hf0 : (w == a₀) = false := beq_false_of_ne hw0
            have hwt1 : (w == a₁) = true := hw1 ▸ beq_self_eq_true w
            simp only [hf0, hwt1, Bool.false_eq_true, ↓reduceIte] at heq
            exact hne_new (heq.symm ▸ List.mem_cons_of_mem w hy)
          · have hf0 : (w == a₀) = false := beq_false_of_ne hw0
            have hf1 : (w == a₁) = false := beq_false_of_ne hw1
            simp only [hf0, hf1, Bool.false_eq_true, ↓reduceIte] at heq
            exact hyne heq

private theorem list_nodup_map_single_rewrite {α : Type} (a_new a₀ : α) [BEq α] [LawfulBEq α]
    (ws : List α) (hnd : ws.Nodup) (hne_new : a_new ∉ ws) :
    (ws.map (fun w => if w == a₀ then a_new else w)).Nodup := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    simp only [List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun hm => hne_new (List.mem_cons_of_mem w hm))
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih'⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨y, hy, heq⟩ := hm
    have hyne : y ≠ w := fun h => hnd.1 (h ▸ hy)
    by_cases hy0 : y = a₀
    · have hyt : (y == a₀) = true := hy0 ▸ beq_self_eq_true y
      rw [hyt] at heq; simp only [↓reduceIte] at heq
      by_cases hw0 : w = a₀
      · exact hyne (hy0.trans hw0.symm)
      · rw [beq_false_of_ne hw0] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
        exact hne_new (heq ▸ List.mem_cons_self)
    · rw [beq_false_of_ne hy0] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
      by_cases hw0 : w = a₀
      · have hwt : (w == a₀) = true := hw0 ▸ beq_self_eq_true w
        rw [hwt] at heq; simp only [↓reduceIte] at heq
        exact hne_new (heq.symm ▸ List.mem_cons_of_mem w hy)
      · rw [beq_false_of_ne hw0] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
        exact hyne heq

theorem substGStateWith_mergeAbsWaits_eq (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A₀ A₁ A_out A_push : GRegionAbs} {A_push_c : LLBCSharp.RegionAbs}
    (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (_hne : A₀.absId ≠ A₁.absId)
    (hIdPush : A_push.absId = A_out.absId)
    (hner₀ : A₀.isErased tps θ = false) (hner₁ : A₁.isErased tps θ = false) (hnerP : A_push.isErased tps θ = false)
    (hndW : ∀ B ∈ Ω_l.abs, B.waitsOn.Nodup)
    (hnoBoth : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn))
    (hnoEdgeOut : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → A₀.absId ∉ C.edgeOutIds ∧ A₁.absId ∉ C.edgeOutIds)
    (hnoWaiterChildA : ∀ B ∈ Ω_l.abs, A_out.absId ∉ B.waitsOn ∧ A_out.absId ∉ B.edgeOutIds)
    (hsubPush : substGRegionAbsWith? expandRefMut loanOf tps θ
      ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A_out.absId]) A_push = some A_push_c) :
    substGStateWith expandRefMut loanOf tps θ
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A_push.absId A₀.absId).rewriteWaitsOnAll
          A_push.absId A₁.absId).pushAbs A_push) =
      (((((substGStateWith expandRefMut loanOf tps θ Ω_l).removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
        A_push.absId A₀.absId).rewriteWaitsOnAll A_push.absId A₁.absId).pushAbs A_push_c := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · rw [hIdPush]
    dsimp only [substGStateWith, LLBCSharp.State.pushAbs, LLBCSharp.State.rewriteWaitsOnAll,
      LLBCSharp.State.removeAbs, GState.pushAbs, GState.rewriteWaitsOnAll, GState.removeAbs]
    let keptIds_l := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let keptIds_rem := (((Ω_l.abs.filter (·.absId != A₀.absId)).filter (·.absId != A₁.absId)).filter
      (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let keptIds_lhs :=
      (((((Ω_l.abs.filter (·.absId != A₀.absId)).filter (·.absId != A₁.absId)).map
        (rewriteWaitsOnAbs A_out.absId A₀.absId)).map
        (rewriteWaitsOnAbs A_out.absId A₁.absId) ++ [A_push]).filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    have hkept_lhs_eq : keptIds_lhs = keptIds_rem ++ [A_out.absId] := by
      dsimp only [keptIds_lhs, keptIds_rem]
      rw [List.filter_append, List.map_append]
      have hkpP : ([A_push].filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId = [A_out.absId] := by
        simp [hnerP, hIdPush]
      rw [hkpP]; congr 1
      rw [List.filter_map, List.map_map, List.filter_map, List.map_map]
      have haux : ∀ (xs : List GRegionAbs),
          List.map (GRegionAbs.absId ∘ rewriteWaitsOnAbs A_out.absId A₁.absId ∘ rewriteWaitsOnAbs A_out.absId A₀.absId)
            (List.filter (fun B => !B.isErased tps θ) xs) =
          List.map GRegionAbs.absId (List.filter (fun B => !B.isErased tps θ) xs) := by
        intro xs; induction xs with
        | nil => rfl
        | cons B Bs ih =>
          rw [List.filter_cons]
          cases hBe : !B.isErased tps θ
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
          · simp only [↓reduceIte, List.map_cons, Function.comp_def, rewriteWaitsOnAbs]
      have hres := haux ((Ω_l.abs.filter (·.absId != A₀.absId)).filter (·.absId != A₁.absId))
      simp only [Function.comp_def] at hres ⊢
      exact hres
    have hin0 : A₀.absId ∈ keptIds_l := by
      refine List.mem_map.mpr ⟨A₀, List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hA₀, ?_⟩, rfl⟩
      simp [hner₀]
    have hin1 : A₁.absId ∈ keptIds_l := by
      refine List.mem_map.mpr ⟨A₁, List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hA₁, ?_⟩, rfl⟩
      simp [hner₁]
    have hmem_rem : ∀ w, w ≠ A₀.absId → w ≠ A₁.absId → (w ∈ keptIds_rem ↔ w ∈ keptIds_l) := by
      intro w hw0 hw1
      simp only [keptIds_rem, keptIds_l, List.mem_map, List.mem_filter, bne_iff_ne]
      constructor
      · rintro ⟨B, ⟨⟨⟨hB, _⟩, _⟩, hBer⟩, rfl⟩; exact ⟨B, ⟨hB, hBer⟩, rfl⟩
      · rintro ⟨B, ⟨hB, hBer⟩, rfl⟩; exact ⟨B, ⟨⟨⟨hB, hw0⟩, hw1⟩, hBer⟩, rfl⟩
    change (((((Ω_l.abs.filter (·.absId != A₀.absId)).filter (·.absId != A₁.absId)).map
      (rewriteWaitsOnAbs A_out.absId A₀.absId)).map
      (rewriteWaitsOnAbs A_out.absId A₁.absId) ++ [A_push]).filterMap
      (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_lhs)) =
      ((((Ω_l.abs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l)).filter
        (·.absId != A₀.absId)).filter (·.absId != A₁.absId)).map
        (LLBCSharp.RegionAbs.rewriteWaitsOn A_out.absId A₀.absId)).map
        (LLBCSharp.RegionAbs.rewriteWaitsOn A_out.absId A₁.absId) ++ [A_push_c]
    rw [hkept_lhs_eq, List.filterMap_append]
    have hsomeP : [A_push].filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ (keptIds_rem ++ [A_out.absId])) =
        [A_push_c] := by
      simp only [List.filterMap_cons, List.filterMap_nil]
      dsimp only [keptIds_rem] at hsubPush ⊢
      dsimp only [GState.removeAbs] at hsubPush
      rw [hsubPush]
    rw [hsomeP]; congr 1
    have hpush_er : ∀ (B : GRegionAbs), B ∈ Ω_l.abs → B.absId ≠ A₀.absId → B.absId ≠ A₁.absId →
        (substGRegionAbsWith? expandRefMut loanOf tps θ (keptIds_rem ++ [A_out.absId])
          (rewriteWaitsOnAbs A_out.absId A₁.absId (rewriteWaitsOnAbs A_out.absId A₀.absId B))) =
        (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l B).map
          (fun Bc => (Bc.rewriteWaitsOn A_out.absId A₀.absId).rewriteWaitsOn A_out.absId A₁.absId) := by
      intro B hB hB0 hB1
      unfold substGRegionAbsWith?
      have her_eq : (rewriteWaitsOnAbs A_out.absId A₁.absId (rewriteWaitsOnAbs A_out.absId A₀.absId B)).isErased tps θ =
          B.isErased tps θ := rfl
      rw [her_eq]
      cases hBer : B.isErased tps θ
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq]
        dsimp only [rewriteWaitsOnAbs, LLBCSharp.RegionAbs.rewriteWaitsOn]
        have hnd1 := list_nodup_map_single_rewrite A_out.absId A₀.absId B.waitsOn (hndW B hB)
          (hnoWaiterChildA B hB).1
        have hnd2 := list_nodup_map_rewrite A_out.absId A₀.absId A₁.absId B.waitsOn (hndW B hB)
          (hnoWaiterChildA B hB).1 (hnoBoth B hB hB0 hB1)
        have hwaits_eq :
            ((((B.waitsOn.map (fun w => if w == A₀.absId then A_out.absId else w)).eraseDups.map
              (fun w => if w == A₁.absId then A_out.absId else w)).eraseDups).filter
              (keptIds_rem ++ [A_out.absId]).contains) =
            ((B.waitsOn.filter keptIds_l.contains).map (fun w => if w == A₀.absId then A_out.absId else w)).map
              (fun w => if w == A₁.absId then A_out.absId else w) := by
          rw [list_eraseDups_eq_self_of_nodup hnd1, list_eraseDups_eq_self_of_nodup hnd2]
          have hnoA : A_out.absId ∉ B.waitsOn := (hnoWaiterChildA B hB).1
          clear hnd1 hnd2 hsomeP hsubPush
          suffices hwaits_aux : ∀ (ws : List LLBCSharp.AbsId), A_out.absId ∉ ws →
              ((ws.map (fun w => if w == A₀.absId then A_out.absId else w)).map
                (fun w => if w == A₁.absId then A_out.absId else w)).filter
                (keptIds_rem ++ [A_out.absId]).contains =
              ((ws.filter keptIds_l.contains).map (fun w => if w == A₀.absId then A_out.absId else w)).map
                (fun w => if w == A₁.absId then A_out.absId else w) from hwaits_aux B.waitsOn hnoA
          intro ws hnoA
          induction ws with
          | nil => rfl
          | cons w ws ihw =>
            have hih := ihw (fun hm => hnoA (List.mem_cons_of_mem w hm))
            rw [List.map_cons, List.map_cons, List.filter_cons, List.filter_cons]
            by_cases hw0 : w = A₀.absId
            · subst hw0
              have hin_lhs : (keptIds_rem ++ [A_out.absId]).contains A_out.absId = true :=
                List.contains_iff_mem.mpr (List.mem_append.mpr (Or.inr List.mem_cons_self))
              have hin_rhs : keptIds_l.contains A₀.absId = true := List.contains_iff_mem.mpr hin0
              have hite : (if A_out.absId == A₁.absId then A_out.absId else A_out.absId) = A_out.absId := by
                split <;> rfl
              simp only [beq_self_eq_true, ↓reduceIte, hite]
              rw [hin_lhs, hin_rhs]
              simp only [↓reduceIte, List.map_cons, beq_self_eq_true, hite]
              exact congrArg (A_out.absId :: ·) hih
            · have hf0 : (w == A₀.absId) = false := beq_false_of_ne hw0
              by_cases hw1 : w = A₁.absId
              · subst hw1
                have hin_lhs : (keptIds_rem ++ [A_out.absId]).contains A_out.absId = true :=
                  List.contains_iff_mem.mpr (List.mem_append.mpr (Or.inr List.mem_cons_self))
                have hin_rhs : keptIds_l.contains A₁.absId = true := List.contains_iff_mem.mpr hin1
                simp only [hf0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hin_lhs, hin_rhs, List.map_cons]
                exact congrArg (A_out.absId :: ·) hih
              · have hf1 : (w == A₁.absId) = false := beq_false_of_ne hw1
                have hneA : w ≠ A_out.absId := fun h => hnoA (h ▸ List.mem_cons_self)
                have hcon_eq : (keptIds_rem ++ [A_out.absId]).contains w = keptIds_l.contains w := by
                  apply Bool.eq_iff_iff.mpr
                  simp only [List.contains_iff_mem, List.mem_append, List.mem_singleton]
                  exact ⟨fun h => (hmem_rem w hw0 hw1).mp (h.resolve_right hneA),
                    fun h => Or.inl ((hmem_rem w hw0 hw1).mpr h)⟩
                simp only [hf0, hf1, Bool.false_eq_true, ↓reduceIte, hcon_eq]
                cases hcw : keptIds_l.contains w
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact hih
                · simp only [↓reduceIte, List.map_cons, hf0, hf1, Bool.false_eq_true]
                  exact congrArg (w :: ·) hih
        have hedge_eq :
            ((B.edgeOutIds.filter (keptIds_rem ++ [A_out.absId]).contains).map
              (fun x => (x, ([] : List LLBCSharp.DataTy)))) =
            (((B.edgeOutIds.filter keptIds_l.contains).map
              (fun x => (x, ([] : List LLBCSharp.DataTy)))).map
              (fun p => (if p.fst == A₀.absId then A_out.absId else p.fst, p.snd))).map
              (fun p => (if p.fst == A₁.absId then A_out.absId else p.fst, p.snd)) := by
          have hnoE0 : A₀.absId ∉ B.edgeOutIds := (hnoEdgeOut B hB hB0 hB1).1
          have hnoE1 : A₁.absId ∉ B.edgeOutIds := (hnoEdgeOut B hB hB0 hB1).2
          have hnoEA : A_out.absId ∉ B.edgeOutIds := (hnoWaiterChildA B hB).2
          clear hwaits_eq hnd1 hnd2 hsomeP hsubPush
          suffices hedge_aux : ∀ (es : List LLBCSharp.AbsId),
              A₀.absId ∉ es → A₁.absId ∉ es → A_out.absId ∉ es →
              ((es.filter (keptIds_rem ++ [A_out.absId]).contains).map
                (fun x => (x, ([] : List LLBCSharp.DataTy)))) =
              (((es.filter keptIds_l.contains).map (fun x => (x, ([] : List LLBCSharp.DataTy)))).map
                (fun p => (if p.fst == A₀.absId then A_out.absId else p.fst, p.snd))).map
                (fun p => (if p.fst == A₁.absId then A_out.absId else p.fst, p.snd)) from
            hedge_aux B.edgeOutIds hnoE0 hnoE1 hnoEA
          intro es hnoE0 hnoE1 hnoEA
          induction es with
          | nil => rfl
          | cons e es ihe =>
            have hw0 : e ≠ A₀.absId := fun h => hnoE0 (h ▸ List.mem_cons_self)
            have hw1 : e ≠ A₁.absId := fun h => hnoE1 (h ▸ List.mem_cons_self)
            have hwA : e ≠ A_out.absId := fun h => hnoEA (h ▸ List.mem_cons_self)
            have hcon_eq : (keptIds_rem ++ [A_out.absId]).contains e = keptIds_l.contains e := by
              apply Bool.eq_iff_iff.mpr
              simp only [List.contains_iff_mem, List.mem_append, List.mem_singleton]
              exact ⟨fun h => (hmem_rem e hw0 hw1).mp (h.resolve_right hwA),
                fun h => Or.inl ((hmem_rem e hw0 hw1).mpr h)⟩
            have hih := ihe (fun h => hnoE0 (List.mem_cons_of_mem e h))
              (fun h => hnoE1 (List.mem_cons_of_mem e h))
              (fun h => hnoEA (List.mem_cons_of_mem e h))
            rw [List.filter_cons, List.filter_cons, hcon_eq]
            cases hce : keptIds_l.contains e
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hih
            · simp only [↓reduceIte, List.map_cons, beq_false_of_ne hw0, beq_false_of_ne hw1, Bool.false_eq_true]
              exact congrArg ((e, ([] : List LLBCSharp.DataTy)) :: ·) hih
        congr 1 <;> first | exact hwaits_eq | exact hedge_eq
      · rfl
    clear hsomeP hsubPush
    suffices hmain : ∀ (xs : List GRegionAbs),
        (∀ B ∈ xs, B.absId ≠ A₀.absId → B.absId ≠ A₁.absId →
          substGRegionAbsWith? expandRefMut loanOf tps θ (keptIds_rem ++ [A_out.absId])
            (rewriteWaitsOnAbs A_out.absId A₁.absId (rewriteWaitsOnAbs A_out.absId A₀.absId B)) =
          (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l B).map
            (fun Bc => (Bc.rewriteWaitsOn A_out.absId A₀.absId).rewriteWaitsOn A_out.absId A₁.absId)) →
        List.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ (keptIds_rem ++ [A_out.absId]))
          (List.map (rewriteWaitsOnAbs A_out.absId A₁.absId)
            (List.map (rewriteWaitsOnAbs A_out.absId A₀.absId)
              (List.filter (·.absId != A₁.absId) (List.filter (·.absId != A₀.absId) xs)))) =
        List.map (LLBCSharp.RegionAbs.rewriteWaitsOn A_out.absId A₁.absId)
          (List.map (LLBCSharp.RegionAbs.rewriteWaitsOn A_out.absId A₀.absId)
            (List.filter (·.absId != A₁.absId) (List.filter (·.absId != A₀.absId)
              (List.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l) xs)))) by
      exact hmain Ω_l.abs hpush_er
    intro xs hpr
    induction xs with
    | nil => rfl
    | cons B Bs ih =>
      have hih := ih (fun C hC => hpr C (List.mem_cons_of_mem B hC))
      by_cases hB0 : B.absId = A₀.absId
      · have h0f : (B.absId != A₀.absId) = false := by simp [hB0]
        rw [List.filter_cons, h0f]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.filterMap_cons]
        cases hsB : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l B with
        | none => exact hih
        | some Bc =>
          have hBc_id : Bc.absId = B.absId := by
            unfold substGRegionAbsWith? at hsB; split at hsB <;> cases hsB; rfl
          have h0f' : (Bc.absId != A₀.absId) = false := by simp [hBc_id, hB0]
          rw [List.filter_cons, h0f']; simp only [Bool.false_eq_true, ↓reduceIte]
          exact hih
      · by_cases hB1 : B.absId = A₁.absId
        · have h0t : (B.absId != A₀.absId) = true := bne_iff_ne.mpr hB0
          have h1f : (B.absId != A₁.absId) = false := by simp [hB1]
          rw [List.filter_cons, h0t]; simp only [↓reduceIte]
          rw [List.filter_cons, h1f]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [List.filterMap_cons]
          cases hsB : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l B with
          | none => exact hih
          | some Bc =>
            have hBc_id : Bc.absId = B.absId := by
              unfold substGRegionAbsWith? at hsB; split at hsB <;> cases hsB; rfl
            have h0t' : (Bc.absId != A₀.absId) = true := by simp [hBc_id, bne_iff_ne.mpr hB0]
            have h1f' : (Bc.absId != A₁.absId) = false := by simp [hBc_id, hB1]
            rw [List.filter_cons, h0t']; simp only [↓reduceIte]
            rw [List.filter_cons, h1f']; simp only [Bool.false_eq_true, ↓reduceIte]
            exact hih
        · have h0t : (B.absId != A₀.absId) = true := bne_iff_ne.mpr hB0
          have h1t : (B.absId != A₁.absId) = true := bne_iff_ne.mpr hB1
          rw [List.filter_cons, h0t]; simp only [↓reduceIte]
          rw [List.filter_cons, h1t]; simp only [↓reduceIte]
          rw [List.map_cons, List.map_cons, List.filterMap_cons, List.filterMap_cons]
          rw [hpr B List.mem_cons_self hB0 hB1]
          cases hsB : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l B with
          | none => exact hih
          | some Bc =>
            have hBc_id : Bc.absId = B.absId := by
              unfold substGRegionAbsWith? at hsB; split at hsB <;> cases hsB; rfl
            have h0t' : (Bc.absId != A₀.absId) = true := by simp [hBc_id, bne_iff_ne.mpr hB0]
            have h1t' : (Bc.absId != A₁.absId) = true := by simp [hBc_id, bne_iff_ne.mpr hB1]
            rw [List.filter_cons, h0t']; simp only [↓reduceIte]
            rw [List.filter_cons, h1t']; simp only [↓reduceIte]
            simp only [List.map_cons]; exact congrArg (_ :: ·) hih

/-! ### `substGStateWith` & `MergeAbs*` Helpers -/

private theorem substGVal_eq_substGValWith_false (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (v : GVal) :
    substGVal θ v = substGValWith false loanOf θ v := by
  induction v with
  | lit _ | unit | bot _ | ignored _ | sym _ _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp only [substGVal, substGValWith]; congr 1
  | left _ _ ih => simp only [substGVal, substGValWith]; congr 1
  | right _ _ ih => simp only [substGVal, substGValWith]; congr 1
  | borrowMut _ _ ih => simp only [substGVal, substGValWith]; congr 1
  | loanShr _ _ ih => simp only [substGVal, substGValWith]; congr 1
  | symB _ _ => simp [substGVal, substGValWith]

private theorem substGRegionAbsWith?_false_eq (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (keptIds : List LLBCSharp.AbsId) (A : GRegionAbs) :
    substGRegionAbsWith? false loanOf tps θ keptIds A = substGRegionAbs? tps θ keptIds A := by
  unfold substGRegionAbs?
  unfold substGRegionAbsWith?
  dsimp only []
  cases A.isErased tps θ
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    congr 1
    rw [List.append_nil, List.append_nil]
    exact List.map_congr_left (fun v _ => (substGVal_eq_substGValWith_false loanOf θ v).symm)
  · rfl

private theorem substGState_eq_substGStateWith_false (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) :
    substGState tps θ Ω = substGStateWith false loanOf tps θ Ω := by
  apply LLBCSharp.State.ext
  · intro id
    dsimp only [substGState, substGStateWith]
    have henv : List.foldr (fun x m => Iris.Std.insert m x.fst (substGValWith false (fun _ => 0) θ x.snd))
          (Iris.Std.empty : LLBCSharp.Env) Ω.env =
        List.foldr (fun x m => Iris.Std.insert m x.fst (substGValWith false loanOf θ x.snd))
          (Iris.Std.empty : LLBCSharp.Env) Ω.env := by
      congr 1
      funext x m
      congr 1
      have h := substGVal_eq_substGValWith_false loanOf θ x.snd
      unfold substGVal at h
      exact h
    rw [henv]
    rfl
  · dsimp only [substGState, substGStateWith]
    apply congrArg (fun f => List.filterMap f Ω.abs)
    funext A
    exact (substGRegionAbsWith?_false_eq loanOf tps θ _ A).symm

private theorem substGRegionAbsWith?_absId (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) {A : GRegionAbs} {A_c : LLBCSharp.RegionAbs}
    (h : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = some A_c) :
    A_c.absId = A.absId := by
  unfold substGRegionAbsWith? at h
  cases he : A.isErased tps θ <;> simp [he] at h
  subst h; rfl

private theorem substGStateWith_pushAbs_of_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) {A : GRegionAbs} (he : A.isErased tps θ = true) :
    substGStateWith expandRefMut loanOf tps θ (Ω.pushAbs A) =
      substGStateWith expandRefMut loanOf tps θ Ω := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGStateWith, GState.pushAbs]
    have hkept : ((Ω.abs ++ [A]).filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
        (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      simp [List.filter_append, he]
    rw [hkept, List.filterMap_append]
    have hnone : [A].filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId)) = [] := by
      simp [substGRegionAbsWith?, he]
    rw [hnone, List.append_nil]

private theorem substGStateWith_removeAbs_of_erased_local (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {A : GRegionAbs}
    (hA : Ω.lookupAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (he : A.isErased tps θ = true) :
    substGStateWith expandRefMut loanOf tps θ (Ω.removeAbs A.absId) =
      substGStateWith expandRefMut loanOf tps θ Ω := by
  have hall : ∀ B ∈ Ω.abs, B.absId = A.absId → B.isErased tps θ = true := fun B hB hEq => by
    rw [mem_uniqueAbsAt_eq hA huniq hB hEq]; exact he
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGStateWith, GState.removeAbs]
    have hkept : ((Ω.abs.filter (·.absId != A.absId)).filter (fun B => !B.isErased tps θ)).map
          GRegionAbs.absId =
        (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      congr 1
      clear hA huniq
      generalize Ω.abs = xs at hall ⊢
      induction xs with
      | nil => rfl
      | cons B Bs ih =>
        rw [List.filter_cons]
        by_cases hEq : B.absId = A.absId
        · have hBe := hall B List.mem_cons_self hEq
          have hf : (B.absId != A.absId) = false := by simp [hEq]
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [List.filter_cons, hBe]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih (fun C hC => hall C (List.mem_cons_of_mem B hC))
        · have ht : (B.absId != A.absId) = true := bne_iff_ne.mpr hEq
          rw [ht]; simp only [↓reduceIte, List.filter_cons]
          cases hBe : !B.isErased tps θ
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih (fun C hC => hall C (List.mem_cons_of_mem B hC))
          · simp only [↓reduceIte]
            exact congrArg (B :: ·) (ih (fun C hC => hall C (List.mem_cons_of_mem B hC)))
    rw [hkept]
    clear hkept hA huniq
    let kept := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    change (Ω.abs.filter (·.absId != A.absId)).filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ kept) =
      Ω.abs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ kept)
    generalize Ω.abs = xs at hall ⊢
    induction xs with
    | nil => rfl
    | cons B Bs ih =>
      by_cases hEq : B.absId = A.absId
      · have hBe := hall B List.mem_cons_self hEq
        have hf : (B.absId != A.absId) = false := by simp [hEq]
        rw [List.filter_cons, hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.filterMap_cons]
        have hnone : substGRegionAbsWith? expandRefMut loanOf tps θ kept B = none := by
          unfold substGRegionAbsWith?; simp [hBe]
        rw [hnone]
        exact ih (fun C hC => hall C (List.mem_cons_of_mem B hC))
      · have ht : (B.absId != A.absId) = true := bne_iff_ne.mpr hEq
        rw [List.filter_cons, ht]; simp only [↓reduceIte, List.filterMap_cons]
        cases substGRegionAbsWith? expandRefMut loanOf tps θ kept B
        · exact ih (fun C hC => hall C (List.mem_cons_of_mem B hC))
        · exact congrArg (_ :: ·) (ih (fun C hC => hall C (List.mem_cons_of_mem B hC)))

private theorem substGStateWith_uniqueAbsAt_local (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} (huniq : Ω.UniqueAbsAt aid) :
    (substGStateWith expandRefMut loanOf tps θ Ω).UniqueAbsAt aid := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, substGStateWith]
  dsimp only [GState.UniqueAbsAt] at huniq
  have hle : ∀ (f : GRegionAbs → Option LLBCSharp.RegionAbs),
      (∀ B Bc, f B = some Bc → Bc.absId = B.absId) →
      ∀ (xs : List GRegionAbs), (xs.filterMap f).countP (·.absId == aid) ≤
        (xs.filter (·.absId == aid)).length := by
    intro f hfid xs
    induction xs with
    | nil => exact Nat.le.refl
    | cons B Bs ih =>
      rw [List.filterMap_cons, List.filter_cons]
      cases hfb : f B with
      | none =>
        cases B.absId == aid
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        · simp only [↓reduceIte, List.length_cons]; exact Nat.le_trans ih (Nat.le_succ _)
      | some Bc =>
        rw [List.countP_cons, hfid B Bc hfb]
        cases B.absId == aid
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        · simp only [↓reduceIte, List.length_cons]; exact Nat.succ_le_succ ih
  exact Nat.le_trans (hle _ (fun B Bc h => substGRegionAbsWith?_absId expandRefMut loanOf tps θ _ h) Ω.abs) huniq

private theorem substGStateWith_freshAbsId_rem (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {a₀ a₁ a_new : LLBCSharp.AbsId}
    (hfresh : ((Ω.removeAbs a₀).removeAbs a₁).FreshAbsId a_new) :
    (((substGStateWith expandRefMut loanOf tps θ Ω).removeAbs a₀).removeAbs a₁).FreshAbsId a_new := by
  dsimp only [LLBCSharp.State.FreshAbsId, LLBCSharp.State.containsAbsId, LLBCSharp.State.removeAbs,
    substGStateWith]
  intro hm
  obtain ⟨Bc, hBc, hid⟩ := hm
  rw [List.mem_filter, List.mem_filter, List.mem_filterMap] at hBc
  obtain ⟨⟨⟨B, hB, hsubB⟩, hne1⟩, hne0⟩ := hBc
  have hBid := substGRegionAbsWith?_absId expandRefMut loanOf tps θ _ hsubB
  rw [hBid] at hne0 hne1 hid
  have hbot : ((Ω.removeAbs a₀).removeAbs a₁).hasAbsId a_new = true := by
    dsimp only [GState.hasAbsId, GState.removeAbs]
    rw [List.any_eq_true]
    exact ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB, hne1⟩, hne0⟩, beq_iff_eq.mpr hid⟩
  dsimp only [GState.FreshAbsId] at hfresh
  rw [hbot] at hfresh; cases hfresh

private theorem substGAbsProj?_isPending_false {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} {pc : LLBCSharp.AbsProj} (hp : p.isPending = false)
    (hsub : substGAbsProj? tps θ p = some pc) : pc.isPending = false := by
  cases p with
  | projLoans _ τ R | projBorrows _ τ R =>
    simp only [substGAbsProj?] at hsub
    split at hsub
    · cases hsub
    · cases hτ : substGTySym θ τ <;> simp [hτ] at hsub <;> cases hsub <;> rfl
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp

private theorem substGRegionAbsWith?_projs_isPending_false {expandRefMut : Bool}
    {loanOf : LLBCSharp.SymId → LLBC.Loan} {tps : List TyParamDecl} {θ : TySubst}
    {keptIds : List LLBCSharp.AbsId} {A : GRegionAbs} {A_c : LLBCSharp.RegionAbs}
    (hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = some A_c)
    (hnoPend : ∀ p ∈ A.projs, p.isPending = false) :
    ∀ p ∈ A_c.projs, p.isPending = false := by
  unfold substGRegionAbsWith? at hsub
  cases her : A.isErased tps θ
  · simp only [her, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
    rw [← hsub]
    intro p hp
    dsimp only [] at hp
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap] at hp
      obtain ⟨pg, hpg, hsubp⟩ := hp
      exact substGAbsProj?_isPending_false (hnoPend pg hpg) hsubp
    · simp only [↓reduceIte, List.mem_filterMap] at hp
      obtain ⟨pg, hpg, hsubp⟩ := hp
      cases pg with
      | projBorrows _ τ R | projLoans _ τ R =>
        dsimp only [] at hsubp
        split at hsubp
        · split at hsubp
          · cases hsubp
          · exact substGAbsProj?_isPending_false (hnoPend _ hpg) hsubp
        · exact substGAbsProj?_isPending_false (hnoPend _ hpg) hsubp
      | pendingProjBorrows _ _ _ | pendingProjLoans _ _ _ => cases hnoPend _ hpg
  · simp [her] at hsub

private theorem mergeAbsGen_not_waitsOn {A₀ A₁ A : GRegionAbs} (h : MergeAbsGen A₀ A₁ A) :
    A₁.absId ∉ A₀.waitsOn ∧ A₀.absId ∉ A₁.waitsOn := by
  induction h with
  | union _ _ _ hw _ => exact ⟨hw.2, hw.1⟩
  | mutCancel _ _ _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ _ _ ih => exact ih

private theorem mem_erase_of_nodup_false {α : Type} [BEq α] [LawfulBEq α]
    {a : α} {xs : List α} (hnd : xs.Nodup) : a ∉ xs.erase a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    rw [List.erase_cons]
    cases hx : x == a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rintro (rfl | hm)
      · exact absurd (beq_self_eq_true a) (Bool.eq_false_iff.mp hx)
      · exact ih hnd'.2 hm
    · simp only [↓reduceIte]; exact beq_iff_eq.mp hx ▸ hnd'.1

private theorem gState_uniqueAbsAt_removeAbs (Ω : GState) (a₀ a₁ : LLBCSharp.AbsId)
    (huniq : Ω.UniqueAbsAt a₁) : (Ω.removeAbs a₀).UniqueAbsAt a₁ := by
  dsimp only [GState.UniqueAbsAt, GState.removeAbs] at huniq ⊢
  have hle : ∀ (xs : List GRegionAbs),
      ((xs.filter (·.absId != a₀)).filter (·.absId == a₁)).length ≤
      (xs.filter (·.absId == a₁)).length := by
    intro xs
    induction xs with
    | nil => exact Nat.le.refl
    | cons B Bs ih =>
      rw [List.filter_cons]
      cases B.absId != a₀
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_cons]
        cases B.absId == a₁
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        · simp only [↓reduceIte, List.length_cons]; exact Nat.le_trans ih (Nat.le_succ _)
      · simp only [↓reduceIte, List.filter_cons]
        cases B.absId == a₁
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        · simp only [↓reduceIte, List.length_cons]; exact Nat.succ_le_succ ih
  exact Nat.le_trans (hle Ω.abs) huniq

private theorem substGStateWith_findAbs?_of_not_erased_local (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {A : GRegionAbs} (hA : Ω.lookupAbs? A.absId = some A)
    (hner : A.isErased tps θ = false) :
    (substGStateWith expandRefMut loanOf tps θ Ω).findAbs? A.absId =
      substGRegionAbsWith? expandRefMut loanOf tps θ
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A := by
  dsimp only [LLBCSharp.State.findAbs?, substGStateWith]
  dsimp only [GState.lookupAbs?] at hA
  let kept := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
  change (Ω.abs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ kept)).find? (·.absId == A.absId) =
    substGRegionAbsWith? expandRefMut loanOf tps θ kept A
  have haux : ∀ (xs : List GRegionAbs), xs.find? (·.absId == A.absId) = some A →
      (xs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ kept)).find? (·.absId == A.absId) =
        substGRegionAbsWith? expandRefMut loanOf tps θ kept A := by
    intro xs hxs
    induction xs with
    | nil => cases hxs
    | cons B Bs ih =>
      rw [List.find?_cons] at hxs
      rw [List.filterMap_cons]
      cases hb : B.absId == A.absId
      · rw [hb] at hxs
        cases hsub : substGRegionAbsWith? expandRefMut loanOf tps θ kept B with
        | none => exact ih hxs
        | some Bc =>
          rw [List.find?_cons]
          have hBid := substGRegionAbsWith?_absId expandRefMut loanOf tps θ kept hsub
          rw [hBid, hb]
          exact ih hxs
      · rw [hb] at hxs; injection hxs with hBA; subst hBA
        cases hsub : substGRegionAbsWith? expandRefMut loanOf tps θ kept B with
        | none =>
          unfold substGRegionAbsWith? at hsub; simp [hner] at hsub
        | some Bc =>
          rw [List.find?_cons]
          have hBid := substGRegionAbsWith?_absId expandRefMut loanOf tps θ kept hsub
          rw [hBid, beq_self_eq_true]
  exact haux Ω.abs hA

private theorem substGStateWith_removeAbs_of_not_erased_local (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {A : GRegionAbs}
    (hA : Ω.lookupAbs? A.absId = some A) (hner : A.isErased tps θ = false)
    (hnoW : ∀ B ∈ Ω.abs, B.absId ≠ A.absId → A.absId ∉ B.waitsOn)
    (hnoE : ∀ B ∈ Ω.abs, B.absId ≠ A.absId → A.absId ∉ B.edgeOutIds) :
    substGStateWith expandRefMut loanOf tps θ (Ω.removeAbs A.absId) =
      (substGStateWith expandRefMut loanOf tps θ Ω).removeAbs A.absId := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGStateWith, GState.removeAbs, LLBCSharp.State.removeAbs]
    let kept_l := ((Ω.abs.filter (·.absId != A.absId)).filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let kept_r := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    have hmem_iff : ∀ x, x ≠ A.absId → (x ∈ kept_l ↔ x ∈ kept_r) := by
      intro x hx
      simp only [kept_l, kept_r, List.mem_map, List.mem_filter, bne_iff_ne]
      constructor
      · rintro ⟨B, ⟨⟨hB, _⟩, hBer⟩, rfl⟩; exact ⟨B, ⟨hB, hBer⟩, rfl⟩
      · rintro ⟨B, ⟨hB, hBer⟩, rfl⟩; exact ⟨B, ⟨⟨hB, hx⟩, hBer⟩, rfl⟩
    have haux : ∀ (xs : List GRegionAbs), (∀ B ∈ xs, B.absId ≠ A.absId → A.absId ∉ B.waitsOn) →
        (∀ B ∈ xs, B.absId ≠ A.absId → A.absId ∉ B.edgeOutIds) →
        (xs.filter (·.absId != A.absId)).filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ kept_l) =
        (xs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ kept_r)).filter (·.absId != A.absId) := by
      intro xs hw he
      induction xs with
      | nil => rfl
      | cons B Bs ih =>
        have hih := ih (fun C hC => hw C (List.mem_cons_of_mem B hC))
          (fun C hC => he C (List.mem_cons_of_mem B hC))
        rw [List.filter_cons, List.filterMap_cons]
        by_cases hBA : B.absId = A.absId
        · have hf : (B.absId != A.absId) = false := by simp [hBA]
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
          cases hsub : substGRegionAbsWith? expandRefMut loanOf tps θ kept_r B with
          | none => exact hih
          | some Bc =>
            have hBid := substGRegionAbsWith?_absId expandRefMut loanOf tps θ kept_r hsub
            rw [List.filter_cons, show (Bc.absId != A.absId) = false by simp [hBid, hBA]]
            simp only [Bool.false_eq_true, ↓reduceIte]; exact hih
        · have ht : (B.absId != A.absId) = true := bne_iff_ne.mpr hBA
          rw [ht]; simp only [↓reduceIte, List.filterMap_cons]
          have hsub_eq : substGRegionAbsWith? expandRefMut loanOf tps θ kept_l B =
              substGRegionAbsWith? expandRefMut loanOf tps θ kept_r B := by
            apply substGRegionAbsWith?_keptIds_congr
            · intro w hwB
              have hne : w ≠ A.absId := fun h => hw B List.mem_cons_self hBA (h ▸ hwB)
              apply Bool.eq_iff_iff.mpr
              simp only [List.contains_iff_mem]; exact hmem_iff w hne
            · intro e heB
              have hne : e ≠ A.absId := fun h => he B List.mem_cons_self hBA (h ▸ heB)
              apply Bool.eq_iff_iff.mpr
              simp only [List.contains_iff_mem]; exact hmem_iff e hne
          rw [hsub_eq]
          cases hsub : substGRegionAbsWith? expandRefMut loanOf tps θ kept_r B with
          | none => exact hih
          | some Bc =>
            have hBid := substGRegionAbsWith?_absId expandRefMut loanOf tps θ kept_r hsub
            rw [List.filter_cons, show (Bc.absId != A.absId) = true by simp [hBid, bne_iff_ne.mpr hBA]]
            simp only [↓reduceIte]; exact congrArg (Bc :: ·) hih
    have _ := hA; have _ := hner
    exact haux Ω.abs hnoW hnoE

theorem stateRelGen_mergeAbs_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A₀ A₁ A : GRegionAbs}
    (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hmerge_g : MergeAbsGen A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hwaits₀ : A₀.waitsOn = []) (hwaits₁ : A₁.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn)
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = false)
    (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = false)
    (hchild₀ : A₀.edgeOutIds = []) (hchild₁ : A₁.edgeOutIds = [])
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hvalid : MergeConcreteValid expandRefMut loanOf tps θ Ω_l A₀ A₁ A false false)
    (hmerge_cb : ∀ (keptIds : List LLBCSharp.AbsId) {B₀ B₁ B : GRegionAbs} {B₀' B₁' B' : LLBCSharp.RegionAbs},
      MergeAbsGen B₀ B₁ B →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B₀ = some B₀' →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B₁ = some B₁' →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B = some B' →
      (∀ r₁ ∈ B₀.regions ++ B₁.regions, ∀ r₂ ∈ B₀.regions ++ B₁.regions,
        r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂) →
      (∀ σ τ R, GAbsProj.projLoans σ τ R ∈ B₀.projs → τ.noRawPtrRegionsOf tps = true) →
      (tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) →
      LLBCSharp.MergeAbs B₀' B₁' B')
    (k_r : ContITree E R) :
    let Ω_c := substGStateWith expandRefMut loanOf tps θ Ω_l
    let k_l :=
      if A₀.isErased tps θ && A₁.isErased tps θ then k_r
      else
        let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
          (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]
        match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId,
              substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A with
        | some A₀_c, some A₁_c, some A_c => LLBCSharp.synthesizeMergeAbsITree A₀_c A₁_c A_c k_r
        | _, _, _ => k_r
    LLBCSharp.StateRelITree Ω_c
      (substGStateWith expandRefMut loanOf tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A))
      k_r k_l := by
  intro Ω_c k_l
  rcases hvalid with ⟨_, ⟨he₀, he₁⟩ | ⟨hner₀, hner₁, hnoEdgeOut, hnoWaiterChildA, hregDisj, hnoRawPtr, _, hrest⟩⟩
  · have hkl : k_l = k_r := by simp [k_l, he₀, he₁]
    rw [hkl]
    have heA := mergeAbsGen_erased_of_both_erased hmerge_g he₀ he₁
    have huniq₁' : (Ω_l.removeAbs A₀.absId).UniqueAbsAt A₁.absId :=
      gState_uniqueAbsAt_removeAbs Ω_l A₀.absId A₁.absId huniq₁
    have hA₁' : (Ω_l.removeAbs A₀.absId).lookupAbs? A₁.absId = some A₁ := by
      dsimp only [GState.lookupAbs?, GState.removeAbs] at hA₁ ⊢
      have hneq : ∀ B : GRegionAbs, (B.absId == A₁.absId) = true → (B.absId != A₀.absId) = true := fun B hB =>
        bne_iff_ne.mpr (fun h => hne (h.symm.trans (beq_iff_eq.mp hB)))
      clear hA₀ huniq₀ huniq₁ huniq₁' hmerge_g hfreshAbs hwaits₀ hwaits₁ hnoWaiter hnoPending₀ hnoPending₁
        hchild₀ hchild₁ he₀ he₁ heA
      generalize Ω_l.abs = xs at hA₁ ⊢
      induction xs with
      | nil => cases hA₁
      | cons B Bs ih =>
        rw [List.find?_cons] at hA₁
        cases hb1 : B.absId == A₁.absId
        · rw [hb1] at hA₁; rw [List.filter_cons]
          cases B.absId != A₀.absId
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hA₁
          · simp only [↓reduceIte, List.find?_cons, hb1]; exact ih hA₁
        · have hb0 := hneq B hb1; rw [hb1] at hA₁
          simp only [List.filter_cons, hb0, ↓reduceIte, List.find?_cons, hb1]; exact hA₁
    rw [substGStateWith_pushAbs_of_erased expandRefMut loanOf tps θ _ heA,
        substGStateWith_removeAbs_of_erased_local expandRefMut loanOf tps θ hA₁' huniq₁' he₁,
        substGStateWith_removeAbs_of_erased_local expandRefMut loanOf tps θ hA₀ huniq₀ he₀]
    exact .refl Ω_c k_r
  · have hkl_f : (A₀.isErased tps θ && A₁.isErased tps θ) = false := by simp [hner₀, hner₁]
    dsimp only [Ω_c] at hrest
    let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
      (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]
    change match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId,
        substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A with
      | some A₀_c, some A₁_c, some A_c => _ | _, _, _ => False at hrest
    cases hfind₀ : Ω_c.findAbs? A₀.absId with
    | none => rw [hfind₀] at hrest; cases hrest
    | some A₀_c =>
      cases hfind₁ : Ω_c.findAbs? A₁.absId with
      | none => rw [hfind₀, hfind₁] at hrest; cases hrest
      | some A₁_c =>
        cases hsubA : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A with
        | none => rw [hfind₀, hfind₁, hsubA] at hrest; cases hrest
        | some A_c =>
          rw [hfind₀, hfind₁, hsubA] at hrest
          simp only [Bool.false_eq_true, ↓reduceIte] at hrest
          obtain ⟨hnoDupShr_c, hnoDupMut_c, hnoUncancMut_c, hnoUncancProj_c, hdisjProjBorrows_c,
            huniqProjCancel_c, hnoCancelBorrow_c, hnoCancelLoan_c, _, _, _⟩ := hrest
          have hkl_eq : k_l = LLBCSharp.synthesizeMergeAbsITree A₀_c A₁_c A_c k_r := by
            dsimp only [k_l]
            rw [hkl_f]; simp only [Bool.false_eq_true, ↓reduceIte, hfind₀, hfind₁]
            have hsubA' : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = some A_c := hsubA
            dsimp only [keptIds] at hsubA'
            rw [hsubA']
          rw [hkl_eq]
          have hsub₀_l := substGStateWith_findAbs?_of_not_erased_local expandRefMut loanOf tps θ hA₀ hner₀
          have hsub₁_l := substGStateWith_findAbs?_of_not_erased_local expandRefMut loanOf tps θ hA₁ hner₁
          change Ω_c.findAbs? A₀.absId = _ at hsub₀_l
          change Ω_c.findAbs? A₁.absId = _ at hsub₁_l
          rw [hfind₀] at hsub₀_l; rw [hfind₁] at hsub₁_l
          have hid₀ : A₀_c.absId = A₀.absId := substGRegionAbsWith?_absId _ _ _ _ _ hsub₀_l.symm
          have hid₁ : A₁_c.absId = A₁.absId := substGRegionAbsWith?_absId _ _ _ _ _ hsub₁_l.symm
          have hidA : A_c.absId = A.absId := substGRegionAbsWith?_absId _ _ _ _ _ hsubA
          let keptIds_l := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
          have hsub₀_k : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A₀ = some A₀_c := by
            rw [substGRegionAbsWith?_keptIds_congr _ _ _ _ keptIds keptIds_l A₀
              (fun w hw => by rw [hwaits₀] at hw; cases hw)
              (fun e he => by rw [hchild₀] at he; cases he)]
            exact hsub₀_l.symm
          have hsub₁_k : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A₁ = some A₁_c := by
            rw [substGRegionAbsWith?_keptIds_congr _ _ _ _ keptIds keptIds_l A₁
              (fun w hw => by rw [hwaits₁] at hw; cases hw)
              (fun e he => by rw [hchild₁] at he; cases he)]
            exact hsub₁_l.symm
          have hmerge_c := hmerge_cb keptIds hmerge_g hsub₀_k hsub₁_k hsubA hregDisj hnoRawPtr hnoImpStatic
          have hnerA := mergeAbsGen_not_erased_of_not_erased hmerge_g hner₀
          have hstate_eq := substGStateWith_mergeAbs_eq expandRefMut loanOf tps θ hA₀ hA₁ huniq₁ hne
            hner₀ hner₁ hnerA hwaits₁ hchild₁ hnoWaiter hnoEdgeOut hnoWaiterChildA hsubA
          rw [hstate_eq, ← hid₀, ← hid₁]
          have huniq₀_c := substGStateWith_uniqueAbsAt_local expandRefMut loanOf tps θ huniq₀
          have huniq₁_c := substGStateWith_uniqueAbsAt_local expandRefMut loanOf tps θ huniq₁
          have hfresh_c := substGStateWith_freshAbsId_rem expandRefMut loanOf tps θ hfreshAbs
          have hwaits₀_c : A₀_c.waitsOn = [] := by
            have hs := hsub₀_l.symm; unfold substGRegionAbsWith? at hs
            simp only [hner₀, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
            rw [← hs]; simp [hwaits₀]
          have hwaits₁_c : A₁_c.waitsOn = [] := by
            have hs := hsub₁_l.symm; unfold substGRegionAbsWith? at hs
            simp only [hner₁, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
            rw [← hs]; simp [hwaits₁]
          have hchild₀_c : A₀_c.childOutTys = [] := by
            have hs := hsub₀_l.symm; unfold substGRegionAbsWith? at hs
            simp only [hner₀, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
            rw [← hs]; simp [LLBCSharp.RegionAbs.childOutTys, hchild₀]
          have hchild₁_c : A₁_c.childOutTys = [] := by
            have hs := hsub₁_l.symm; unfold substGRegionAbsWith? at hs
            simp only [hner₁, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
            rw [← hs]; simp [LLBCSharp.RegionAbs.childOutTys, hchild₁]
          have hnoPending₀_c : ∀ p ∈ A₀_c.projs, p.isPending = false :=
            substGRegionAbsWith?_projs_isPending_false hsub₀_l.symm hnoPending₀
          have hnoPending₁_c : ∀ p ∈ A₁_c.projs, p.isPending = false :=
            substGRegionAbsWith?_projs_isPending_false hsub₁_l.symm hnoPending₁
          have hnoWaiter_c : ∀ C ∈ Ω_c.abs, C.absId ≠ A₀_c.absId → C.absId ≠ A₁_c.absId →
              A₀_c.absId ∉ C.waitsOn ∧ A₁_c.absId ∉ C.waitsOn := by
            intro C hC hne0 hne1
            dsimp only [Ω_c, substGStateWith] at hC
            rw [List.mem_filterMap] at hC; obtain ⟨Cg, hCg, hsubC⟩ := hC
            have hCid := substGRegionAbsWith?_absId _ _ _ _ _ hsubC
            unfold substGRegionAbsWith? at hsubC
            split at hsubC
            · cases hsubC
            · cases hsubC
              have hw := hnoWaiter Cg hCg (hid₀ ▸ hCid ▸ hne0) (hid₁ ▸ hCid ▸ hne1)
              refine ⟨fun hm => hw.1 (hid₀ ▸ (List.mem_filter.mp hm).1),
                      fun hm => hw.2 (hid₁ ▸ (List.mem_filter.mp hm).1)⟩
          exact .mergeAbs (hid₀ ▸ hfind₀) (hid₁ ▸ hfind₁) (hid₀ ▸ hid₁ ▸ hne) (.mk hmerge_c)
            (hid₀ ▸ huniq₀_c) (hid₁ ▸ huniq₁_c) (hid₀ ▸ hid₁ ▸ hidA ▸ hfresh_c)
            (fun ℓ h1 h2 => by simpa [Ω_c, hid₀, hid₁] using hnoDupShr_c ℓ h1 h2)
            (fun ℓ h0 h2 =>
              let hdm := hnoDupMut_c ℓ h0 h2
              ⟨by simpa [Ω_c, hid₀, hid₁] using hdm.1, hdm.2⟩)
            hnoUncancMut_c hnoUncancProj_c hdisjProjBorrows_c huniqProjCancel_c
            hnoWaiter_c hnoCancelBorrow_c hnoCancelLoan_c hwaits₀_c hwaits₁_c
            hnoPending₀_c hnoPending₁_c hchild₀_c hchild₁_c

theorem stateRelGen_mergeAbsWaits_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A₀ A₁ A : GRegionAbs}
    (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hmerge_g : MergeAbsGen A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoBoth : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn))
    (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ∉ A₁.waitsOn)
    (hselfNoWaits : A₀.isErased tps θ = false → A₁.isErased tps θ = false →
      A₀.absId ∉ A₀.waitsOn ∧ A₁.absId ∉ A₁.waitsOn ∧
      A₀.absId ∉ A₀.edgeOutIds ∧ A₁.absId ∉ A₀.edgeOutIds ∧
      A₀.absId ∉ A₁.edgeOutIds ∧ A₁.absId ∉ A₁.edgeOutIds)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hvalid : MergeConcreteValid expandRefMut loanOf tps θ Ω_l A₀ A₁ A true false)
    (hmerge_cb : ∀ (keptIds : List LLBCSharp.AbsId) {B₀ B₁ B : GRegionAbs} {B₀' B₁' B' : LLBCSharp.RegionAbs},
      MergeAbsGen B₀ B₁ B →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B₀ = some B₀' →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B₁ = some B₁' →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B = some B' →
      (∀ r₁ ∈ B₀.regions ++ B₁.regions, ∀ r₂ ∈ B₀.regions ++ B₁.regions,
        r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂) →
      (∀ σ τ R, GAbsProj.projLoans σ τ R ∈ B₀.projs → τ.noRawPtrRegionsOf tps = true) →
      (tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) →
      LLBCSharp.MergeAbs B₀' B₁' B')
    (k_r : ContITree E R) :
    let Ω_c := substGStateWith expandRefMut loanOf tps θ Ω_l
    let k_l :=
      if A₀.isErased tps θ && A₁.isErased tps θ then k_r
      else
        let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
          (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]
        match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId,
              substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A with
        | some A₀_c, some A₁_c, some A_c => LLBCSharp.synthesizeMergeAbsWaitsITree Ω_c A₀_c A₁_c A_c k_r
        | _, _, _ => k_r
    LLBCSharp.StateRelITree Ω_c
      (substGStateWith expandRefMut loanOf tps θ
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
          A.absId A₁.absId).pushAbs A))
      k_r k_l := by
  intro Ω_c k_l
  rcases hvalid with ⟨hndW_imp, ⟨he₀, he₁⟩ | ⟨hner₀, hner₁, hnoEdgeOut, hnoWaiterChildA, hregDisj, hnoRawPtr, _, hrest⟩⟩
  · have hkl : k_l = k_r := by simp [k_l, he₀, he₁]
    rw [hkl]
    have hndW := hndW_imp (Or.inl rfl)
    have heA := mergeAbsGen_erased_of_both_erased hmerge_g he₀ he₁
    rw [substGStateWith_mergeAbsWaits_erased_eq expandRefMut loanOf tps θ hA₀ hA₁ huniq₀ huniq₁ hfreshAbs hndW he₀ he₁ heA]
    exact .refl Ω_c k_r
  · have hndW := hndW_imp (Or.inl rfl)
    have hkl_f : (A₀.isErased tps θ && A₁.isErased tps θ) = false := by simp [hner₀, hner₁]
    dsimp only [Ω_c] at hrest
    let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
      (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]
    change match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId,
        substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A with
      | some A₀_c, some A₁_c, some A_c => _ | _, _, _ => False at hrest
    cases hfind₀ : Ω_c.findAbs? A₀.absId with
    | none => rw [hfind₀] at hrest; cases hrest
    | some A₀_c =>
      cases hfind₁ : Ω_c.findAbs? A₁.absId with
      | none => rw [hfind₀, hfind₁] at hrest; cases hrest
      | some A₁_c =>
        cases hsubA : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A with
        | none => rw [hfind₀, hfind₁, hsubA] at hrest; cases hrest
        | some A_c =>
          rw [hfind₀, hfind₁, hsubA] at hrest
          simp only [Bool.false_eq_true, ↓reduceIte] at hrest
          obtain ⟨hnoDupShr_c, hnoDupMut_c, hnoUncancMut_c, hnoUncancProj_c, hdisjProjBorrows_c,
            huniqProjCancel_c, hnoCancelBorrow_c, hnoCancelLoan_c, hwaits_c, _, _⟩ := hrest
          obtain ⟨hdisjPendLoans_c, hdisjPendBorrows_c, hnoReach₀₁_c, hnoReach₁₀_c⟩ := hwaits_c trivial
          have hkl_eq : k_l = LLBCSharp.synthesizeMergeAbsWaitsITree Ω_c A₀_c A₁_c A_c k_r := by
            dsimp only [k_l]
            rw [hkl_f]; simp only [Bool.false_eq_true, ↓reduceIte, hfind₀, hfind₁]
            have hsubA' : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = some A_c := hsubA
            dsimp only [keptIds] at hsubA'
            rw [hsubA']
          rw [hkl_eq]
          have hsub₀_l := substGStateWith_findAbs?_of_not_erased_local expandRefMut loanOf tps θ hA₀ hner₀
          have hsub₁_l := substGStateWith_findAbs?_of_not_erased_local expandRefMut loanOf tps θ hA₁ hner₁
          change Ω_c.findAbs? A₀.absId = _ at hsub₀_l
          change Ω_c.findAbs? A₁.absId = _ at hsub₁_l
          rw [hfind₀] at hsub₀_l; rw [hfind₁] at hsub₁_l
          have hid₀ : A₀_c.absId = A₀.absId := substGRegionAbsWith?_absId _ _ _ _ _ hsub₀_l.symm
          have hid₁ : A₁_c.absId = A₁.absId := substGRegionAbsWith?_absId _ _ _ _ _ hsub₁_l.symm
          have hidA : A_c.absId = A.absId := substGRegionAbsWith?_absId _ _ _ _ _ hsubA
          obtain ⟨hw00, hw11, he00, he10, he01, he11⟩ := hselfNoWaits hner₀ hner₁
          have hnotW₀₁ := mergeAbsGen_not_waitsOn hmerge_g
          have hmemA₀ := List.mem_of_find?_eq_some hA₀
          have hmemA₁ := List.mem_of_find?_eq_some hA₁
          let keptIds_l := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
          have hmem_kept : ∀ x, x ≠ A₀.absId → x ≠ A₁.absId → x ≠ A.absId →
              (keptIds.contains x = keptIds_l.contains x) := by
            intro x hx0 hx1 hxA
            apply Bool.eq_iff_iff.mpr
            simp only [keptIds, keptIds_l, GState.removeAbs, List.contains_iff_mem,
              List.mem_append, List.mem_singleton, List.mem_map, List.mem_filter, bne_iff_ne]
            constructor
            · rintro (⟨B, ⟨⟨⟨hB, _⟩, _⟩, hBer⟩, rfl⟩ | hEq)
              · exact ⟨B, ⟨hB, hBer⟩, rfl⟩
              · exact absurd hEq hxA
            · rintro ⟨B, ⟨hB, hBer⟩, rfl⟩
              exact Or.inl ⟨B, ⟨⟨⟨hB, hx0⟩, hx1⟩, hBer⟩, rfl⟩
          have hsub₀_k : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A₀ = some A₀_c := by
            rw [substGRegionAbsWith?_keptIds_congr _ _ _ _ keptIds keptIds_l A₀
              (fun w hw => hmem_kept w (fun h => hw00 (h ▸ hw)) (fun h => hnotW₀₁.1 (h ▸ hw))
                (fun h => (hnoWaiterChildA A₀ hmemA₀).1 (h ▸ hw)))
              (fun e he => hmem_kept e (fun h => he00 (h ▸ he)) (fun h => he10 (h ▸ he))
                (fun h => (hnoWaiterChildA A₀ hmemA₀).2 (h ▸ he)))]
            exact hsub₀_l.symm
          have hsub₁_k : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A₁ = some A₁_c := by
            rw [substGRegionAbsWith?_keptIds_congr _ _ _ _ keptIds keptIds_l A₁
              (fun w hw => hmem_kept w (fun h => hnotW₀₁.2 (h ▸ hw)) (fun h => hw11 (h ▸ hw))
                (fun h => (hnoWaiterChildA A₁ hmemA₁).1 (h ▸ hw)))
              (fun e he => hmem_kept e (fun h => he01 (h ▸ he)) (fun h => he11 (h ▸ he))
                (fun h => (hnoWaiterChildA A₁ hmemA₁).2 (h ▸ he)))]
            exact hsub₁_l.symm
          have hmerge_c := hmerge_cb keptIds hmerge_g hsub₀_k hsub₁_k hsubA hregDisj hnoRawPtr hnoImpStatic
          have hnerA := mergeAbsGen_not_erased_of_not_erased hmerge_g hner₀
          have hstate_eq := substGStateWith_mergeAbsWaits_eq expandRefMut loanOf tps θ hA₀ hA₁ hne rfl
            hner₀ hner₁ hnerA hndW hnoBoth hnoEdgeOut hnoWaiterChildA hsubA
          rw [hstate_eq, ← hid₀, ← hid₁, ← hidA]
          have huniq₀_c := substGStateWith_uniqueAbsAt_local expandRefMut loanOf tps θ huniq₀
          have huniq₁_c := substGStateWith_uniqueAbsAt_local expandRefMut loanOf tps θ huniq₁
          have hfresh_c := substGStateWith_freshAbsId_rem expandRefMut loanOf tps θ hfreshAbs
          have hnoBoth_c : ∀ C ∈ Ω_c.abs, C.absId ≠ A₀_c.absId → C.absId ≠ A₁_c.absId →
              ¬ (A₀_c.absId ∈ C.waitsOn ∧ A₁_c.absId ∈ C.waitsOn) := by
            intro C hC hne0 hne1 ⟨hm0, hm1⟩
            dsimp only [Ω_c, substGStateWith] at hC
            rw [List.mem_filterMap] at hC; obtain ⟨Cg, hCg, hsubC⟩ := hC
            have hCid := substGRegionAbsWith?_absId _ _ _ _ _ hsubC
            unfold substGRegionAbsWith? at hsubC; split at hsubC
            · cases hsubC
            · cases hsubC
              exact hnoBoth Cg hCg (hid₀ ▸ hCid ▸ hne0) (hid₁ ▸ hCid ▸ hne1)
                ⟨hid₀ ▸ (List.mem_filter.mp hm0).1, hid₁ ▸ (List.mem_filter.mp hm1).1⟩
          have hdisjWaits_c : ∀ w, w ∈ A₀_c.waitsOn → w ∉ A₁_c.waitsOn := by
            intro w hw0 hw1
            have hs0 := hsub₀_l.symm; unfold substGRegionAbsWith? at hs0
            have hs1 := hsub₁_l.symm; unfold substGRegionAbsWith? at hs1
            simp only [hner₀, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs0
            simp only [hner₁, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs1
            rw [← hs0] at hw0; rw [← hs1] at hw1
            exact hdisjWaits w (List.mem_filter.mp hw0).1 (List.mem_filter.mp hw1).1
          exact .mergeAbsWaits (hid₀ ▸ hfind₀) (hid₁ ▸ hfind₁) (hid₀ ▸ hid₁ ▸ hne) hmerge_c
            (hid₀ ▸ huniq₀_c) (hid₁ ▸ huniq₁_c) (hid₀ ▸ hid₁ ▸ hidA ▸ hfresh_c)
            (fun ℓ h1 h2 => by simpa [Ω_c, hid₀, hid₁] using hnoDupShr_c ℓ h1 h2)
            (fun ℓ h0 h2 =>
              let hdm := hnoDupMut_c ℓ h0 h2
              ⟨by simpa [Ω_c, hid₀, hid₁] using hdm.1, hdm.2⟩)
            hnoUncancMut_c hnoUncancProj_c hdisjProjBorrows_c huniqProjCancel_c
            hnoBoth_c hdisjWaits_c hdisjPendLoans_c hdisjPendBorrows_c
            ⟨by simpa [Ω_c, hid₀, hid₁] using hnoReach₀₁_c, by simpa [Ω_c, hid₀, hid₁] using hnoReach₁₀_c⟩
            hnoCancelBorrow_c hnoCancelLoan_c

theorem stateRelGen_mergeParentChildWaits_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A₀ A₁ A' : GRegionAbs}
    (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hchild : A₁.absId ∈ A₀.waitsOn) (huniqW : A₀.waitsOn.Nodup)
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = false)
    (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = false)
    (hmerge_g : MergeAbsGen { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A'.absId)
    (hnoOtherWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → A₁.absId ∉ C.waitsOn)
    (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ≠ A₁.absId → w ∉ A₁.waitsOn)
    (hselfNoWaits : A₀.isErased tps θ = false → A₁.isErased tps θ = false →
      A₀.absId ∉ A₀.waitsOn ∧ A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₁.waitsOn ∧
      A₀.absId ∉ A₁.edgeOutIds ∧ A₁.absId ∉ A₁.edgeOutIds)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hvalid : MergeConcreteValid expandRefMut loanOf tps θ Ω_l A₀ A₁ A' false true)
    (hmerge_cb : ∀ (keptIds : List LLBCSharp.AbsId) {B₀ B₁ B : GRegionAbs} {B₀' B₁' B' : LLBCSharp.RegionAbs},
      MergeAbsGen B₀ B₁ B →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B₀ = some B₀' →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B₁ = some B₁' →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B = some B' →
      (∀ r₁ ∈ B₀.regions ++ B₁.regions, ∀ r₂ ∈ B₀.regions ++ B₁.regions,
        r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂) →
      (∀ σ τ R, GAbsProj.projLoans σ τ R ∈ B₀.projs → τ.noRawPtrRegionsOf tps = true) →
      (tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) →
      LLBCSharp.MergeAbs B₀' B₁' B')
    (k_r : ContITree E R) :
    let Ω_c := substGStateWith expandRefMut loanOf tps θ Ω_l
    let k_l :=
      if A₀.isErased tps θ && A₁.isErased tps θ then k_r
      else
        let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
          (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A'.absId]
        match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId,
              substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A' with
        | some A₀_c, some A₁_c, some A_c =>
          LLBCSharp.synthesizeMergeParentChildITree Ω_c A₀_c A₁_c { A_c with edgeOutTys := A₀_c.edgeOutTys } k_r
        | _, _, _ => k_r
    LLBCSharp.StateRelITree Ω_c
      (substGStateWith expandRefMut loanOf tps θ
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
          A'.absId A₁.absId).pushAbs { A' with edgeOutIds := A₀.edgeOutIds }))
      k_r k_l := by
  intro Ω_c k_l
  rcases hvalid with ⟨hndW_imp, ⟨he₀, he₁⟩ | ⟨hner₀, hner₁, hnoEdgeOut, hnoWaiterChildA, hregDisj, hnoRawPtr, hpcEdge, hrest⟩⟩
  · have hkl : k_l = k_r := by simp [k_l, he₀, he₁]
    rw [hkl]
    have hndW := hndW_imp (Or.inr rfl)
    have heA' := mergeAbsGen_erased_of_both_erased hmerge_g (show ({ A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } : GRegionAbs).isErased tps θ = true from he₀) he₁
    have hePush : ({ A' with edgeOutIds := A₀.edgeOutIds } : GRegionAbs).isErased tps θ = true := heA'
    rw [substGStateWith_mergeAbsWaits_erased_eq expandRefMut loanOf tps θ
      (A_push := { A' with edgeOutIds := A₀.edgeOutIds }) hA₀ hA₁ huniq₀ huniq₁ hfreshAbs hndW he₀ he₁ hePush]
    exact .refl Ω_c k_r
  · have hndW := hndW_imp (Or.inr rfl)
    obtain ⟨he00, he10, heA0⟩ := hpcEdge rfl
    have hkl_f : (A₀.isErased tps θ && A₁.isErased tps θ) = false := by simp [hner₀, hner₁]
    dsimp only [Ω_c] at hrest
    let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
      (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A'.absId]
    change match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId,
        substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A' with
      | some A₀_c, some A₁_c, some A_c => _ | _, _, _ => False at hrest
    cases hfind₀ : Ω_c.findAbs? A₀.absId with
    | none => rw [hfind₀] at hrest; cases hrest
    | some A₀_c =>
      cases hfind₁ : Ω_c.findAbs? A₁.absId with
      | none => rw [hfind₀, hfind₁] at hrest; cases hrest
      | some A₁_c =>
        cases hsubA : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A' with
        | none => rw [hfind₀, hfind₁, hsubA] at hrest; cases hrest
        | some A_c =>
          rw [hfind₀, hfind₁, hsubA] at hrest
          simp only [Bool.false_eq_true, ↓reduceIte] at hrest
          obtain ⟨hnoDupShr_c, hnoDupMut_c, hnoUncancMut_c, hnoUncancProj_c, hdisjProjBorrows_c,
            huniqProjCancel_c, hnoCancelBorrow_c, hnoCancelLoan_c, _, hpcReach, _⟩ := hrest
          have hnoReach₁₀_c := hpcReach trivial
          have hkl_eq : k_l = LLBCSharp.synthesizeMergeParentChildITree Ω_c A₀_c A₁_c
              { A_c with edgeOutTys := A₀_c.edgeOutTys } k_r := by
            dsimp only [k_l]
            rw [hkl_f]; simp only [Bool.false_eq_true, ↓reduceIte, hfind₀, hfind₁]
            have hsubA' : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A' = some A_c := hsubA
            dsimp only [keptIds] at hsubA'
            rw [hsubA']
          rw [hkl_eq]
          have hsub₀_l := substGStateWith_findAbs?_of_not_erased_local expandRefMut loanOf tps θ hA₀ hner₀
          have hsub₁_l := substGStateWith_findAbs?_of_not_erased_local expandRefMut loanOf tps θ hA₁ hner₁
          change Ω_c.findAbs? A₀.absId = _ at hsub₀_l
          change Ω_c.findAbs? A₁.absId = _ at hsub₁_l
          rw [hfind₀] at hsub₀_l; rw [hfind₁] at hsub₁_l
          have hid₀ : A₀_c.absId = A₀.absId := substGRegionAbsWith?_absId _ _ _ _ _ hsub₀_l.symm
          have hid₁ : A₁_c.absId = A₁.absId := substGRegionAbsWith?_absId _ _ _ _ _ hsub₁_l.symm
          have hidA : A_c.absId = A'.absId := substGRegionAbsWith?_absId _ _ _ _ _ hsubA
          obtain ⟨hw00, hw01, hw11, he01, he11⟩ := hselfNoWaits hner₀ hner₁
          have hmemA₀ := List.mem_of_find?_eq_some hA₀
          have hmemA₁ := List.mem_of_find?_eq_some hA₁
          let keptIds_l := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
          have hmem_kept : ∀ x, x ≠ A₀.absId → x ≠ A₁.absId → x ≠ A'.absId →
              (keptIds.contains x = keptIds_l.contains x) := by
            intro x hx0 hx1 hxA
            apply Bool.eq_iff_iff.mpr
            simp only [keptIds, keptIds_l, GState.removeAbs, List.contains_iff_mem,
              List.mem_append, List.mem_singleton, List.mem_map, List.mem_filter, bne_iff_ne]
            constructor
            · rintro (⟨B, ⟨⟨⟨hB, _⟩, _⟩, hBer⟩, rfl⟩ | hEq)
              · exact ⟨B, ⟨hB, hBer⟩, rfl⟩
              · exact absurd hEq hxA
            · rintro ⟨B, ⟨hB, hBer⟩, rfl⟩
              exact Or.inl ⟨B, ⟨⟨⟨hB, hx0⟩, hx1⟩, hBer⟩, rfl⟩
          have hnot_erased1_erase : A₁.absId ∉ A₀.waitsOn.erase A₁.absId :=
            mem_erase_of_nodup_false huniqW
          let A₀_er : GRegionAbs := { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId }
          let A₀_c_er : LLBCSharp.RegionAbs := { A₀_c with waitsOn := A₀_c.waitsOn.erase A₁_c.absId }
          have hsub₀_er_k : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A₀_er = some A₀_c_er := by
            rw [substGRegionAbsWith?_keptIds_congr _ _ _ _ keptIds keptIds_l A₀_er
              (fun w hw =>
                have hw' : w ∈ A₀.waitsOn.erase A₁.absId := hw
                hmem_kept w
                  (fun h => hw00 (h ▸ List.mem_of_mem_erase hw'))
                  (fun h => hnot_erased1_erase (h ▸ hw'))
                  (fun h => (hnoWaiterChildA A₀ hmemA₀).1 (h ▸ List.mem_of_mem_erase hw')))
              (fun e he => hmem_kept e
                (fun h => he00 (h ▸ he)) (fun h => he10 (h ▸ he)) (fun h => heA0 (h ▸ he)))]
            have hs0 := hsub₀_l.symm
            unfold substGRegionAbsWith? at hs0 ⊢
            have her_eq : A₀_er.isErased tps θ = A₀.isErased tps θ := rfl
            rw [her_eq, hner₀]
            simp only [hner₀, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs0 ⊢
            dsimp only [A₀_er, A₀_c_er]
            rw [← hs0, hid₁]
            congr 1
            have hkp1 : keptIds_l.contains A₁.absId = true := List.contains_iff_mem.mpr
              (List.mem_map.mpr ⟨A₁, List.mem_filter.mpr ⟨hmemA₁, by simp [hner₁]⟩, rfl⟩)
            exact (list_erase_filter_comm keptIds_l.contains A₁.absId hkp1 A₀.waitsOn).symm
          have hsub₁_k : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A₁ = some A₁_c := by
            rw [substGRegionAbsWith?_keptIds_congr _ _ _ _ keptIds keptIds_l A₁
              (fun w hw => hmem_kept w (fun h => hw01 (h ▸ hw)) (fun h => hw11 (h ▸ hw))
                (fun h => (hnoWaiterChildA A₁ hmemA₁).1 (h ▸ hw)))
              (fun e he => hmem_kept e (fun h => he01 (h ▸ he)) (fun h => he11 (h ▸ he))
                (fun h => (hnoWaiterChildA A₁ hmemA₁).2 (h ▸ he)))]
            exact hsub₁_l.symm
          have hmerge_c := hmerge_cb keptIds hmerge_g hsub₀_er_k hsub₁_k hsubA hregDisj hnoRawPtr hnoImpStatic
          have hnerA' := mergeAbsGen_not_erased_of_not_erased hmerge_g (show A₀_er.isErased tps θ = false from hner₀)
          let A_push : GRegionAbs := { A' with edgeOutIds := A₀.edgeOutIds }
          let A_push_c : LLBCSharp.RegionAbs := { A_c with edgeOutTys := A₀_c.edgeOutTys }
          have hsubPush : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A_push = some A_push_c := by
            have hs0 := hsub₀_l.symm; have hsA := hsubA
            unfold substGRegionAbsWith? at hs0 hsA ⊢
            have her_eq : A_push.isErased tps θ = A'.isErased tps θ := rfl
            rw [her_eq, hnerA']
            simp only [hner₀, hnerA', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs0 hsA ⊢
            dsimp only [A_push, A_push_c]
            rw [← hsA, ← hs0]
            congr 1
            congr 1
            exact list_filter_congr A₀.edgeOutIds keptIds.contains keptIds_l.contains
              (fun e he => hmem_kept e (fun h => he00 (h ▸ he)) (fun h => he10 (h ▸ he)) (fun h => heA0 (h ▸ he)))
          have hnoBoth_pc : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
              ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn) := fun C hC h0 h1 ⟨_, hm1⟩ =>
            hnoOtherWaiter C hC h0 h1 hm1
          have hstate_eq := substGStateWith_mergeAbsWaits_eq expandRefMut loanOf tps θ
            (A_out := A') (A_push := A_push) hA₀ hA₁ hne rfl
            hner₀ hner₁ hnerA' hndW hnoBoth_pc hnoEdgeOut hnoWaiterChildA hsubPush
          rw [hstate_eq, ← hid₀, ← hid₁, ← hidA]
          have huniq₀_c := substGStateWith_uniqueAbsAt_local expandRefMut loanOf tps θ huniq₀
          have huniq₁_c := substGStateWith_uniqueAbsAt_local expandRefMut loanOf tps θ huniq₁
          have hfresh_c := substGStateWith_freshAbsId_rem expandRefMut loanOf tps θ hfreshAbs
          have hchild_c : A₁_c.absId ∈ A₀_c.waitsOn := by
            have hs0 := hsub₀_l.symm; unfold substGRegionAbsWith? at hs0
            simp only [hner₀, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs0
            rw [← hs0, hid₁]
            refine List.mem_filter.mpr ⟨hchild, List.contains_iff_mem.mpr ?_⟩
            refine List.mem_map.mpr ⟨A₁, List.mem_filter.mpr ⟨hmemA₁, by simp [hner₁]⟩, rfl⟩
          have huniqW_c : A₀_c.waitsOn.Nodup := by
            have hs0 := hsub₀_l.symm; unfold substGRegionAbsWith? at hs0
            simp only [hner₀, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs0
            rw [← hs0]; exact huniqW.filter _
          have hnoPending₀_c : ∀ p ∈ A₀_c.projs, p.isPending = false :=
            substGRegionAbsWith?_projs_isPending_false hsub₀_l.symm hnoPending₀
          have hnoPending₁_c : ∀ p ∈ A₁_c.projs, p.isPending = false :=
            substGRegionAbsWith?_projs_isPending_false hsub₁_l.symm hnoPending₁
          have hnoOtherWaiter_c : ∀ C ∈ Ω_c.abs, C.absId ≠ A₀_c.absId → C.absId ≠ A₁_c.absId →
              A₁_c.absId ∉ C.waitsOn := by
            intro C hC hne0 hne1 hm
            dsimp only [Ω_c, substGStateWith] at hC
            rw [List.mem_filterMap] at hC; obtain ⟨Cg, hCg, hsubC⟩ := hC
            have hCid := substGRegionAbsWith?_absId _ _ _ _ _ hsubC
            unfold substGRegionAbsWith? at hsubC; split at hsubC
            · cases hsubC
            · cases hsubC
              exact hnoOtherWaiter Cg hCg (hid₀ ▸ hCid ▸ hne0) (hid₁ ▸ hCid ▸ hne1)
                (hid₁ ▸ (List.mem_filter.mp hm).1)
          have hdisjWaits_c : ∀ w, w ∈ A₀_c.waitsOn → w ≠ A₁_c.absId → w ∉ A₁_c.waitsOn := by
            intro w hw0 hne1 hw1
            have hs0 := hsub₀_l.symm; unfold substGRegionAbsWith? at hs0
            have hs1 := hsub₁_l.symm; unfold substGRegionAbsWith? at hs1
            simp only [hner₀, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs0
            simp only [hner₁, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs1
            rw [← hs0] at hw0; rw [← hs1] at hw1
            exact hdisjWaits w (List.mem_filter.mp hw0).1 (hid₁ ▸ hne1) (List.mem_filter.mp hw1).1
          exact .mergeParentChildWaits (hid₀ ▸ hfind₀) (hid₁ ▸ hfind₁) (hid₀ ▸ hid₁ ▸ hne)
            hchild_c huniqW_c hnoPending₀_c hnoPending₁_c (by simpa [A₀_c_er, hid₁] using hmerge_c)
            (hid₀ ▸ huniq₀_c) (hid₁ ▸ huniq₁_c) (hid₀ ▸ hid₁ ▸ hidA ▸ hfresh_c)
            (fun ℓ h1 h2 => by simpa [Ω_c, hid₀, hid₁] using hnoDupShr_c ℓ h1 h2)
            (fun ℓ h0 h2 =>
              let hdm := hnoDupMut_c ℓ h0 h2
              ⟨by simpa [Ω_c, hid₀, hid₁] using hdm.1, hdm.2⟩)
            hnoUncancMut_c hnoUncancProj_c hdisjProjBorrows_c huniqProjCancel_c
            hnoOtherWaiter_c hdisjWaits_c (by simpa [Ω_c, hid₀, hid₁] using hnoReach₁₀_c)
            hnoCancelBorrow_c hnoCancelLoan_c

/-! ## Section 2: Computable Continuation Synthesis, `StateRelGen.validForConcrete`, & Full `StateRelGen` Lowering -/

private theorem updateHole?_insideAbs_false_abs {Ω Ω' : GState} {h : GHole} {w : GVal}
    (hupd : Ω.updateHole? h w = some Ω') (hna : h.insideAbs = false) :
    Ω'.abs = Ω.abs := by
  cases h with
  | inVar id vh =>
    dsimp only [GState.updateHole?] at hupd
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
    rcases hupd with ⟨_, _, _, _, rfl⟩
    rfl
  | inAbs _ _ _ => simp [GHole.insideAbs] at hna
  | _ => cases hupd

private theorem mergeAbsGen_not_erased_of_not_erased_right {tps : List TyParamDecl} {θ : TySubst}
    {A₀ A₁ A : GRegionAbs} (hm : MergeAbsGen A₀ A₁ A)
    (hne₁ : A₁.isErased tps θ = false) :
    A.isErased tps θ = false := by
  obtain ⟨hi, his, hr, _⟩ := mergeAbsGen_invariants hm
  cases hi1 : A₁.isImplicit
  · simp [GRegionAbs.isErased, hi, his, hi1]
  · have hne_reg : ¬ (A₁.regions.flatMap (mapRegion tps θ) = []) := by
      intro h; simp [GRegionAbs.isErased, hi1, h] at hne₁
    cases heA : A.isErased tps θ
    · rfl
    · exfalso
      simp only [GRegionAbs.isErased, hi, his, hi1, Bool.true_and, List.isEmpty_iff,
        List.flatMap_eq_nil_iff] at heA
      exact hne_reg (List.flatMap_eq_nil_iff.mpr fun r hr1 => heA r ((hr r).mpr (Or.inr hr1)))

private theorem mergeAbsGen_erasedEmptyVals_push {tps : List TyParamDecl} {θ : TySubst}
    {A₀ A₁ A : GRegionAbs} (hm : MergeAbsGen A₀ A₁ A)
    (he₀ : A₀.isErased tps θ = true → A₀.vals = [] ∧ ∀ p ∈ A₀.projs, substGAbsProj? tps θ p = none)
    (he₁ : A₁.isErased tps θ = true → A₁.vals = [] ∧ ∀ p ∈ A₁.projs, substGAbsProj? tps θ p = none)
    (hAe : A.isErased tps θ = true) :
    A.vals = [] ∧ ∀ p ∈ A.projs, substGAbsProj? tps θ p = none := by
  have he0t : A₀.isErased tps θ = true := by
    cases h0 : A₀.isErased tps θ
    · exact absurd (mergeAbsGen_not_erased_of_not_erased hm h0) (by simp [hAe])
    · rfl
  have he1t : A₁.isErased tps θ = true := by
    cases h1 : A₁.isErased tps θ
    · exact absurd (mergeAbsGen_not_erased_of_not_erased_right hm h1) (by simp [hAe])
    · rfl
  obtain ⟨hv₀, hp₀⟩ := he₀ he0t
  obtain ⟨hv₁, hp₁⟩ := he₁ he1t
  obtain ⟨_, _, _, hv, hp, _, _⟩ := mergeAbsGen_invariants hm
  refine ⟨?_, fun p hpm => ?_⟩
  · cases hvs : A.vals with
    | nil => rfl
    | cons v vs =>
      rcases hv v (hvs ▸ List.mem_cons_self) with h0 | h1
      · rw [hv₀] at h0; cases h0
      · rw [hv₁] at h1; cases h1
  · rcases hp p hpm with h0 | h1
    · exact hp₀ p h0
    · exact hp₁ p h1

private theorem erasedAbsEmptyVals_removeAbs_local {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} (aid : LLBCSharp.AbsId) (her : ErasedAbsEmptyVals tps θ Ω) :
    ErasedAbsEmptyVals tps θ (Ω.removeAbs aid) := fun B hB hBer =>
  her B (List.mem_filter.mp hB).1 hBer

/-- Computable continuation synthesis (`: ContITree E R`, zero `Classical.choose`) lowering every
    constructor of `StateRelGen` to the exact `ContITree E R` expected by `LLBCSharp.StateRelITree`. -/
def synthStateRelGenITree {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) :
    {Ω_l Ω_r : GState} → StateRelGen tps Ω_l Ω_r → ContITree E R → ContITree E R
  | _, _, .refl _, k_r => k_r
  | _, _, .trans h₀₁ h₁₂, k_r =>
    synthStateRelGenITree expandRefMut loanOf tps θ h₀₁
      (synthStateRelGenITree expandRefMut loanOf tps θ h₁₂ k_r)
  | Ω_l, _, .toSymbolic (h := h) (v := v) (σ := σ) .., k_r =>
    fun ρ => ITree.bind
      (holeOrFallbackReaderITree (substGStateWith expandRefMut loanOf tps θ Ω_l)
        (substGHole h) (substGValWith expandRefMut loanOf θ v) ρ)
      (fun dv => k_r (ρ.setVar (.sym σ) dv))
  | Ω_l, _, .moveValue (h := h) (v := v) (u := u) .., k_r =>
    fun ρ => ITree.bind
      (holeOrFallbackReaderITree (substGStateWith expandRefMut loanOf tps θ Ω_l)
        (substGHole h) (substGValWith expandRefMut loanOf θ v) ρ)
      (fun dv => k_r (ρ.setVar (.anon u) dv))
  | Ω_l, _, .toAbs (u := u) (htoAbs := htoAbs) .., k_r =>
    let keptIds := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal := fun ρ =>
      match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.ub
    synthToAbsGenITree expandRefMut loanOf tps θ keptIds m_u htoAbs k_r
  | _, _, .toAbsSymB (u := u) (σ := σ) (τ := τ) (absId := absId) .., k_r =>
    let m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal := fun ρ =>
      match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.ub
    if (substGTySym θ τ).hasBorrows = false then k_r
    else if expandRefMut then
      match substGTySym θ τ with
      | .refMut _ τ_in =>
        if τ_in.hasBorrows = false then LLBCSharp.synthesizeToAbsMutBorrowITree m_u (.sym σ τ_in) [] absId k_r
        else LLBCSharp.synthesizeToAbsSymBITree m_u (substGTySym θ τ) absId k_r
      | _ => LLBCSharp.synthesizeToAbsSymBITree m_u (substGTySym θ τ) absId k_r
    else LLBCSharp.synthesizeToAbsSymBITree m_u (substGTySym θ τ) absId k_r
  | Ω_l, _, .substSymBAt h σ_new σ_old τ .., k_r =>
    let Ω_c := substGStateWith expandRefMut loanOf tps θ Ω_l
    if (substGTySym θ τ).hasBorrows = false then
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
  | _, _, .substLoan .., k_r => k_r
  | Ω_l, _, .reborrowMutBorrow (h := h) (ℓ₀ := ℓ₀) (v := v) (u := u) .., k_r =>
    fun ρ => ITree.bind
      (holeOrFallbackReaderITree (substGStateWith expandRefMut loanOf tps θ Ω_l)
        (substGHole h) (.borrowMut ℓ₀ (substGValWith expandRefMut loanOf θ v)) ρ)
      (fun dv => k_r (ρ.setVar (.anon u) dv))
  | Ω_l, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (A := A) .., k_r =>
    if A₀.isErased tps θ && A₁.isErased tps θ then k_r
    else
      let Ω_c := substGStateWith expandRefMut loanOf tps θ Ω_l
      let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]
      match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId,
            substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A with
      | some A₀_c, some A₁_c, some A_c => LLBCSharp.synthesizeMergeAbsITree A₀_c A₁_c A_c k_r
      | _, _, _ => k_r
  | Ω_l, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) (A := A) .., k_r =>
    if A₀.isErased tps θ && A₁.isErased tps θ then k_r
    else
      let Ω_c := substGStateWith expandRefMut loanOf tps θ Ω_l
      let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]
      match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId,
            substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A with
      | some A₀_c, some A₁_c, some A_c => LLBCSharp.synthesizeMergeAbsWaitsITree Ω_c A₀_c A₁_c A_c k_r
      | _, _, _ => k_r
  | Ω_l, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A') .., k_r =>
    if A₀.isErased tps θ && A₁.isErased tps θ then k_r
    else
      let Ω_c := substGStateWith expandRefMut loanOf tps θ Ω_l
      let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A'.absId]
      match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId,
            substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A' with
      | some A₀_c, some A₁_c, some A_c =>
        LLBCSharp.synthesizeMergeParentChildITree Ω_c A₀_c A₁_c { A_c with edgeOutTys := A₀_c.edgeOutTys } k_r
      | _, _, _ => k_r
  | Ω_l, _, .absPerm (A := A) (vals' := vals') .., k_r =>
    match (substGStateWith expandRefMut loanOf tps θ Ω_l).findAbs? A.absId with
    | some A_c =>
      LLBCSharp.synthesizeAbsPermITree A_c
        (vals'.map (substGValWith expandRefMut loanOf θ) ++ A_c.vals.drop A.vals.length) k_r
    | none => k_r
  | Ω_l, _, .absPermProjs (A := A) (projs' := projs') .., k_r =>
    match (substGStateWith expandRefMut loanOf tps θ Ω_l).findAbs? A.absId with
    | some A_c =>
      if expandRefMut then
        let vals_c' := A_c.vals.take A.vals.length ++ absPermProjsExpandVals loanOf tps θ projs'
        LLBCSharp.synthesizeAbsPermITree A_c vals_c'
          (LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := vals_c' }
            (absPermProjsExpandProjs tps θ projs') k_r)
      else
        LLBCSharp.synthesizeAbsPermProjsITree A_c (projs'.filterMap (substGAbsProj? tps θ)) k_r
    | none => k_r
  | _, _, .absClearValue .., k_r => k_r
  | _, _, .absTaintNoPureShr .., k_r => k_r
  | _, _, .dropStaticMut .., k_r => k_r
  | _, _, .dropStaticLoanMut .., k_r => k_r
  | _, _, .dropStaticShr .., k_r => k_r
  | _, _, .dropStaticLoanShr .., k_r => k_r
  | _, _, .clearStaticAbs .., k_r => k_r
  | _, _, .introEmptyAbs (absId := absId) .., k_r =>
    fun ρ => k_r (ρ.setBack absId (fun _ => .ret []))

private def gholeRootIdent : GHole → LLBCSharp.Ident
  | .inVar id _ => id
  | _ => .unnamed 0

private theorem gholeRootIdent_eq (h : GHole) :
    gholeRootIdent h = match h with | .inVar id _ => id | _ => .unnamed 0 := by
  cases h <;> rfl

/-- Plain-`Prop` residual concrete validity conditions for lowering `StateRelGen` to `StateRelITree`. -/
def StateRelGen.validForConcrete (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    {Ω_l Ω_r : GState} → StateRelGen tps Ω_l Ω_r → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ =>
    h₀₁.validForConcrete expandRefMut loanOf tps fnRegs θ ∧
    h₁₂.validForConcrete expandRefMut loanOf tps fnRegs θ
  | _, _, .toSymbolic .. => True
  | _, _, .moveValue .. => True
  | Ω_l, _, .toAbs (As := As) .. =>
    let keptIds := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    (∀ A ∈ As, ∀ B ∈ Ω_l.abs, A.absId ∉ B.waitsOn ∧ A.absId ∉ B.edgeOutIds) ∧
    (∀ A ∈ As, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
      ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs) ∧
    (∀ A ∈ As, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
      (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ)) ∧
    (∀ Ac ∈ As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds),
      Ac.vals.all LLBCSharp.Val.noNestedMutSlots = true)
  | Ω_l, _, .toAbsSymB (τ := τ) (absId := absId) (regions := regions) .. =>
    (∀ B ∈ Ω_l.abs, absId ∉ B.waitsOn ∧ absId ∉ B.edgeOutIds) ∧
    ((substGTySym θ τ).hasBorrows = true →
      (substGTySym θ τ).distinctRegions = regions.flatMap (mapRegion tps θ))
  | Ω_l, _, .substSymBAt h σ_new σ_old τ .. =>
    expandRefMut = true → ∀ ρ_r τ_in, substGTySym θ τ = .refMut ρ_r τ_in →
      τ_in.hasBorrows = false →
      (∀ σ, σ ≠ σ_old → loanOf σ ≠ loanOf σ_old) ∧
      (substGStateWith true loanOf tps θ Ω_l).FreshLoan (loanOf σ_new) ∧
      (substGStateWith true loanOf tps θ Ω_l).ValidSubstLoan (loanOf σ_old) ∧
      (∀ A ∈ Ω_l.abs, ∀ v ∈ A.vals, v.containsLoan (loanOf σ_old) = false) ∧
      (∀ A ∈ Ω_l.abs, ∀ p ∈ A.projs, p.containsLoan (loanOf σ_old) = false) ∧
      (∀ id' w, id' ≠ gholeRootIdent h →
        Ω_l.lookupIdent? id' = some w → w.containsLoan (loanOf σ_old) = false) ∧
      (∃ Ω_b, Ω_l.updateHole? h (.bot τ) = some Ω_b ∧
        ∀ v_b, (match h with | .inVar id _ => Ω_b.lookupIdent? id = some v_b | _ => False) →
          v_b.containsLoan (loanOf σ_old) = false)
  | Ω_l, _, .substLoan ℓ_new ℓ_old .. =>
    (expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ_old) ∧
    (expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ_new) ∧
    (substGStateWith expandRefMut loanOf tps θ Ω_l).ValidSubstLoan ℓ_old
  | _, _, .reborrowMutBorrow (ℓ₁ := ℓ₁) .. =>
    expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ₁
  | Ω_l, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (A := A) .. =>
    MergeConcreteValid expandRefMut loanOf tps θ Ω_l A₀ A₁ A false false
  | Ω_l, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) (A := A) .. =>
    MergeConcreteValid expandRefMut loanOf tps θ Ω_l A₀ A₁ A true false ∧
    (A₀.isErased tps θ = false → A₁.isErased tps θ = false →
      A₀.absId ∉ A₀.waitsOn ∧ A₁.absId ∉ A₁.waitsOn ∧
      A₀.absId ∉ A₀.edgeOutIds ∧ A₁.absId ∉ A₀.edgeOutIds ∧
      A₀.absId ∉ A₁.edgeOutIds ∧ A₁.absId ∉ A₁.edgeOutIds)
  | Ω_l, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A') .. =>
    MergeConcreteValid expandRefMut loanOf tps θ Ω_l A₀ A₁ A' false true ∧
    (A₀.isErased tps θ = false → A₁.isErased tps θ = false →
      A₀.absId ∉ A₀.waitsOn ∧ A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₁.waitsOn ∧
      A₀.absId ∉ A₁.edgeOutIds ∧ A₁.absId ∉ A₁.edgeOutIds)
  | _, _, .absPerm .. => True
  | Ω_l, _, .absPermProjs (A := A) .. =>
    ∀ A_c, (substGStateWith expandRefMut loanOf tps θ Ω_l).findAbs? A.absId = some A_c →
      A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup
  | _, _, .absClearValue .. => True
  | _, _, .absTaintNoPureShr .. => True
  | _, _, .dropStaticMut .. => True
  | _, _, .dropStaticLoanMut (ℓ := ℓ) .. =>
    expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ
  | _, _, .dropStaticShr .. => True
  | _, _, .dropStaticLoanShr (ℓ := ℓ) .. =>
    expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ
  | _, _, .clearStaticAbs .. => True
  | _, _, .introEmptyAbs .. => True

theorem stateRelGen_erasedAbsEmptyVals {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {Ω_l Ω_r : GState}, StateRelGen tps Ω_l Ω_r →
      ErasedAbsEmptyVals tps θ Ω_l → ErasedAbsEmptyVals tps θ Ω_r
  | _, _, .refl _, her => her
  | _, _, .trans h₀₁ h₁₂, her =>
    stateRelGen_erasedAbsEmptyVals h₁₂ (stateRelGen_erasedAbsEmptyVals h₀₁ her)
  | Ω_l, _, .toSymbolic (hnotInAbs := hna) (hupd := hupd) .., her => fun B hB hBer => by
    rw [updateHole?_insideAbs_false_abs hupd hna] at hB
    exact her B hB hBer
  | Ω_l, _, .moveValue (hnotInAbs := hna) (hupd := hupd) .., her => fun B hB hBer => by
    dsimp only [GState.setIdent] at hB
    rw [updateHole?_insideAbs_false_abs hupd hna] at hB
    exact her B hB hBer
  | Ω_l, _, .toAbs (u := u) (htoAbs := htoAbs) .., her =>
    erasedAbsEmptyVals_pushAbsList (her : ErasedAbsEmptyVals tps θ (Ω_l.eraseIdent (.unnamed u)))
      (toAbsGen_erasedAbsEmptyVals htoAbs)
  | Ω_l, _, .toAbsSymB (u := u) (σ := σ) (τ := τ) (absId := absId) (regions := regions) .., her => by
    refine erasedAbsEmptyVals_pushAbs (her : ErasedAbsEmptyVals tps θ (Ω_l.eraseIdent (.unnamed u))) ?_
    intro hAe
    refine ⟨rfl, fun p hp => ?_⟩
    rw [List.mem_map] at hp
    rcases hp with ⟨r, hr, rfl⟩
    have hflat_nil : regions.flatMap (mapRegion tps θ) = [] := by
      simpa [GRegionAbs.isErased] using hAe
    have hr_nil : mapRegion tps θ r = [] := List.flatMap_eq_nil_iff.mp hflat_nil r hr
    simp [substGAbsProj?, hr_nil]
  | _, _, .substSymBAt _ σ_new σ_old _ .., her => erasedAbsEmptyVals_substSymB σ_new σ_old her
  | _, _, .substLoan ℓ_new ℓ_old .., her => erasedAbsEmptyVals_substLoan ℓ_new ℓ_old her
  | Ω_l, _, .reborrowMutBorrow (hnotInAbs := hna) (hupd := hupd) .., her => fun B hB hBer => by
    dsimp only [GState.setIdent] at hB
    rw [updateHole?_insideAbs_false_abs hupd hna] at hB
    exact her B hB hBer
  | Ω_l, _, .mergeAbs (hA₀ := hA₀) (hA₁ := hA₁) (hmerge := hmerge) .., her =>
    erasedAbsEmptyVals_pushAbs
      (erasedAbsEmptyVals_removeAbs_local _ (erasedAbsEmptyVals_removeAbs_local _ her))
      (mergeAbsGen_erasedEmptyVals_push hmerge
        (her _ (List.mem_of_find?_eq_some hA₀))
        (her _ (List.mem_of_find?_eq_some hA₁)))
  | Ω_l, _, .mergeAbsWaits (hA₀ := hA₀) (hA₁ := hA₁) (hmerge := hmerge) .., her =>
    erasedAbsEmptyVals_pushAbs
      (erasedAbsEmptyVals_rewriteWaitsOnAll _ _
        (erasedAbsEmptyVals_rewriteWaitsOnAll _ _
          (erasedAbsEmptyVals_removeAbs_local _ (erasedAbsEmptyVals_removeAbs_local _ her))))
      (mergeAbsGen_erasedEmptyVals_push hmerge
        (her _ (List.mem_of_find?_eq_some hA₀))
        (her _ (List.mem_of_find?_eq_some hA₁)))
  | Ω_l, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A') (hA₀ := hA₀) (hA₁ := hA₁) (hmerge := hmerge) .., her => by
    refine erasedAbsEmptyVals_pushAbs
      (erasedAbsEmptyVals_rewriteWaitsOnAll _ _
        (erasedAbsEmptyVals_rewriteWaitsOnAll _ _
          (erasedAbsEmptyVals_removeAbs_local _ (erasedAbsEmptyVals_removeAbs_local _ her))))
      ?_
    intro hAe
    have h0 := her A₀ (List.mem_of_find?_eq_some hA₀)
    have h1 := her A₁ (List.mem_of_find?_eq_some hA₁)
    exact @mergeAbsGen_erasedEmptyVals_push tps θ
      { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A' hmerge
      (fun he => h0 he) h1 (by simpa [GRegionAbs.isErased] using hAe)
  | _, _, .absPerm (hA := hA) (hperm := hperm) (huniq := huniq) .., her =>
    erasedAbsEmptyVals_updateAbsVals_perm her hA huniq hperm
  | _, _, .absPermProjs (hA := hA) (hperm := hperm) (huniq := huniq) .., her =>
    erasedAbsEmptyVals_updateAbsProjs her hA huniq hperm
  | Ω_l, _, .absClearValue (A := A) (v := v) (pre := pre) (suf := suf)
      (hA := hA) (hvals := hvals) (huniq := huniq) .., her => fun B hB hBer => by
    simp only [GState.updateAbsVals, List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩
    by_cases hEq : (C.absId == A.absId) = true
    · simp only [hEq, ↓reduceIte] at hBer ⊢
      have hCA := mem_uniqueAbsAt_eq hA huniq hC (beq_iff_eq.mp hEq)
      subst hCA
      have hCer : C.isErased tps θ = true := by simpa [GRegionAbs.isErased] using hBer
      have hv_nil := (her C hC hCer).1
      rw [hvals] at hv_nil
      simp at hv_nil
    · have hf : (C.absId == A.absId) = false := Bool.eq_false_iff.mpr hEq
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
      exact her C hC hBer
  | _, _, .absTaintNoPureShr (A := A) .., her =>
    erasedAbsEmptyVals_updateAbsNoPureShr A.absId true her
  | _, _, .dropStaticMut (hnotInAbs := hna) (hupd := hupd) .., her => fun B hB hBer => by
    rw [updateHole?_insideAbs_false_abs hupd hna] at hB
    exact her B hB hBer
  | _, _, .dropStaticLoanMut (hA := hA) (hnotImp := hnotImp) (huniq := huniq) .., her =>
    erasedAbsEmptyVals_updateAbsVals tps θ her hA huniq
      (by simp [GRegionAbs.isErased, hnotImp]) _
  | _, _, .dropStaticShr (hnotInAbs := hna) (hupd := hupd) .., her => fun B hB hBer => by
    rw [updateHole?_insideAbs_false_abs hupd hna] at hB
    exact her B hB hBer
  | _, _, .dropStaticLoanShr (hA := hA) (hnotImp := hnotImp) (huniq := huniq) .., her =>
    erasedAbsEmptyVals_updateAbsVals tps θ her hA huniq
      (by simp [GRegionAbs.isErased, hnotImp]) _
  | _, _, .clearStaticAbs (A := A) .., her =>
    erasedAbsEmptyVals_removeAbs_local A.absId her
  | _, _, .introEmptyAbs .., her =>
    erasedAbsEmptyVals_pushAbs her (fun _ => ⟨rfl, fun _ h => by cases h⟩)

theorem stateRelGen_dropStaticMut_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    {Ω_l Ω_r : GState} {h_bor : GHole} {ℓ : LLBC.Loan} {v_plain : GVal}
    {A : GRegionAbs} {τ : GTy}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hlook : Ω_l.lookupHole? h_bor = some (.borrowMut ℓ v_plain))
    (hnotInBor : h_bor.insideBorrowedValue = false)
    (hnotInAbs : h_bor.insideAbs = false)
    (hplain : v_plain.isPlain tps = true)
    (hA : A ∈ Ω_l.abs)
    (hnotImp : A.isImplicit = false)
    (hregs : A.regions = [LLBCSharp.staticRegion])
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hloan : .loanMut ℓ τ ∈ A.vals)
    (hnoBor : τ.hasBorrowsOf tps = false)
    (hnr : τ.noRawPtrRegionsOf tps = true)
    (hupd : Ω_l.updateHole? h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω_r)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ Ω_r)
      k_r k_r := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω_l hnotInAbs
  have hlook_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
  dsimp only [substGValWith] at hlook_c
  have hupd_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq_b hupd
  have hbot : substGValWith expandRefMut loanOf θ (.bot (.refMut 0 v_plain.ty)) =
      .bot (.refMut 0 (substGValWith expandRefMut loanOf θ v_plain).ty) := by
    simp [substGValWith, substGValWith_ty_eq_of_isPlain expandRefMut loanOf θ hplain]
  rw [hbot] at hupd_c
  have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
  cases hsubA : substGRegionAbsWith? expandRefMut loanOf tps θ
      ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
  | none =>
    dsimp only [substGRegionAbsWith?] at hsubA; simp [hAner] at hsubA
  | some Ac =>
    have hAc_mem : Ac ∈ (substGStateWith expandRefMut loanOf tps θ Ω_l).abs :=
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
    exact .dropStaticMut hlook_c
      (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
      (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
      (substGValWith_isPlainVal_of_isPlain expandRefMut loanOf θ hplain)
      hAc_mem hAc_static hloan_c
      (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
      (substGTySym_noRawPtrRegions hval τ hnr)
      hupd_c

theorem stateRelGen_dropStaticLoanMut_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A : GRegionAbs} {ℓ : LLBC.Loan} {τ : GTy} {pre suf : List GVal}
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hnotImp : A.isImplicit = false)
    (hregs : A.regions = [LLBCSharp.staticRegion])
    (hprojs : A.projs = [])
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf)
    (hnoBor : Ω_l.containsBorrowMut ℓ = false)
    (hfreshLoan : (Ω_l.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hvc : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ (Ω_l.updateAbsVals A.absId (pre ++ suf)))
      k_r k_r := by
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
    substGRegionAbsWith?_absId expandRefMut loanOf tps θ _ hsubA
  have hfind : (substGStateWith expandRefMut loanOf tps θ Ω_l).findAbs? Ac.absId = some Ac := by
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
  exact .dropStaticLoanMut hfind hAc_static hAc_vals
    (substGStateWith_not_containsBorrowMut expandRefMut loanOf tps θ hvc hnoBor)
    hfresh_c
    (hAc_id ▸ substGStateWith_uniqueAbsAt expandRefMut loanOf tps θ huniq)

theorem stateRelGen_dropStaticShr_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l Ω_r : GState} {h : GHole} {ℓ_s : LLBC.Loan} {τ : GTy}
    {A : GRegionAbs}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hlook : Ω_l.lookupHole? h = some (.borrowShr ℓ_s τ))
    (hnotInBor : h.insideBorrowedValue = false)
    (hnotInAbs : h.insideAbs = false)
    (hA : A ∈ Ω_l.abs)
    (hnotImp : A.isImplicit = false)
    (hregs : A.regions = [LLBCSharp.staticRegion])
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hloan : A.containsLoanShr ℓ_s = true)
    (hupd : Ω_l.updateHole? h (.bot (.ref 0 τ)) = some Ω_r)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ Ω_r)
      k_r k_r := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω_l hnotInAbs
  have hlook_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
  dsimp only [substGValWith] at hlook_c
  have hupd_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq_b hupd
  dsimp only [substGValWith, substGTySym_ref] at hupd_c
  have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
  cases hsubA : substGRegionAbsWith? expandRefMut loanOf tps θ
      ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
  | none =>
    dsimp only [substGRegionAbsWith?] at hsubA; simp [hAner] at hsubA
  | some Ac =>
    have hAc_mem : Ac ∈ (substGStateWith expandRefMut loanOf tps θ Ω_l).abs :=
      List.mem_filterMap.mpr ⟨A, hA, hsubA⟩
    have hAc_static : Ac.isStatic = true := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
      subst hsubA
      simp [LLBCSharp.RegionAbs.isStatic, hregs,
        mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
    have hloan_c : Ac.containsLoanShr ℓ_s = true := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
      subst hsubA
      dsimp only [LLBCSharp.RegionAbs.containsLoanShr, GRegionAbs.containsLoanShr] at hloan ⊢
      rw [List.any_append, Bool.or_eq_true]
      left
      rw [List.any_map]
      have hfn : ((fun v => LLBCSharp.Val.containsLoanShr ℓ_s v) ∘
          substGValWith expandRefMut loanOf θ) = GVal.containsLoanShr ℓ_s := by
        funext v
        exact substGValWith_containsLoanShr_eq expandRefMut loanOf θ ℓ_s v
      rw [hfn]
      exact hloan
    exact .dropStaticShr hlook_c
      (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
      (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
      hAc_mem hAc_static hloan_c hupd_c

theorem stateRelGen_dropStaticLoanShr_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    {Ω_l : GState} {A : GRegionAbs} {ℓ : LLBC.Loan} {v : GVal} {pre suf : List GVal}
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hnotImp : A.isImplicit = false)
    (hprojs : A.projs = [])
    (hvals : A.vals = pre ++ [.loanShr ℓ v] ++ suf)
    (hnoBor : Ω_l.containsBorrowShrRes ℓ = false)
    (hdrop : v.isShrDropVal tps = true)
    (hfreshLoan : (Ω_l.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hborHasLoan : ∀ ℓ', v.containsBorrowShrRes ℓ' = true → Ω_l.hasLiveLoanShr ℓ' = true)
    (hvc : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ (Ω_l.updateAbsVals A.absId (pre ++ suf)))
      k_r k_r := by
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
    substGRegionAbsWith?_absId expandRefMut loanOf tps θ _ hsubA
  have hfind : (substGStateWith expandRefMut loanOf tps θ Ω_l).findAbs? Ac.absId = some Ac := by
    rw [hAc_id]
    have hf := substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA hAner
    dsimp only [] at hf; rwa [hsubA] at hf
  have hAc_vals : Ac.vals = pre.map (substGValWith expandRefMut loanOf θ) ++
      [.loanShr ℓ (substGValWith expandRefMut loanOf θ v)] ++
      suf.map (substGValWith expandRefMut loanOf θ) := by
    dsimp only [substGRegionAbsWith?] at hsubA
    simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
      Option.some.injEq] at hsubA
    subst hsubA
    cases expandRefMut <;> simp [hvals, substGValWith]
  have hfresh_c := substGStateWith_freshLoan expandRefMut loanOf tps θ hvc hfreshLoan
  rw [hupd_eq, ← hAc_id] at hfresh_c
  rw [hupd_eq, ← hAc_id]
  refine .absEndSharedLoanDrop hfind hAc_vals
    (substGStateWith_not_containsBorrowShrRes expandRefMut loanOf tps θ hnoBor)
    (substGValWith_isShrDropVal expandRefMut loanOf hval hdrop)
    hfresh_c
    (hAc_id ▸ substGStateWith_uniqueAbsAt expandRefMut loanOf tps θ huniq) ?_
  intro ℓ' hℓ'
  rw [substGValWith_containsBorrowShrRes] at hℓ'
  exact substGStateWith_containsLoanShr_of_hasLiveLoanShr expandRefMut loanOf tps θ
    (hborHasLoan ℓ' hℓ')

theorem stateRelGen_clearStaticAbs_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A : GRegionAbs}
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hnotImp : A.isImplicit = false)
    (hempty : A.vals = [] ∧ A.projs = [])
    (hwaits : A.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω_l.abs, A.absId ∉ C.waitsOn)
    (hnoEdgeOut : ∀ C ∈ Ω_l.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ (Ω_l.removeAbs A.absId))
      k_r k_r := by
  have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
  have hrem := substGStateWith_removeAbs_of_not_erased expandRefMut loanOf tps θ
    hA hAner (fun C hC _ => hnoWaiter C hC) hnoEdgeOut
  cases hsubA : substGRegionAbsWith? expandRefMut loanOf tps θ
      ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
  | none =>
    dsimp only [substGRegionAbsWith?] at hsubA; simp [hAner] at hsubA
  | some Ac =>
    have hAc_id : Ac.absId = A.absId :=
      substGRegionAbsWith?_absId expandRefMut loanOf tps θ _ hsubA
    have hfind : (substGStateWith expandRefMut loanOf tps θ Ω_l).findAbs? Ac.absId = some Ac := by
      rw [hAc_id]
      have hf := substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA hAner
      dsimp only [] at hf; rwa [hsubA] at hf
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
    have hnoWaiter_c : ∀ C ∈ (substGStateWith expandRefMut loanOf tps θ Ω_l).abs, Ac.absId ∉ C.waitsOn := by
      rw [hAc_id]
      intro C hC hw
      dsimp only [substGStateWith] at hC
      rw [List.mem_filterMap] at hC
      obtain ⟨Cg, hCg, hsubC⟩ := hC
      dsimp only [substGRegionAbsWith?] at hsubC
      split at hsubC
      · cases hsubC
      · cases hsubC
        exact hnoWaiter Cg hCg (List.mem_filter.mp hw).1
    rw [hrem, ← hAc_id]
    exact .clearAbs hfind hAc_empty hAc_waits hnoWaiter_c
      (hAc_id ▸ substGStateWith_uniqueAbsAt expandRefMut loanOf tps θ huniq)

theorem stateRelGen_introEmptyAbs_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    {Ω_l : GState} {absId : LLBCSharp.AbsId} {regions : List LLBC.RegionVar}
    (hfresh : Ω_l.FreshAbsId absId)
    (hnoDangling : ∀ C ∈ Ω_l.abs, absId ∉ C.waitsOn ∧ absId ∉ C.edgeOutIds)
    (hstaticReg : (!regions.contains LLBCSharp.staticRegion ||
      (regions == [LLBCSharp.staticRegion] &&
        tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion))) = true)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ
        (Ω_l.pushAbs { absId := absId, regions := regions, vals := [] }))
      k_r (fun ρ => k_r (ρ.setBack absId (fun _ => .ret []))) := by
  let A : GRegionAbs := { absId := absId, regions := regions, vals := [] }
  have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, A]
  have hsubA : ∀ ks, substGRegionAbsWith? expandRefMut loanOf tps θ ks A =
      some { absId := absId, regions := regions.flatMap (mapRegion tps θ), vals := [] } := by
    intro ks
    unfold substGRegionAbsWith?
    simp only [hAner, Bool.false_eq_true, ↓reduceIte]
    dsimp only [A]
    cases expandRefMut <;> simp
  have hpush : substGStateWith expandRefMut loanOf tps θ (Ω_l.pushAbs A) =
      (substGStateWith expandRefMut loanOf tps θ Ω_l).pushAbs
        { absId := absId, regions := regions.flatMap (mapRegion tps θ), vals := [] } := by
    apply LLBCSharp.State.ext
    · intro id; rfl
    · dsimp only [substGStateWith, GState.pushAbs, LLBCSharp.State.pushAbs]
      rw [List.filter_append, List.map_append, List.filterMap_append]
      have hA_filt : ([A].filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId = [absId] := by
        simp [hAner, A]
      rw [hA_filt, List.filterMap_cons, List.filterMap_nil, hsubA]
      congr 1
      apply list_filterMap_congr
      intro B hB
      apply substGRegionAbsWith?_keptIds_congr
      · intro w hw
        have hne : w ≠ absId := fun heq => (hnoDangling B hB).1 (heq ▸ hw)
        simp [hne]
      · intro e he
        have hne : e ≠ absId := fun heq => (hnoDangling B hB).2 (heq ▸ he)
        simp [hne]
  rw [hpush]
  have hstaticReg_c : (!(regions.flatMap (mapRegion tps θ)).contains LLBCSharp.staticRegion ||
      (regions.flatMap (mapRegion tps θ)) == [LLBCSharp.staticRegion]) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hstaticReg ⊢
    rcases hstaticReg with hno | ⟨rfl, hnoImp⟩
    · exact Or.inl (flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hno)
    · refine Or.inr ?_
      simp [mapRegion_staticRegion_of_noImpStatic θ hnoImp]
  exact .introEmptyAbs (substGStateWith_freshAbsId expandRefMut loanOf tps θ hfresh) hstaticReg_c

theorem stateRelGen_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htoAbs_cb : ∀ (keptIds : List LLBCSharp.AbsId) {v' : GVal} {As' : List GRegionAbs},
      ToAbsGen tps v' As' →
      (∀ A ∈ As', ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs) →
      (∀ A ∈ As', ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ)) →
      LLBCSharp.ToAbs (substGValWith expandRefMut loanOf θ v')
        (As'.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)))
    (hmerge_cb : ∀ (keptIds : List LLBCSharp.AbsId) {B₀ B₁ B : GRegionAbs} {B₀' B₁' B' : LLBCSharp.RegionAbs},
      MergeAbsGen B₀ B₁ B →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B₀ = some B₀' →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B₁ = some B₁' →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B = some B' →
      (∀ r₁ ∈ B₀.regions ++ B₁.regions, ∀ r₂ ∈ B₀.regions ++ B₁.regions,
        r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂) →
      (∀ σ τ R, GAbsProj.projLoans σ τ R ∈ B₀.projs → τ.noRawPtrRegionsOf tps = true) →
      (tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) →
      LLBCSharp.MergeAbs B₀' B₁' B') :
    ∀ {Ω_l Ω_r : GState} (d : StateRelGen tps Ω_l Ω_r),
      ErasedAbsEmptyVals tps θ Ω_l →
      d.validForConcrete expandRefMut loanOf tps fnRegs θ →
      ∀ (k_r : ContITree E R),
        LLBCSharp.StateRelITree
          (substGStateWith expandRefMut loanOf tps θ Ω_l)
          (substGStateWith expandRefMut loanOf tps θ Ω_r)
          k_r (synthStateRelGenITree expandRefMut loanOf tps θ d k_r)
  | _, _, .refl _, _, _, k_r => .refl _ k_r
  | _, _, .trans h₀₁ h₁₂, her, hvalid, k_r =>
    .trans
      (stateRelGen_substWith expandRefMut loanOf hval himp_uniq htoAbs_cb hmerge_cb
        h₀₁ her hvalid.1 (synthStateRelGenITree expandRefMut loanOf tps θ h₁₂ k_r))
      (stateRelGen_substWith expandRefMut loanOf hval himp_uniq htoAbs_cb hmerge_cb
        h₁₂ (stateRelGen_erasedAbsEmptyVals h₀₁ her) hvalid.2 k_r)
  | _, _, .toSymbolic hlook hna hplain hfresh hupd hsize hty huniq, her, _, k_r =>
    stateRelGen_toSymbolic_substWith expandRefMut loanOf tps θ her hlook hna hplain hfresh hupd hty hsize huniq k_r
  | _, _, .moveValue hlook hnoOuter hnb hna hupd hfresh hsize hnbot hty, her, _, k_r =>
    stateRelGen_moveValue_substWith expandRefMut loanOf tps θ her hlook hnoOuter hnb hna hupd hfresh hsize hnbot hty k_r
  | Ω_l, _, .toAbs hlook htoAbs hnodup hfresh, _, hvalid, k_r =>
    let keptIds := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    stateRelGen_toAbs_substWith expandRefMut loanOf tps fnRegs θ hval himp_uniq hlook htoAbs hnodup hfresh
      hvalid.1 (fun hta hexp hdist => htoAbs_cb keptIds hta hexp hdist) hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2 k_r
  | _, _, .toAbsSymB hlook hfresh hreg hflat hforget hregs hnoStaticReg hnoStaticTy, _, hvalid, k_r =>
    stateRelGen_toAbsSymB_substWith expandRefMut loanOf tps fnRegs θ hval himp_uniq
      hlook hfresh hreg hflat hforget hregs hnoStaticReg hnoStaticTy hvalid.1 hvalid.2 k_r
  | _, _, .substSymBAt h σ_new σ_old τ hlook hna hfresh hunique hprojsTy hnr, her, hvalid, k_r => by
    dsimp only [StateRelGen.validForConcrete] at hvalid
    rw [gholeRootIdent_eq h] at hvalid
    exact stateRelGen_substSymBAt_substWith expandRefMut loanOf hval himp_uniq σ_new σ_old
      her hlook hna hfresh hunique hprojsTy hnr hvalid k_r
  | _, _, .substLoan ℓ_new ℓ_old hfresh _, _, hvalid, k_r =>
    stateRelGen_substLoan_substWith expandRefMut loanOf tps θ ℓ_new ℓ_old
      hfresh hvalid.1 hvalid.2.1 hvalid.2.2 k_r
  | Ω_l, _, .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize hty _ hns hna, her, hvalid, k_r =>
    stateRelGen_reborrowMutBorrow_substWith expandRefMut loanOf tps θ her hlook hfreshLoan hupd hfreshAnon
      hsize hty (GHole.uniqueAbsIn_of_insideAbs_false Ω_l hna) hns hna hvalid k_r
  | _, _, .mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs _ _ _ _ _ _ hwaits₀ hwaits₁ hnoWaiter _ _
      hnoPending₀ hnoPending₁ hchild₀ hchild₁ hnoImpStatic, _, hvalid, k_r =>
    stateRelGen_mergeAbs_substWith expandRefMut loanOf tps θ hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs
      hwaits₀ hwaits₁ hnoWaiter hnoPending₀ hnoPending₁ hchild₀ hchild₁ hnoImpStatic hvalid hmerge_cb k_r
  | _, _, .mergeAbsWaits hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs _ _ _ _ _ _ hnoBoth hdisjWaits _ _ _ _ _
      hnoImpStatic, _, hvalid, k_r =>
    stateRelGen_mergeAbsWaits_substWith expandRefMut loanOf tps θ hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs
      hnoBoth hdisjWaits hvalid.2 hnoImpStatic hvalid.1 hmerge_cb k_r
  | _, _, .mergeParentChildWaits hA₀ hA₁ hne hchild huniqW hnoPending₀ hnoPending₁ hmerge huniq₀ huniq₁ hfreshAbs
      _ _ _ _ _ _ hnoOtherWaiter hdisjWaits _ _ _ hnoImpStatic, _, hvalid, k_r =>
    stateRelGen_mergeParentChildWaits_substWith expandRefMut loanOf tps θ hA₀ hA₁ hne hchild huniqW
      hnoPending₀ hnoPending₁ hmerge huniq₀ huniq₁ hfreshAbs hnoOtherWaiter hdisjWaits hvalid.2 hnoImpStatic hvalid.1 hmerge_cb k_r
  | _, _, .absPerm hA hperm huniq, her, _, k_r =>
    stateRelGen_absPerm_substWith expandRefMut loanOf tps θ her hA hperm huniq k_r
  | _, _, .absPermProjs hA hperm _ huniq, _, hvalid, k_r => by
    cases expandRefMut
    · exact stateRelGen_absPermProjs_substWith false loanOf tps θ hA hperm huniq (fun h => by cases h) hvalid k_r
    · exact stateRelGen_absPermProjs_substTrue loanOf tps θ hA hperm huniq hvalid k_r
  | _, _, .absClearValue hA hclear hvals huniq, her, _, k_r =>
    stateRelGen_absClearValue_substWith expandRefMut loanOf tps θ her hA hclear hvals huniq k_r
  | _, _, .absTaintNoPureShr hA hfalse hnoPureWaiter huniq hnotStatic, _, _, k_r =>
    stateRelGen_absTaintNoPureShr_substWith expandRefMut loanOf tps θ
      (fun _ htp => hval.not_containsStatic htp) hA hfalse hnoPureWaiter huniq hnotStatic k_r
  | _, _, .dropStaticMut hlook hnotInBor hnotInAbs hplain hA hnotImp hregs hnoImpStatic hloan hnoBor hnr hupd,
      her, _, k_r =>
    stateRelGen_dropStaticMut_substWith expandRefMut loanOf hval her hlook hnotInBor hnotInAbs
      hplain hA hnotImp hregs hnoImpStatic hloan hnoBor hnr hupd k_r
  | _, _, .dropStaticLoanMut hA hnotImp hregs hprojs hnoImpStatic hvals hnoBor hfreshLoan huniq, _, hvalid, k_r =>
    stateRelGen_dropStaticLoanMut_substWith expandRefMut loanOf tps θ hA hnotImp hregs hprojs
      hnoImpStatic hvals hnoBor hfreshLoan huniq hvalid k_r
  | _, _, .dropStaticShr hlook hnotInBor hnotInAbs hA hnotImp hregs hnoImpStatic hloan hupd, her, _, k_r =>
    stateRelGen_dropStaticShr_substWith expandRefMut loanOf tps θ her hlook hnotInBor hnotInAbs
      hA hnotImp hregs hnoImpStatic hloan hupd k_r
  | _, _, .dropStaticLoanShr hA hnotImp _ hprojs _ hvals hnoBor hdrop hfreshLoan huniq hborHasLoan,
      _, hvalid, k_r =>
    stateRelGen_dropStaticLoanShr_substWith expandRefMut loanOf hval hA hnotImp hprojs
      hvals hnoBor hdrop hfreshLoan huniq hborHasLoan hvalid k_r
  | _, _, .clearStaticAbs hA hnotImp _ _ hempty hwaits hnoWaiter hnoEdgeOut huniq, _, _, k_r =>
    stateRelGen_clearStaticAbs_substWith expandRefMut loanOf tps θ hA hnotImp hempty hwaits
      hnoWaiter hnoEdgeOut huniq k_r
  | _, _, .introEmptyAbs hfresh hnoDangling hstaticReg, _, _, k_r =>
    stateRelGen_introEmptyAbs_substWith expandRefMut loanOf hval hfresh hnoDangling hstaticReg k_r

theorem stateRelGen_subst {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htoAbs_cb : ∀ (keptIds : List LLBCSharp.AbsId) {v' : GVal} {As' : List GRegionAbs},
      ToAbsGen tps v' As' →
      (∀ A ∈ As', ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs) →
      (∀ A ∈ As', ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ)) →
      LLBCSharp.ToAbs (substGVal θ v')
        (As'.filterMap (substGRegionAbs? tps θ keptIds)))
    (hmerge_cb : ∀ (keptIds : List LLBCSharp.AbsId) {B₀ B₁ B : GRegionAbs} {B₀' B₁' B' : LLBCSharp.RegionAbs},
      MergeAbsGen B₀ B₁ B →
      substGRegionAbs? tps θ keptIds B₀ = some B₀' →
      substGRegionAbs? tps θ keptIds B₁ = some B₁' →
      substGRegionAbs? tps θ keptIds B = some B' →
      (∀ r₁ ∈ B₀.regions ++ B₁.regions, ∀ r₂ ∈ B₀.regions ++ B₁.regions,
        r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂) →
      (∀ σ τ R, GAbsProj.projLoans σ τ R ∈ B₀.projs → τ.noRawPtrRegionsOf tps = true) →
      (tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) →
      LLBCSharp.MergeAbs B₀' B₁' B')
    {Ω_l Ω_r : GState} (d : StateRelGen tps Ω_l Ω_r)
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hvalid : d.validForConcrete false (fun _ => 0) tps fnRegs θ)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree (substGState tps θ Ω_l) (substGState tps θ Ω_r)
      k_r (synthStateRelGenITree false (fun _ => 0) tps θ d k_r) := by
  let loanOf : LLBCSharp.SymId → LLBC.Loan := fun _ => 0
  rw [substGState_eq_substGStateWith_false loanOf tps θ Ω_l,
      substGState_eq_substGStateWith_false loanOf tps θ Ω_r]
  refine stateRelGen_substWith false loanOf hval himp_uniq ?_ ?_ d her hvalid k_r
  · intro keptIds v' As' hta hexp hdist
    have h := htoAbs_cb keptIds hta hexp hdist
    rw [substGVal_eq_substGValWith_false loanOf θ v'] at h
    rw [list_filterMap_congr As' _ _ (fun A _ => (substGRegionAbsWith?_false_eq loanOf tps θ keptIds A).symm)] at h
    exact h
  · intro keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr hnoImpStatic
    rw [substGRegionAbsWith?_false_eq] at h0 h1 hB
    exact hmerge_cb keptIds hm h0 h1 hB hreg hnr hnoImpStatic

def JoinStateGen.left {tps : List TyParamDecl} {r : LLBCSharp.Outcome} {Ω₀ Ω₁ Ω_j : GState} :
    JoinStateGen tps (r, Ω₀) (r, Ω₁) (r, Ω_j) → StateRelGen tps Ω₀ Ω_j
  | .mk h₀ _ => h₀

def JoinStateGen.right {tps : List TyParamDecl} {r : LLBCSharp.Outcome} {Ω₀ Ω₁ Ω_j : GState} :
    JoinStateGen tps (r, Ω₀) (r, Ω₁) (r, Ω_j) → StateRelGen tps Ω₁ Ω_j
  | .mk _ h₁ => h₁

theorem joinStateGen_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htoAbs_cb : ∀ (keptIds : List LLBCSharp.AbsId) {v' : GVal} {As' : List GRegionAbs},
      ToAbsGen tps v' As' →
      (∀ A ∈ As', ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs) →
      (∀ A ∈ As', ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ)) →
      LLBCSharp.ToAbs (substGValWith expandRefMut loanOf θ v')
        (As'.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)))
    (hmerge_cb : ∀ (keptIds : List LLBCSharp.AbsId) {B₀ B₁ B : GRegionAbs} {B₀' B₁' B' : LLBCSharp.RegionAbs},
      MergeAbsGen B₀ B₁ B →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B₀ = some B₀' →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B₁ = some B₁' →
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B = some B' →
      (∀ r₁ ∈ B₀.regions ++ B₁.regions, ∀ r₂ ∈ B₀.regions ++ B₁.regions,
        r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂) →
      (∀ σ τ R, GAbsProj.projLoans σ τ R ∈ B₀.projs → τ.noRawPtrRegionsOf tps = true) →
      (tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) →
      LLBCSharp.MergeAbs B₀' B₁' B')
    {r : LLBCSharp.Outcome} {Ω₀ Ω₁ Ω_j : GState}
    (j : JoinStateGen tps (r, Ω₀) (r, Ω₁) (r, Ω_j))
    (her₀ : ErasedAbsEmptyVals tps θ Ω₀) (her₁ : ErasedAbsEmptyVals tps θ Ω₁)
    (hvalid₀ : j.left.validForConcrete expandRefMut loanOf tps fnRegs θ)
    (hvalid₁ : j.right.validForConcrete expandRefMut loanOf tps fnRegs θ)
    (k_j : ContITree E R) :
    LLBCSharp.StateRelITree
        (substGStateWith expandRefMut loanOf tps θ Ω₀)
        (substGStateWith expandRefMut loanOf tps θ Ω_j)
        k_j (synthStateRelGenITree expandRefMut loanOf tps θ j.left k_j) ∧
      LLBCSharp.StateRelITree
        (substGStateWith expandRefMut loanOf tps θ Ω₁)
        (substGStateWith expandRefMut loanOf tps θ Ω_j)
        k_j (synthStateRelGenITree expandRefMut loanOf tps θ j.right k_j) := by
  cases j with
  | mk d₀ d₁ =>
    exact ⟨stateRelGen_substWith expandRefMut loanOf hval himp_uniq htoAbs_cb hmerge_cb d₀ her₀ hvalid₀ k_j,
           stateRelGen_substWith expandRefMut loanOf hval himp_uniq htoAbs_cb hmerge_cb d₁ her₁ hvalid₁ k_j⟩

theorem joinStateGen_subst {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htoAbs_cb : ∀ (keptIds : List LLBCSharp.AbsId) {v' : GVal} {As' : List GRegionAbs},
      ToAbsGen tps v' As' →
      (∀ A ∈ As', ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs) →
      (∀ A ∈ As', ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ)) →
      LLBCSharp.ToAbs (substGVal θ v')
        (As'.filterMap (substGRegionAbs? tps θ keptIds)))
    (hmerge_cb : ∀ (keptIds : List LLBCSharp.AbsId) {B₀ B₁ B : GRegionAbs} {B₀' B₁' B' : LLBCSharp.RegionAbs},
      MergeAbsGen B₀ B₁ B →
      substGRegionAbs? tps θ keptIds B₀ = some B₀' →
      substGRegionAbs? tps θ keptIds B₁ = some B₁' →
      substGRegionAbs? tps θ keptIds B = some B' →
      (∀ r₁ ∈ B₀.regions ++ B₁.regions, ∀ r₂ ∈ B₀.regions ++ B₁.regions,
        r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂) →
      (∀ σ τ R, GAbsProj.projLoans σ τ R ∈ B₀.projs → τ.noRawPtrRegionsOf tps = true) →
      (tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) →
      LLBCSharp.MergeAbs B₀' B₁' B')
    {r : LLBCSharp.Outcome} {Ω₀ Ω₁ Ω_j : GState}
    (j : JoinStateGen tps (r, Ω₀) (r, Ω₁) (r, Ω_j))
    (her₀ : ErasedAbsEmptyVals tps θ Ω₀) (her₁ : ErasedAbsEmptyVals tps θ Ω₁)
    (hvalid₀ : j.left.validForConcrete false (fun _ => 0) tps fnRegs θ)
    (hvalid₁ : j.right.validForConcrete false (fun _ => 0) tps fnRegs θ)
    (k_j : ContITree E R) :
    LLBCSharp.StateRelITree (substGState tps θ Ω₀) (substGState tps θ Ω_j)
        k_j (synthStateRelGenITree false (fun _ => 0) tps θ j.left k_j) ∧
      LLBCSharp.StateRelITree (substGState tps θ Ω₁) (substGState tps θ Ω_j)
        k_j (synthStateRelGenITree false (fun _ => 0) tps θ j.right k_j) := by
  cases j with
  | mk d₀ d₁ =>
    exact ⟨stateRelGen_subst hval himp_uniq htoAbs_cb hmerge_cb d₀ her₀ hvalid₀ k_j,
           stateRelGen_subst hval himp_uniq htoAbs_cb hmerge_cb d₁ her₁ hvalid₁ k_j⟩

/-! ## Section 3: 2-Step Lowering for `SymEvalStmtGen.postSplitPendingAndClear` (`expandRefMut = false`) -/

private theorem list_set_append_mid {α : Type} (pre suf : List α) (a b : α) :
    (pre ++ [a] ++ suf).set pre.length b = pre ++ [b] ++ suf := by
  induction pre with
  | nil => simp
  | cons x xs ih => dsimp only [List.cons_append, List.set]; exact congrArg (x :: ·) ih

private theorem llbcTyList_allRegions_nil_of_hasBorrows_false :
    ∀ (l : LLBC.TyList), l.hasBorrows = false → l.allRegions = []
  | .nil, _ => rfl
  | .cons τ l, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.TyList.allRegions, llbcTy_allRegions_nil_of_hasBorrows_false τ h.1,
      llbcTyList_allRegions_nil_of_hasBorrows_false l h.2]
where
  llbcAdt_allRegions_nil_of_hasBorrows_false :
      ∀ (s : LLBC.AdtSpec), s.hasBorrows = false → s.allRegions = []
    | .mk _ args _ _ _ rs _, h => by
      simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
        Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at h
      simp [LLBC.AdtSpec.allRegions, h.1, llbcTyList_allRegions_nil_of_hasBorrows_false args h.2]
  llbcTy_allRegions_nil_of_hasBorrows_false :
      ∀ (τ : LLBC.Ty), τ.hasBorrows = false → τ.allRegions = []
    | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
    | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
      simp [LLBC.Ty.allRegions, llbcTy_allRegions_nil_of_hasBorrows_false τ₀ h.1,
        llbcTy_allRegions_nil_of_hasBorrows_false τ₁ h.2]
    | .ref _ _, h | .refMut _ _, h => by simp [LLBC.Ty.hasBorrows] at h
    | .unsafeCell τ₀, h => llbcTy_allRegions_nil_of_hasBorrows_false τ₀ h
    | .adt s, h => llbcAdt_allRegions_nil_of_hasBorrows_false s h

private theorem symTy_allRegions_nil_of_hasBorrows_false :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = false → τ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.allRegions, symTy_allRegions_nil_of_hasBorrows_false τ₀ h.1,
      symTy_allRegions_nil_of_hasBorrows_false τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell τ₀, h => symTy_allRegions_nil_of_hasBorrows_false τ₀ h
  | .adt s, h => llbcTyList_allRegions_nil_of_hasBorrows_false.llbcAdt_allRegions_nil_of_hasBorrows_false s h

private theorem gTy_eqUpToRegions_tvar_eq {τ : GTy} {α : TyVar}
    (h : τ.eqUpToRegions (.tvar α) = true) : τ = .tvar α := by
  cases τ with
  | tvar β =>
    simp only [GTy.eqUpToRegions, beq_iff_eq] at h
    subst h; rfl
  | _ => simp [GTy.eqUpToRegions] at h

private theorem mapRegion_of_implicit_unique {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp : TyParamDecl} (htp : tp ∈ tps) {r : LLBC.RegionVar} (hr : tp.implicitRegion = some r) :
    mapRegion tps θ r = (substGTySym θ (.tvar tp.id)).allRegions := by
  dsimp only [mapRegion]
  cases hfind : tps.find? (fun tp' => tp'.implicitRegion == some r) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind tp htp
    simp [hr] at hnone
  | some tp' =>
    have htp' : tp' ∈ tps := List.mem_of_find?_eq_some hfind
    have heq_r : tp'.implicitRegion = some r := by
      have hp := List.find?_some hfind
      simpa [beq_iff_eq] using hp
    have hid : tp'.id = tp.id := by
      by_cases hne : tp'.id = tp.id
      · exact hne
      · exact absurd (heq_r.trans hr.symm) (himp_uniq tp htp tp' htp' hne (by simp [hr]))
    dsimp only []
    rw [hid]

private theorem postSplit_free_targets_r_nil {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {τ_in : GTy} {v_gb : GVal} {targets : List GSplitPendingTarget} {Ω₂ : GState}
    (hb_false : (substGTySym θ τ_in).hasBorrows = false)
    (hfree_end : τ_in.hasExplicitBorrowsGen = true ∨
      (v_gb.isSymBGen = true ∧
       ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧
         A_pipe.isImplicit = true ∧
         ∀ r ∈ t.R_reg, r ∈ A_pipe.regions ∧
           ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧ τ_in = .tvar tp.id)) :
    v_gb.isSymBGen = true ∧
    (∀ t ∈ targets, t.R_reg.flatMap (mapRegion tps θ) = []) ∧
    (∀ t ∈ targets, (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.1 = [] ∧
      ∀ p ∈ (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2, substGAbsProj? tps θ p = none) := by
  rcases hfree_end with hexp | ⟨hsb, ht_ex⟩
  · exact absurd (hasExplicitBorrowsGen_imp_substGTySym θ hexp) (by simp [hb_false])
  · have hregs_nil : ∀ t ∈ targets, t.R_reg.flatMap (mapRegion tps θ) = [] := by
      intro t ht
      rw [List.flatMap_eq_nil_iff]
      intro r hr
      obtain ⟨A_pipe, _, _, hregs⟩ := ht_ex t ht
      obtain ⟨_, tp, htp, _, hrim, hτeq⟩ := hregs r hr
      rw [mapRegion_of_implicit_unique himp_uniq htp hrim, ← hτeq]
      exact symTy_allRegions_nil_of_hasBorrows_false _ hb_false
    refine ⟨hsb, hregs_nil, fun t ht => ?_⟩
    cases v_gb with
    | symB σ τ_gb =>
      dsimp only [splitPendingByTyGen]
      split
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [List.mem_singleton] at hp; subst hp
        simp [substGAbsProj?, hregs_nil t ht]
      · exact ⟨rfl, fun _ h => by cases h⟩
    | _ => simp [GVal.isSymBGen] at hsb

private def stepPipeAbs (tps : List TyParamDecl) (targets : List GSplitPendingTarget)
    (v_gb : GVal) (τ_in : GTy) (A : GRegionAbs) : GRegionAbs :=
  match targets.find? (fun t => t.pipeId == A.absId) with
  | some t =>
    let p := splitPendingByTyGen tps t.R_reg v_gb τ_in
    { A with vals := A.vals ++ p.2.1, projs := t.pre_p ++ t.suf_p ++ p.2.2 }
  | none => A

private theorem stepPipeAbs_absId (tps : List TyParamDecl) (targets : List GSplitPendingTarget)
    (v_gb : GVal) (τ_in : GTy) (A : GRegionAbs) :
    (stepPipeAbs tps targets v_gb τ_in A).absId = A.absId := by
  unfold stepPipeAbs
  cases targets.find? (fun t => t.pipeId == A.absId) <;> rfl

private theorem stepPipeAbs_isErased (tps : List TyParamDecl) (θ : TySubst)
    (targets : List GSplitPendingTarget) (v_gb : GVal) (τ_in : GTy) (A : GRegionAbs) :
    (stepPipeAbs tps targets v_gb τ_in A).isErased tps θ = A.isErased tps θ := by
  unfold stepPipeAbs
  cases targets.find? (fun t => t.pipeId == A.absId) <;> rfl

private theorem postSplit_updateGAbsListMulti_subst_eq {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω₂ : GState} {aid : LLBCSharp.AbsId} {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal}
    {targets : List GSplitPendingTarget}
    (hb_false : (substGTySym θ τ_in).hasBorrows = false)
    (_hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.lookupAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
      A_pipe.waitsOn.contains aid = true)
    (hfree_end : τ_in.hasExplicitBorrowsGen = true ∨
      (v_gb.isSymBGen = true ∧
       ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧
         A_pipe.isImplicit = true ∧
         ∀ r ∈ t.R_reg, r ∈ A_pipe.regions ∧
           ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧ τ_in = .tvar tp.id))
    (Ω_base : GState)
    (habs_eq : ∀ B ∈ Ω_base.abs, ∀ t ∈ targets, B.absId = t.pipeId →
      B.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p) :
    substGState tps θ (updateGAbsListMulti tps Ω_base targets v_gb τ_in) =
      substGState tps θ Ω_base := by
  obtain ⟨_, hregs_nil, hsplit_none⟩ := postSplit_free_targets_r_nil himp_uniq hb_false hfree_end
  apply LLBCSharp.State.ext
  · intro id; rfl
  · rw [substGState_eq_substGStateWith_false (fun _ => 0), substGState_eq_substGStateWith_false (fun _ => 0)]
    dsimp only [substGStateWith, updateGAbsListMulti]
    have hkept_eq : ((Ω_base.abs.map (stepPipeAbs tps targets v_gb τ_in)).filter
          (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
        (Ω_base.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      clear habs_eq _hpipes
      induction Ω_base.abs with
      | nil => rfl
      | cons B Bs ih =>
        rw [List.map_cons, List.filter_cons, List.filter_cons, stepPipeAbs_isErased]
        cases hBe : !B.isErased tps θ
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        · simp only [↓reduceIte, List.map_cons, stepPipeAbs_absId]; exact congrArg (B.absId :: ·) ih
    change (List.map (stepPipeAbs tps targets v_gb τ_in) Ω_base.abs).filterMap
        (substGRegionAbsWith? false (fun _ => 0) tps θ
          ((List.filter (fun B => !B.isErased tps θ)
            (List.map (stepPipeAbs tps targets v_gb τ_in) Ω_base.abs)).map GRegionAbs.absId)) =
      Ω_base.abs.filterMap (substGRegionAbsWith? false (fun _ => 0) tps θ
        ((Ω_base.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))
    rw [hkept_eq, List.filterMap_map]
    refine list_filterMap_congr Ω_base.abs _ _ (fun B hB => ?_)
    dsimp only [Function.comp_def]
    cases hf : targets.find? (fun t => t.pipeId == B.absId) with
    | none =>
      unfold stepPipeAbs; rw [hf]
    | some t =>
      have ht : t ∈ targets := List.mem_of_find?_eq_some hf
      have hid : t.pipeId = B.absId := by simpa [beq_iff_eq] using List.find?_some hf
      have hB_projs := habs_eq B hB t ht hid.symm
      obtain ⟨hpvals, hpprojs⟩ := hsplit_none t ht
      unfold stepPipeAbs; rw [hf]; dsimp only []
      unfold substGRegionAbsWith?
      have her_eq : ({ B with
          vals := B.vals ++ (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.1,
          projs := t.pre_p ++ t.suf_p ++ (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2 } :
          GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
      rw [her_eq]
      cases hBe : B.isErased tps θ
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
        congr 1
        · simp [hpvals]
        · rw [hB_projs]
          have hdrop_pend : substGAbsProj? tps θ (.pendingProjBorrows ℓ τ_in t.R_reg) = none := by
            simp [substGAbsProj?, hregs_nil t ht]
          have hdrop_pipe : (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2.filterMap (substGAbsProj? tps θ) = [] := by
            rw [List.filterMap_eq_nil_iff]
            exact hpprojs
          simp [List.filterMap_append, hdrop_pend, hdrop_pipe]
      · rfl

/-- Computable pre-reorg continuation for `SymEvalStmtGen.postSplitPendingAndClear`
    (`expandRefMut = false`), dispatching between `applyReorgSplitPendingMultiITree`
    (`hasBorrows = true`) and `applyReorgEndMutITree` (`hasBorrows = false`). -/
def synthPostSplitPendingClearITree {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (aid : LLBCSharp.AbsId) (idx : Nat) (h_borrow : GHole)
    (ℓ : LLBC.Loan) (τ_in : GTy) (targets : List GSplitPendingTarget)
    (k_r : ContITree E R) : ContITree E R :=
  let Ω_c := substGState tps θ Ω
  let h_loan_c : LLBCSharp.Hole := .abs aid idx
  let h_bor_c := substGHole h_borrow
  if (substGTySym θ τ_in).hasBorrows = true then
    LLBCSharp.applyReorgSplitPendingMultiITree Ω_c h_loan_c h_bor_c ℓ
      (substGTySym θ τ_in) (targets.map (substGSplitPendingTarget tps θ)) k_r
  else
    LLBCSharp.applyReorgEndMutITree Ω_c h_loan_c h_bor_c k_r

/-- Computable intermediate concrete state between `ReorgITree` (Step 1) and
    `StateRelITree.absClearValue` (Step 2) in `postSplitPendingAndClear`. -/
def postSplitPendingClearMidState (tps : List TyParamDecl) (θ : TySubst)
    (Ω₂ : GState) (aid : LLBCSharp.AbsId) (pre suf : List GVal)
    (τ_in : GTy) (v_gb : GVal) (targets : List GSplitPendingTarget) : LLBCSharp.State :=
  if (substGTySym θ τ_in).hasBorrows = true then
    substGState tps θ (updateGAbsListMulti tps Ω₂ targets v_gb τ_in)
  else
    substGState tps θ (Ω₂.updateAbsVals aid (pre ++ [v_gb] ++ suf))

private theorem lookupHole?_inAbs_mid {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    {pre suf : List GVal} {v : GVal}
    (hA : Ω.lookupAbs? aid = some A) (hvals : A.vals = pre ++ [v] ++ suf) :
    Ω.lookupHole? (.inAbs aid pre.length .hole) = some v := by
  dsimp only [GState.lookupHole?]
  rw [hA]
  dsimp only [Option.bind]
  rw [hvals]
  simp [GHole.lookupVal?]

private theorem updateHole?_inAbs_mid_eq {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    {pre suf : List GVal} {v w : GVal}
    (hA : Ω.lookupAbs? aid = some A) (hvals : A.vals = pre ++ [v] ++ suf) :
    Ω.updateHole? (.inAbs aid pre.length .hole) w = some (Ω.updateAbsVals aid (pre ++ [w] ++ suf)) := by
  dsimp only [GState.updateHole?]
  rw [hA]
  dsimp only [Option.bind]
  rw [hvals]
  have hlt : pre.length < (pre ++ [v] ++ suf).length := by simp
  simp [GHole.updateVal?]

private theorem lookupAbs?_updateAbsVals_self {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (vals' : List GVal) :
    (Ω.updateAbsVals aid vals').lookupAbs? aid = some { A with vals := vals' } := by
  dsimp only [GState.lookupAbs?, GState.updateAbsVals] at hA ⊢
  generalize Ω.abs = xs at hA ⊢
  induction xs with
  | nil => cases hA
  | cons B Bs ih =>
    rw [List.find?_cons] at hA
    rw [List.map_cons, List.find?_cons]
    cases hb : B.absId == aid
    · rw [hb] at hA; simp only [Bool.false_eq_true, ↓reduceIte, hb]; exact ih hA
    · rw [hb] at hA; injection hA with hBA; subst hBA
      simp only [↓reduceIte, hb]

private theorem lookupAbs?_updateAbsVals_ne {Ω : GState} {aid aid' : LLBCSharp.AbsId}
    (hne : aid' ≠ aid) (vals' : List GVal) :
    (Ω.updateAbsVals aid vals').lookupAbs? aid' = Ω.lookupAbs? aid' := by
  dsimp only [GState.lookupAbs?, GState.updateAbsVals]
  induction Ω.abs with
  | nil => rfl
  | cons B Bs ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    by_cases hb : B.absId = aid
    · have ht : (B.absId == aid) = true := hb ▸ beq_self_eq_true B.absId
      have hf' : (B.absId == aid') = false := beq_false_of_ne (fun h => hne (h.symm.trans hb))
      simp only [ht, ↓reduceIte, hf', ih]
    · have hf : (B.absId == aid) = false := beq_false_of_ne hb
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      cases B.absId == aid'
      · exact ih
      · rfl

private theorem uniqueAbsAt_updateAbsVals {Ω : GState} {aid aid' : LLBCSharp.AbsId}
    (huniq : Ω.UniqueAbsAt aid') (vals' : List GVal) :
    (Ω.updateAbsVals aid vals').UniqueAbsAt aid' := by
  dsimp only [GState.UniqueAbsAt, GState.updateAbsVals] at huniq ⊢
  have hle : ∀ (xs : List GRegionAbs),
      ((xs.map (fun A => if A.absId == aid then { A with vals := vals' } else A)).filter
        (·.absId == aid')).length = (xs.filter (·.absId == aid')).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons B Bs ih =>
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      have hid : (if B.absId == aid then { B with vals := vals' } else B).absId = B.absId := by
        cases B.absId == aid <;> rfl
      rw [hid]
      cases B.absId == aid'
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [↓reduceIte, List.length_cons, ih]
  rw [hle]; exact huniq

private theorem updateAbsVals_twice {Ω : GState} (aid : LLBCSharp.AbsId) (v₁ v₂ : List GVal) :
    (Ω.updateAbsVals aid v₁).updateAbsVals aid v₂ = Ω.updateAbsVals aid v₂ := by
  cases Ω with | mk env abs =>
  dsimp only [GState.updateAbsVals]
  congr 1
  induction abs with
  | nil => rfl
  | cons B Bs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons]
    cases hb : B.absId == aid
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [hb, ↓reduceIte, ih]

private theorem updateGAbsListMulti_updateAbsVals_comm (tps : List TyParamDecl)
    (Ω : GState) (targets : List GSplitPendingTarget) (v_gb : GVal) (τ_in : GTy)
    (aid : LLBCSharp.AbsId) (vals' : List GVal) (hpipe_ne : ∀ t ∈ targets, t.pipeId ≠ aid) :
    (updateGAbsListMulti tps Ω targets v_gb τ_in).updateAbsVals aid vals' =
      updateGAbsListMulti tps (Ω.updateAbsVals aid vals') targets v_gb τ_in := by
  cases Ω with | mk env abs =>
  dsimp only [updateGAbsListMulti, GState.updateAbsVals]
  congr 1
  rw [List.map_map, List.map_map]
  refine List.map_congr_left (fun B _ => ?_)
  dsimp only [Function.comp_def]
  have hif_id : (if (B.absId == aid) = true then { B with vals := vals' } else B).absId = B.absId := by
    cases B.absId == aid <;> rfl
  rw [hif_id]
  cases hf : targets.find? (fun t => t.pipeId == B.absId) with
  | none => dsimp only [stepPipeAbs]
  | some t =>
    have ht : t ∈ targets := List.mem_of_find?_eq_some hf
    have hid : t.pipeId = B.absId := by simpa [beq_iff_eq] using List.find?_some hf
    have hne : B.absId ≠ aid := hid ▸ hpipe_ne t ht
    have hbf : (B.absId == aid) = false := beq_false_of_ne hne
    dsimp only [stepPipeAbs]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]

private theorem updateGAbsListMulti_lookupAbs?_ne (tps : List TyParamDecl)
    (Ω : GState) (targets : List GSplitPendingTarget) (v_gb : GVal) (τ_in : GTy)
    (aid : LLBCSharp.AbsId) (hpipe_ne : ∀ t ∈ targets, t.pipeId ≠ aid) :
    (updateGAbsListMulti tps Ω targets v_gb τ_in).lookupAbs? aid = Ω.lookupAbs? aid := by
  dsimp only [GState.lookupAbs?, updateGAbsListMulti]
  induction Ω.abs with
  | nil => rfl
  | cons B Bs ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    cases hf : targets.find? (fun t => t.pipeId == B.absId) with
    | none =>
      dsimp only []
      cases B.absId == aid
      · exact ih
      · rfl
    | some t =>
      have ht : t ∈ targets := List.mem_of_find?_eq_some hf
      have hid : t.pipeId = B.absId := by simpa [beq_iff_eq] using List.find?_some hf
      have hne : B.absId ≠ aid := hid ▸ hpipe_ne t ht
      have hbf : (B.absId == aid) = false := beq_false_of_ne hne
      dsimp only []
      rw [hbf]; exact ih

private theorem updateGAbsListMulti_uniqueAbsAt (tps : List TyParamDecl)
    (Ω : GState) (targets : List GSplitPendingTarget) (v_gb : GVal) (τ_in : GTy)
    (aid : LLBCSharp.AbsId) (huniq : Ω.UniqueAbsAt aid) :
    (updateGAbsListMulti tps Ω targets v_gb τ_in).UniqueAbsAt aid := by
  dsimp only [GState.UniqueAbsAt, updateGAbsListMulti] at huniq ⊢
  have hle : ∀ (xs : List GRegionAbs),
      ((xs.map (stepPipeAbs tps targets v_gb τ_in)).filter (·.absId == aid)).length =
        (xs.filter (·.absId == aid)).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons B Bs ih =>
      rw [List.map_cons, List.filter_cons, List.filter_cons, stepPipeAbs_absId]
      cases B.absId == aid
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [↓reduceIte, List.length_cons, ih]
  change ((Ω.abs.map (stepPipeAbs tps targets v_gb τ_in)).filter (·.absId == aid)).length ≤ 1
  rw [hle]; exact huniq

theorem postSplitPendingAndClear_erasedAbsEmptyVals {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω Ω₁ Ω₂ : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs} {pre suf : List GVal}
    {h_borrow : GHole} {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal}
    {targets : List GSplitPendingTarget}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hpipe_ne : ∀ t ∈ targets, t.pipeId ≠ aid)
    (hA : Ω.lookupAbs? aid = some A) (hA_vals : A.vals = pre ++ [.loanMut ℓ τ_in] ++ suf)
    (huniqA : Ω.UniqueAbsAt aid)
    (hnotInAbs : h_borrow.insideAbs = false)
    (hupd₁ : Ω.updateHole? h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.updateHole? (.inAbs aid pre.length .hole) (.ignored τ_in) = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.lookupAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
      A_pipe.waitsOn.contains aid = true)
    (hfree_end : τ_in.hasExplicitBorrowsGen = true ∨
      (v_gb.isSymBGen = true ∧
       ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧
         A_pipe.isImplicit = true ∧
         ∀ r ∈ t.R_reg, r ∈ A_pipe.regions ∧
           ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧ τ_in = .tvar tp.id))
    (hsplit_valid : (substGTySym θ τ_in).hasBorrows = true →
      ReorgGen.splitPendingValid tps θ Ω₂ (.inAbs aid pre.length .hole) ℓ τ_in v_gb targets) :
    ErasedAbsEmptyVals tps θ ((updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf)) := by
  have hnerA : A.isErased tps θ = false := by
    cases h : A.isErased tps θ
    · rfl
    · have hv := (her A (List.mem_of_find?_eq_some hA) h).1
      rw [hA_vals] at hv; simp at hv
  have huniq_bor := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
  have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hupd₁
  have huniq_loan₁ : (GHole.inAbs aid pre.length .hole).UniqueAbsIn Ω₁ := by
    dsimp only [GHole.UniqueAbsIn, GHole.absId?]
    dsimp only [GState.UniqueAbsAt]
    rw [updateHole?_insideAbs_false_abs hupd₁ hnotInAbs]; exact huniqA
  have her₂ := erasedAbsEmptyVals_updateHole? tps θ her₁ huniq_loan₁ hupd₂
  have hA₁ : Ω₁.lookupAbs? aid = some A := by
    dsimp only [GState.lookupAbs?]; rw [updateHole?_insideAbs_false_abs hupd₁ hnotInAbs]; exact hA
  have hΩ₂_eq := Option.some.inj (hupd₂.symm.trans (updateHole?_inAbs_mid_eq hA₁ hA_vals))
  have hA₂ : Ω₂.lookupAbs? aid = some { A with vals := pre ++ [.ignored τ_in] ++ suf } := by
    rw [hΩ₂_eq]; exact lookupAbs?_updateAbsVals_self hA₁ _
  have huniq₂_aid : Ω₂.UniqueAbsAt aid := by
    rw [hΩ₂_eq]; exact uniqueAbsAt_updateAbsVals huniq_loan₁ _
  have her_mid : ErasedAbsEmptyVals tps θ (updateGAbsListMulti tps Ω₂ targets v_gb τ_in) := by
    intro B hB hBer
    simp only [updateGAbsListMulti, List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩
    cases hf : targets.find? (fun t => t.pipeId == C.absId) with
    | none =>
      rw [hf] at hBer
      dsimp only [] at hBer ⊢; exact her₂ C hC hBer
    | some t =>
      rw [hf] at hBer
      dsimp only [] at hBer ⊢
      have ht : t ∈ targets := List.mem_of_find?_eq_some hf
      have hid : t.pipeId = C.absId := by simpa [beq_iff_eq] using List.find?_some hf
      have hCer : C.isErased tps θ = true := hBer
      cases hb : (substGTySym θ τ_in).hasBorrows
      · obtain ⟨_, _, hsplit_none⟩ := postSplit_free_targets_r_nil himp_uniq hb hfree_end
        obtain ⟨hpvals, hpprojs⟩ := hsplit_none t ht
        obtain ⟨hCv, hCp⟩ := her₂ C hC hCer
        obtain ⟨A_pipe, hlookPipe, huniqPipe, hprojsPipe, _⟩ := hpipes t ht
        have hCA := mem_uniqueAbsAt_eq hlookPipe huniqPipe hC hid.symm
        subst hCA
        refine ⟨by simp [hCv, hpvals], fun p hp => ?_⟩
        simp only [List.mem_append] at hp
        rcases hp with (hp | hp) | hp
        · exact hCp p (by rw [hprojsPipe]; exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hp))))
        · exact hCp p (by rw [hprojsPipe]; exact List.mem_append.mpr (Or.inr hp))
        · exact hpprojs p hp
      · obtain ⟨_, _, _, _, _, hpipes_ex, _⟩ := hsplit_valid hb
        obtain ⟨A_pipe, hlookPipe, hnerPipe, _⟩ := hpipes_ex t ht
        obtain ⟨_, hlookP2, huniqP2, _⟩ := hpipes t ht
        have huniqC := huniqP2
        have hCA := mem_uniqueAbsAt_eq hlookPipe huniqC hC hid.symm
        rw [hCA, hnerPipe] at hCer; cases hCer
  intro B hB hBer
  simp only [GState.updateAbsVals, List.mem_map] at hB
  rcases hB with ⟨C, hC, rfl⟩
  by_cases hEq : (C.absId == aid) = true
  · exfalso
    simp only [hEq, ↓reduceIte] at hBer
    have hlookMid : (updateGAbsListMulti tps Ω₂ targets v_gb τ_in).lookupAbs? aid =
        some { A with vals := pre ++ [.ignored τ_in] ++ suf } := by
      rw [updateGAbsListMulti_lookupAbs?_ne tps Ω₂ targets v_gb τ_in aid hpipe_ne]; exact hA₂
    have huniqMid := updateGAbsListMulti_uniqueAbsAt tps Ω₂ targets v_gb τ_in aid huniq₂_aid
    have hCA := mem_uniqueAbsAt_eq hlookMid huniqMid hC (beq_iff_eq.mp hEq)
    subst hCA
    have hAer : A.isErased tps θ = true := hBer
    rw [hnerA] at hAer; cases hAer
  · have hf : (C.absId == aid) = false := Bool.eq_false_iff.mpr hEq
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
    exact her_mid C hC hBer

theorem postSplitPendingAndClear_subst_itree {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    {Ω Ω₁ Ω₂ : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs} {pre suf : List GVal}
    {h_borrow : GHole} {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal}
    {targets : List GSplitPendingTarget}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (htargets_ne : targets ≠ [])
    (htargets_nd : (targets.map GSplitPendingTarget.pipeId).Nodup)
    (hpipe_ne : ∀ t ∈ targets, t.pipeId ≠ aid)
    (hA : Ω.lookupAbs? aid = some A) (hA_vals : A.vals = pre ++ [.loanMut ℓ τ_in] ++ suf)
    (huniqA : Ω.UniqueAbsAt aid)
    (hbor : Ω.lookupHole? h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = false) (hnotInAbs : h_borrow.insideAbs = false)
    (hsize : sizeEqBool v_gb.ty τ_in = true) (hty_gb : v_gb.ty.eqUpToRegions τ_in = true)
    (hsplit_ign : (splitPendingByTyGen tps (targets.flatMap GSplitPendingTarget.R_reg) v_gb τ_in).1 = .ignored τ_in)
    (hupd₁ : Ω.updateHole? h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.updateHole? (.inAbs aid pre.length .hole) (.ignored τ_in) = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.lookupAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
      A_pipe.waitsOn.contains aid = true)
    (hother_pend : ∀ B ∈ Ω₂.abs,
      ∀ p ∈ (match targets.find? (fun t => t.pipeId == B.absId) with
        | some t => t.pre_p ++ t.suf_p | none => B.projs),
        ¬ (p.isPendingProjBorrowsGen = true ∧
          (p.containsLoan ℓ = true ∨
            ∃ t ∈ targets, ∃ p' ∈ (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2,
              ∃ ℓ', p'.containsLoan ℓ' = true ∧ p.containsLoan ℓ' = true)))
    (hfree_end : τ_in.hasExplicitBorrowsGen = true ∨
      (v_gb.isSymBGen = true ∧
       ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧
         A_pipe.isImplicit = true ∧
         ∀ r ∈ t.R_reg, r ∈ A_pipe.regions ∧
           ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧ τ_in = .tvar tp.id))
    (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false)
    (hsplit_valid : (substGTySym θ τ_in).hasBorrows = true →
      ReorgGen.splitPendingValid tps θ Ω₂ (.inAbs aid pre.length .hole) ℓ τ_in v_gb targets)
    (htaint : (substGTySym θ τ_in).hasBorrows = true →
      ReorgGen.splitPendingTaintOk tps θ Ω₂ v_gb targets)
    (k_r : ContITree E R) :
    let Ω_c := substGState tps θ Ω
    let Ω_mid_c := postSplitPendingClearMidState tps θ Ω₂ aid pre suf τ_in v_gb targets
    let Ω_final_c := substGState tps θ ((updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf))
    let k_out := synthPostSplitPendingClearITree tps θ Ω aid pre.length h_borrow ℓ τ_in targets k_r
    LLBCSharp.ReorgITree Ω_c Ω_mid_c k_r k_out ∧
      LLBCSharp.StateRelITree Ω_mid_c Ω_final_c k_r k_r := by
  intro Ω_c Ω_mid_c Ω_final_c k_out
  have hnerA : A.isErased tps θ = false := by
    cases h : A.isErased tps θ
    · rfl
    · have hv := (her A (List.mem_of_find?_eq_some hA) h).1
      rw [hA_vals] at hv; simp at hv
  have hloan := lookupHole?_inAbs_mid hA hA_vals
  have hclean_loan := lookupHole?_some_isRootedClean hloan
  have hclean_bor := lookupHole?_some_isRootedClean hbor
  have huniq_loan : (GHole.inAbs aid pre.length .hole).UniqueAbsIn Ω := huniqA
  have huniq_bor := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
  have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hupd₁
  have huniq_loan₁ : (GHole.inAbs aid pre.length .hole).UniqueAbsIn Ω₁ := by
    dsimp only [GHole.UniqueAbsIn, GHole.absId?]
    dsimp only [GState.UniqueAbsAt]
    rw [updateHole?_insideAbs_false_abs hupd₁ hnotInAbs]; exact huniqA
  have her₂ := erasedAbsEmptyVals_updateHole? tps θ her₁ huniq_loan₁ hupd₂
  have hA₁ : Ω₁.lookupAbs? aid = some A := by
    dsimp only [GState.lookupAbs?]; rw [updateHole?_insideAbs_false_abs hupd₁ hnotInAbs]; exact hA
  have hΩ₂_eq := Option.some.inj (hupd₂.symm.trans (updateHole?_inAbs_mid_eq hA₁ hA_vals))
  have hA₂ : Ω₂.lookupAbs? aid = some { A with vals := pre ++ [.ignored τ_in] ++ suf } := by
    rw [hΩ₂_eq]; exact lookupAbs?_updateAbsVals_self hA₁ _
  have huniq₂_aid : Ω₂.UniqueAbsAt aid := by
    rw [hΩ₂_eq]; exact uniqueAbsAt_updateAbsVals huniq_loan₁ _
  have hupd₁_c : (substGState tps θ Ω).update (substGHole h_borrow)
      (.bot (.refMut 0 (substGVal θ v_gb).ty)) = some (substGState tps θ Ω₁) := by
    rw [substGState_eq_substGStateWith_false (fun _ => 0)]
    have hu := substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq_bor hupd₁
    have hbot : substGValWith false (fun _ => 0) θ (.bot (.refMut 0 v_gb.ty)) =
        .bot (.refMut 0 (substGVal θ v_gb).ty) := by
      simp [substGValWith, substGVal_ty]
    rw [hbot] at hu
    simpa [substGState_eq_substGStateWith_false (fun _ => 0)] using hu
  have hloan_c : Ω_c.lookup (.abs aid pre.length) = some (.loanMut ℓ (substGTySym θ τ_in)) := by
    dsimp only [Ω_c]
    rw [substGState_eq_substGStateWith_false (fun _ => 0)]
    simpa [substGHole, substGValHole, substGValWith] using
      substGStateWith_lookupHole? false (fun _ => 0) tps θ her hloan
  have hbor_c : Ω_c.lookup (substGHole h_borrow) = some (.borrowMut ℓ (substGVal θ v_gb)) := by
    dsimp only [Ω_c]
    rw [substGState_eq_substGStateWith_false (fun _ => 0)]
    have hb_l := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hbor
    dsimp only [substGValWith] at hb_l
    simpa [substGVal_eq_substGValWith_false (fun _ => 0)] using hb_l
  have hnb_bor_c : (substGHole h_borrow).insideBorrowedValue = false := by
    simpa [substGHole_insideBorrowedValue hclean_bor] using hnotInBor
  have hna_bor_c : (substGHole h_borrow).insideAbs = false := by
    simpa [substGHole_insideAbs hclean_bor] using hnotInAbs
  have huniq_loan_c : (LLBCSharp.Hole.abs aid pre.length).UniqueAbsIn Ω_c := by
    dsimp only [Ω_c]
    rw [substGState_eq_substGStateWith_false (fun _ => 0)]
    simpa [substGHole, substGValHole] using
      substGStateWith_uniqueAbsIn false (fun _ => 0) tps θ hclean_loan huniq_loan
  cases hb : (substGTySym θ τ_in).hasBorrows
  · have hmid_eq : Ω_mid_c = substGState tps θ (Ω₂.updateAbsVals aid (pre ++ [v_gb] ++ suf)) := by
      simp [Ω_mid_c, postSplitPendingClearMidState, hb]
    have hk_eq : k_out = LLBCSharp.applyReorgEndMutITree Ω_c (.abs aid pre.length) (substGHole h_borrow) k_r := by
      simp [k_out, synthPostSplitPendingClearITree, hb, Ω_c]
    rw [hmid_eq, hk_eq]
    obtain ⟨hsb, hregs_nil, _⟩ := postSplit_free_targets_r_nil himp_uniq hb hfree_end
    obtain ⟨σ_gb, τ_gb, rfl⟩ : ∃ σ_gb τ_gb, v_gb = .symB σ_gb τ_gb := by
      cases v_gb with
      | symB σ τ => exact ⟨σ, τ, rfl⟩
      | _ => simp [GVal.isSymBGen] at hsb
    have hR_any : (targets.flatMap GSplitPendingTarget.R_reg).any (fun r => τ_in.containsRegion tps r) = true := by
      dsimp only [splitPendingByTyGen] at hsplit_ign
      cases h_any : (targets.flatMap GSplitPendingTarget.R_reg).any (fun r => τ_in.containsRegion tps r)
      · rw [h_any] at hsplit_ign; simp at hsplit_ign
      · rfl
    obtain ⟨r_any, hr_mem, _⟩ := List.any_eq_true.mp hR_any
    obtain ⟨t₀, ht₀, hr₀⟩ := List.mem_flatMap.mp hr_mem
    obtain ⟨tp_id, rfl⟩ : ∃ tp_id, τ_in = .tvar tp_id := by
      rcases hfree_end with hexp | ⟨_, hfe⟩
      · exact absurd (hasExplicitBorrowsGen_imp_substGTySym θ hexp) (by simp [hb])
      · obtain ⟨_, _, _, hregs⟩ := hfe t₀ ht₀
        obtain ⟨_, tp, _, _, _, hτ_eq⟩ := hregs r_any hr₀
        exact ⟨tp.id, hτ_eq⟩
    have hτ_gb_eq : τ_gb = .tvar tp_id := gTy_eqUpToRegions_tvar_eq hty_gb
    subst hτ_gb_eq
    have hv_gb_c : substGVal θ (.symB σ_gb (.tvar tp_id)) = .sym σ_gb (substGTySym θ (.tvar tp_id)) := by
      simp [substGVal, substGValWith, hb]
    have hupd₂_end : Ω₁.updateHole? (.inAbs aid pre.length .hole) (.symB σ_gb (.tvar tp_id)) =
        some (Ω₂.updateAbsVals aid (pre ++ [.symB σ_gb (.tvar tp_id)] ++ suf)) := by
      rw [updateHole?_inAbs_mid_eq hA₁ hA_vals, hΩ₂_eq, updateAbsVals_twice]
    have hupd₂_c : (substGState tps θ Ω₁).update (.abs aid pre.length) (substGVal θ (.symB σ_gb (.tvar tp_id))) =
        some (substGState tps θ (Ω₂.updateAbsVals aid (pre ++ [.symB σ_gb (.tvar tp_id)] ++ suf))) := by
      rw [substGState_eq_substGStateWith_false (fun _ => 0), substGState_eq_substGStateWith_false (fun _ => 0)]
      simpa [substGHole, substGValHole, substGVal_eq_substGValWith_false (fun _ => 0)] using
        substGStateWith_updateHole? false (fun _ => 0) tps θ her₁ huniq_loan₁ hupd₂_end
    have hvalid_c : (substGVal θ (.symB σ_gb (.tvar tp_id))).canEndMutBor = true := by
      rw [hv_gb_c]; rfl
    have hsz_c : (substGVal θ (.symB σ_gb (.tvar tp_id))).sizeof = (substGTySym θ (.tvar tp_id)).sizeof :=
      substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsize)
    have hplain_c : (LLBCSharp.Hole.abs aid pre.length).insideAbs = true →
        (substGVal θ (.symB σ_gb (.tvar tp_id))).hasPlainTy (substGTySym θ (.tvar tp_id)) = true := by
      intro _; rw [hv_gb_c]; simp [LLBCSharp.Val.hasPlainTy]
    have hty_c : LLBCSharp.EqUpToRegions (LLBCSharp.stateValTy Ω_c (substGVal θ (.symB σ_gb (.tvar tp_id))))
        (substGTySym θ (.tvar tp_id)) := by
      simp [hv_gb_c, LLBCSharp.stateValTy]; exact .refl _
    have hnoPend_c : ∀ B_c ∈ Ω_c.abs, ∀ p_c ∈ B_c.projs,
        ¬ (p_c.isPendingProjBorrows = true ∧ p_c.containsLoan ℓ = true) := by
      intro B_c hB_c p_c hp_c ⟨hp_pb, hp_loan⟩
      dsimp only [Ω_c, substGState, substGStateWith] at hB_c
      rw [List.mem_filterMap] at hB_c
      obtain ⟨B, hB, hsubB⟩ := hB_c
      have hB_projs : B_c.projs = B.projs.filterMap (substGAbsProj? tps θ) := by
        unfold substGRegionAbsWith? at hsubB
        cases hBer : B.isErased tps θ <;> simp [hBer] at hsubB
        subst hsubB; rfl
      rw [hB_projs, List.mem_filterMap] at hp_c
      obtain ⟨p, hp, hsubp⟩ := hp_c
      have hp_gen : p.isPendingProjBorrowsGen = true ∧ p.containsLoan ℓ = true ∧
          ∃ τ' R', p = .pendingProjBorrows ℓ τ' R' ∧ R'.flatMap (mapRegion tps θ) ≠ [] := by
        cases p with
        | pendingProjBorrows ℓ' τ' R' =>
          dsimp only [substGAbsProj?] at hsubp
          cases hR : (R'.flatMap (mapRegion tps θ)).isEmpty
          · simp [hR] at hsubp; subst hsubp
            simp only [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hp_loan
            subst hp_loan
            exact ⟨rfl, by simp [GAbsProj.containsLoan], τ', R', rfl,
              by simpa [List.isEmpty_iff] using hR⟩
          · simp [hR] at hsubp
        | projLoans _ _ _ | projBorrows _ _ _ =>
          dsimp only [substGAbsProj?] at hsubp
          split at hsubp
          · cases hsubp
          · cases hsubp; simp [LLBCSharp.AbsProj.isPendingProjBorrows] at hp_pb
        | pendingProjLoans _ _ _ =>
          dsimp only [substGAbsProj?] at hsubp
          split at hsubp
          · cases hsubp
          · cases hsubp; simp [LLBCSharp.AbsProj.isPendingProjBorrows] at hp_pb
      have hB₁ : B ∈ Ω₁.abs := by rw [updateHole?_insideAbs_false_abs hupd₁ hnotInAbs]; exact hB
      have hB₂ : ∃ B₂ ∈ Ω₂.abs, B₂.absId = B.absId ∧ B₂.projs = B.projs := by
        rw [hΩ₂_eq]
        refine ⟨if B.absId == aid then { B with vals := pre ++ [.ignored (.tvar tp_id)] ++ suf } else B,
          List.mem_map.mpr ⟨B, hB₁, rfl⟩, ?_, ?_⟩
        · cases B.absId == aid <;> rfl
        · cases B.absId == aid <;> rfl
      obtain ⟨B₂, hB₂_mem, _, hB₂_projs⟩ := hB₂
      have hp₂ : p ∈ B₂.projs := hB₂_projs ▸ hp
      cases hf : targets.find? (fun t => t.pipeId == B₂.absId) with
      | none =>
        exact hother_pend B₂ hB₂_mem p (by rw [hf]; exact hp₂) ⟨hp_gen.1, Or.inl hp_gen.2.1⟩
      | some t =>
        have ht : t ∈ targets := List.mem_of_find?_eq_some hf
        have hid : t.pipeId = B₂.absId := by simpa [beq_iff_eq] using List.find?_some hf
        obtain ⟨A_pipe, hlookP, huniqP, hprojsP, _⟩ := hpipes t ht
        have hB₂_eq : B₂ = A_pipe := mem_uniqueAbsAt_eq hlookP huniqP hB₂_mem hid.symm
        rw [hB₂_eq, hprojsP] at hp₂
        simp only [List.mem_append, List.mem_singleton] at hp₂
        rcases hp₂ with (hp_pre | rfl) | hp_suf
        · exact hother_pend B₂ hB₂_mem p (by rw [hf]; exact List.mem_append.mpr (Or.inl hp_pre))
            ⟨hp_gen.1, Or.inl hp_gen.2.1⟩
        · obtain ⟨_, _, _, R', hp_r, hne_nil⟩ := hp_gen
          cases hp_r
          exact hne_nil (hregs_nil t ht)
        · exact hother_pend B₂ hB₂_mem p (by rw [hf]; exact List.mem_append.mpr (Or.inr hp_suf))
            ⟨hp_gen.1, Or.inl hp_gen.2.1⟩
    have hnonNested_c : (LLBCSharp.Hole.abs aid pre.length).insideAbs = true →
        ((substGTySym θ (.tvar tp_id)).hasBorrows && (substGTySym θ (.tvar tp_id)).nestedMutShapeOk) = false := by
      intro _; simp [hb]
    have hnotStatic_c : (LLBCSharp.Hole.abs aid pre.length).insideStaticAbs Ω_c = false := by
      dsimp only [Ω_c]
      rw [substGState_eq_substGStateWith_false (fun _ => 0)]
      have hg : (GHole.inAbs aid pre.length .hole).insideStaticAbs Ω = false := by
        dsimp only [GHole.insideStaticAbs, GHole.absId?, Option.bind_some]
        rw [hA]; exact hnotStatic
      exact substGHole_insideStaticAbs_false false (fun _ => 0) hnc
        (h := .inAbs aid pre.length .hole) rfl huniq_loan hg
    have hreorg : LLBCSharp.ReorgITree Ω_c (substGState tps θ (Ω₂.updateAbsVals aid (pre ++ [.symB σ_gb (.tvar tp_id)] ++ suf))) k_r
        (LLBCSharp.applyReorgEndMutITree Ω_c (.abs aid pre.length) (substGHole h_borrow) k_r) :=
      .endMutBorrow hloan_c hbor_c hnb_bor_c hna_bor_c hvalid_c hupd₁_c hupd₂_c
        hsz_c hplain_c huniq_loan_c hty_c hnoPend_c hnonNested_c hnotStatic_c
    refine ⟨hreorg, ?_⟩
    let S_end := Ω₂.updateAbsVals aid (pre ++ [.symB σ_gb (.tvar tp_id)] ++ suf)
    have hA_end : S_end.lookupAbs? aid = some { A with vals := pre ++ [.symB σ_gb (.tvar tp_id)] ++ suf } :=
      lookupAbs?_updateAbsVals_self hA₂ _
    have huniq_end : S_end.UniqueAbsAt aid := uniqueAbsAt_updateAbsVals huniq₂_aid _
    have hner_end : ({ A with vals := pre ++ [.symB σ_gb (.tvar tp_id)] ++ suf } : GRegionAbs).isErased tps θ = false :=
      hnerA
    rw [substGState_eq_substGStateWith_false (fun _ => 0)]
    obtain ⟨Ac, hsubAc, hupd_eq⟩ := substGStateWith_updateAbsVals false (fun _ => 0) tps θ hA_end huniq_end hner_end (pre ++ suf)
    have hfind_mid := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA_end hner_end
    dsimp only [] at hfind_mid
    rw [hsubAc] at hfind_mid
    have hid_A : A.absId = aid := by
      dsimp only [GState.lookupAbs?] at hA
      have hEq := List.find?_some hA
      exact beq_iff_eq.mp hEq
    have hid_Ac : Ac.absId = aid :=
      (substGRegionAbsWith?_absId false (fun _ => 0) tps θ _ hsubAc).trans hid_A
    have hAc_vals : Ac.vals = pre.map (substGVal θ) ++ [.sym σ_gb (substGTySym θ (.tvar tp_id))] ++ suf.map (substGVal θ) := by
      unfold substGRegionAbsWith? at hsubAc
      simp only [hner_end, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubAc
      rw [← hsubAc]
      simp [hv_gb_c, List.map_congr_left (fun (v : GVal) _ => (substGVal_eq_substGValWith_false (fun _ => 0) θ v).symm)]
    have hdrop_nil : Ac.vals.drop (pre ++ [GVal.symB σ_gb (GTy.tvar tp_id)] ++ suf).length = [] := by
      unfold substGRegionAbsWith? at hsubAc
      simp only [hner_end, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubAc
      rw [← hsubAc]; dsimp only []; rw [List.append_nil]
      exact List.drop_of_length_le (by simp)
    rw [hdrop_nil, List.append_nil] at hupd_eq
    have hfinal_eq : Ω_final_c = substGState tps θ (S_end.updateAbsVals aid (pre ++ suf)) := by
      dsimp only [Ω_final_c, S_end]
      rw [updateAbsVals_twice, updateGAbsListMulti_updateAbsVals_comm _ _ _ _ _ _ _ hpipe_ne]
      exact postSplit_updateGAbsListMulti_subst_eq himp_uniq hb hpipes hfree_end (Ω₂.updateAbsVals aid (pre ++ suf))
        (fun B hB t ht hBid => by
          obtain ⟨A_pipe, hlookP, huniqP, hprojsP, _⟩ := hpipes t ht
          have hne_aid : B.absId ≠ aid := hBid ▸ hpipe_ne t ht
          have hB₂ : B ∈ Ω₂.abs := by
            simp only [GState.updateAbsVals, List.mem_map] at hB
            rcases hB with ⟨C, hC, rfl⟩
            have hbf : (C.absId == aid) = false := by
              by_cases hCa : C.absId = aid
              · exfalso; apply hne_aid; simp [hCa]
              · exact beq_false_of_ne hCa
            simpa [hbf] using hC
          have hBeq := mem_uniqueAbsAt_eq hlookP huniqP hB₂ hBid
          rw [hBeq]; exact hprojsP)
    rw [show Ω_final_c = substGStateWith false (fun _ => 0) tps θ (S_end.updateAbsVals aid (pre ++ suf)) from by
      rw [hfinal_eq]; exact substGState_eq_substGStateWith_false (fun _ => 0) tps θ _]
    rw [hupd_eq]
    have hmap_pre : pre.map (substGValWith false (fun _ => 0) θ) = pre.map (substGVal θ) :=
      List.map_congr_left (fun (v : GVal) _ => (substGVal_eq_substGValWith_false (fun _ => 0) θ v).symm)
    have hmap_suf : suf.map (substGValWith false (fun _ => 0) θ) = suf.map (substGVal θ) :=
      List.map_congr_left (fun (v : GVal) _ => (substGVal_eq_substGValWith_false (fun _ => 0) θ v).symm)
    rw [List.map_append, hmap_pre, hmap_suf]
    have hres := LLBCSharp.StateRelITree.absClearValue (k_r := k_r) (hid_Ac ▸ hfind_mid) (by rfl) hAc_vals
      (hid_Ac ▸ substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq_end)
    rw [hid_Ac] at hres
    exact hres
  · have hmid_eq : Ω_mid_c = substGState tps θ (updateGAbsListMulti tps Ω₂ targets v_gb τ_in) := by
      simp [Ω_mid_c, postSplitPendingClearMidState, hb]
    have hk_eq : k_out = LLBCSharp.applyReorgSplitPendingMultiITree Ω_c (.abs aid pre.length) (substGHole h_borrow) ℓ
        (substGTySym θ τ_in) (targets.map (substGSplitPendingTarget tps θ)) k_r := by
      simp [k_out, synthPostSplitPendingClearITree, hb, Ω_c]
    rw [hmid_eq, hk_eq]
    rcases hsplit_valid hb with
      ⟨hdisj_c, hborTy_c, hcanSplit_c, hsp_outer, hup_eq, hpipes_ex,
        hsplitOK_c, hnoOtherPend_c, hnoOverlap_c, hnoPendNested_c⟩
    have hu₂_raw := substGStateWith_updateHole? false (fun _ => 0) tps θ her₁ huniq_loan₁ hupd₂
    change _ = some (substGState tps θ Ω₂) at hu₂_raw
    rw [show substGValWith false (fun _ => 0) θ _ = substGVal θ _ from rfl] at hu₂_raw
    have hupd₂_c : (substGState tps θ Ω₁).update (.abs aid pre.length)
        (LLBCSharp.splitPendingByTyDag ((targets.map (substGSplitPendingTarget tps θ)).flatMap
          LLBCSharp.SplitPendingTarget.R_reg) (substGVal θ v_gb) (substGTySym θ τ_in)).1 =
        some (substGState tps θ Ω₂) := by
      rw [← hsp_outer, hsplit_ign]
      simpa [substGHole, substGValHole, substGState_eq_substGStateWith_false (fun _ => 0)] using hu₂_raw
    have hpipes_c : ∀ tc ∈ targets.map (substGSplitPendingTarget tps θ), ∃ A_pipe,
        (substGState tps θ Ω₂).findAbs? tc.pipeId = some A_pipe ∧
        (substGState tps θ Ω₂).UniqueAbsAt tc.pipeId ∧
        A_pipe.projs = tc.pre_p ++ [.pendingProjBorrows ℓ (substGTySym θ τ_in) tc.R_reg] ++ tc.suf_p ∧
        (match (LLBCSharp.Hole.abs aid pre.length).root with
          | .abs absId _ => A_pipe.waitsOn.contains absId | _ => true) = true := by
      intro tc htc
      simp only [List.mem_map] at htc
      rcases htc with ⟨t, ht, rfl⟩
      obtain ⟨A_pipe, hlookPipe, huniqPipe, hprojsPipe, _⟩ := hpipes t ht
      obtain ⟨A_pipe', hlookPipe', hnerPipe, hregNE, hwaitsPipe⟩ := hpipes_ex t ht
      have hEqA : A_pipe' = A_pipe := by rw [hlookPipe] at hlookPipe'; cases hlookPipe'; rfl
      subst hEqA
      have hfind_c := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hlookPipe hnerPipe
      dsimp only [] at hfind_c
      cases hsubP : substGRegionAbsWith? false (fun _ => 0) tps θ
          ((Ω₂.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A_pipe' with
      | none => dsimp only [substGRegionAbsWith?] at hsubP; simp [hnerPipe] at hsubP
      | some Ap_c =>
        rw [hsubP] at hfind_c
        rw [← substGState_eq_substGStateWith_false (fun _ => 0)] at hfind_c
        refine ⟨Ap_c, hfind_c, ?_, ?_, ?_⟩
        · rw [substGState_eq_substGStateWith_false (fun _ => 0)]
          exact substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniqPipe
        · dsimp only [substGRegionAbsWith?] at hsubP
          simp only [hnerPipe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubP
          subst hsubP
          have hne : (List.flatMap (mapRegion tps θ) t.R_reg).isEmpty = false := by simpa using hregNE
          simp only [hprojsPipe, List.filterMap_append, List.filterMap_cons, substGSplitPendingTarget]
          rw [substGAbsProj?]
          simp [hne]
        · dsimp only [substGRegionAbsWith?] at hsubP
          simp only [hnerPipe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubP
          subst hsubP
          simpa [substGHole, substGValHole, LLBCSharp.Hole.root] using hwaitsPipe
    have hreorg : LLBCSharp.ReorgITree Ω_c (substGState tps θ (updateGAbsListMulti tps Ω₂ targets v_gb τ_in)) k_r
        (LLBCSharp.applyReorgSplitPendingMultiITree Ω_c (.abs aid pre.length) (substGHole h_borrow) ℓ
          (substGTySym θ τ_in) (targets.map (substGSplitPendingTarget tps θ)) k_r) := by
      rw [hup_eq, updateAbsListMultiKeepNoPureShr_eq_updateAbsListMulti _ _ _ _ (htaint hb)]
      exact .splitPendingMutBorrowMulti (by simp [htargets_ne])
        (by simpa [List.map_map, Function.comp_def, substGSplitPendingTarget] using htargets_nd)
        hdisj_c hloan_c rfl hbor_c hnb_bor_c hna_bor_c hborTy_c hcanSplit_c
        hupd₁_c hupd₂_c hpipes_c huniq_loan_c hsplitOK_c hnoOtherPend_c hnoOverlap_c hnoPendNested_c
    refine ⟨hreorg, ?_⟩
    let S_mid := updateGAbsListMulti tps Ω₂ targets v_gb τ_in
    have hA_mid : S_mid.lookupAbs? aid = some { A with vals := pre ++ [.ignored τ_in] ++ suf } := by
      dsimp only [S_mid]; rw [updateGAbsListMulti_lookupAbs?_ne tps Ω₂ targets v_gb τ_in aid hpipe_ne]; exact hA₂
    have huniq_mid : S_mid.UniqueAbsAt aid :=
      updateGAbsListMulti_uniqueAbsAt tps Ω₂ targets v_gb τ_in aid huniq₂_aid
    have hner_mid : ({ A with vals := pre ++ [.ignored τ_in] ++ suf } : GRegionAbs).isErased tps θ = false := hnerA
    rw [substGState_eq_substGStateWith_false (fun _ => 0)]
    obtain ⟨Ac, hsubAc, hupd_eq⟩ := substGStateWith_updateAbsVals false (fun _ => 0) tps θ hA_mid huniq_mid hner_mid (pre ++ suf)
    have hfind_mid := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA_mid hner_mid
    dsimp only [] at hfind_mid
    rw [hsubAc] at hfind_mid
    have hid_A : A.absId = aid := by
      dsimp only [GState.lookupAbs?] at hA
      have hEq := List.find?_some hA
      exact beq_iff_eq.mp hEq
    have hid_Ac : Ac.absId = aid :=
      (substGRegionAbsWith?_absId false (fun _ => 0) tps θ _ hsubAc).trans hid_A
    have hAc_vals : Ac.vals = pre.map (substGVal θ) ++ [.ignored (substGTySym θ τ_in)] ++ suf.map (substGVal θ) := by
      unfold substGRegionAbsWith? at hsubAc
      simp only [hner_mid, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubAc
      rw [← hsubAc]
      have hign' : substGVal θ (.ignored τ_in) = .ignored (substGTySym θ τ_in) := rfl
      simp [hign', List.map_congr_left (fun (v : GVal) _ => (substGVal_eq_substGValWith_false (fun _ => 0) θ v).symm)]
    have hdrop_nil : Ac.vals.drop (pre ++ [GVal.ignored τ_in] ++ suf).length = [] := by
      unfold substGRegionAbsWith? at hsubAc
      simp only [hner_mid, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubAc
      rw [← hsubAc]; dsimp only []; rw [List.append_nil]
      exact List.drop_of_length_le (by simp)
    rw [hdrop_nil, List.append_nil] at hupd_eq
    rw [show Ω_final_c = substGStateWith false (fun _ => 0) tps θ (S_mid.updateAbsVals aid (pre ++ suf)) from by
      dsimp only [Ω_final_c, S_mid]; exact substGState_eq_substGStateWith_false (fun _ => 0) tps θ _]
    rw [hupd_eq, ← hid_Ac]
    have hmap_pre : pre.map (substGValWith false (fun _ => 0) θ) = pre.map (substGVal θ) :=
      List.map_congr_left (fun (v : GVal) _ => (substGVal_eq_substGValWith_false (fun _ => 0) θ v).symm)
    have hmap_suf : suf.map (substGValWith false (fun _ => 0) θ) = suf.map (substGVal θ) :=
      List.map_congr_left (fun (v : GVal) _ => (substGVal_eq_substGValWith_false (fun _ => 0) θ v).symm)
    rw [List.map_append, hmap_pre, hmap_suf]
    exact .absClearValue (hid_Ac ▸ hfind_mid) (by rfl) hAc_vals
      (hid_Ac ▸ substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq_mid)

