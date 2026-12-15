import LeanDev.LLBCSharp.Generic.SubstInitFinalDagFanoutTop
import LeanDev.LLBCSharp.Generic.SubstPanicFanout
import LeanDev.LLBCSharp.Generic.SubstReorgFanoutTop
import LeanDev.LLBCSharp.Generic.SubstStmtHelpersFanout
import LeanDev.LLBCSharp.Generic.SubstStateRelFanoutMain
import LeanDev.LLBCSharp.Generic.SubstTop
import LeanDev.LLBCSharp.Generic.TaintFloor
import LeanDev.LinkedProgNested

/-!
# Top-Level Generic Fan-Out Borrow-Checking Substitution (`SubstTopFanout.lean`)

Assembles Stage 3b-3 end-to-end fan-out instantiation (`expandRefMut = false`, `loanOf = fun _ => 0`)
from generic `GenDeriv` / `BorrowChecksGen` (under `ValidTySubstMulti`, with ZERO `noShrBorrows`
guards) into concrete Stage 2b `LLBCSharp.BorrowChecksSemDag` and `BorrowChecksSafeNested`:
1. Hint-with-fallback pickers (`ReorgHint`, `RelHint`, `FinalHint`), initial state invariants, and
   explicit-only `ToAbsGen` fan-out lowering.
2. 2-step `postSplitPendingAndClear` fan-out lowering (`synthPostSplitPendingClearITreeFanout`,
   `postSplitPendingAndClear_substFanout_itree`).
3. Generic `noPureShr` taint-floor lifting (`taintGStateAbsIds`, `taintStateRelGen_fanout`, and
   `substGStateFanout_taintGStateAbsIds`) bridging `substGStateFanout` to `TaintFloor.taintAbsIds`
   and `TaintFloor.taintAllNoPureShr`.
4. Mutual statement lowering (`synthSymEvalStmtGenITreeFanout`, `symEvalStmtGen_validFanout`,
   `symEvalStmtGen_taintAbsIds_substFanout_itree`, `symEvalStmtGen_substFanout_itree`).
5. Top-level Stage 2b DAG exports (`FunDeclDagSubstWFFanout`, `GenDerivDagExitValidFanout`,
   `synthGenFnSemDagFanout`, `borrowChecksSemDag_of_genDeriv_dag_fanout_with`,
   `borrowChecksSafeNested_of_genDeriv_dag_fanout_with`).
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.ITree
attribute [local simp] taintGStateAbsIds_lookupAbs? taintGStateAbsIds_uniqueAbsAt

/-! ## Section 1: Hint-with-Fallback Pickers, Initial Invariants, & Region Helpers -/

def initExternOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} :
    InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀ →
      InitExternGenList gfd.tyParams (GState.mk [] [] 0 0 0) (gfd.params.map Prod.snd) A_ext P_ext M_ext
  | .mk (hext := hext) .. => hext

private theorem list_eq_singleton_headD_top {α : Type _} :
    ∀ (xs : List α) (d : α), xs.length = 1 → [xs.headD d] = xs
  | [_], _, _ => rfl

private theorem implicitRegion_eq_of_id_nodup_fan {tps : List TyParamDecl}
    (hnd : (tps.map TyParamDecl.id).Nodup) :
    ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion := by
  induction tps with
  | nil => intro _ h₁; cases h₁
  | cons hd tl ih =>
    intro tp₁ h₁ tp₂ h₂ hid
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact absurd ⟨tp₂, h₂', hid.symm⟩ hnd.1
    · exact absurd ⟨tp₁, h₁', hid⟩ hnd.1
    · exact ih hnd.2 tp₁ h₁' tp₂ h₂' hid

private theorem projOutputGen_erased_none_fan {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} :
    ∀ {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      ∀ r, mapRegion tps θ r = [] →
        (∀ p ∈ P r, substGAbsProj? tps θ p = none) ∧
        (∀ p ∈ M r, substGAbsProj? tps θ p = none)
  | _, _, _, _, _, .symbolic _ _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, _, .shared _ _ _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, _, .mutPlain _ _ _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, _, .symProjAdt _ _ _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, _, .pair h₀ h₁ _, r, hnil => by
    have r₀ := projOutputGen_erased_none_fan h₀ r hnil
    have r₁ := projOutputGen_erased_none_fan h₁ r hnil
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.1 p h
      · exact r₁.1 p h
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.2 p h
      · exact r₁.2 p h
  | _, _, _, _, _, .mutNestedTvar (r_tp := r_tp) _ _ _ _ _ _, r, hnil => by
    constructor <;> intro p hp <;> dsimp only at hp
    · by_cases h : r == r_tp
      · simp only [h, ↓reduceIte, List.mem_singleton] at hp; subst hp
        have heq := beq_iff_eq.mp h; subst heq; simp [substGAbsProj?, hnil]
      · simp [h] at hp
    · by_cases h : r == r_tp
      · simp only [h, ↓reduceIte, List.mem_singleton] at hp; subst hp
        have heq := beq_iff_eq.mp h; subst heq; simp [substGAbsProj?, hnil]
      · simp [h] at hp
  | _, _, _, _, _, .symProjTvar (r_tp := r_tp) _ _ _ _, r, hnil => by
    refine ⟨fun _ h => by simp at h, fun p hp => ?_⟩
    dsimp only at hp
    by_cases h : r == r_tp
    · simp only [h, ↓reduceIte, List.mem_singleton] at hp; subst hp
      have heq := beq_iff_eq.mp h; subst heq; simp [substGAbsProj?, hnil]
    · simp [h] at hp

private theorem projOutputGenList_erased_none_fan {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} :
    ∀ {τs : List GTy} {vs : List GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGenList tps Ω τs vs A P M →
      ∀ r, mapRegion tps θ r = [] →
        (∀ p ∈ P r, substGAbsProj? tps θ p = none) ∧
        (∀ p ∈ M r, substGAbsProj? tps θ p = none)
  | _, _, _, _, _, .nil, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, _, .cons hh ht _, r, hnil => by
    have r₀ := projOutputGen_erased_none_fan hh r hnil
    have r₁ := projOutputGenList_erased_none_fan ht r hnil
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.1 p h
      · exact r₁.1 p h
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.2 p h
      · exact r₁.2 p h

private theorem initExternGen_erased_none_fan {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} :
    ∀ {τ : GTy} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGen tps Ω τ A P M →
      ∀ r, mapRegion tps θ r = [] →
        (∀ p ∈ P r, substGAbsProj? tps θ p = none) ∧
        (∀ p ∈ M r, substGAbsProj? tps θ p = none)
  | _, _, _, _, .symbolic _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, .shared _ _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, .mutPlain _ _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, .pair h₀ h₁ _ _, r, hnil => by
    have r₀ := initExternGen_erased_none_fan h₀ r hnil
    have r₁ := initExternGen_erased_none_fan h₁ r hnil
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.1 p h
      · exact r₁.1 p h
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.2 p h
      · exact r₁.2 p h
  | _, _, _, _, .mutNestedTvar (r_tp := r_tp) _ _ _ _ _ _, r, hnil => by
    constructor <;> intro p hp <;> dsimp only at hp
    · by_cases h : r == r_tp
      · simp only [h, ↓reduceIte, List.mem_singleton] at hp; subst hp
        have heq := beq_iff_eq.mp h; subst heq; simp [substGAbsProj?, hnil]
      · simp [h] at hp
    · by_cases h : r == r_tp
      · simp only [h, ↓reduceIte, List.mem_singleton] at hp; subst hp
        have heq := beq_iff_eq.mp h; subst heq; simp [substGAbsProj?, hnil]
      · simp [h] at hp
  | _, _, _, _, .symProjTvar (r_tp := r_tp) _ _ _ _, r, hnil => by
    refine ⟨fun _ h => by simp at h, fun p hp => ?_⟩
    dsimp only at hp
    by_cases h : r == r_tp
    · simp only [h, ↓reduceIte, List.mem_singleton] at hp; subst hp
      have heq := beq_iff_eq.mp h; subst heq; simp [substGAbsProj?, hnil]
    · simp [h] at hp
  | _, _, _, _, .symProjAdt _ _ _, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

private theorem initExternGenList_erased_none_fan {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} :
    ∀ {τs : List GTy} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      InitExternGenList tps Ω τs A P M →
      ∀ r, mapRegion tps θ r = [] →
        (∀ p ∈ P r, substGAbsProj? tps θ p = none) ∧
        (∀ p ∈ M r, substGAbsProj? tps θ p = none)
  | _, _, _, _, .nil, _, _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | _, _, _, _, .cons hh ht _ _, r, hnil => by
    have r₀ := initExternGen_erased_none_fan hh r hnil
    have r₁ := initExternGenList_erased_none_fan ht r hnil
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.1 p h
      · exact r₁.1 p h
    · rcases List.mem_append.mp hp with h | h
      · exact r₀.2 p h
      · exact r₁.2 p h

theorem initSymGen_erasedAbsEmptyVals_fan {gfd : GFunDecl} {θ : TySubst}
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀) :
    ErasedAbsEmptyVals gfd.tyParams θ Ω₀ := by
  cases hinit with
  | @mk _ _ _ _ _ _ _ _ _ _ _ _ _ hext hparams _ _ hA_in hΩ _ _ _ _ _ =>
  have habs_nil_bind : ∀ (ps : List (LLBC.Var × GVal)) (Ω : GState),
      Ω.abs = [] → (Ω.bindVars ps).abs = [] := by
    intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindVars, GState.setIdent]
  have habs_nil_bot : ∀ (ps : List (LLBC.Var × GTy)) (Ω : GState),
      Ω.abs = [] → (Ω.bindBotVars ps).abs = [] := by
    intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindBotVars, GState.setIdent]
  have hbase : ((({ } : GState).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
      gfd.locals).abs = [] :=
    habs_nil_bot _ _ (habs_nil_bind _ _ rfl)
  intro B hB hBer
  rw [hΩ] at hB
  dsimp only [GState.pushAbsList, GState.setIdent] at hB
  rw [hbase, List.nil_append, hA_in, List.mem_append] at hB
  rcases hB with hB | hB_st
  · dsimp only [buildGenAbsList] at hB
    rw [List.mem_append] at hB
    rcases hB with hB | hB
    · rw [List.mem_map] at hB
      rcases hB with ⟨⟨_, _⟩, _, rfl⟩
      simp [GRegionAbs.isErased] at hBer
    · rw [List.mem_flatMap] at hB
      rcases hB with ⟨r_tp, _, hmem⟩
      have hnil_of_er : ∀ B' : GRegionAbs, B'.regions = [r_tp] →
          B'.isErased gfd.tyParams θ = true → mapRegion gfd.tyParams θ r_tp = [] := by
        intro B' hreg her
        dsimp only [GRegionAbs.isErased] at her
        rw [Bool.and_eq_true, hreg, List.flatMap_cons, List.flatMap_nil, List.append_nil] at her
        cases hmr : mapRegion gfd.tyParams θ r_tp
        · rfl
        · rw [hmr] at her; cases her.2
      split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      · subst hmem
        have hnil := hnil_of_er _ rfl hBer
        have he1 := (initExternGenList_erased_none_fan hext r_tp hnil).2
        have ho1 := (projOutputGenList_erased_none_fan hparams r_tp hnil).2
        refine ⟨rfl, fun p hp => ?_⟩
        simp only [List.flatMap_nil, List.append_nil] at hp
        rcases List.mem_append.mp hp with h | h
        · exact he1 p h
        · exact ho1 p h
      · rcases hmem with rfl | rfl
        · have hnil := hnil_of_er _ rfl hBer
          have he1 := (initExternGenList_erased_none_fan hext r_tp hnil).1
          have ho1 := (projOutputGenList_erased_none_fan hparams r_tp hnil).1
          refine ⟨rfl, fun p hp => ?_⟩
          simp only [List.flatMap_nil, List.append_nil] at hp
          rcases List.mem_append.mp hp with h | h
          · exact he1 p h
          · exact ho1 p h
        · have hnil := hnil_of_er _ rfl hBer
          have he1 := (initExternGenList_erased_none_fan hext r_tp hnil).2
          have ho1 := (projOutputGenList_erased_none_fan hparams r_tp hnil).2
          refine ⟨rfl, fun p hp => ?_⟩
          simp only [List.flatMap_nil, List.append_nil] at hp
          rcases List.mem_append.mp hp with h | h
          · exact he1 p h
          · exact ho1 p h
  · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hB_st
    simp [GRegionAbs.isErased] at hBer

private theorem getD_find?_mem_of_zip_eq {xs : List LLBCSharp.AbsId} {ys : List LLBC.RegionVar}
    (hlen : xs.length = ys.length) (r : LLBC.RegionVar) (hr : r ∈ ys) :
    (((xs.zip ys).find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hlen hr
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.find?_cons]
      cases hy : (y == r)
      · dsimp only
        rcases List.mem_cons.mp hr with rfl | hr'
        · simp at hy
        · exact List.mem_cons_of_mem x (ih hlen hr')
      · exact List.mem_cons_self

private theorem mem_buildGenAbsList_absId_subset {gfd : GFunDecl}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    {A_main : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_pipe M_imp : LLBC.RegionVar → List GAbsProj}
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    {A : GRegionAbs} (hA : A ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp) :
    A.absId ∈ absIds ++ pipeIds ++ mainImpIds := by
  dsimp only [buildGenAbsList] at hA
  rw [List.mem_append] at hA
  rcases hA with h | h
  · rw [List.mem_map] at h
    rcases h with ⟨⟨aid, _⟩, hmem, rfl⟩
    exact List.mem_append_left _ (List.mem_append_left _ (List.of_mem_zip hmem).1)
  · rw [List.mem_flatMap] at h
    rcases h with ⟨r_tp, hr, hmem⟩
    have hlen_i : (gfd.implicitRegions.map Prod.snd).length = gfd.implicitRegions.length := by simp
    split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    · subst hmem
      exact List.mem_append_right _ (getD_find?_mem_of_zip_eq (hlenImp.trans hlen_i.symm) r_tp hr)
    · rcases hmem with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_right _
          (getD_find?_mem_of_zip_eq (hlenPipe.trans hlen_i.symm) r_tp hr))
      · exact List.mem_append_right _ (getD_find?_mem_of_zip_eq (hlenImp.trans hlen_i.symm) r_tp hr)

theorem initSymGen_map_absId_nodup_fan {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀) :
    (Ω₀.abs.map GRegionAbs.absId).Nodup := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId hlenAbs hlenPipe hlenImp hnodupAll _ hnodupRegs
      _ _ _ _ hA_in hΩ hstaticDisj _ _ _ _ =>
  have habs_nil_bind : ∀ (ps : List (LLBC.Var × GVal)) (Ω : GState),
      Ω.abs = [] → (Ω.bindVars ps).abs = [] := by
    intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindVars, GState.setIdent]
  have habs_nil_bot : ∀ (ps : List (LLBC.Var × GTy)) (Ω : GState),
      Ω.abs = [] → (Ω.bindBotVars ps).abs = [] := by
    intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindBotVars, GState.setIdent]
  have hbase : ((({ } : GState).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
      gfd.locals).abs = [] :=
    habs_nil_bot _ _ (habs_nil_bind _ _ rfl)
  rw [hΩ]
  dsimp only [GState.pushAbsList, GState.setIdent]
  rw [hbase, List.nil_append, hA_in, List.map_append, List.nodup_append]
  suffices hbuild_nd : ((buildGenAbsList gfd absIds pipeIds mainImpIds
      (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
      (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r)).map GRegionAbs.absId).Nodup by
    refine ⟨hbuild_nd, by cases (A_out LLBCSharp.staticRegion).1 <;> simp [mkStaticOutGAbs_cons], ?_⟩
    intro x hx y hy heq
    subst heq
    obtain ⟨B₁, hB₁, rfl⟩ := List.mem_map.mp hx
    obtain ⟨B₂, hB₂, hBeq⟩ := List.mem_map.mp hy
    obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hB₂
    dsimp only at hBeq
    exact hstaticDisj (hBeq ▸ mem_buildGenAbsList_absId_subset hlenPipe hlenImp hB₁)
  have hnd1 : (absIds ++ pipeIds).Nodup := (List.nodup_append.mp hnodupAll).1
  have hnd_all : (absIds.Nodup ∧ pipeIds.Nodup ∧ (∀ a ∈ absIds, ∀ p ∈ pipeIds, a ≠ p)) ∧
      mainImpIds.Nodup ∧ (∀ x ∈ absIds ++ pipeIds, ∀ m ∈ mainImpIds, x ≠ m) :=
    ⟨List.nodup_append.mp hnd1, (List.nodup_append.mp hnodupAll).2⟩
  have hnd_imps : (gfd.implicitRegions.map Prod.snd).Nodup :=
    (List.nodup_append.mp hnodupRegs).2.1
  dsimp only [buildGenAbsList]
  simp only [List.flatMap_nil, List.append_nil]
  rw [List.map_append, List.nodup_append]
  have hlen_pi : pipeIds.length = (gfd.implicitRegions.map Prod.snd).length := by simpa using hlenPipe
  have hlen_mi : mainImpIds.length = (gfd.implicitRegions.map Prod.snd).length := by simpa using hlenImp
  have hmem_getD_uniq : ∀ {ids : List LLBCSharp.AbsId} {rs : List LLBC.RegionVar}
      (hlen : ids.length = rs.length) (hnd_rs : rs.Nodup) {r₁ r₂ : LLBC.RegionVar},
      r₁ ∈ rs → r₂ ∈ rs →
      (((ids.zip rs).find? (fun p => p.2 == r₁)).map Prod.fst).getD 0 =
        (((ids.zip rs).find? (fun p => p.2 == r₂)).map Prod.fst).getD 0 →
      ids.Nodup → r₁ = r₂ := by
    intro ids rs hlen hnd_rs r₁ r₂ hr₁ hr₂ heq hnd_ids
    induction ids generalizing rs with
    | nil => cases rs <;> cases hlen <;> cases hr₁
    | cons x xs ih =>
      cases rs with
      | nil => cases hlen
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.nodup_cons] at hnd_rs hnd_ids
        simp only [List.zip_cons_cons, List.find?_cons] at heq
        rcases List.mem_cons.mp hr₁ with rfl | hr₁' <;> rcases List.mem_cons.mp hr₂ with rfl | hr₂'
        · rfl
        · have hne : (r₁ == r₂) = false := beq_false_of_ne (fun h => hnd_rs.1 (h ▸ hr₂'))
          simp only [beq_self_eq_true, Option.map_some, Option.getD_some, hne] at heq
          have hm := getD_find?_mem_of_zip_eq hlen r₂ hr₂'
          exact absurd (heq ▸ hm) hnd_ids.1
        · have hne : (r₂ == r₁) = false := beq_false_of_ne (fun h => hnd_rs.1 (h ▸ hr₁'))
          simp only [beq_self_eq_true, Option.map_some, Option.getD_some, hne] at heq
          have hm := getD_find?_mem_of_zip_eq hlen r₁ hr₁'
          exact absurd (heq.symm ▸ hm) hnd_ids.1
        · have hne₁ : (y == r₁) = false := beq_false_of_ne (fun h => hnd_rs.1 (h ▸ hr₁'))
          have hne₂ : (y == r₂) = false := beq_false_of_ne (fun h => hnd_rs.1 (h ▸ hr₂'))
          simp only [hne₁, hne₂] at heq
          exact ih hlen hnd_rs.2 hr₁' hr₂' heq hnd_ids.2
  have himp_elt_mem : ∀ (r_tp : LLBC.RegionVar) (B : GRegionAbs),
      B ∈ (if ((gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
            ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst)).isEmpty then
            [{ absId := (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                (fun p => p.2 == r_tp)).map Prod.fst).getD 0,
               regions := [r_tp], vals := [], projs := M_ext r_tp ++ M_out r_tp,
               waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }]
          else
            [{ absId := (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                (fun p => p.2 == r_tp)).map Prod.fst).getD 0,
               regions := [r_tp], vals := [], projs := P_ext r_tp ++ P_out r_tp,
               waitsOn := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
                 ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst),
               edgeOutIds := [(((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                 (fun p => p.2 == r_tp)).map Prod.fst).getD 0],
               isImplicit := true, isPipe := true },
             { absId := (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                (fun p => p.2 == r_tp)).map Prod.fst).getD 0,
               regions := [r_tp], vals := [], projs := M_ext r_tp ++ M_out r_tp,
               waitsOn := [(((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                 (fun p => p.2 == r_tp)).map Prod.fst).getD 0],
               edgeOutIds := [], isImplicit := true, isPipe := false }]) →
      (r_tp ∈ gfd.implicitRegions.map Prod.snd → B.absId ∈ pipeIds ++ mainImpIds) ∧
      (B.absId = (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0 ∨
       B.absId = (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0) := by
    intro r_tp B hB
    by_cases hempty : ((gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
        ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst)).isEmpty = true
    · simp only [hempty, ↓reduceIte, List.mem_singleton] at hB
      subst hB
      exact ⟨fun hr => List.mem_append_right _ (getD_find?_mem_of_zip_eq hlen_mi r_tp hr), Or.inr rfl⟩
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact ⟨fun hr => List.mem_append_left _ (getD_find?_mem_of_zip_eq hlen_pi r_tp hr), Or.inl rfl⟩
      · exact ⟨fun hr => List.mem_append_right _ (getD_find?_mem_of_zip_eq hlen_mi r_tp hr), Or.inr rfl⟩
  have himp_nodup : ∀ (rs : List LLBC.RegionVar), rs.Nodup →
      (∀ r ∈ rs, r ∈ gfd.implicitRegions.map Prod.snd) →
      ((rs.flatMap fun r_tp =>
        if ((gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
            ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst)).isEmpty then
          [{ absId := (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
              (fun p => p.2 == r_tp)).map Prod.fst).getD 0,
             regions := [r_tp], vals := [], projs := M_ext r_tp ++ M_out r_tp,
             waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }]
        else
          [{ absId := (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find?
              (fun p => p.2 == r_tp)).map Prod.fst).getD 0,
             regions := [r_tp], vals := [], projs := P_ext r_tp ++ P_out r_tp,
             waitsOn := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
               ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst),
             edgeOutIds := [(((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
               (fun p => p.2 == r_tp)).map Prod.fst).getD 0],
             isImplicit := true, isPipe := true },
           { absId := (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
              (fun p => p.2 == r_tp)).map Prod.fst).getD 0,
             regions := [r_tp], vals := [], projs := M_ext r_tp ++ M_out r_tp,
             waitsOn := [(((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find?
               (fun p => p.2 == r_tp)).map Prod.fst).getD 0],
             edgeOutIds := [], isImplicit := true, isPipe := false }])
        |>.map GRegionAbs.absId).Nodup := by
    intro rs hnd_rs hsub
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.nodup_cons] at hnd_rs
      have ih' := ih hnd_rs.2 (fun x hx => hsub x (List.mem_cons_of_mem r hx))
      have hr : r ∈ gfd.implicitRegions.map Prod.snd := hsub r List.mem_cons_self
      rw [List.flatMap_cons, List.map_append, List.nodup_append]
      refine ⟨?_, ih', ?_⟩
      · by_cases hempty : ((gfd.outerRegionsOfImplicit r).filterMap (fun ρ =>
            ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst)).isEmpty = true
        · simp [hempty]
        · simp only [hempty, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
          have hp := getD_find?_mem_of_zip_eq hlen_pi r hr
          have hm := getD_find?_mem_of_zip_eq hlen_mi r hr
          exact ⟨fun h => hnd_all.2.2 _ (List.mem_append_right _ hp) _ hm h, List.not_mem_nil⟩
      · intro x hx y hy heq
        subst heq
        rw [List.mem_map] at hx hy
        obtain ⟨B₁, hB₁, rfl⟩ := hx
        obtain ⟨B₂, hB₂, hBeq⟩ := hy
        rw [List.mem_flatMap] at hB₂
        obtain ⟨r', hr', hB₂'⟩ := hB₂
        have hr'_imp := hsub r' (List.mem_cons_of_mem r hr')
        rcases (himp_elt_mem r B₁ hB₁).2 with h1p | h1m <;>
          rcases (himp_elt_mem r' B₂ hB₂').2 with h2p | h2m
        · have heq_r : r = r' := hmem_getD_uniq hlen_pi hnd_imps hr hr'_imp
            (h1p.symm.trans (hBeq.symm.trans h2p)) hnd_all.1.2.1
          exact hnd_rs.1 (heq_r ▸ hr')
        · have hp := h1p ▸ getD_find?_mem_of_zip_eq hlen_pi r hr
          have hm := h2m ▸ getD_find?_mem_of_zip_eq hlen_mi r' hr'_imp
          exact hnd_all.2.2 _ (List.mem_append_right _ hp) _ hm hBeq.symm
        · have hm := h1m ▸ getD_find?_mem_of_zip_eq hlen_mi r hr
          have hp := h2p ▸ getD_find?_mem_of_zip_eq hlen_pi r' hr'_imp
          exact hnd_all.2.2 _ (List.mem_append_right _ hp) _ hm hBeq
        · have heq_r : r = r' := hmem_getD_uniq hlen_mi hnd_imps hr hr'_imp
            (h1m.symm.trans (hBeq.symm.trans h2m)) hnd_all.2.1
          exact hnd_rs.1 (heq_r ▸ hr')
  have hmap_exp : ∀ (ids : List LLBCSharp.AbsId) (regs : List LLBC.RegionVar),
      ids.length = regs.length →
      ((ids.zip regs).map fun p =>
        ({ absId := p.1, regions := [p.2], vals := (A_ext p.2).1 ++ (A_out p.2).1,
           projs := (A_ext p.2).2 ++ (A_out p.2).2,
           edgeOutIds := (gfd.implicitRegions.map Prod.snd |>.filter
             (fun r_in => (gfd.outerRegionsOfImplicit r_in).contains p.2)).filterMap
               (fun r_in => ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                 (fun q => q.2 == r_in)).map Prod.fst) } : GRegionAbs)).map GRegionAbs.absId = ids := by
    intro ids; induction ids with
    | nil => intros; rfl
    | cons a xs ih =>
      intro regs hlen
      cases regs with
      | nil => cases hlen
      | cons r rs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.zip_cons_cons, List.map_cons]
        exact congrArg (a :: ·) (ih rs hlen)
  refine ⟨?_, himp_nodup _ hnd_imps (fun _ h => h), ?_⟩
  · rw [hmap_exp absIds gfd.regions hlenAbs]
    exact hnd_all.1.1
  · intro x hx y hy heq
    subst heq
    rw [List.mem_map] at hx hy
    obtain ⟨B₁, hB₁, rfl⟩ := hx
    obtain ⟨B₂, hB₂, hBeq⟩ := hy
    rw [List.mem_map] at hB₁
    obtain ⟨⟨aid₁, r₁⟩, hmem₁, rfl⟩ := hB₁
    have hx_abs := (List.of_mem_zip hmem₁).1
    rw [List.mem_flatMap] at hB₂
    obtain ⟨r', hr', hB₂'⟩ := hB₂
    have hy_pm := (himp_elt_mem r' B₂ hB₂').1 hr'
    have hB₁_id : B₂.absId = aid₁ := hBeq
    rw [← hB₁_id] at hx_abs
    rcases List.mem_append.mp hy_pm with hp | hm
    · exact hnd_all.1.2.2 _ hx_abs _ hp rfl
    · exact hnd_all.2.2 _ (List.mem_append_left _ hx_abs) _ hm rfl

theorem initSymGen_uniqueAbsAt_fan {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀) :
    ∀ aid, Ω₀.UniqueAbsAt aid := by
  have hnd := initSymGen_map_absId_nodup_fan hinit
  intro aid
  dsimp only [GState.UniqueAbsAt]
  have hle : ∀ (xs : List GRegionAbs), (xs.map GRegionAbs.absId).Nodup →
      (xs.filter (·.absId == aid)).length ≤ 1 := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons B Bs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hxs
      rw [List.filter_cons]
      cases hb : (B.absId == aid)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hxs.2
      · have hnone : Bs.filter (·.absId == aid) = [] := by
          rw [List.filter_eq_nil_iff]
          intro C hC hc
          exact hxs.1 ⟨C, hC, (beq_iff_eq.mp hc).trans (beq_iff_eq.mp hb).symm⟩
        simp [hnone]
  exact hle _ hnd

private theorem pipePairsAdjacent_flatMap_top {α : Type _} (f : α → List GRegionAbs) :
    ∀ (xs : List α), xs.Nodup →
      (∀ x ∈ xs, PipePairsAdjacent (f x)) →
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ B ∈ f x, ∀ A ∈ f y, isFanoutPipeMainPair B A = false) →
      PipePairsAdjacent (xs.flatMap f)
  | [], _, _, _ => fun _ _ _ _ _ h _ => by cases h
  | x :: xs, hnd, hf, hcross => by
    simp only [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    refine pipePairsAdjacent_append_right (hf x List.mem_cons_self)
      (pipePairsAdjacent_flatMap_top f xs hnd.2 (fun y hy => hf y (List.mem_cons_of_mem x hy))
        (fun y hy z hz hne => hcross y (List.mem_cons_of_mem x hy) z (List.mem_cons_of_mem x hz) hne)) ?_
    intro B hB A hA
    rw [List.mem_flatMap] at hA
    obtain ⟨y, hy, hAy⟩ := hA
    have hxy : x ≠ y := fun h => hnd.1 (h ▸ hy)
    exact hcross x List.mem_cons_self y (List.mem_cons_of_mem x hy) hxy B hB A hAy

theorem initSymGen_pipePairsAdjacent_fan {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀) :
    PipePairsAdjacent Ω₀.abs := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId _ _ _ _ _ hnodupRegs _ _ _ _ hA_in hΩ _ _ _ _ _ =>
  have habs_nil_bind : ∀ (ps : List (LLBC.Var × GVal)) (Ω : GState),
      Ω.abs = [] → (Ω.bindVars ps).abs = [] := by
    intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindVars, GState.setIdent]
  have habs_nil_bot : ∀ (ps : List (LLBC.Var × GTy)) (Ω : GState),
      Ω.abs = [] → (Ω.bindBotVars ps).abs = [] := by
    intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindBotVars, GState.setIdent]
  have hbase : ((({ } : GState).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
      gfd.locals).abs = [] :=
    habs_nil_bot _ _ (habs_nil_bind _ _ rfl)
  rw [hΩ]
  dsimp only [GState.pushAbsList, GState.setIdent]
  rw [hbase, List.nil_append, hA_in]
  refine pipePairsAdjacent_append_right ?_ ?_ ?_
  · dsimp only [buildGenAbsList]
    refine pipePairsAdjacent_append_right ?_ ?_ ?_
    · intro i j _ B₁ B₃ h1 h3
      obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h1)
      simp [isFanoutPipeMainPair]
    · have hnd_imps : (gfd.implicitRegions.map Prod.snd).Nodup :=
        (List.nodup_append.mp hnodupRegs).2.1
      refine pipePairsAdjacent_flatMap_top _ _ hnd_imps ?_ ?_
      · intro r_tp _ i j hij B₁ B₃ h1 h3
        by_cases hempty : ((gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
            ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst)).isEmpty = true
        · simp only [hempty, ↓reduceIte] at h1 h3
          rw [List.getElem?_eq_some_iff] at h1 h3
          obtain ⟨hi, _⟩ := h1; obtain ⟨hj, _⟩ := h3
          simp at hi hj; omega
        · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at h1 h3
          rw [List.getElem?_eq_some_iff] at h1 h3
          obtain ⟨hi, _⟩ := h1; obtain ⟨hj, _⟩ := h3
          simp only [List.length_cons, List.length_nil] at hi hj
          omega
      · intro r₁ _ r₂ _ hne B₁ h1 B₃ h3
        by_cases hempty₁ : ((gfd.outerRegionsOfImplicit r₁).filterMap (fun ρ =>
            ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst)).isEmpty = true
        · simp only [hempty₁, ↓reduceIte, List.mem_singleton] at h1
          subst h1; simp [isFanoutPipeMainPair]
        · simp only [hempty₁, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · by_cases hempty₂ : ((gfd.outerRegionsOfImplicit r₂).filterMap (fun ρ =>
                ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst)).isEmpty = true
            · simp only [hempty₂, ↓reduceIte, List.mem_singleton] at h3
              subst h3; simp only [isFanoutPipeMainPair]
              cases hb : ([r₁] == [r₂])
              · simp
              · exfalso; exact hne (by simpa using hb)
            · simp only [hempty₂, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h3
              rcases h3 with rfl | rfl
              · simp [isFanoutPipeMainPair]
              · simp only [isFanoutPipeMainPair]
                cases hb : ([r₁] == [r₂])
                · simp
                · exfalso; exact hne (by simpa using hb)
          · simp [isFanoutPipeMainPair]
    · intro B hB A hA
      obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hB
      simp [isFanoutPipeMainPair]
  · intro i j hij B₁ B₃ h1 h3
    cases hvs : (A_out LLBCSharp.staticRegion).1 with
    | nil => rw [hvs, mkStaticOutGAbs_nil] at h1; cases h1
    | cons v vs =>
      rw [hvs, mkStaticOutGAbs_cons] at h1 h3
      rw [List.getElem?_eq_some_iff] at h1 h3
      obtain ⟨hi, _⟩ := h1; obtain ⟨hj, _⟩ := h3
      simp at hi hj; omega
  · intro B _ A hA
    obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hA
    simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut]

private theorem toAbsGen_noBorBot_flat_top (tps : List TyParamDecl) :
    ∀ {v : GVal} {As : List GRegionAbs},
      ToAbsGen tps v As → v.hasNoBorrowsOrBotGen = true →
      ∀ A ∈ As, A.isImplicit = false ∧ A.projs = [] ∧ A.waitsOn = [] ∧ A.edgeOutIds = []
  | _, _, .empty _, _, _, hm => by cases hm
  | _, _, .plain .., _, A, hm => by
    simp only [List.mem_singleton] at hm; subst hm; exact ⟨rfl, rfl, rfl, rfl⟩
  | _, _, .sumLeft h, hno, A, hm => toAbsGen_noBorBot_flat_top tps h hno A hm
  | _, _, .sumRight h, hno, A, hm => toAbsGen_noBorBot_flat_top tps h hno A hm
  | _, _, .pair h₀ h₁ _, hno, A, hm => by
    simp only [GVal.hasNoBorrowsOrBotGen, Bool.and_eq_true] at hno
    rcases List.mem_append.mp hm with h | h
    · exact toAbsGen_noBorBot_flat_top tps h₀ hno.1 A h
    · exact toAbsGen_noBorBot_flat_top tps h₁ hno.2 A h
  | _, _, .sharedBorrow .., _, A, hm | _, _, .sharedLoan .., _, A, hm | _, _, .mutLoan .., _, A, hm => by
    simp only [List.mem_singleton] at hm; subst hm; exact ⟨rfl, rfl, rfl, rfl⟩
  | _, _, .mutBorrow .., hno, _, hm => by cases hno
  | _, _, .symB .., hno, _, hm => by cases hno

private theorem toAbsGen_explicit_waits_edge_nil (tps : List TyParamDecl) :
    ∀ {v : GVal} {As : List GRegionAbs},
      ToAbsGen tps v As → (∀ A ∈ As, A.isImplicit = false) →
      ∀ A ∈ As, A.waitsOn = [] ∧ A.edgeOutIds = []
  | _, _, .empty _, _, _, hm => by cases hm
  | _, _, .plain .., _, A, hm | _, _, .sharedBorrow .., _, A, hm
  | _, _, .sharedLoan .., _, A, hm | _, _, .mutLoan .., _, A, hm | _, _, .mutBorrow .., _, A, hm => by
    simp only [List.mem_singleton] at hm; subst hm; exact ⟨rfl, rfl⟩
  | _, _, .sumLeft h, hex, A, hm => toAbsGen_explicit_waits_edge_nil tps h hex A hm
  | _, _, .sumRight h, hex, A, hm => toAbsGen_explicit_waits_edge_nil tps h hex A hm
  | _, _, .pair h₀ h₁ _, hex, A, hm => by
    rcases List.mem_append.mp hm with h | h
    · exact toAbsGen_explicit_waits_edge_nil tps h₀ (fun B hB => hex B (List.mem_append_left _ hB)) A h
    · exact toAbsGen_explicit_waits_edge_nil tps h₁ (fun B hB => hex B (List.mem_append_right _ hB)) A h
  | _, _, .symB .., hex, _, _ => False.elim (by cases hex _ List.mem_cons_self)

private theorem substGAbsListFanout_explicit_eq_map (tps : List TyParamDecl) (θ : TySubst)
    (As : List GRegionAbs) (hexp : ∀ A ∈ As, A.isImplicit = false ∧ A.waitsOn = [] ∧ A.edgeOutIds = []) :
    substGAbsListFanout false (fun _ => 0) tps θ As =
      As.map fun A =>
        { absId := fanoutAbsId A.absId 0
          regions := (A.regions.flatMap (mapRegionDedup tps θ)).eraseDups
          vals := A.vals.map (substGValWith false (fun _ => 0) θ)
          projs := A.projs.filterMap (substGAbsProjDedup? tps θ)
          waitsOn := []
          edgeOutTys := []
          noPureShr := A.noPureShr } := by
  dsimp only [substGAbsListFanout]
  generalize mkFanoutMeta tps θ As = metaList
  induction As with
  | nil => rfl
  | cons A As ih =>
    obtain ⟨himp, hw, he⟩ := hexp A List.mem_cons_self
    have ih' := ih (fun B hB => hexp B (List.mem_cons_of_mem A hB))
    have hsingle : substGRegionAbsFanout? false (fun _ => 0) tps θ metaList A =
        [{ absId := fanoutAbsId A.absId 0
           regions := (A.regions.flatMap (mapRegionDedup tps θ)).eraseDups
           vals := A.vals.map (substGValWith false (fun _ => 0) θ)
           projs := A.projs.filterMap (substGAbsProjDedup? tps θ)
           waitsOn := []
           edgeOutTys := []
           noPureShr := A.noPureShr }] := by
      simp [substGRegionAbsFanout?, GRegionAbs.isErased, GRegionAbs.isFannedOut, GRegionAbs.fanoutRegions,
        himp, substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs, hw, he]
    cases As with
    | nil => simp [substGAbsListFanoutAux, hsingle]
    | cons B Bs =>
      have hnp : isFanoutPipeMainPair A B = false := by simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut, himp]
      simp [substGAbsListFanoutAux, hnp, hsingle] at ih' ⊢
      exact ih'

private theorem substGValWith_hasNoBorrowsOrBot_top (θ : TySubst) :
    ∀ (v : GVal), v.hasNoBorrowsOrBotGen = true →
      (substGValWith false (fun _ => 0) θ v).hasNoBorrowsOrBot = true
  | .lit _, _ | .unit, _ | .sym _ _, _ | .loanMut _ _, _ => rfl
  | .bot _, h | .ignored _, h | .borrowShr _ _, h | .borrowMut _ _, h
  | .resBorrowMut _ _, h | .symB _ _, h => by simp [GVal.hasNoBorrowsOrBotGen] at h
  | .loanShr _ v, h => by
    simpa [GVal.hasNoBorrowsOrBotGen, substGValWith, LLBCSharp.Val.hasNoBorrowsOrBot] using
      substGValWith_hasNoBorrowsOrBot_top θ v h
  | .left v _, h | .right _ v, h => by
    simpa [GVal.hasNoBorrowsOrBotGen, substGValWith, LLBCSharp.Val.hasNoBorrowsOrBot] using
      substGValWith_hasNoBorrowsOrBot_top θ v h
  | .pair v₀ v₁, h => by
    simp only [GVal.hasNoBorrowsOrBotGen, Bool.and_eq_true] at h
    simp [substGValWith, LLBCSharp.Val.hasNoBorrowsOrBot,
      substGValWith_hasNoBorrowsOrBot_top θ v₀ h.1,
      substGValWith_hasNoBorrowsOrBot_top θ v₁ h.2]

theorem toAbsGen_subst_fanout_explicit {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false) :
    ∀ {v : GVal} {As : List GRegionAbs},
      ToAbsGen tps v As →
      (∀ A ∈ As, A.isImplicit = false) →
      LLBCSharp.ToAbs (substGValWith false (fun _ => 0) θ v)
        (substGAbsListFanout false (fun _ => 0) tps θ As)
  | _, _, .empty hplain, _ =>
    .empty (substGValWith_hasNoLoansOrBorrows_fan θ _ hplain)
  | _, _, .plain absId regions hplain hnoStaticReg, hex => by
    have hwe := toAbsGen_explicit_waits_edge_nil tps (.plain absId regions hplain hnoStaticReg) hex
    rw [substGAbsListFanout_explicit_eq_map tps θ _ (fun A hA => ⟨hex A hA, (hwe A hA).1, (hwe A hA).2⟩)]
    exact .plain (fanoutAbsId absId 0) ((regions.flatMap (mapRegionDedup tps θ)).eraseDups)
      (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regions }) hnc hnoStaticReg)
  | _, _, .sumLeft h, hex => .sumLeft (toAbsGen_subst_fanout_explicit hnc h hex)
  | _, _, .sumRight h, hex => .sumRight (toAbsGen_subst_fanout_explicit hnc h hex)
  | _, _, .pair (As₀ := As₀) (As₁ := As₁) h₀ h₁ hdisj, hex => by
    have hex₀ : ∀ A ∈ As₀, A.isImplicit = false := fun A hA => hex A (List.mem_append_left _ hA)
    have hex₁ : ∀ A ∈ As₁, A.isImplicit = false := fun A hA => hex A (List.mem_append_right _ hA)
    have hwe₀ := toAbsGen_explicit_waits_edge_nil tps h₀ hex₀
    have hwe₁ := toAbsGen_explicit_waits_edge_nil tps h₁ hex₁
    have hwe_all := toAbsGen_explicit_waits_edge_nil tps (.pair h₀ h₁ hdisj) hex
    rw [substGAbsListFanout_explicit_eq_map tps θ (As₀ ++ As₁) (fun A hA => ⟨hex A hA, (hwe_all A hA).1, (hwe_all A hA).2⟩),
      List.map_append,
      ← substGAbsListFanout_explicit_eq_map tps θ As₀ (fun A hA => ⟨hex₀ A hA, (hwe₀ A hA).1, (hwe₀ A hA).2⟩),
      ← substGAbsListFanout_explicit_eq_map tps θ As₁ (fun A hA => ⟨hex₁ A hA, (hwe₁ A hA).1, (hwe₁ A hA).2⟩)]
    refine .pair (toAbsGen_subst_fanout_explicit hnc h₀ hex₀) (toAbsGen_subst_fanout_explicit hnc h₁ hex₁) ?_
    intro id hid₀ hid₁
    rw [substGAbsListFanout_explicit_eq_map tps θ As₀ (fun A hA => ⟨hex₀ A hA, (hwe₀ A hA).1, (hwe₀ A hA).2⟩),
      List.map_map] at hid₀
    rw [substGAbsListFanout_explicit_eq_map tps θ As₁ (fun A hA => ⟨hex₁ A hA, (hwe₁ A hA).1, (hwe₁ A hA).2⟩),
      List.map_map] at hid₁
    rcases List.mem_map.mp hid₀ with ⟨A₀, hA₀, hEq₀⟩
    rcases List.mem_map.mp hid₁ with ⟨A₁, hA₁, hEq₁⟩
    have heq : A₀.absId = A₁.absId := (fanoutAbsId_inj (hEq₀.trans hEq₁.symm)).1
    exact hdisj A₀.absId (List.mem_map_of_mem hA₀) (heq ▸ List.mem_map_of_mem hA₁)
  | _, _, .sharedBorrow absId regions ℓ τ hnoStaticReg, hex => by
    have hwe := toAbsGen_explicit_waits_edge_nil tps (.sharedBorrow absId regions ℓ τ hnoStaticReg) hex
    rw [substGAbsListFanout_explicit_eq_map tps θ _ (fun A hA => ⟨hex A hA, (hwe A hA).1, (hwe A hA).2⟩)]
    exact .sharedBorrow (fanoutAbsId absId 0) ((regions.flatMap (mapRegionDedup tps θ)).eraseDups) ℓ (substGTySym θ τ)
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regions }) hnc hnoStaticReg)
  | _, _, .sharedLoan absId regions ℓ v hnoStaticReg, hex => by
    have hwe := toAbsGen_explicit_waits_edge_nil tps (.sharedLoan absId regions ℓ v hnoStaticReg) hex
    rw [substGAbsListFanout_explicit_eq_map tps θ _ (fun A hA => ⟨hex A hA, (hwe A hA).1, (hwe A hA).2⟩)]
    exact .sharedLoan (fanoutAbsId absId 0) ((regions.flatMap (mapRegionDedup tps θ)).eraseDups) ℓ
      (substGValWith false (fun _ => 0) θ v)
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regions }) hnc hnoStaticReg)
  | _, _, .mutLoan absId regions ℓ τ hnoStaticReg, hex => by
    have hwe := toAbsGen_explicit_waits_edge_nil tps (.mutLoan absId regions ℓ τ hnoStaticReg) hex
    rw [substGAbsListFanout_explicit_eq_map tps θ _ (fun A hA => ⟨hex A hA, (hwe A hA).1, (hwe A hA).2⟩)]
    exact .mutLoan (fanoutAbsId absId 0) ((regions.flatMap (mapRegionDedup tps θ)).eraseDups) ℓ (substGTySym θ τ)
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regions }) hnc hnoStaticReg)
  | _, _, .mutBorrow (ℓ := ℓ) (v := v) (As := As) absId regions (τ := τ) hnoBorBot hinner hnotMem hsize hty hnoStaticReg, hex => by
    let A_outer : GRegionAbs :=
      { absId := absId, regions := regions,
        vals := GVal.borrowMut ℓ (.ignored τ) :: As.flatMap GRegionAbs.vals,
        projs := As.flatMap GRegionAbs.projs }
    have hwe : ∀ B ∈ [A_outer], B.isImplicit = false ∧ B.waitsOn = [] ∧ B.edgeOutIds = [] := by
      intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact ⟨rfl, rfl, rfl⟩
    have hno := toAbsGen_noBorBot_flat_top tps hinner hnoBorBot
    have hinner_c := toAbsGen_subst_fanout_explicit hnc hinner (fun A hA => (hno A hA).1)
    have hinner_map := substGAbsListFanout_explicit_eq_map tps θ As
      (fun A hA => ⟨(hno A hA).1, (hno A hA).2.2.1, (hno A hA).2.2.2⟩)
    have hvals_eq :
        (As.flatMap GRegionAbs.vals).map (substGValWith false (fun _ => 0) θ) =
          (substGAbsListFanout false (fun _ => 0) tps θ As).flatMap LLBCSharp.RegionAbs.vals := by
      rw [hinner_map, List.flatMap_map, List.map_flatMap]
    have hprojs_nil_g : As.flatMap GRegionAbs.projs = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro p hp
      rw [List.mem_flatMap] at hp
      obtain ⟨A, hA, hAp⟩ := hp
      simp [(hno A hA).2.1] at hAp
    have hprojs_nil_c : (substGAbsListFanout false (fun _ => 0) tps θ As).flatMap LLBCSharp.RegionAbs.projs = [] := by
      rw [hinner_map, List.eq_nil_iff_forall_not_mem]
      intro p hp
      rw [List.mem_flatMap] at hp
      obtain ⟨B, hB, hBp⟩ := hp
      rw [List.mem_map] at hB
      obtain ⟨A, hA, rfl⟩ := hB
      simp [(hno A hA).2.1] at hBp
    have hnotMem_c : fanoutAbsId absId 0 ∉
        (substGAbsListFanout false (fun _ => 0) tps θ As).map LLBCSharp.RegionAbs.absId := by
      rw [hinner_map, List.map_map]
      intro hm
      obtain ⟨B, hB, hBeq⟩ := List.mem_map.mp hm
      exact hnotMem ((fanoutAbsId_inj hBeq).1 ▸ List.mem_map_of_mem hB)
    have hnb_c : (substGValWith false (fun _ => 0) θ v).hasNoBorrowsOrBot = true :=
      substGValWith_hasNoBorrowsOrBot_top θ v hnoBorBot
    have hsz_c : (substGValWith false (fun _ => 0) θ v).sizeof = (substGTySym θ τ).sizeof := by
      subst hty; exact substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsize)
    have hty_c : (substGValWith false (fun _ => 0) θ v).ty = substGTySym θ τ := by
      subst hty; exact substGValWith_false_ty_eq_fanout (fun _ => 0) θ v
    rw [substGAbsListFanout_explicit_eq_map tps θ _ hwe]
    simp only [List.map_cons, List.map_nil, substGValWith]
    have hcon := LLBCSharp.ToAbs.mutBorrow (ℓ := ℓ) (fanoutAbsId absId 0)
      ((regions.flatMap (mapRegionDedup tps θ)).eraseDups)
      hnb_c hinner_c hnotMem_c hsz_c hty_c
      (fanoutRegions_containsStatic_false (A := { absId := absId, regions := regions }) hnc hnoStaticReg)
    simpa [A_outer, substGValWith, hvals_eq, hprojs_nil_g, hprojs_nil_c] using hcon
  | _, _, .symB .., hex => by
    have := hex _ List.mem_cons_self
    cases this

mutual

private theorem tvarIn_of_dagFanout {tps : List TyParamDecl} :
    ∀ (τ : GTy), SubstInitFinalDagFanout.tvarIn tps τ = true → tvarIn tps τ = true
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [SubstInitFinalDagFanout.tvarIn, Bool.and_eq_true] at h
    simp [tvarIn, tvarIn_of_dagFanout τ₀ h.1, tvarIn_of_dagFanout τ₁ h.2]
  | .ref _ τ, h | .refMut _ τ, h | .rawPtr τ, h | .unsafeCell τ, h =>
    tvarIn_of_dagFanout τ (by simpa [SubstInitFinalDagFanout.tvarIn] using h)
  | .adt (.mk _ args _ _ _ _ _ _ _ _), h =>
    tvarInList_of_dagFanout args (by simpa [SubstInitFinalDagFanout.tvarIn] using h)
  | .tvar _, h => by simpa [SubstInitFinalDagFanout.tvarIn, tvarIn] using h
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)

private theorem tvarInList_of_dagFanout {tps : List TyParamDecl} :
    ∀ (xs : GTyList), SubstInitFinalDagFanout.tvarInList tps xs = true → tvarInList tps xs = true
  | .nil, _ => rfl
  | .cons τ τs, h => by
    simp only [SubstInitFinalDagFanout.tvarInList, Bool.and_eq_true] at h
    simp [tvarInList, tvarIn_of_dagFanout τ h.1, tvarInList_of_dagFanout τs h.2]
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

end

mutual

private theorem explicitRegsIn_of_dagFanout {regs : List LLBC.RegionVar} :
    ∀ (τ : GTy), SubstInitFinalDagFanout.explicitRegsIn regs τ = true → explicitRegsIn regs τ = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .tvar _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [SubstInitFinalDagFanout.explicitRegsIn, Bool.and_eq_true] at h
    simp [explicitRegsIn, explicitRegsIn_of_dagFanout τ₀ h.1, explicitRegsIn_of_dagFanout τ₁ h.2]
  | .ref ρ τ, h | .refMut ρ τ, h => by
    simp only [SubstInitFinalDagFanout.explicitRegsIn, Bool.and_eq_true] at h
    dsimp only [explicitRegsIn]
    rw [h.1, explicitRegsIn_of_dagFanout τ h.2]
  | .unsafeCell τ, h =>
    explicitRegsIn_of_dagFanout τ (by simpa [SubstInitFinalDagFanout.explicitRegsIn] using h)
  | .adt (.mk _ args _ _ _ _ _ _ rs _), h => by
    simp only [SubstInitFinalDagFanout.explicitRegsIn, Bool.and_eq_true] at h
    simp [explicitRegsIn, explicitRegsInAdt, h.1, explicitRegsInList_of_dagFanout args h.2]
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)

private theorem explicitRegsInList_of_dagFanout {regs : List LLBC.RegionVar} :
    ∀ (xs : GTyList), SubstInitFinalDagFanout.explicitRegsInList regs xs = true →
      explicitRegsInList regs xs = true
  | .nil, _ => rfl
  | .cons τ τs, h => by
    simp only [SubstInitFinalDagFanout.explicitRegsInList, Bool.and_eq_true] at h
    simp [explicitRegsInList, explicitRegsIn_of_dagFanout τ h.1, explicitRegsInList_of_dagFanout τs h.2]
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

end

theorem regionsStaticWF_substGFunDecl_fanout
    (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnoStaticReg : gfd.regions.contains LLBCSharp.staticRegion = false)
    (houtlStatic : gfd.outlives.all (fun p => p.1 != LLBCSharp.staticRegion && p.2 != LLBCSharp.staticRegion) = true)
    (htpOutlStatic : gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) = true)
    (hparamTvars : ∀ p ∈ gfd.params, SubstInitFinalDagFanout.tvarIn gfd.tyParams p.2 = true)
    (hretTvars : SubstInitFinalDagFanout.tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, SubstInitFinalDagFanout.explicitRegsIn gfd.regions p.2 = true)
    (hretExp : SubstInitFinalDagFanout.explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamShape : ∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true)
    (hlocalShape : ∀ p ∈ gfd.locals, p.2.staticShapeOkOf gfd.tyParams = true)
    (hretShape : gfd.retTy.staticShapeOkOf gfd.tyParams = true)
    (hbodyShape : gfd.body.staticShapeOkOf gfd.tyParams = true) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.regionsStaticWF = true :=
  SubstInitFinal.regionsStaticWF_substGFunDecl_of_tp gfd θ hnoStaticReg houtlStatic htpOutlStatic
    (fun p hp => tvarIn_of_dagFanout p.2 (hparamTvars p hp))
    (tvarIn_of_dagFanout gfd.retTy hretTvars)
    (fun p hp => explicitRegsIn_of_dagFanout p.2 (hparamExp p hp))
    (explicitRegsIn_of_dagFanout gfd.retTy hretExp)
    hparamShape hlocalShape hretShape hbodyShape
    (fun _ h => substGTySym_staticShapeOk_multi hval h)

/-! ## Section 2: `postSplitPendingAndClear` Fan-Out Lowering -/

def synthPostSplitPendingClearITreeFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    (Ω Ω₂ : GState) (aid : LLBCSharp.AbsId) (idx : Nat) (h_borrow : GHole)
    (ℓ : LLBC.Loan) (τ_in : GTy) (targets : List GSplitPendingTarget)
    (k_r : ContITree E R) : ContITree E R :=
  let Ω_c := substGStateFanout tps θ Ω
  let h_loan_c : LLBCSharp.Hole := .abs (fanoutAbsId aid 0) idx
  let h_bor_c := substGHoleFanout h_borrow
  if (substGTySym θ τ_in).hasBorrows = true then
    let expanded := expandGSplitTargets tps θ Ω₂ τ_in targets
    if expanded.isEmpty then fun _ => ITree.ub
    else LLBCSharp.applyReorgSplitPendingMultiITree Ω_c h_loan_c h_bor_c ℓ
      (substGTySym θ τ_in) expanded k_r
  else
    LLBCSharp.applyReorgEndMutITree Ω_c h_loan_c h_bor_c k_r

def postSplitPendingClearMidStateFanout (tps : List TyParamDecl) (θ : TySubst)
    (Ω₂ : GState) (aid : LLBCSharp.AbsId) (pre suf : List GVal)
    (τ_in : GTy) (v_gb : GVal) (targets : List GSplitPendingTarget) : LLBCSharp.State :=
  if (substGTySym θ τ_in).hasBorrows = true then
    substGStateFanout tps θ (updateGAbsListMulti tps Ω₂ targets v_gb τ_in)
  else
    substGStateFanout tps θ (Ω₂.updateAbsVals aid (pre ++ [v_gb] ++ suf))

private theorem lookupHole?_inAbs_mid_fan {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    {pre suf : List GVal} {v : GVal}
    (hA : Ω.lookupAbs? aid = some A) (hvals : A.vals = pre ++ [v] ++ suf) :
    Ω.lookupHole? (.inAbs aid pre.length .hole) = some v := by
  dsimp only [GState.lookupHole?]; rw [hA]; dsimp only [Option.bind]; rw [hvals]; simp [GHole.lookupVal?]

private theorem updateHole?_inAbs_mid_eq_fan {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    {pre suf : List GVal} {v w : GVal}
    (hA : Ω.lookupAbs? aid = some A) (hvals : A.vals = pre ++ [v] ++ suf) :
    Ω.updateHole? (.inAbs aid pre.length .hole) w = some (Ω.updateAbsVals aid (pre ++ [w] ++ suf)) := by
  dsimp only [GState.updateHole?]; rw [hA]; dsimp only [Option.bind]; rw [hvals]
  have hlt : pre.length < (pre ++ [v] ++ suf).length := by simp
  simp [GHole.updateVal?]

private theorem lookupAbs?_updateAbsVals_self_fan {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (vals' : List GVal) :
    (Ω.updateAbsVals aid vals').lookupAbs? aid = some { A with vals := vals' } := by
  dsimp only [GState.lookupAbs?, GState.updateAbsVals] at hA ⊢
  generalize Ω.abs = xs at hA ⊢
  induction xs with
  | nil => cases hA
  | cons B Bs ih =>
    rw [List.find?_cons] at hA; rw [List.map_cons, List.find?_cons]
    cases hb : B.absId == aid
    · rw [hb] at hA; simp only [Bool.false_eq_true, ↓reduceIte, hb]; exact ih hA
    · rw [hb] at hA; injection hA with hBA; subst hBA; simp only [↓reduceIte, hb]

private theorem updateAbsVals_twice_fan {Ω : GState} (aid : LLBCSharp.AbsId) (v₁ v₂ : List GVal) :
    (Ω.updateAbsVals aid v₁).updateAbsVals aid v₂ = Ω.updateAbsVals aid v₂ := by
  cases Ω with | mk env abs =>
  dsimp only [GState.updateAbsVals]; congr 1
  induction abs with
  | nil => rfl
  | cons B Bs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons]
    cases hb : B.absId == aid <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, ih]

private theorem updateGAbsListMulti_lookupAbs?_ne_fan (tps : List TyParamDecl)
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
      cases B.absId == aid
      · exact ih
      · rfl
    | some t =>
      have ht : t ∈ targets := List.mem_of_find?_eq_some hf
      have hid : t.pipeId = B.absId := by simpa [beq_iff_eq] using List.find?_some hf
      have hne : B.absId ≠ aid := hid ▸ hpipe_ne t ht
      have hbf : (B.absId == aid) = false := beq_false_of_ne hne
      simp only [hbf]; exact ih

private theorem updateGAbsListMulti_updateAbsVals_comm_fan (tps : List TyParamDecl)
    (Ω : GState) (targets : List GSplitPendingTarget) (v_gb : GVal) (τ_in : GTy)
    (aid : LLBCSharp.AbsId) (vals' : List GVal) (hpipe_ne : ∀ t ∈ targets, t.pipeId ≠ aid) :
    (updateGAbsListMulti tps Ω targets v_gb τ_in).updateAbsVals aid vals' =
      updateGAbsListMulti tps (Ω.updateAbsVals aid vals') targets v_gb τ_in := by
  cases Ω with | mk env abs =>
  dsimp only [updateGAbsListMulti, GState.updateAbsVals]; congr 1
  rw [List.map_map, List.map_map]
  refine List.map_congr_left (fun B _ => ?_)
  dsimp only [Function.comp_def]
  have hif_id : (if (B.absId == aid) = true then { B with vals := vals' } else B).absId = B.absId := by
    cases B.absId == aid <;> rfl
  rw [hif_id]
  cases hf : targets.find? (fun t => t.pipeId == B.absId) with
  | none => rfl
  | some t =>
    have ht : t ∈ targets := List.mem_of_find?_eq_some hf
    have hid : t.pipeId = B.absId := by simpa [beq_iff_eq] using List.find?_some hf
    have hne : B.absId ≠ aid := hid ▸ hpipe_ne t ht
    have hbf : (B.absId == aid) = false := beq_false_of_ne hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]

private theorem mapRegion_of_implicit_unique_top {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp : TyParamDecl} {r : LLBC.RegionVar} (htp : tp ∈ tps) (hrim : tp.implicitRegion = some r) :
    mapRegion tps θ r = (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
  dsimp only [mapRegion]
  cases hf : tps.find? (fun tp' => tp'.implicitRegion == some r) with
  | none =>
    have hff := List.find?_eq_none.mp hf tp htp
    simp [hrim] at hff
  | some tp' =>
    have htp' := List.mem_of_find?_eq_some hf
    have hrim' : tp'.implicitRegion = some r := by simpa [beq_iff_eq] using List.find?_some hf
    have hid : tp'.id = tp.id :=
      Classical.byContradiction fun hne =>
        himp_uniq tp htp tp' htp' hne (by simp [hrim]) (hrim'.trans hrim.symm)
    simp only [substGTySym, substGTy, hid]

private theorem symTy_allRegions_nil_of_hasBorrows_false_top
    (τ : LLBCSharp.Ty) (h : τ.hasBorrows = false) : τ.allRegions = [] :=
  SubstInitFinalDagFanout.allRegions_eq_nil_of_hasBorrows_false h

private theorem postSplit_free_targets_r_nil_fan {tps : List TyParamDecl} {θ : TySubst}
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
      rw [mapRegion_of_implicit_unique_top himp_uniq htp hrim]
      rw [hτeq] at hb_false
      exact symTy_allRegions_nil_of_hasBorrows_false_top _ hb_false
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

private theorem substGAbsProjDedup?_eq_none_of_substGAbsProj?_eq_none {tps : List TyParamDecl}
    {θ : TySubst} {p : GAbsProj}
    (h : substGAbsProj? tps θ p = none) : substGAbsProjDedup? tps θ p = none := by
  cases p with
  | projLoans _ _ R | projBorrows _ _ R | pendingProjLoans _ _ R | pendingProjBorrows _ _ R =>
    dsimp only [substGAbsProj?, substGAbsProjDedup?] at h ⊢
    rw [flatMap_mapRegionDedup_eraseDups_isEmpty]
    cases he : (R.flatMap (mapRegion tps θ)).isEmpty <;> simp [he] at h ⊢

private theorem substGAbsProjAt?_eq_none_of_substGAbsProj?_eq_none {tps : List TyParamDecl}
    {θ : TySubst} (c : LLBC.RegionVar) {p : GAbsProj}
    (h : substGAbsProj? tps θ p = none) : substGAbsProjAt? tps θ c p = none := by
  cases p with
  | projLoans _ _ R | projBorrows _ _ R | pendingProjLoans _ _ R | pendingProjBorrows _ _ R =>
    simp only [substGAbsProj?] at h
    split at h
    · next he =>
      have hnil : R.flatMap (mapRegion tps θ) = [] := List.isEmpty_iff.mp he
      simp [substGAbsProjAt?, hnil]
    · cases h

private theorem substGAbsListFanoutAux_map_top (expandRefMut : Bool)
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
    have hinter : ∀ (xs ys : List LLBCSharp.RegionAbs),
        (interleavePairs xs ys).map g = interleavePairs (xs.map g) (ys.map g) := by
      intro xs ys
      induction xs generalizing ys with
      | nil => simp [interleavePairs]
      | cons x xs ihx =>
        cases ys with
        | nil => simp [interleavePairs]
        | cons y ys => simp [interleavePairs, ihx]
    simp only [List.map_cons, substGAbsListFanoutAux]
    rw [hpair B₁ List.mem_cons_self B₂ (List.mem_cons_of_mem _ List.mem_cons_self)]
    split
    · rw [List.map_append, hinter,
        hsub B₁ List.mem_cons_self, hsub B₂ (List.mem_cons_of_mem _ List.mem_cons_self),
        substGAbsListFanoutAux_map_top expandRefMut loanOf tps θ metaList f g rest
          (fun C hC => hsub C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)))
          (fun C₁ hC₁ C₂ hC₂ => hpair C₁ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₁))
            C₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₂)))]
    · rw [List.map_append, hsub B₁ List.mem_cons_self]
      exact congrArg (_ ++ ·)
        (substGAbsListFanoutAux_map_top expandRefMut loanOf tps θ metaList f g (B₂ :: rest)
          (fun C hC => hsub C (List.mem_cons_of_mem _ hC))
          (fun C₁ hC₁ C₂ hC₂ => hpair C₁ (List.mem_cons_of_mem _ hC₁) C₂ (List.mem_cons_of_mem _ hC₂)))
termination_by xs => xs.length

private theorem postSplit_updateGAbsListMulti_substFanout_eq {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω₂ : GState} {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal}
    {targets : List GSplitPendingTarget}
    (hb_false : (substGTySym θ τ_in).hasBorrows = false)
    (hfree_end : τ_in.hasExplicitBorrowsGen = true ∨
      (v_gb.isSymBGen = true ∧
       ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧
         A_pipe.isImplicit = true ∧
         ∀ r ∈ t.R_reg, r ∈ A_pipe.regions ∧
           ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧ τ_in = .tvar tp.id))
    (Ω_base : GState)
    (habs_eq : ∀ B ∈ Ω_base.abs, ∀ t ∈ targets, B.absId = t.pipeId →
      B.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p) :
    substGStateFanout tps θ (updateGAbsListMulti tps Ω_base targets v_gb τ_in) =
      substGStateFanout tps θ Ω_base := by
  obtain ⟨_, hregs_nil, hsplit_none⟩ := postSplit_free_targets_r_nil_fan himp_uniq hb_false hfree_end
  let f : GRegionAbs → GRegionAbs := fun B =>
    match targets.find? (fun t => t.pipeId == B.absId) with
    | some t =>
      let p := splitPendingByTyGen tps t.R_reg v_gb τ_in
      { B with vals := B.vals ++ p.2.1, projs := t.pre_p ++ t.suf_p ++ p.2.2 }
    | none => B
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ := by
    intro B; dsimp only [f]; cases targets.find? (fun t => t.pipeId == B.absId) <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout, updateGAbsListMulti]
    change substGAbsListFanoutAux false (fun _ => 0) tps θ
        (mkFanoutMeta tps θ (Ω_base.abs.map f)) (Ω_base.abs.map f) =
      substGAbsListFanoutAux false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_base.abs) Ω_base.abs
    rw [mkFanoutMeta_map_eq_self_rel tps θ f hmeta Ω_base.abs]
    have hmap := substGAbsListFanoutAux_map_top false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_base.abs) f id Ω_base.abs
      (fun B hB => by
        dsimp only [f]
        cases hf : targets.find? (fun t => t.pipeId == B.absId) with
        | none => simp [List.map_id]
        | some t =>
          have ht : t ∈ targets := List.mem_of_find?_eq_some hf
          have hid : t.pipeId = B.absId := by simpa [beq_iff_eq] using List.find?_some hf
          have hB_projs := habs_eq B hB t ht hid.symm
          obtain ⟨hpvals, hpprojs⟩ := hsplit_none t ht
          have hdrop_pend : substGAbsProj? tps θ (.pendingProjBorrows ℓ τ_in t.R_reg) = none := by
            simp [substGAbsProj?, hregs_nil t ht]
          have hdrop_pipe : (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2.filterMap (substGAbsProj? tps θ) = [] := by
            rw [List.filterMap_eq_nil_iff]; exact hpprojs
          have hdrop_pend_dedup : substGAbsProjDedup? tps θ (.pendingProjBorrows ℓ τ_in t.R_reg) = none :=
            substGAbsProjDedup?_eq_none_of_substGAbsProj?_eq_none hdrop_pend
          have hdrop_pipe_dedup :
              (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2.filterMap (substGAbsProjDedup? tps θ) = [] := by
            rw [List.filterMap_eq_nil_iff]
            intro p hp; exact substGAbsProjDedup?_eq_none_of_substGAbsProj?_eq_none (hpprojs p hp)
          have hprojs_sub_none :
              fanoutMappedProjs false tps θ none (t.pre_p ++ t.suf_p ++ (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2) =
                fanoutMappedProjs false tps θ none B.projs := by
            rw [hB_projs]
            simp [fanoutMappedProjs, List.filterMap_append, hdrop_pend_dedup, hdrop_pipe_dedup]
          have hprojs_sub_some : ∀ c,
              fanoutMappedProjs false tps θ (some c) (t.pre_p ++ t.suf_p ++ (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2) =
                fanoutMappedProjs false tps θ (some c) B.projs := by
            intro c; rw [hB_projs]
            have hp_c := substGAbsProjAt?_eq_none_of_substGAbsProj?_eq_none c hdrop_pend
            have hpipe_c : (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2.filterMap (substGAbsProjAt? tps θ c) = [] := by
              rw [List.filterMap_eq_nil_iff]
              intro p hp; exact substGAbsProjAt?_eq_none_of_substGAbsProj?_eq_none c (hpprojs p hp)
            simp [fanoutMappedProjs, List.filterMap_append, hp_c, hpipe_c]
          rw [List.map_id]
          dsimp only [substGRegionAbsFanout?]
          let B' : GRegionAbs := {
            absId := B.absId
            regions := B.regions
            vals := B.vals ++ (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.1
            projs := t.pre_p ++ t.suf_p ++ (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2
            waitsOn := B.waitsOn
            edgeOutIds := B.edgeOutIds
            isImplicit := B.isImplicit
            isPipe := B.isPipe
            noPureShr := B.noPureShr }
          have her : B'.isErased tps θ = B.isErased tps θ := rfl
          have hfan : B'.isFannedOut = B.isFannedOut := rfl
          have hfr : B'.fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
          rw [her]
          cases B.isErased tps θ
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hfan, hfr]
            cases B.isFannedOut
            · simp only [Bool.false_eq_true, ↓reduceIte]
              dsimp only [substGRegionAbsOne, fanoutExtraVals]
              rw [hpvals, List.append_nil, hprojs_sub_none]
              simp [GRegionAbs.isFannedOut]
            · simp only [↓reduceIte]
              apply List.map_congr_left
              rintro ⟨c, idx⟩ _
              dsimp only [substGRegionAbsOne, fanoutExtraVals]
              rw [hpvals, List.append_nil, hprojs_sub_some c]
              simp [GRegionAbs.isFannedOut]
          · rfl)
      (fun B₁ _ B₂ _ => by
        dsimp only [f]
        cases targets.find? (fun t => t.pipeId == B₁.absId) <;>
          cases targets.find? (fun t => t.pipeId == B₂.absId) <;>
          simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut])
    simpa [List.map_id] using hmap

private theorem updateHole?_insideAbs_false_abs_top {Ω Ω' : GState} {h : GHole} {w : GVal}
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

private theorem erasedAbsEmptyVals_updateAbsVals_top (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (aid : LLBCSharp.AbsId)
    {pre suf : List GVal} {A : GRegionAbs} (hA : Ω.lookupAbs? aid = some A)
    (huniq : Ω.UniqueAbsAt aid)
    (hsub : ∀ x ∈ pre ++ suf, x ∈ A.vals) :
    ErasedAbsEmptyVals tps θ (Ω.updateAbsVals aid (pre ++ suf)) := by
  intro B hB hBer
  simp only [GState.updateAbsVals, List.mem_map] at hB
  rcases hB with ⟨C, hC, rfl⟩
  by_cases hEq : (C.absId == aid) = true
  · simp only [hEq, ↓reduceIte] at hBer ⊢
    have hCer : C.isErased tps θ = true := by simpa [GRegionAbs.isErased] using hBer
    have hCA := uniqueAbsAt_all_eq_fan hA huniq C hC (beq_iff_eq.mp hEq)
    subst hCA
    obtain ⟨hv, hp⟩ := her C hC hCer
    refine ⟨?_, hp⟩
    cases hps : pre ++ suf with
    | nil => rfl
    | cons x _ =>
      have hx := hsub x (hps ▸ List.mem_cons_self)
      rw [hv] at hx; cases hx
  · have hbf : (C.absId == aid) = false := Bool.eq_false_iff.mpr hEq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
    exact her C hC hBer

private theorem pipePairsAdjacent_updateAbsVals_top {Ω : GState} (hadj : PipePairsAdjacent Ω.abs)
    (aid : LLBCSharp.AbsId) (vals' : List GVal) :
    PipePairsAdjacent (Ω.updateAbsVals aid vals').abs := by
  dsimp only [GState.updateAbsVals]
  exact pipePairsAdjacent_map_of_shape _ (fun B₁ B₂ => by
    split <;> split <;> simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut]) hadj

private theorem uniqueAbsAt_updateAbsVals_top {Ω : GState} {aid aid' : LLBCSharp.AbsId}
    (h : Ω.UniqueAbsAt aid) (vals' : List GVal) :
    (Ω.updateAbsVals aid' vals').UniqueAbsAt aid := by
  dsimp only [GState.UniqueAbsAt, GState.updateAbsVals] at h ⊢
  rw [List.filter_map]
  have hfn : ((fun B : GRegionAbs => B.absId == aid) ∘
      (fun B : GRegionAbs => if B.absId == aid' then { B with vals := vals' } else B)) =
      fun B : GRegionAbs => B.absId == aid := by
    funext B; dsimp only [Function.comp_def]; split <;> rfl
  rw [hfn, List.length_map]; exact h

private theorem gTy_eqUpToRegions_tvar_eq {τ_gb : GTy} {tp_id : TyVar}
    (h : τ_gb.eqUpToRegions (.tvar tp_id) = true) : τ_gb = .tvar tp_id := by
  cases τ_gb <;> simp [GTy.eqUpToRegions] at h
  subst h; rfl

theorem postSplitPendingAndClear_fanoutInv {tps : List TyParamDecl} {θ : TySubst}
    {Ω Ω₁ Ω₂ : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs} {pre suf : List GVal}
    {h_borrow : GHole} {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal}
    {targets : List GSplitPendingTarget}
    (_htargets_ne : targets ≠ [])
    (_htargets_nd : (targets.map GSplitPendingTarget.pipeId).Nodup)
    (_htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hA : Ω.lookupAbs? aid = some A) (hA_vals : A.vals = pre ++ [.loanMut ℓ τ_in] ++ suf)
    (_huniqA : Ω.UniqueAbsAt aid) (_hbor : Ω.lookupHole? h_borrow = some (.borrowMut ℓ v_gb))
    (_hnotInBor : h_borrow.insideBorrowedValue = false) (hnotInAbs : h_borrow.insideAbs = false)
    (_hborTy : τ_in.hasBorrowsOf tps = true)
    (_hsize : sizeEqBool v_gb.ty τ_in = true) (_hty_gb : v_gb.ty.eqUpToRegions τ_in = true)
    (hupd₁ : Ω.updateHole? h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.updateHole? (.inAbs aid pre.length .hole) (.ignored τ_in) = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.lookupAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p)
    (hvalid : (substGTySym θ τ_in).hasBorrows = true →
      ReorgGen.splitPendingValidFanout false tps θ Ω₂ (.inAbs aid pre.length .hole) ℓ τ_in v_gb targets)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hfree_end : τ_in.hasExplicitBorrowsGen = true ∨
      (v_gb.isSymBGen = true ∧
       ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧
         A_pipe.isImplicit = true ∧
         ∀ r ∈ t.R_reg, r ∈ A_pipe.regions ∧
           ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧ τ_in = .tvar tp.id))
    (_hsplit_ign : (splitPendingByTyGen tps (targets.flatMap GSplitPendingTarget.R_reg) v_gb τ_in).1 = .ignored τ_in)
    (hinv : FanoutStmtInv tps θ Ω) :
    FanoutStmtInv tps θ ((updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf)) := by
  obtain ⟨her, hadj, huniqAll⟩ := hinv
  have huniq_bor := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
  have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hupd₁
  have hadj₁ := pipePairsAdjacent_updateHole? hadj hupd₁
  have huniqAll₁ : ∀ id, Ω₁.UniqueAbsAt id := fun id => uniqueAbsAt_updateHole? (huniqAll id) hupd₁
  have her₂ := erasedAbsEmptyVals_updateHole? tps θ her₁ (uniqueAbsIn_of_all_reorg huniqAll₁ _) hupd₂
  have hadj₂ := pipePairsAdjacent_updateHole? hadj₁ hupd₂
  have huniqAll₂ : ∀ id, Ω₂.UniqueAbsAt id := fun id => uniqueAbsAt_updateHole? (huniqAll₁ id) hupd₂
  have hA₁ : Ω₁.lookupAbs? aid = some A := by
    dsimp only [GState.lookupAbs?]; rw [updateHole?_insideAbs_false_abs_top hupd₁ hnotInAbs]; exact hA
  have hΩ₂_eq := Option.some.inj (hupd₂.symm.trans (updateHole?_inAbs_mid_eq_fan hA₁ hA_vals))
  have hA₂ : Ω₂.lookupAbs? aid = some { A with vals := pre ++ [.ignored τ_in] ++ suf } := by
    rw [hΩ₂_eq]; exact lookupAbs?_updateAbsVals_self_fan hA₁ _
  have her_mid : ErasedAbsEmptyVals tps θ (updateGAbsListMulti tps Ω₂ targets v_gb τ_in) := by
    cases hb : (substGTySym θ τ_in).hasBorrows
    · obtain ⟨_, _, hsplit_none⟩ := postSplit_free_targets_r_nil_fan himp_uniq hb hfree_end
      intro B hB hBer
      rw [updateGAbsListMulti, List.mem_map] at hB
      rcases hB with ⟨B₀, hB₀, rfl⟩
      cases hf : targets.find? (fun t => t.pipeId == B₀.absId) with
      | none =>
        simp only [hf] at hBer ⊢
        exact her₂ B₀ hB₀ hBer
      | some t =>
        have ht : t ∈ targets := List.mem_of_find?_eq_some hf
        have hid : t.pipeId = B₀.absId := by simpa [beq_iff_eq] using List.find?_some hf
        obtain ⟨A_pipe, hlookP, huniqP, hprojsP⟩ := hpipes t ht
        have hBeq := uniqueAbsAt_all_eq_fan hlookP huniqP B₀ hB₀ hid.symm
        subst hBeq
        rw [hf] at hBer
        have hB₀er : B₀.isErased tps θ = true := by simpa [GRegionAbs.isErased] using hBer
        obtain ⟨hv₀, hp₀⟩ := her₂ B₀ hB₀ hB₀er
        obtain ⟨hpv, hpp⟩ := hsplit_none t ht
        dsimp only
        refine ⟨by simp [hv₀, hpv], fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp1 | hp2
        · apply hp₀ p
          rw [hprojsP]
          rcases List.mem_append.mp hp1 with hp_pre | hp_suf
          · exact List.mem_append_left _ (List.mem_append_left _ hp_pre)
          · exact List.mem_append_right _ hp_suf
        · exact hpp p hp2
    · have hnonEr := (hvalid hb).2.2.2.2.2.2.2.1
      refine erasedAbsEmptyVals_updateGAbsListMulti tps θ her₂ _ _ _ (fun t ht B hB hBeq => ?_)
      obtain ⟨A_pipe, hAp, _⟩ := hnonEr t ht
      obtain ⟨_, _, huniqP, _⟩ := hpipes t ht
      rwa [uniqueAbsAt_all_eq_fan hAp huniqP B hB hBeq]
  have hadj_mid := pipePairsAdjacent_updateGAbsListMulti tps hadj₂ targets v_gb τ_in
  have huniqAll_mid : ∀ id, (updateGAbsListMulti tps Ω₂ targets v_gb τ_in).UniqueAbsAt id :=
    fun id => uniqueAbsAt_updateGAbsListMulti tps (huniqAll₂ id) targets v_gb τ_in
  have her_fin : ErasedAbsEmptyVals tps θ
      ((updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf)) := by
    intro B hB hBer
    simp only [GState.updateAbsVals, List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩
    by_cases hEq : (C.absId == aid) = true
    · simp only [hEq, ↓reduceIte] at hBer ⊢
      have hCer : C.isErased tps θ = true := by simpa [GRegionAbs.isErased] using hBer
      have hC_nil := (her_mid C hC hCer).1
      have hC_aid : C.absId = aid := beq_iff_eq.mp hEq
      have hlookup : ∃ C₀ ∈ Ω₂.abs, C₀.absId = aid ∧ C.vals.length ≥ C₀.vals.length := by
        rw [updateGAbsListMulti, List.mem_map] at hC
        rcases hC with ⟨C₀, hC₀, rfl⟩
        cases hf : targets.find? (fun t => t.pipeId == C₀.absId) with
        | none => exact ⟨C₀, hC₀, by simpa [hf] using hC_aid, Nat.le_refl _⟩
        | some t =>
          simp only [hf] at hC_aid ⊢
          exact ⟨C₀, hC₀, hC_aid, by simp⟩
      obtain ⟨C₀, hC₀, hC₀aid, hle⟩ := hlookup
      have hC₀_eq := uniqueAbsAt_all_eq_fan hA₂ (huniqAll₂ aid) C₀ hC₀ hC₀aid
      rw [hC₀_eq] at hle; simp at hle
      rw [hC_nil] at hle; cases hle
    · have hbf : (C.absId == aid) = false := Bool.eq_false_iff.mpr hEq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
      exact her_mid C hC hBer
  exact ⟨her_fin, pipePairsAdjacent_updateAbsVals_top hadj_mid aid _,
    fun id => uniqueAbsAt_updateAbsVals_top (huniqAll_mid id) _⟩

private theorem uniqueAbsIn_of_all_top {Ω : GState} (h : ∀ id, Ω.UniqueAbsAt id) :
    ∀ gh : GHole, gh.UniqueAbsIn Ω
  | .inVar _ _ => trivial
  | .inAbs aid _ _ => h aid
  | .hole | .pairL _ _ | .pairR _ _ | .sumLeft _ _ | .sumRight _ _
  | .borrowMut _ _ | .loanShr _ _ => trivial

private theorem substGRegionAbsFanout?_head_vals_top (tps : List TyParamDecl) (θ : TySubst)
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

private theorem gState_abs_projs_updateHole?_insideAbs_false_top {Ω Ω' : GState} {h : GHole} {w : GVal}
    (hupd : Ω.updateHole? h w = some Ω') (hna : h.insideAbs = false) :
    Ω'.abs.map GRegionAbs.projs = Ω.abs.map GRegionAbs.projs := by
  rw [updateHole?_insideAbs_false_abs_top hupd hna]

private theorem substGAbsProj?_pending_inv_top {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} {ℓ' : LLBC.Loan} {τ' : LLBCSharp.Ty} {R' : List LLBC.RegionVar}
    (h : substGAbsProj? tps θ p = some (.pendingProjBorrows ℓ' τ' R')) :
    p.isPendingProjBorrowsGen = true ∧ p.containsLoan ℓ' = true := by
  cases p <;> dsimp only [substGAbsProj?] at h <;> split at h <;> cases h
  simp [GAbsProj.isPendingProjBorrowsGen, GAbsProj.containsLoan]

private theorem substGAbsProjDedup?_pending_inv_top {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} {ℓ' : LLBC.Loan} {τ' : LLBCSharp.Ty} {R' : List LLBC.RegionVar}
    (h : substGAbsProjDedup? tps θ p = some (.pendingProjBorrows ℓ' τ' R')) :
    p.isPendingProjBorrowsGen = true ∧ p.containsLoan ℓ' = true := by
  cases p <;> dsimp only [substGAbsProjDedup?] at h <;> split at h <;> cases h
  simp [GAbsProj.isPendingProjBorrowsGen, GAbsProj.containsLoan]

private theorem substGAbsProjAt?_pending_inv_top {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {p : GAbsProj} {ℓ' : LLBC.Loan} {τ' : LLBCSharp.Ty} {R' : List LLBC.RegionVar}
    (h : substGAbsProjAt? tps θ c p = some (.pendingProjBorrows ℓ' τ' R')) :
    p.isPendingProjBorrowsGen = true ∧ p.containsLoan ℓ' = true := by
  cases p <;> dsimp only [substGAbsProjAt?] at h <;> split at h <;> cases h
  simp [GAbsProj.isPendingProjBorrowsGen, GAbsProj.containsLoan]

theorem postSplitPendingAndClear_substFanout_itree {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω Ω₁ Ω₂ : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs} {pre suf : List GVal}
    {h_borrow : GHole} {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal}
    {targets : List GSplitPendingTarget}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (huniqAll : ∀ id, Ω.UniqueAbsAt id)
    (htargets_ne : targets ≠ [])
    (htargets_nd : (targets.map GSplitPendingTarget.pipeId).Nodup)
    (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hpipe_ne : ∀ t ∈ targets, t.pipeId ≠ aid)
    (hA : Ω.lookupAbs? aid = some A) (hA_vals : A.vals = pre ++ [.loanMut ℓ τ_in] ++ suf)
    (huniqA : Ω.UniqueAbsAt aid)
    (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false)
    (hbor : Ω.lookupHole? h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = false) (hnotInAbs : h_borrow.insideAbs = false)
    (hborTy : τ_in.hasBorrowsOf tps = true)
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
    (hsplit_valid : (substGTySym θ τ_in).hasBorrows = true →
      ReorgGen.splitPendingValidFanout false tps θ Ω₂ (.inAbs aid pre.length .hole) ℓ τ_in v_gb targets)
    (hsplit_taint : (substGTySym θ τ_in).hasBorrows = true →
      ReorgGen.splitPendingTaintOkFanout false tps θ Ω₂ τ_in v_gb targets)
    (k_r : ContITree E R) :
    let Ω_c := substGStateFanout tps θ Ω
    let Ω_mid_c := postSplitPendingClearMidStateFanout tps θ Ω₂ aid pre suf τ_in v_gb targets
    let Ω_final_c := substGStateFanout tps θ ((updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf))
    let k_out := synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r
    LLBCSharp.ReorgITree Ω_c Ω_mid_c k_r k_out ∧
      LLBCSharp.StateRelITree Ω_mid_c Ω_final_c k_r k_r := by
  intro Ω_c Ω_mid_c Ω_final_c k_out
  have hnerA : A.isErased tps θ = false := by
    cases h : A.isErased tps θ
    · rfl
    · have hv := (her A (List.mem_of_find?_eq_some hA) h).1
      rw [hA_vals] at hv; simp at hv
  have hloan := lookupHole?_inAbs_mid_fan hA hA_vals
  have hclean_loan := lookupHole?_some_isRootedClean hloan
  have hclean_bor := lookupHole?_some_isRootedClean hbor
  have huniq_loan := uniqueAbsIn_of_all_top huniqAll (GHole.inAbs aid pre.length .hole)
  have huniq_bor := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
  have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hupd₁
  have huniqAll₁ : ∀ id, Ω₁.UniqueAbsAt id := fun id => uniqueAbsAt_updateHole? (huniqAll id) hupd₁
  have huniq_loan₁ := uniqueAbsIn_of_all_top huniqAll₁ (GHole.inAbs aid pre.length .hole)
  have her₂ := erasedAbsEmptyVals_updateHole? tps θ her₁ huniq_loan₁ hupd₂
  have huniqAll₂ : ∀ id, Ω₂.UniqueAbsAt id := fun id => uniqueAbsAt_updateHole? (huniqAll₁ id) hupd₂
  have hA₁ : Ω₁.lookupAbs? aid = some A := by
    dsimp only [GState.lookupAbs?]; rw [updateHole?_insideAbs_false_abs_top hupd₁ hnotInAbs]; exact hA
  have hΩ₂_eq := Option.some.inj (hupd₂.symm.trans (updateHole?_inAbs_mid_eq_fan hA₁ hA_vals))
  have hA₂ : Ω₂.lookupAbs? aid = some { A with vals := pre ++ [.ignored τ_in] ++ suf } := by
    rw [hΩ₂_eq]; exact lookupAbs?_updateAbsVals_self_fan hA₁ _
  have hid_A : A.absId = aid := beq_iff_eq.mp (List.find?_some (p := fun B : GRegionAbs => B.absId == aid) hA)
  cases hb : (substGTySym θ τ_in).hasBorrows
  · have hmid_eq : Ω_mid_c = substGStateFanout tps θ (Ω₂.updateAbsVals aid (pre ++ [v_gb] ++ suf)) := by
      simp [Ω_mid_c, postSplitPendingClearMidStateFanout, hb]
    have hk_eq : k_out = LLBCSharp.applyReorgEndMutITree Ω_c (.abs (fanoutAbsId aid 0) pre.length)
        (substGHoleFanout h_borrow) k_r := by
      simp [k_out, synthPostSplitPendingClearITreeFanout, hb, Ω_c]
    rw [hmid_eq, hk_eq]
    obtain ⟨hsb, hregs_nil, _⟩ := postSplit_free_targets_r_nil_fan himp_uniq hb hfree_end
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
    have hupd₁_c : (substGStateFanout tps θ Ω).update (substGHoleFanout h_borrow)
        (.bot (.refMut 0 (substGVal θ (.symB σ_gb (.tvar tp_id))).ty)) =
        some (substGStateFanout tps θ Ω₁) := by
      dsimp only [substGStateFanout]
      have hu := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq_bor hupd₁
      have hbot : substGValWith false (fun _ => 0) θ (.bot (.refMut 0 (.tvar tp_id))) =
          .bot (.refMut 0 (substGVal θ (.symB σ_gb (.tvar tp_id))).ty) := by
        have hty_v : (substGVal θ (.symB σ_gb (.tvar tp_id))).ty = substGTySym θ (.tvar tp_id) := by
          rw [hv_gb_c]; rfl
        rw [hty_v]; rfl
      have hbot_eq : (GVal.symB σ_gb (.tvar tp_id)).ty = .tvar tp_id := rfl
      rw [hbot_eq, hbot] at hu
      exact hu
    have hloan_c : Ω_c.lookup (.abs (fanoutAbsId aid 0) pre.length) =
        some (.loanMut ℓ (substGTySym θ (.tvar tp_id))) := by
      dsimp only [Ω_c, substGStateFanout]
      simpa [substGHoleFanout, substGValHole, substGValWith] using
        substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq_loan hloan
    have hbor_c : Ω_c.lookup (substGHoleFanout h_borrow) =
        some (.borrowMut ℓ (substGVal θ (.symB σ_gb (.tvar tp_id)))) := by
      dsimp only [Ω_c, substGStateFanout]
      have hb_l := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq_bor hbor
      simpa [substGVal, substGValWith] using hb_l
    have hnb_bor_c : (substGHoleFanout h_borrow).insideBorrowedValue = false := by
      simpa [substGHoleFanout_insideBorrowedValue hclean_bor] using hnotInBor
    have hna_bor_c : (substGHoleFanout h_borrow).insideAbs = false := by
      simpa [substGHoleFanout_insideAbs hclean_bor] using hnotInAbs
    have huniq_loan_c : (LLBCSharp.Hole.abs (fanoutAbsId aid 0) pre.length).UniqueAbsIn Ω_c := by
      dsimp only [Ω_c, substGStateFanout]
      simpa [substGHoleFanout, substGValHole] using
        substGStateFanoutWith_uniqueAbsIn false (fun _ => 0) tps θ hclean_loan huniq_loan
    have hupd₂_end : Ω₁.updateHole? (.inAbs aid pre.length .hole) (.symB σ_gb (.tvar tp_id)) =
        some (Ω₂.updateAbsVals aid (pre ++ [.symB σ_gb (.tvar tp_id)] ++ suf)) := by
      rw [updateHole?_inAbs_mid_eq_fan hA₁ hA_vals, hΩ₂_eq, updateAbsVals_twice_fan]
    have hupd₂_c : (substGStateFanout tps θ Ω₁).update (.abs (fanoutAbsId aid 0) pre.length)
          (substGVal θ (.symB σ_gb (.tvar tp_id))) =
        some (substGStateFanout tps θ (Ω₂.updateAbsVals aid (pre ++ [.symB σ_gb (.tvar tp_id)] ++ suf))) := by
      dsimp only [substGStateFanout]
      simpa [substGHoleFanout, substGValHole, substGVal] using
        substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her₁ huniq_loan₁ hupd₂_end
    have hvalid_c : (substGVal θ (.symB σ_gb (.tvar tp_id))).canEndMutBor = true := by
      rw [hv_gb_c]; rfl
    have hsz_c : (substGVal θ (.symB σ_gb (.tvar tp_id))).sizeof = (substGTySym θ (.tvar tp_id)).sizeof :=
      substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsize)
    have hplain_c : (LLBCSharp.Hole.abs (fanoutAbsId aid 0) pre.length).insideAbs = true →
        (substGVal θ (.symB σ_gb (.tvar tp_id))).hasPlainTy (substGTySym θ (.tvar tp_id)) = true := by
      intro _; rw [hv_gb_c]; simp [LLBCSharp.Val.hasPlainTy]
    have hty_c : LLBCSharp.EqUpToRegions
        (LLBCSharp.stateValTy Ω_c (substGVal θ (.symB σ_gb (.tvar tp_id))))
        (substGTySym θ (.tvar tp_id)) := by
      simp [hv_gb_c, LLBCSharp.stateValTy]; exact .refl _
    have hnoPend_c : ∀ B_c ∈ Ω_c.abs, ∀ p_c ∈ B_c.projs,
        ¬ (p_c.isPendingProjBorrows = true ∧ p_c.containsLoan ℓ = true) := by
      intro B_c hB_c p_c hp_c ⟨hp_pb, hp_loan⟩
      cases p_c with
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
        simp [LLBCSharp.AbsProj.isPendingProjBorrows] at hp_pb
      | pendingProjBorrows ℓ_c τ_c R_c =>
        have hℓeq : ℓ = ℓ_c := by simpa [LLBCSharp.AbsProj.containsLoan] using hp_loan
        subst hℓeq
        simp only [Ω_c, substGStateFanout, substGStateFanoutWith, mem_substGAbsListFanout_iff] at hB_c
        obtain ⟨B, hB, hBc⟩ := hB_c
        obtain ⟨_, _, _, hEq⟩ := mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ _ hBc
        rw [hEq] at hp_c
        dsimp only [substGRegionAbsOne, fanoutMappedProjs] at hp_c
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap] at hp_c
        obtain ⟨p, hp, hp_sub⟩ := hp_c
        have hp_orig : p.isPendingProjBorrowsGen = true ∧ p.containsLoan ℓ = true := by
          split at hp_sub
          · exact substGAbsProjAt?_pending_inv_top hp_sub
          · exact substGAbsProjDedup?_pending_inv_top hp_sub
        have hB_in_Ω₂ : ∃ B₂ ∈ Ω₂.abs, B₂.absId = B.absId ∧ B₂.projs = B.projs := by
          have hB₁ : B ∈ Ω₁.abs := by rw [updateHole?_insideAbs_false_abs_top hupd₁ hnotInAbs]; exact hB
          have hB₂_mem : { B with vals := if B.absId == aid then pre ++ [.ignored (.tvar tp_id)] ++ suf else B.vals } ∈ Ω₂.abs := by
            rw [hΩ₂_eq, GState.updateAbsVals]; exact List.mem_map.mpr ⟨B, hB₁, by split <;> rfl⟩
          exact ⟨_, hB₂_mem, by split <;> rfl, by split <;> rfl⟩
        obtain ⟨B₂, hB₂, _, hB₂projs⟩ := hB_in_Ω₂
        cases hf : targets.find? (fun t => t.pipeId == B₂.absId) with
        | none =>
          have hop := hother_pend B₂ hB₂ p
          simp only [hf] at hop
          exact hop (hB₂projs ▸ hp) ⟨hp_orig.1, Or.inl hp_orig.2⟩
        | some t =>
          have ht : t ∈ targets := List.mem_of_find?_eq_some hf
          have htid : t.pipeId = B₂.absId := by simpa [beq_iff_eq] using List.find?_some hf
          obtain ⟨A_pipe, hlookP, huniqP, hprojsP, _⟩ := hpipes t ht
          have hBeq := uniqueAbsAt_all_eq_fan hlookP huniqP B₂ hB₂ htid.symm
          have hBp : B.projs = t.pre_p ++ [.pendingProjBorrows ℓ (.tvar tp_id) t.R_reg] ++ t.suf_p := by
            rw [← hB₂projs, hBeq, hprojsP]
          rw [hBp] at hp
          rcases List.mem_append.mp hp with hp_pre_pend | hp_suf
          · rcases List.mem_append.mp hp_pre_pend with hp_pre | hp_mid
            · have hop := hother_pend B₂ hB₂ p
              simp only [hf] at hop
              exact hop (List.mem_append_left _ hp_pre) ⟨hp_orig.1, Or.inl hp_orig.2⟩
            · simp only [List.mem_singleton] at hp_mid
              subst hp_mid
              split at hp_sub
              · exact absurd (@substGAbsProjAt?_eq_none_of_substGAbsProj?_eq_none tps θ _
                  (.pendingProjBorrows ℓ (.tvar tp_id) t.R_reg)
                  (by simp [substGAbsProj?, hregs_nil t ht])) (fun h => by rw [hp_sub] at h; cases h)
              · simp [substGAbsProjDedup?, flatMap_mapRegionDedup_eraseDups_isEmpty, hregs_nil t ht] at hp_sub
          · have hop := hother_pend B₂ hB₂ p
            simp only [hf] at hop
            exact hop (List.mem_append_right _ hp_suf) ⟨hp_orig.1, Or.inl hp_orig.2⟩
    have hnonNested_c : (LLBCSharp.Hole.abs (fanoutAbsId aid 0) pre.length).insideAbs = true →
        ((substGTySym θ (.tvar tp_id)).hasBorrows && (substGTySym θ (.tvar tp_id)).nestedMutShapeOk) = false := by
      intro _; simp [hb]
    have hreorg : LLBCSharp.ReorgITree Ω_c
        (substGStateFanout tps θ (Ω₂.updateAbsVals aid (pre ++ [.symB σ_gb (.tvar tp_id)] ++ suf))) k_r
        (LLBCSharp.applyReorgEndMutITree Ω_c (.abs (fanoutAbsId aid 0) pre.length)
          (substGHoleFanout h_borrow) k_r) :=
      .endMutBorrow hloan_c hbor_c hnb_bor_c hna_bor_c hvalid_c hupd₁_c hupd₂_c
        hsz_c hplain_c huniq_loan_c hty_c hnoPend_c hnonNested_c
        (substGHoleFanout_insideStaticAbs_false false (fun _ => 0) hnc hclean_loan huniq_loan
          (by dsimp only [GHole.insideStaticAbs, GHole.absId?, Option.bind]; rw [hA]; exact hnotStatic))
    refine ⟨hreorg, ?_⟩
    let S_end := Ω₂.updateAbsVals aid (pre ++ [.symB σ_gb (.tvar tp_id)] ++ suf)
    have hA_end : S_end.lookupAbs? aid = some { A with vals := pre ++ [.symB σ_gb (.tvar tp_id)] ++ suf } :=
      lookupAbs?_updateAbsVals_self_fan hA₂ _
    have huniq_end : S_end.UniqueAbsAt aid := uniqueAbsAt_updateAbsVals_top (huniqAll₂ aid) _
    have hA_end_a : S_end.lookupAbs? ({ A with vals := pre ++ [GVal.symB σ_gb (.tvar tp_id)] ++ suf }).absId =
        some { A with vals := pre ++ [GVal.symB σ_gb (.tvar tp_id)] ++ suf } := by
      simpa [hid_A] using hA_end
    have huniq_end_a : S_end.UniqueAbsAt ({ A with vals := pre ++ [GVal.symB σ_gb (.tvar tp_id)] ++ suf }).absId := by
      simpa [hid_A] using huniq_end
    have hfind_c := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ
      hA_end_a huniq_end_a hnerA (fanoutCount_pos_of_not_erased tps θ hnerA)
    obtain ⟨Ac, hsub_cons, hupd_end⟩ := substGStateFanoutWith_updateAbsVals false (fun _ => 0) tps θ
      hA_end_a huniq_end_a hnerA (pre ++ suf)
    have hget0 : (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ S_end.abs)
        { A with vals := pre ++ [GVal.symB σ_gb (.tvar tp_id)] ++ suf })[0]? = some Ac := by
      rw [hsub_cons]; rfl
    rw [hget0] at hfind_c
    have hAc_id : Ac.absId = fanoutAbsId aid 0 := by
      simpa [hid_A] using state_findAbs?_absId_fan hfind_c
    have hAc_vals : Ac.vals = (pre ++ [GVal.symB σ_gb (.tvar tp_id)] ++ suf).map (substGValWith false (fun _ => 0) θ) :=
      substGRegionAbsFanout?_head_vals_top tps θ _ hsub_cons
    have hdrop : Ac.vals.drop ((pre ++ [GVal.symB σ_gb (.tvar tp_id)] ++ suf).map
        (substGValWith false (fun _ => 0) θ)).length = [] := by
      rw [hAc_vals]; exact List.drop_length
    have hvals_c : Ac.vals = pre.map (substGValWith false (fun _ => 0) θ) ++
        [substGVal θ (.symB σ_gb (.tvar tp_id))] ++ suf.map (substGValWith false (fun _ => 0) θ) := by
      rw [hAc_vals]; simp [List.map_append, substGVal]
    have hclear_c : (substGVal θ (.symB σ_gb (.tvar tp_id))).hasNoLoansOrBorrows = true := by
      rw [hv_gb_c]; rfl
    have huniq_c : (substGStateFanout tps θ S_end).UniqueAbsAt (fanoutAbsId aid 0) := by
      dsimp only [substGStateFanout]
      simpa [hid_A] using substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ (hid_A ▸ huniq_end) (idx := 0)
    have hrel_step : LLBCSharp.StateRelITree (substGStateFanout tps θ S_end)
        (substGStateFanout tps θ (S_end.updateAbsVals aid (pre ++ suf))) k_r k_r := by
      dsimp only [substGStateFanout]
      rw [hid_A] at hupd_end
      rw [hupd_end, hdrop, List.append_nil, List.map_append]
      have hstep := LLBCSharp.StateRelITree.absClearValue (E := E) (R := R) (k_r := k_r)
        (by rw [hAc_id]; simpa [hid_A] using hfind_c) hclear_c hvals_c (by rw [hAc_id]; exact huniq_c)
      simpa [hAc_id] using hstep
    have hfinal_eq : Ω_final_c = substGStateFanout tps θ (S_end.updateAbsVals aid (pre ++ suf)) := by
      dsimp only [Ω_final_c, S_end]
      rw [updateAbsVals_twice_fan, updateGAbsListMulti_updateAbsVals_comm_fan _ _ _ _ _ _ _ hpipe_ne]
      exact postSplit_updateGAbsListMulti_substFanout_eq himp_uniq hb hfree_end
        (Ω₂.updateAbsVals aid (pre ++ suf))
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
          have hBeq := uniqueAbsAt_all_eq_fan hlookP huniqP B hB₂ hBid
          rw [hBeq]; exact hprojsP)
    rw [hfinal_eq]; exact hrel_step
  · have hmid_eq : Ω_mid_c = substGStateFanout tps θ (updateGAbsListMulti tps Ω₂ targets v_gb τ_in) := by
      simp [Ω_mid_c, postSplitPendingClearMidStateFanout, hb]
    have hpipes' : ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧
        A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p := fun t ht => by
      obtain ⟨A_pipe, h1, h2, h3, _⟩ := hpipes t ht; exact ⟨A_pipe, h1, h2, h3⟩
    have hv_split := hsplit_valid hb
    have hne_t : (expandGSplitTargets tps θ Ω₂ τ_in targets).isEmpty = false := by
      cases h : expandGSplitTargets tps θ Ω₂ τ_in targets with
      | nil => exact False.elim (hv_split.1 h)
      | cons _ _ => rfl
    have hk_eq : k_out = lowerReorgGenContFanout tps θ (ReorgGen.splitPendingMutBorrow htargets_ne
        htargets_nd htargets_disj hloan rfl hbor hnotInBor hnotInAbs hborTy hsize hty_gb
        hupd₁ (hsplit_ign ▸ hupd₂) hpipes' huniqA) k_r := by
      dsimp only [k_out, synthPostSplitPendingClearITreeFanout, lowerReorgGenContFanout,
        substGHoleFanout, substGValHole]
      simp [hb, hne_t]
    rw [hmid_eq, hk_eq]
    have hreorg := reorgGen_splitPendingMutBorrow_fanout_sound false tps θ htargets_ne htargets_nd
      htargets_disj hloan rfl hbor hnotInBor hnotInAbs hborTy hsize hty_gb hupd₁
      (hsplit_ign ▸ hupd₂) hpipes' huniqA her huniqAll
      (by dsimp only [ReorgGen.validFanout]; exact ⟨hv_split, hsplit_taint hb⟩) k_r
    refine ⟨hreorg, ?_⟩
    let S_mid := updateGAbsListMulti tps Ω₂ targets v_gb τ_in
    have hA_mid : S_mid.lookupAbs? aid = some { A with vals := pre ++ [.ignored τ_in] ++ suf } := by
      dsimp only [S_mid]; rw [updateGAbsListMulti_lookupAbs?_ne_fan tps Ω₂ targets v_gb τ_in aid hpipe_ne]; exact hA₂
    have huniq_mid : S_mid.UniqueAbsAt aid :=
      uniqueAbsAt_updateGAbsListMulti tps (huniqAll₂ aid) targets v_gb τ_in
    have her_mid : ErasedAbsEmptyVals tps θ S_mid :=
      erasedAbsEmptyVals_reorgGen (taintFloor := false) tps θ
        (ReorgGen.splitPendingMutBorrow htargets_ne htargets_nd htargets_disj hloan rfl hbor
          hnotInBor hnotInAbs hborTy hsize hty_gb hupd₁ (hsplit_ign ▸ hupd₂) hpipes' huniqA)
        her huniqAll ⟨hv_split, hsplit_taint hb⟩
    have hclear_ign : (GVal.ignored τ_in).hasNoLoansOrBorrows tps = true := rfl
    have hA_mid_a : S_mid.lookupAbs? ({ A with vals := pre ++ [GVal.ignored τ_in] ++ suf }).absId =
        some { A with vals := pre ++ [GVal.ignored τ_in] ++ suf } := by
      simpa [hid_A] using hA_mid
    have huniq_mid_a : S_mid.UniqueAbsAt ({ A with vals := pre ++ [GVal.ignored τ_in] ++ suf }).absId := by
      simpa [hid_A] using huniq_mid
    have hrel := stateRelGen_absClearValue_substFanout tps θ her_mid hA_mid_a
      hclear_ign rfl huniq_mid_a k_r
    simpa [S_mid, hid_A] using hrel

/-! ## Section 3: Generic `TaintFloor` Lifting (`taintGStateAbsIds`, `taintStateRelGen_fanout`) -/

@[simp] theorem taintGRegionAbsOf_isFannedOut (ids : List LLBCSharp.AbsId) (b : Bool) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).isFannedOut = A.isFannedOut := by
  simp [GRegionAbs.isFannedOut]

@[simp] theorem taintGRegionAbsOf_fanoutRegions (ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).fanoutRegions tps θ = A.fanoutRegions tps θ := by
  simp [GRegionAbs.fanoutRegions]

@[simp] theorem taintGRegionAbsOf_fanoutCount (ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst) (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).fanoutCount tps θ = A.fanoutCount tps θ := by
  simp [GRegionAbs.fanoutCount]

@[simp] theorem taintGRegionAbsOf_projLoansData (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) :
    (taintGRegionAbsOf ids b A).projLoansData = A.projLoansData := by
  simp [GRegionAbs.projLoansData]

@[simp] theorem taintGRegionAbsOf_containsLoanShr (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) (ℓ : LLBC.Loan) :
    (taintGRegionAbsOf ids b A).containsLoanShr ℓ = A.containsLoanShr ℓ := by
  simp [GRegionAbs.containsLoanShr]

@[simp] theorem taintGRegionAbsOf_containsSym (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) (σ : LLBCSharp.SymId) :
    (taintGRegionAbsOf ids b A).containsSym σ = A.containsSym σ := by
  simp [GRegionAbs.containsSym]

private theorem substGRegionAbsFanout?_taint (g_ids c_ids : List LLBCSharp.AbsId)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (m : List FanoutMeta) (B : GRegionAbs)
    (hcov : B.isErased tps θ = false → ∀ idx < B.fanoutCount tps θ,
      fanoutAbsId B.absId idx ∈ c_ids ↔ B.absId ∈ g_ids) :
    substGRegionAbsFanout? false (fun _ => 0) tps θ m (taintGRegionAbsOf g_ids true B) =
      (substGRegionAbsFanout? false (fun _ => 0) tps θ m B).map (taintAbsOf c_ids true) := by
  dsimp only [substGRegionAbsFanout?]
  rw [taintGRegionAbsOf_isErased, taintGRegionAbsOf_isFannedOut, taintGRegionAbsOf_fanoutRegions]
  cases hBer : B.isErased tps θ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hOne : ∀ idx (regs : List LLBC.RegionVar) cOpt, idx < B.fanoutCount tps θ →
        (LLBCSharp.staticRegion ∈ regs ↔ LLBCSharp.staticRegion ∈ B.regions) →
        substGRegionAbsOne false (fun _ => 0) tps θ m (taintGRegionAbsOf g_ids true B) idx regs cOpt =
        taintAbsOf c_ids true (substGRegionAbsOne false (fun _ => 0) tps θ m B idx regs cOpt) := by
      intro idx regs cOpt hidx hst_iff
      have hiff := hcov hBer idx hidx
      dsimp only [substGRegionAbsOne, taintAbsOf, taintAbsNoPureShr, taintGRegionAbsOf]
      by_cases hg : B.absId ∈ g_ids
      · have hc : fanoutAbsId B.absId idx ∈ c_ids := hiff.mpr hg
        by_cases hst : LLBCSharp.staticRegion ∈ B.regions
        · have hst_r : LLBCSharp.staticRegion ∈ regs := hst_iff.mpr hst
          simp [hg, hc, hst, hst_r, GRegionAbs.isFannedOut]
        · have hst_r : LLBCSharp.staticRegion ∉ regs := fun h => hst (hst_iff.mp h)
          simp [hg, hc, hst, hst_r, GRegionAbs.isFannedOut]
      · have hc : fanoutAbsId B.absId idx ∉ c_ids := fun h => hg (hiff.mp h)
        simp [hg, hc, GRegionAbs.isFannedOut]
    have hfan_st_iff : LLBCSharp.staticRegion ∈ B.fanoutRegions tps θ ↔
        LLBCSharp.staticRegion ∈ B.regions := by
      constructor
      · intro hmem
        by_cases hBst : LLBCSharp.staticRegion ∈ B.regions
        · exact hBst
        · have hns : B.regions.contains LLBCSharp.staticRegion = false :=
            Bool.eq_false_iff.mpr (by simpa using hBst)
          have hfc := fanoutRegions_containsStatic_false hnc hns
          rw [List.contains_iff_mem.mpr hmem] at hfc; cases hfc
      · intro hBst
        rw [GRegionAbs.mem_fanoutRegions_iff, List.mem_flatMap]
        refine ⟨LLBCSharp.staticRegion, hBst, ?_⟩
        rw [mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
        exact List.mem_cons_self
    cases hBf : B.isFannedOut
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact hOne 0 (B.fanoutRegions tps θ) none
        (GRegionAbs.fanoutCount_pos_of_not_erased hBer) hfan_st_iff
    · simp only [↓reduceIte, List.map_map]
      apply List.map_congr_left
      rintro ⟨c, idx⟩ hp
      dsimp only [Function.comp_def]
      have hmem_z := mem_zipIdx_reorg (B.fanoutRegions tps θ) 0 c idx hp
      have hidx_lt : idx < (B.fanoutRegions tps θ).length := by simpa using hmem_z.2.1
      have hc_mem : c ∈ B.fanoutRegions tps θ := List.mem_of_getElem? (by simpa using hmem_z.2.2)
      have hcnt : B.fanoutCount tps θ = (B.fanoutRegions tps θ).length := by
        simp [GRegionAbs.fanoutCount, hBer, hBf]
      refine hOne idx [c] (some c) (hcnt ▸ hidx_lt) ?_
      simp only [List.mem_singleton]
      constructor
      · intro hceq; subst hceq; exact hfan_st_iff.mp hc_mem
      · intro hBst
        have hlen1 : B.regions.length = 1 := by
          dsimp only [GRegionAbs.isFannedOut] at hBf
          simpa using (Bool.and_eq_true _ _ |>.mp hBf).2
        have hBregs : B.regions = [LLBCSharp.staticRegion] := by
          cases hregs : B.regions with
          | nil => simp [hregs] at hlen1
          | cons r rs =>
            cases rs with
            | cons _ _ => simp [hregs] at hlen1
            | nil =>
              rw [hregs, List.mem_singleton] at hBst
              subst hBst; rfl
        rw [fanoutRegions_static_of_noImpStatic θ hnoImpStatic hBregs, List.mem_singleton] at hc_mem
        exact hc_mem.symm
  · rfl

theorem substGStateFanout_taintGStateAbsIds (g_ids c_ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω : GState)
    (hcov : b = true → ∀ B ∈ Ω.abs, B.isErased tps θ = false →
      ∀ idx < B.fanoutCount tps θ, fanoutAbsId B.absId idx ∈ c_ids ↔ B.absId ∈ g_ids) :
    substGStateFanout tps θ (taintGStateAbsIds g_ids b Ω) =
      taintAbsIds c_ids b (substGStateFanout tps θ Ω) := by
  cases b
  · rfl
  · have hcovT := hcov rfl
    have hmeta : ∀ B : GRegionAbs,
        (taintGRegionAbsOf g_ids true B).absId = B.absId ∧
        (taintGRegionAbsOf g_ids true B).isFannedOut = B.isFannedOut ∧
        (taintGRegionAbsOf g_ids true B).regions = B.regions ∧
        (taintGRegionAbsOf g_ids true B).isErased tps θ = B.isErased tps θ ∧
        (taintGRegionAbsOf g_ids true B).fanoutCount tps θ = B.fanoutCount tps θ :=
      fun B => ⟨by simp, by simp, by simp, by simp, by simp⟩
    apply LLBCSharp.State.ext
    · intro _; rfl
    · simp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout,
        taintGStateAbsIds_true, taintAbsIds_true]
      rw [mkFanoutMeta_map_eq_self_rel tps θ (taintGRegionAbsOf g_ids true) hmeta Ω.abs]
      exact substGAbsListFanoutAux_map_rel false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs)
        (taintGRegionAbsOf g_ids true) (taintAbsOf c_ids true) Ω.abs
        (fun B hB => substGRegionAbsFanout?_taint g_ids c_ids tps θ hnc hnoImpStatic
          (mkFanoutMeta tps θ Ω.abs) B (hcovT B hB))
        (fun B₁ _ B₂ _ => by simp [isFanoutPipeMainPair])

private theorem le_foldl_max_fan (l : List Nat) (acc : Nat) :
    acc ≤ l.foldl Nat.max acc ∧ ∀ x ∈ l, x ≤ l.foldl Nat.max acc := by
  induction l generalizing acc with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons a xs ih =>
    have ⟨h1, h2⟩ := ih (Nat.max acc a)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 x hxs

def maxFanoutCount (tps : List TyParamDecl) (θ : TySubst) : Nat :=
  1 + (tps.map (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.length)).foldl Nat.max 0

def expandFanoutAbsIds (tps : List TyParamDecl) (θ : TySubst) (g_ids : List LLBCSharp.AbsId) :
    List LLBCSharp.AbsId :=
  g_ids.flatMap fun aid => (List.range (maxFanoutCount tps θ)).map (fanoutAbsId aid)

private theorem eraseDups_length_le_top {α : Type} [BEq α] :
    ∀ xs : List α, xs.eraseDups.length ≤ xs.length := by
  have hloop : ∀ xs acc : List α,
      (List.eraseDupsBy.loop (· == ·) xs acc).length ≤ acc.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp [List.eraseDupsBy.loop]
    | cons x xs ih =>
      intro acc
      dsimp only [List.eraseDupsBy.loop]
      split
      · exact Nat.le_trans (ih _) (by simp [List.length_cons])
      · exact Nat.le_trans (ih _) (by simp [List.length_cons]; omega)
  intro xs
  simpa [List.eraseDups, List.eraseDupsBy] using hloop xs []

theorem fanoutCount_le_maxFanoutCount (tps : List TyParamDecl) (θ : TySubst) (B : GRegionAbs) :
    B.fanoutCount tps θ ≤ maxFanoutCount tps θ := by
  dsimp only [GRegionAbs.fanoutCount, maxFanoutCount]
  cases B.isErased tps θ
  · cases hBf : B.isFannedOut
    · exact Nat.le_add_right 1 _
    · dsimp only [GRegionAbs.fanoutRegions]
      cases hreg : B.regions with
      | nil => simp
      | cons r rs =>
        cases rs with
        | cons _ _ => simp [GRegionAbs.isFannedOut, hreg] at hBf
        | nil =>
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, mapRegionDedup]
          dsimp only [mapRegion]
          cases hf : tps.find? (fun tp => tp.implicitRegion == some r) with
          | none =>
            exact Nat.le_trans (Nat.le_trans (eraseDups_length_le_top _) (eraseDups_length_le_top _))
              (by simp)
          | some tp =>
            have hmem : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.length ∈
                tps.map (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.length) :=
              List.mem_map.mpr ⟨tp, List.mem_of_find?_eq_some hf, rfl⟩
            have hle := (le_foldl_max_fan _ 0).2 _ hmem
            simp only [substGTySym, substGTy, Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_trans (Nat.le_trans (eraseDups_length_le_top _) (eraseDups_length_le_top _))
              (Nat.le_trans hle (Nat.le_add_left _ _))
  · simp

theorem fanoutAbsId_mem_expand_iff (tps : List TyParamDecl) (θ : TySubst)
    (g_ids : List LLBCSharp.AbsId) (aid : LLBCSharp.AbsId) {idx : Nat}
    (hlt : idx < maxFanoutCount tps θ) :
    fanoutAbsId aid idx ∈ expandFanoutAbsIds tps θ g_ids ↔ aid ∈ g_ids := by
  simp only [expandFanoutAbsIds, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, idx', _, heq⟩
    exact (fanoutAbsId_inj heq).1 ▸ ha
  · intro ha
    exact ⟨aid, ha, idx, hlt, rfl⟩

theorem substGStateFanout_taintGStateAbsIds_univ (g_ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω : GState) :
    substGStateFanout tps θ (taintGStateAbsIds g_ids b Ω) =
      taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ Ω) :=
  substGStateFanout_taintGStateAbsIds g_ids (expandFanoutAbsIds tps θ g_ids) b tps θ hnc hnoImpStatic Ω
    (fun _ B _ _ idx hidx =>
      fanoutAbsId_mem_expand_iff tps θ g_ids B.absId
        (idx := idx) (Nat.lt_of_lt_of_le hidx (fanoutCount_le_maxFanoutCount tps θ B)))

def StateRelGenTaintOk_fan {tps : List TyParamDecl} (ids : List LLBCSharp.AbsId) (b : Bool) :
    ∀ {Ω₀ Ω₁ : GState}, StateRelGen tps Ω₀ Ω₁ → Prop
  | _, _, .refl _ | _, _, .toSymbolic .. | _, _, .moveValue ..
  | _, _, .substSymBAt .. | _, _, .substLoan .. | _, _, .reborrowMutBorrow ..
  | _, _, .absPerm .. | _, _, .absPermProjs .. | _, _, .absClearValue ..
  | _, _, .absTaintNoPureShr ..
  | _, _, .dropStaticMut .. | _, _, .dropStaticLoanMut .. | _, _, .dropStaticShr ..
  | _, _, .dropStaticLoanShr .. | _, _, .clearStaticAbs .. => True
  | _, _, .trans h₀₁ h₁₂ => StateRelGenTaintOk_fan ids b h₀₁ ∧ StateRelGenTaintOk_fan ids b h₁₂
  | _, _, .toAbs (As := As) .. => b = true → ∀ A ∈ As, A.absId ∉ ids
  | _, _, .toAbsSymB (absId := aid) .. => b = true → aid ∉ ids
  | _, _, .introEmptyAbs (absId := aid) (regions := regs) .. =>
    b = true → regs.contains LLBCSharp.staticRegion = false → aid ∉ ids
  | _, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (A := A) .. =>
    b = true → (A.absId ∈ ids ↔ A₀.absId ∈ ids ∨ A₁.absId ∈ ids)
  | _, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) (A := A) .. =>
    b = true → (A.absId ∈ ids ↔ A₀.absId ∈ ids ∨ A₁.absId ∈ ids)
  | _, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A') .. =>
    b = true → (A'.absId ∈ ids ↔ A₀.absId ∈ ids ∨ A₁.absId ∈ ids)

@[simp] theorem stateRelGenTaintOk_fan_eq_rec_gstate_right {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGenTaintOk_fan ids b
        (@Eq.rec GState Ω₁ (fun x _ => StateRelGen tps Ω₀ x) r Ω₂ h) ↔
      StateRelGenTaintOk_fan ids b r := by
  subst h; rfl

@[simp] theorem stateRelGenTaintOk_fan_eq_rec_gstate_left {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₀' Ω₁ : GState}
    (h : Ω₀ = Ω₀') (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGenTaintOk_fan ids b
        (@Eq.rec GState Ω₀ (fun x _ => StateRelGen tps x Ω₁) r Ω₀' h) ↔
      StateRelGenTaintOk_fan ids b r := by
  subst h; rfl

theorem stateRelGenTaintOk_fan_eq_rec_of_state_eq {tps : List TyParamDecl}
    (ids : List LLBCSharp.AbsId) (b : Bool) {Ω₀ Ω₀' Ω₁ Ω₁' : GState}
    (h₀ : Ω₀ = Ω₀') (h₁ : Ω₁ = Ω₁')
    (hp : StateRelGen tps Ω₀ Ω₁ = StateRelGen tps Ω₀' Ω₁')
    (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGenTaintOk_fan ids b
        (@Eq.rec Type (StateRelGen tps Ω₀ Ω₁) (fun x _ => x) r (StateRelGen tps Ω₀' Ω₁') hp) ↔
      StateRelGenTaintOk_fan ids b r := by
  subst h₀; subst h₁
  rw [Subsingleton.elim hp rfl]

theorem stateRelGenTaintOk_fan_pickFinalPanicCore_from_opt {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ : GState}
    {finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀}
    (ids : List LLBCSharp.AbsId) (b : Bool)
    {Ω' : GState} (hex : ∃ Ω₁_p, Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p))
    (hok : match finalPanicHint Ω' with
      | some wp => StateRelGenTaintOk_fan ids b (SubstPanicFanout.finalPanicSymRelOf wp.2)
      | none => False) :
    StateRelGenTaintOk_fan ids b (SubstPanicFanout.finalPanicSymRelOf (pickFinalPanicCore finalPanicHint hex).2) := by
  cases hfind : finalPanicHint Ω' with
  | none => simp [hfind] at hok
  | some wp =>
    rcases wp with ⟨Ω₁_p, hf⟩
    rw [pickFinalPanicCore_some hfind hex]
    simpa [hfind] using hok

private theorem taintGStateAbsIds_pushAbs_taint (ids : List LLBCSharp.AbsId)
    (Ω : GState) (A : GRegionAbs) :
    taintGStateAbsIds ids true (Ω.pushAbs A) =
      (taintGStateAbsIds ids true Ω).pushAbs (taintGRegionAbsOf ids true A) := by
  simp [taintGStateAbsIds_true, GState.pushAbs]

private theorem taintGStateAbsIds_waitsReachable (ids : List LLBCSharp.AbsId)
    (Ω : GState) (src dst : LLBCSharp.AbsId) :
    (taintGStateAbsIds ids true Ω).waitsReachable src dst = Ω.waitsReachable src dst := by
  have hgen : ∀ n (As : List GRegionAbs) s d,
      GState.waitsReachableAux (As.map (taintGRegionAbsOf ids true)) n s d =
        GState.waitsReachableAux As n s d := by
    intro n; induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro As s d
      dsimp only [GState.waitsReachableAux]
      have hfind : (As.map (taintGRegionAbsOf ids true)).find? (fun C => C.absId == s) =
          (As.find? (fun C => C.absId == s)).map (taintGRegionAbsOf ids true) := by
        induction As with
        | nil => rfl
        | cons C Cs ihc =>
          simp only [List.map_cons, List.find?_cons, taintGRegionAbsOf_absId]
          cases C.absId == s
          · exact ihc
          · rfl
      rw [hfind]
      cases As.find? (fun C => C.absId == s) with
      | none => rfl
      | some C => simp [taintGRegionAbsOf_waitsOn, ih]
  dsimp only [GState.waitsReachable, taintGStateAbsIds_true]
  simpa using hgen Ω.abs.length Ω.abs src dst

private theorem taintGRegionAbsOf_updateAbsNoPureShr_mem (ids : List LLBCSharp.AbsId)
    (Ω : GState) (aid : LLBCSharp.AbsId) {A₀ : GRegionAbs}
    (hlook : Ω.lookupAbs? aid = some A₀) (huniq : Ω.UniqueAbsAt aid)
    (hnotSt : A₀.regions.contains LLBCSharp.staticRegion = false) (h : aid ∈ ids) :
    taintGStateAbsIds ids true (Ω.updateAbsNoPureShr aid true) = taintGStateAbsIds ids true Ω := by
  simp only [taintGStateAbsIds_true, GState.updateAbsNoPureShr]
  congr 1; simp only [List.map_map]
  refine List.map_congr_left fun A hA => ?_
  simp only [Function.comp_def, taintGRegionAbsOf]
  by_cases h1 : A.absId == aid
  · have heq : A.absId = aid := beq_iff_eq.mp h1
    have hAA₀ := uniqueAbsAt_all_eq_fan hlook huniq A hA heq
    subst hAA₀
    have hns : LLBCSharp.staticRegion ∉ A.regions := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at hnotSt; cases hnotSt
    simp [heq, h, hns]
  · simp [h1]

private theorem taintGStateAbsIds_updateAbsNoPureShr_not_mem (ids : List LLBCSharp.AbsId)
    (Ω : GState) (aid : LLBCSharp.AbsId) (h : aid ∉ ids) :
    taintGStateAbsIds ids true (Ω.updateAbsNoPureShr aid true) =
      (taintGStateAbsIds ids true Ω).updateAbsNoPureShr aid true := by
  simp only [taintGStateAbsIds_true, GState.updateAbsNoPureShr]
  congr 1; simp only [List.map_map]
  refine List.map_congr_left fun A _ => ?_
  simp only [Function.comp_def, taintGRegionAbsOf]
  by_cases h1 : A.absId == aid
  · have heq : A.absId = aid := beq_iff_eq.mp h1
    simp [heq, h]
  · by_cases h2 : A.absId ∈ ids <;> by_cases h3 : LLBCSharp.staticRegion ∈ A.regions <;> simp [h1, h2, h3]

private theorem taintGRegionAbsOf_with_vals (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) (vs : List GVal) :
    taintGRegionAbsOf ids b { A with vals := vs } =
      { taintGRegionAbsOf ids b A with vals := vs } := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

private theorem taintGRegionAbsOf_with_projs (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) (ps : List GAbsProj) :
    taintGRegionAbsOf ids b { A with projs := ps } =
      { taintGRegionAbsOf ids b A with projs := ps } := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

private theorem taintGRegionAbsOf_with_waitsOn (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) (ws : List LLBCSharp.AbsId) :
    taintGRegionAbsOf ids b { A with waitsOn := ws } =
      { taintGRegionAbsOf ids b A with waitsOn := ws } := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

private theorem taintGRegionAbsOf_with_edgeOutIds (ids : List LLBCSharp.AbsId) (b : Bool)
    (A : GRegionAbs) (es : List LLBCSharp.AbsId) :
    taintGRegionAbsOf ids b { A with edgeOutIds := es } =
      { taintGRegionAbsOf ids b A with edgeOutIds := es } := by
  dsimp only [taintGRegionAbsOf]; split <;> rfl

private def castStateRelGen {tps : List TyParamDecl} {Ω₀ Ω₁ Ω₁' : GState}
    (h : Ω₁' = Ω₁) (d : StateRelGen tps Ω₀ Ω₁') : StateRelGen tps Ω₀ Ω₁ :=
  h ▸ d

def taintStateRelGen_fanout {tps : List TyParamDecl} (ids : List LLBCSharp.AbsId) :
    (b : Bool) → {Ω₀ Ω₁ : GState} → (d : StateRelGen tps Ω₀ Ω₁) → StateRelGenTaintOk_fan ids b d →
      StateRelGen tps (taintGStateAbsIds ids b Ω₀) (taintGStateAbsIds ids b Ω₁)
  | false, _, _, d, _ => d
  | true, _, _, .refl _, _ => .refl _
  | true, _, _, .trans h₀₁ h₁₂, h =>
    .trans (taintStateRelGen_fanout ids true h₀₁ h.1) (taintStateRelGen_fanout ids true h₁₂ h.2)
  | true, _, _, .toSymbolic hlook hna hpl hfr hupd hsz hty huniq, _ =>
    .toSymbolic (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hna hpl
      (by simpa [taintGStateAbsIds_freshSym] using hfr)
      (by simp [taintGStateAbsIds_updateHole?, hupd]) hsz hty
      (by simpa [taintGStateAbsIds_uniqueAbsIn] using huniq)
  | true, Ω_l, _, .moveValue (u := u) (v := v) (Ω₁ := Ω₁) hlook hno hnb hna hupd hfr hsz hnbot hty, _ =>
    castStateRelGen (taintGStateAbsIds_setIdent ids true Ω₁ (.unnamed u) v).symm
      (.moveValue (Ω₁ := taintGStateAbsIds ids true Ω₁)
        (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hno hnb hna
        (by simp [taintGStateAbsIds_updateHole?, hupd]) (by simpa using hfr) hsz hnbot hty)
  | true, Ω_l, _, .toAbs (u := u) (As := As) hlook hta hnd hfr, hnin =>
    castStateRelGen
      (by rw [← taintGStateAbsIds_eraseIdent, taintGStateAbsIds_pushAbsList ids true _ (As := As) (fun _ => hnin rfl)])
      (.toAbs (u := u) (by simpa using hlook) hta hnd (fun A hA => by simpa using hfr A hA))
  | true, Ω_l, _, .toAbsSymB (u := u) (absId := aid) (regions := regs) (σ := σ) (τ := τ)
      hlook hfr hrg hfl hfg hregs hnoStaticReg hnoStaticTy, hnin =>
    castStateRelGen
      (by rw [← taintGStateAbsIds_eraseIdent,
              taintGStateAbsIds_pushAbs ids true (Ω_l.eraseIdent (.unnamed u))
                (A := { absId := aid, regions := regs, isImplicit := true,
                        projs := regs.map (fun r => .projBorrows σ τ [r]) }) (fun _ => hnin rfl)])
      (.toAbsSymB (absId := aid) (regions := regs) (by simpa using hlook)
        (by simpa using hfr) hrg hfl hfg hregs hnoStaticReg hnoStaticTy)
  | true, Ω_l, _, .substSymBAt h σ_new σ_old τ hlook hna hfr hunq hpty hnr, _ =>
    castStateRelGen (taintGStateAbsIds_substSymB ids true Ω_l σ_new σ_old).symm
      (.substSymBAt h σ_new σ_old τ (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hna
        (by simpa using hfr)
        (by simp only [taintGStateAbsIds_updateHole?]; cases hupd : Ω_l.updateHole? h (.bot τ) with
          | none => simp [hupd] at hunq
          | some Ωb => simp [hupd] at hunq ⊢; simpa using hunq)
        (fun B hB p hp hs => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hB
          rcases hB with ⟨B₀, hB₀, rfl⟩
          simpa using hpty B₀ hB₀ p (by simpa using hp) hs) hnr)
  | true, Ω_l, _, .substLoan ℓ_new ℓ_old hfr hval, _ =>
    castStateRelGen (taintGStateAbsIds_substLoan ids true Ω_l ℓ_new ℓ_old).symm
      (.substLoan ℓ_new ℓ_old (by simpa using hfr) (by simpa using hval))
  | true, Ω_l, _, .reborrowMutBorrow (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (τ := τ) (u := u) (Ω₁ := Ω₁) hlook hfrl hupd hfra hsz hty hunq hns hna, _ =>
    castStateRelGen (taintGStateAbsIds_setIdent ids true Ω₁ (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).symm
      (.reborrowMutBorrow (Ω₁ := taintGStateAbsIds ids true Ω₁)
        (by simpa [taintGStateAbsIds_lookupHole?] using hlook)
        (by simpa using hfrl) (by simp [taintGStateAbsIds_updateHole?, hupd])
        (by simpa using hfra) hsz hty (by simpa [taintGStateAbsIds_uniqueAbsIn] using hunq) hns hna)
  | true, Ω_l, _, .absPermProjs (A := A) (projs' := projs') hA hpm hnd hunq, _ =>
    castStateRelGen (by simp [taintGStateAbsIds_updateAbsProjs, taintGRegionAbsOf_absId])
      (.absPermProjs (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A) (projs' := projs')
        (by simp [taintGStateAbsIds_lookupAbs?, hA]) (by simpa using hpm) (by simpa using hnd)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hunq))
  | true, Ω_l, _, .absPerm (A := A) (vals' := vals') hA hpm hunq, _ =>
    castStateRelGen (by simp [taintGStateAbsIds_updateAbsVals, taintGRegionAbsOf_absId])
      (.absPerm (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A) (vals' := vals')
        (by simp [taintGStateAbsIds_lookupAbs?, hA]) (by simpa using hpm)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hunq))
  | true, Ω_l, _, .absClearValue (A := A) (pre := pre) (suf := suf) hA hcl hvs hunq, _ =>
    castStateRelGen (by simp [taintGStateAbsIds_updateAbsVals, taintGRegionAbsOf_absId])
      (.absClearValue (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A) (pre := pre) (suf := suf)
        (by simp [taintGStateAbsIds_lookupAbs?, hA])
        hcl (by simpa using hvs) (by simpa [taintGStateAbsIds_uniqueAbsAt] using hunq))
  | true, Ω_l, _, .absTaintNoPureShr (A := A) hA hfalse hnpw hunq hnotStatic, _ =>
    if hid : A.absId ∈ ids then
      castStateRelGen
        (taintGRegionAbsOf_updateAbsNoPureShr_mem ids Ω_l A.absId hA hunq hnotStatic hid).symm
        (.refl _)
    else
      castStateRelGen (by simp [taintGStateAbsIds_updateAbsNoPureShr_not_mem _ _ _ hid, taintGRegionAbsOf_absId])
        (.absTaintNoPureShr (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
          (A := taintGRegionAbsOf ids true A)
          (by simp [taintGStateAbsIds_lookupAbs?, hA])
          (by dsimp only [taintGRegionAbsOf]; simp [hid, hfalse])
          (fun C hC hw => by
            simp only [taintGStateAbsIds_abs, List.mem_map] at hC
            rcases hC with ⟨C₀, hC₀, rfl⟩
            have hc := hnpw C₀ hC₀ (by simpa using hw)
            dsimp only [taintGRegionAbsOf]
            by_cases hc_mem : C₀.absId ∈ ids <;>
              cases C₀.regions.contains LLBCSharp.staticRegion <;> simp [hc_mem, hc])
          (by simpa [taintGStateAbsIds_uniqueAbsAt] using hunq)
          (by simpa using hnotStatic))
  | true, Ω_l, _, .dropStaticMut (A := A) hlook hnb hna hpl hA hnotImp hregs hnoImpSt hloan hnoBor hnr hupd, _ =>
    .dropStaticMut (A := A) (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hnb hna hpl
      (List.mem_map.mpr ⟨A, hA, taintGRegionAbsOf_of_containsStatic ids true
        (by rw [hregs]; exact List.contains_iff_mem.mpr List.mem_cons_self)⟩)
      hnotImp hregs hnoImpSt hloan hnoBor hnr
      (by simp [taintGStateAbsIds_updateHole?, hupd])
  | true, Ω_l, _, .dropStaticLoanMut (A := A) (pre := pre) (suf := suf)
      hA hnotImp hregs hprojs hnoImpSt hvals hnoBor hfreshLoan huniq, _ =>
    castStateRelGen (by simp [taintGStateAbsIds_updateAbsVals, taintGRegionAbsOf_absId])
      (.dropStaticLoanMut (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A) (pre := pre) (suf := suf)
        (by simp [taintGStateAbsIds_lookupAbs?, hA])
        (by simpa using hnotImp) (by simpa using hregs) (by simpa using hprojs) hnoImpSt
        (by simpa using hvals) (by simpa using hnoBor)
        (by simpa [taintGStateAbsIds_updateAbsVals] using hfreshLoan)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using huniq))
  | true, Ω_l, _, .dropStaticShr (A := A) hlook hnb hna hA hnotImp hregs hnoImpSt hloan hupd, _ =>
    .dropStaticShr (A := A) (by simpa [taintGStateAbsIds_lookupHole?] using hlook) hnb hna
      (List.mem_map.mpr ⟨A, hA, taintGRegionAbsOf_of_containsStatic ids true
        (by rw [hregs]; exact List.contains_iff_mem.mpr List.mem_cons_self)⟩)
      hnotImp hregs hnoImpSt hloan
      (by simp [taintGStateAbsIds_updateHole?, hupd])
  | true, Ω_l, _, .dropStaticLoanShr (A := A) (pre := pre) (suf := suf)
      hA hnotImp hregs hprojs hnoImpSt hvals hnoBor hdrop hfreshLoan huniq hborHasLoan, _ =>
    castStateRelGen (by simp [taintGStateAbsIds_updateAbsVals, taintGRegionAbsOf_absId])
      (.dropStaticLoanShr (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A) (pre := pre) (suf := suf)
        (by simp [taintGStateAbsIds_lookupAbs?, hA])
        (by simpa using hnotImp) (by simpa using hregs) (by simpa using hprojs) hnoImpSt
        (by simpa using hvals) (by simpa using hnoBor) hdrop
        (by simpa [taintGStateAbsIds_updateAbsVals] using hfreshLoan)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using huniq)
        (fun ℓ' hℓ' => by simpa [taintGStateAbsIds_hasLiveLoanShr] using hborHasLoan ℓ' hℓ'))
  | true, Ω_l, _, .clearStaticAbs (A := A)
      hA hnotImp hregs hnoImpSt hempty hwaits hnoWaiter hnoEdgeOut huniq, _ =>
    castStateRelGen (by simp [← taintGStateAbsIds_removeAbs, taintGRegionAbsOf_absId])
      (.clearStaticAbs (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A := taintGRegionAbsOf ids true A)
        (by simp [taintGStateAbsIds_lookupAbs?, hA])
        (by simpa using hnotImp) (by simpa using hregs) hnoImpSt
        ⟨by simpa using hempty.1, by simpa using hempty.2⟩
        (by simpa using hwaits)
        (fun C hC => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnoWaiter C₀ hC₀)
        (fun C hC hne => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnoEdgeOut C₀ hC₀ (by simpa using hne))
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using huniq))
  | true, Ω_l, _, .introEmptyAbs (absId := aid) (regions := regs) hfr hnoDang hstReg, hnin =>
    castStateRelGen
      (by
        rw [taintGStateAbsIds_pushAbs_taint]
        congr 1
        symm
        by_cases hst : regs.contains LLBCSharp.staticRegion = true
        · exact taintGRegionAbsOf_of_containsStatic ids true hst
        · have hsf : regs.contains LLBCSharp.staticRegion = false := Bool.eq_false_iff.mpr hst
          have hna : aid ∉ ids := hnin rfl hsf
          dsimp only [taintGRegionAbsOf]; simp [hna])
      (.introEmptyAbs (absId := aid) (regions := regs)
        (by simpa using hfr)
        (fun C hC => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC
          rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnoDang C₀ hC₀)
        hstReg)
  | true, Ω_l, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (A := A)
      hA₀ hA₁ hne hm hu₀ hu₁ hfr hnds hndm hnum hnup hdjb huc hw₀ hw₁ hnw hncb hncl hnp₀ hnp₁ hc₀ hc₁ hnoImpSt, hids =>
    have heq_st :
        ((((taintGStateAbsIds ids true Ω_l).removeAbs (taintGRegionAbsOf ids true A₀).absId).removeAbs
            (taintGRegionAbsOf ids true A₁).absId).pushAbs (taintGRegionAbsOf ids true A)) =
          taintGStateAbsIds ids true (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) := by
      simp only [taintGStateAbsIds_pushAbs_taint, taintGStateAbsIds_removeAbs, taintGRegionAbsOf_absId]
    castStateRelGen heq_st
      (StateRelGen.mergeAbs (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A₀ := taintGRegionAbsOf ids true A₀) (A₁ := taintGRegionAbsOf ids true A₁)
        (A := taintGRegionAbsOf ids true A)
        (by simp [taintGStateAbsIds_lookupAbs?, hA₀]) (by simp [taintGStateAbsIds_lookupAbs?, hA₁])
        (by simpa using hne) (taintMergeAbsGen ids hm (hids rfl))
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₀)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₁)
        (by simpa [← taintGStateAbsIds_removeAbs] using hfr)
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hnds ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hndm ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl hb => by simpa using hnum ℓ (by simpa using hl) (by simpa using hb))
        (fun σ τ₀ τ₁ R₀ R₁ h0 h1 => by simpa using hnup σ τ₀ τ₁ R₀ R₁ (by simpa using h0) (by simpa using h1))
        (by simpa using hdjb) (by simpa using huc) (by simpa using hw₀) (by simpa using hw₁)
        (fun C hC h0 h1 => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnw C₀ hC₀ (by simpa using h0) (by simpa using h1))
        (fun ℓ τ R hex hb => by
          rcases hex with ⟨C, hC, hp⟩
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hncb ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hb))
        (fun ℓ τ R hex hl => by
          rcases hex with ⟨C, hC, hp⟩
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hncl ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hl))
        (by simpa using hnp₀) (by simpa using hnp₁) (by simpa using hc₀) (by simpa using hc₁) hnoImpSt)
  | true, Ω_l, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) (A := A)
      hA₀ hA₁ hne hm hu₀ hu₁ hfr hnds hndm hnum hnup hdjb huc hnb hdw hdpl hdpb hnr hncb hncl hnoImpSt, hids =>
    have heq_st :
        ((((((taintGStateAbsIds ids true Ω_l).removeAbs (taintGRegionAbsOf ids true A₀).absId).removeAbs
              (taintGRegionAbsOf ids true A₁).absId).rewriteWaitsOnAll
              (taintGRegionAbsOf ids true A).absId (taintGRegionAbsOf ids true A₀).absId).rewriteWaitsOnAll
              (taintGRegionAbsOf ids true A).absId (taintGRegionAbsOf ids true A₁).absId).pushAbs
              (taintGRegionAbsOf ids true A)) =
          taintGStateAbsIds ids true (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
            A.absId A₀.absId).rewriteWaitsOnAll A.absId A₁.absId).pushAbs A) := by
      simp only [taintGStateAbsIds_pushAbs_taint, taintGStateAbsIds_rewriteWaitsOnAll,
        taintGStateAbsIds_removeAbs, taintGRegionAbsOf_absId]
    castStateRelGen heq_st
      (StateRelGen.mergeAbsWaits (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A₀ := taintGRegionAbsOf ids true A₀) (A₁ := taintGRegionAbsOf ids true A₁)
        (A := taintGRegionAbsOf ids true A)
        (by simp [taintGStateAbsIds_lookupAbs?, hA₀]) (by simp [taintGStateAbsIds_lookupAbs?, hA₁])
        (by simpa using hne) (taintMergeAbsGen ids hm (hids rfl))
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₀)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₁)
        (by simpa [← taintGStateAbsIds_removeAbs] using hfr)
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hnds ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hndm ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl hb => by simpa using hnum ℓ (by simpa using hl) (by simpa using hb))
        (fun σ τ₀ τ₁ R₀ R₁ h0 h1 => by simpa using hnup σ τ₀ τ₁ R₀ R₁ (by simpa using h0) (by simpa using h1))
        (by simpa using hdjb) (by simpa using huc)
        (fun C hC h0 h1 => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnb C₀ hC₀ (by simpa using h0) (by simpa using h1))
        (by simpa using hdw) (by simpa using hdpl) (by simpa using hdpb)
        (by simpa [taintGStateAbsIds_waitsReachable] using hnr)
        (fun ℓ τ R hex hb => by
          rcases hex with ⟨C, hC, hp⟩
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hncb ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hb))
        (fun ℓ τ R hex hl => by
          rcases hex with ⟨C, hC, hp⟩
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hncl ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hl))
        hnoImpSt)
  | true, Ω_l, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A')
      hA₀ hA₁ hne hch huw hnp₀ hnp₁ hm hu₀ hu₁ hfr hnds hndm hnum hnup hdjb huc hnow hdw hnr hncb hncl hnoImpSt, hids =>
    have heq_st :
        ((((((taintGStateAbsIds ids true Ω_l).removeAbs (taintGRegionAbsOf ids true A₀).absId).removeAbs
              (taintGRegionAbsOf ids true A₁).absId).rewriteWaitsOnAll
              (taintGRegionAbsOf ids true A').absId (taintGRegionAbsOf ids true A₀).absId).rewriteWaitsOnAll
              (taintGRegionAbsOf ids true A').absId (taintGRegionAbsOf ids true A₁).absId).pushAbs
              { taintGRegionAbsOf ids true A' with edgeOutIds := (taintGRegionAbsOf ids true A₀).edgeOutIds }) =
          taintGStateAbsIds ids true (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
            A'.absId A₀.absId).rewriteWaitsOnAll A'.absId A₁.absId).pushAbs { A' with edgeOutIds := A₀.edgeOutIds }) := by
      simp only [taintGStateAbsIds_pushAbs_taint, taintGRegionAbsOf_with_edgeOutIds,
        taintGStateAbsIds_rewriteWaitsOnAll, taintGStateAbsIds_removeAbs,
        taintGRegionAbsOf_absId, taintGRegionAbsOf_edgeOutIds]
    have hmerge' : MergeAbsGen
        { taintGRegionAbsOf ids true A₀ with waitsOn := (taintGRegionAbsOf ids true A₀).waitsOn.erase (taintGRegionAbsOf ids true A₁).absId }
        (taintGRegionAbsOf ids true A₁) (taintGRegionAbsOf ids true A') := by
      have hm' := taintMergeAbsGen ids hm (by simpa using hids rfl)
      rw [taintGRegionAbsOf_with_waitsOn] at hm'
      simpa only [taintGRegionAbsOf_absId, taintGRegionAbsOf_waitsOn] using hm'
    castStateRelGen heq_st
      (StateRelGen.mergeParentChildWaits (tps := tps) (Ω_l := taintGStateAbsIds ids true Ω_l)
        (A₀ := taintGRegionAbsOf ids true A₀) (A₁ := taintGRegionAbsOf ids true A₁)
        (A' := taintGRegionAbsOf ids true A')
        (by simp [taintGStateAbsIds_lookupAbs?, hA₀]) (by simp [taintGStateAbsIds_lookupAbs?, hA₁])
        (by simpa using hne) (by simpa using hch) (by simpa using huw)
        (by simpa using hnp₀) (by simpa using hnp₁)
        hmerge'
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₀)
        (by simpa [taintGStateAbsIds_uniqueAbsAt] using hu₁)
        (by simpa [← taintGStateAbsIds_removeAbs] using hfr)
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hnds ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl ha => by simpa [← taintGStateAbsIds_removeAbs] using hndm ℓ (by simpa using hl) (by simpa using ha))
        (fun ℓ hl hb => by simpa using hnum ℓ (by simpa using hl) (by simpa using hb))
        (fun σ τ₀ τ₁ R₀ R₁ h0 h1 => by simpa using hnup σ τ₀ τ₁ R₀ R₁ (by simpa using h0) (by simpa using h1))
        (by simpa using hdjb) (by simpa using huc)
        (fun C hC h0 h1 => by
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hnow C₀ hC₀ (by simpa using h0) (by simpa using h1))
        (by simpa using hdw) (by simpa [taintGStateAbsIds_waitsReachable] using hnr)
        (fun ℓ τ R hex hb => by
          rcases hex with ⟨C, hC, hp⟩
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hncb ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hb))
        (fun ℓ τ R hex hl => by
          rcases hex with ⟨C, hC, hp⟩
          simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
          simpa using hncl ℓ τ R ⟨C₀, hC₀, by simpa using hp⟩ (by simpa using hl))
        hnoImpSt)

private theorem holeOrFallbackReaderITreeFan_taintAbsIds {E : Effect}
    (ids : List LLBCSharp.AbsId) (b : Bool) (Ω : LLBCSharp.State) (h : LLBCSharp.Hole) (v : LLBCSharp.Val) :
    holeOrFallbackReaderITreeFan (E := E) (taintAbsIds ids b Ω) h v =
      holeOrFallbackReaderITreeFan (E := E) Ω h v := by
  simp only [holeOrFallbackReaderITreeFan, LLBCSharp.holeToITreeState, taintAbsIds_lookup]

private theorem holeOrFallbackReaderITreeFan_subst_taint {E : Effect}
    (g_ids : List LLBCSharp.AbsId) (b : Bool) (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω : GState) (h : LLBCSharp.Hole) (v : LLBCSharp.Val) :
    holeOrFallbackReaderITreeFan (E := E) (substGStateFanout tps θ (taintGStateAbsIds g_ids b Ω)) h v =
      holeOrFallbackReaderITreeFan (E := E) (substGStateFanout tps θ Ω) h v := by
  rw [substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic,
    holeOrFallbackReaderITreeFan_taintAbsIds]

private theorem synthStateRelGenITreeFanout_cast {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω₀ Ω₁ Ω₁' : GState}
    (h : Ω₁' = Ω₁) (d : StateRelGen tps Ω₀ Ω₁') (k_r : LLBCSharp.ContITree E R) :
    synthStateRelGenITreeFanout tps θ (castStateRelGen h d) k_r =
      synthStateRelGenITreeFanout tps θ d k_r := by
  dsimp only [castStateRelGen]; subst h; rfl

private theorem taintAbsOf_with_edgeOutTys_top (ids : List LLBCSharp.AbsId) (b : Bool)
    (B B₀ : LLBCSharp.RegionAbs) :
    { taintAbsOf ids b B with edgeOutTys := (taintAbsOf ids b B₀).edgeOutTys } =
      taintAbsOf ids b { B with edgeOutTys := B₀.edgeOutTys } := by
  cases b
  · rfl
  · by_cases h1 : B.absId ∈ ids <;> by_cases h2 : B₀.absId ∈ ids <;>
      simp [taintAbsOf, taintAbsNoPureShr, h1, h2]

private theorem applyMergeStepFan_taint (c_ids : List LLBCSharp.AbsId)
    (isWaits isParentChild : Bool) (S : LLBCSharp.State) (B₀ B₁ B : LLBCSharp.RegionAbs) :
    applyMergeStepFan isWaits isParentChild (taintAbsIds c_ids true S)
        (taintAbsOf c_ids true B₀) (taintAbsOf c_ids true B₁) (taintAbsOf c_ids true B) =
      taintAbsIds c_ids true (applyMergeStepFan isWaits isParentChild S B₀ B₁ B) := by
  dsimp only [applyMergeStepFan]
  split
  · simp only [taintAbsOf_absId, ← taintAbsIds_removeAbs, ← taintAbsIds_rewriteWaitsOnAll,
      taintAbsIds_pushAbs_taintAbsOf]
  · split
    · rw [taintAbsOf_with_edgeOutTys_top]
      simp only [taintAbsOf_absId, ← taintAbsIds_removeAbs, ← taintAbsIds_rewriteWaitsOnAll,
        taintAbsIds_pushAbs_taintAbsOf]
    · simp only [taintAbsOf_absId, ← taintAbsIds_removeAbs, taintAbsIds_pushAbs_taintAbsOf]

private theorem foldl_applyMergeStepFan_taint (c_ids : List LLBCSharp.AbsId)
    (isWaits isParentChild : Bool) :
    ∀ (triples : List (LLBCSharp.RegionAbs × LLBCSharp.RegionAbs × LLBCSharp.RegionAbs))
      (S : LLBCSharp.State),
      (triples.map fun p => (taintAbsOf c_ids true p.1, taintAbsOf c_ids true p.2.1, taintAbsOf c_ids true p.2.2)).foldl
        (fun S' p => applyMergeStepFan isWaits isParentChild S' p.1 p.2.1 p.2.2) (taintAbsIds c_ids true S) =
        taintAbsIds c_ids true
          (triples.foldl (fun S' p => applyMergeStepFan isWaits isParentChild S' p.1 p.2.1 p.2.2) S)
  | [], _ => rfl
  | p :: rest, S => by
    simp only [List.map_cons, List.foldl_cons, applyMergeStepFan_taint]
    exact foldl_applyMergeStepFan_taint c_ids isWaits isParentChild rest _

private theorem synthMergeFoldFan_taint {E : Effect} {R : Type} (c_ids : List LLBCSharp.AbsId)
    (isWaits isParentChild : Bool) :
    ∀ (triples : List (LLBCSharp.RegionAbs × LLBCSharp.RegionAbs × LLBCSharp.RegionAbs))
      (S : LLBCSharp.State) (k_r : LLBCSharp.ContITree E R),
      synthMergeFoldFan isWaits isParentChild (taintAbsIds c_ids true S)
        (triples.map fun p => (taintAbsOf c_ids true p.1, taintAbsOf c_ids true p.2.1, taintAbsOf c_ids true p.2.2)) k_r =
        synthMergeFoldFan isWaits isParentChild S triples k_r
  | [], _, _ => rfl
  | (B₀, B₁, B) :: rest, S, k_r => by
    simp only [List.map_cons, synthMergeFoldFan]
    rw [applyMergeStepFan_taint, synthMergeFoldFan_taint c_ids isWaits isParentChild rest]
    split
    · exact taintAbsIds_synthesizeMergeAbsWaitsITree c_ids true S B₀ B₁ B _
    · split
      · rw [taintAbsOf_with_edgeOutTys_top]
        exact taintAbsIds_synthesizeMergeParentChildITree c_ids true S B₀ B₁ { B with edgeOutTys := B₀.edgeOutTys } _
      · funext ρ
        simp only [LLBCSharp.synthesizeMergeAbsITree, taintAbsOf_absId, taintAbsOf_inSlotData,
          taintAbsOf_outSlotData, cancelProjOutTable_taintAbsOf]

private theorem mkFanoutMeta_merge_taint (g_ids : List LLBCSharp.AbsId) (tps : List TyParamDecl)
    (θ : TySubst) (Ω_l : GState) (A₀ A₁ A : GRegionAbs) :
    mkFanoutMeta tps θ
        ((((taintGStateAbsIds g_ids true Ω_l).removeAbs (taintGRegionAbsOf g_ids true A₀).absId).removeAbs
          (taintGRegionAbsOf g_ids true A₁).absId).abs ++ [taintGRegionAbsOf g_ids true A]) =
      mkFanoutMeta tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs ++ [A]) := by
  have hmeta : ∀ B : GRegionAbs,
      (taintGRegionAbsOf g_ids true B).absId = B.absId ∧
      (taintGRegionAbsOf g_ids true B).isFannedOut = B.isFannedOut ∧
      (taintGRegionAbsOf g_ids true B).regions = B.regions ∧
      (taintGRegionAbsOf g_ids true B).isErased tps θ = B.isErased tps θ ∧
      (taintGRegionAbsOf g_ids true B).fanoutCount tps θ = B.fanoutCount tps θ :=
    fun B => ⟨by simp, by simp, by simp, by simp, by simp⟩
  simp only [taintGRegionAbsOf_absId, ← taintGStateAbsIds_removeAbs, taintGStateAbsIds_abs,
    ← List.map_singleton, ← List.map_append]
  exact mkFanoutMeta_map_eq_self_rel tps θ (taintGRegionAbsOf g_ids true) hmeta _

private theorem buildMergeTriplesFanout_taint (g_ids : List LLBCSharp.AbsId)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω_l : GState) (A₀ A₁ A : GRegionAbs) :
    let c_ids := expandFanoutAbsIds tps θ g_ids
    let m_t := mkFanoutMeta tps θ
      ((((taintGStateAbsIds g_ids true Ω_l).removeAbs (taintGRegionAbsOf g_ids true A₀).absId).removeAbs
        (taintGRegionAbsOf g_ids true A₁).absId).abs ++ [taintGRegionAbsOf g_ids true A])
    let m := mkFanoutMeta tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs ++ [A])
    buildMergeTriplesFanout tps θ m_t (substGStateFanout tps θ (taintGStateAbsIds g_ids true Ω_l))
        (taintGRegionAbsOf g_ids true A₀) (taintGRegionAbsOf g_ids true A₁) (taintGRegionAbsOf g_ids true A) =
      (buildMergeTriplesFanout tps θ m (substGStateFanout tps θ Ω_l) A₀ A₁ A).map
        (fun p => (taintAbsOf c_ids true p.1, taintAbsOf c_ids true p.2.1, taintAbsOf c_ids true p.2.2)) := by
  intro c_ids m_t m
  have hm_eq : m_t = m := mkFanoutMeta_merge_taint g_ids tps θ Ω_l A₀ A₁ A
  have hsubA : substGRegionAbsFanout? false (fun _ => 0) tps θ m (taintGRegionAbsOf g_ids true A) =
      (substGRegionAbsFanout? false (fun _ => 0) tps θ m A).map (taintAbsOf c_ids true) :=
    substGRegionAbsFanout?_taint g_ids c_ids tps θ hnc hnoImpStatic m A fun _ idx hidx =>
      fanoutAbsId_mem_expand_iff tps θ g_ids A.absId (idx := idx)
        (Nat.lt_of_lt_of_le hidx (fanoutCount_le_maxFanoutCount tps θ A))
  rw [hm_eq, substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
  dsimp only [buildMergeTriplesFanout]
  simp only [taintGRegionAbsOf_isErased, taintGRegionAbsOf_fanoutCount, taintGRegionAbsOf_absId,
    taintAbsIds_findAbs?, hsubA]
  cases A₀.isErased tps θ && A₁.isErased tps θ
  · simp only [Bool.false_eq_true, ↓reduceIte, List.map_filterMap]
    refine congrArg (fun f => List.filterMap f (List.range (A₀.fanoutCount tps θ))) (funext fun idx => ?_)
    dsimp only [c_ids]
    rw [List.getElem?_map]
    cases (substGStateFanout tps θ Ω_l).findAbs? (fanoutAbsId A₀.absId idx) <;>
      cases (substGStateFanout tps θ Ω_l).findAbs? (fanoutAbsId A₁.absId idx) <;>
      cases (substGRegionAbsFanout? false (fun _ => 0) tps θ m A)[idx]? <;> rfl
  · rfl

private theorem synthStateRelGenITreeFanout_taint {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} (g_ids : List LLBCSharp.AbsId)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    (b : Bool) → {Ω₀ Ω₁ : GState} → (d : StateRelGen tps Ω₀ Ω₁) →
      (hok : StateRelGenTaintOk_fan g_ids b d) → (k_r : LLBCSharp.ContITree E R) →
      synthStateRelGenITreeFanout tps θ (taintStateRelGen_fanout g_ids b d hok) k_r =
        synthStateRelGenITreeFanout tps θ d k_r
  | false, _, _, d, _, _ => by cases d <;> rfl
  | true, _, _, .refl _, _, _ => rfl
  | true, _, _, .trans h₀₁ h₁₂, h, k_r => by
    dsimp only [taintStateRelGen_fanout, synthStateRelGenITreeFanout]
    rw [synthStateRelGenITreeFanout_taint g_ids hnc hnoImpStatic true h₁₂ h.2,
      synthStateRelGenITreeFanout_taint g_ids hnc hnoImpStatic true h₀₁ h.1]
  | true, _, _, .toSymbolic .., _, _ => by
    simp only [taintStateRelGen_fanout, synthStateRelGenITreeFanout,
      holeOrFallbackReaderITreeFan_subst_taint g_ids true tps θ hnc hnoImpStatic]
  | true, _, _, .moveValue .., _, _ => by
    dsimp only [taintStateRelGen_fanout]
    rw [synthStateRelGenITreeFanout_cast]
    simp only [synthStateRelGenITreeFanout,
      holeOrFallbackReaderITreeFan_subst_taint g_ids true tps θ hnc hnoImpStatic]
  | true, _, _, .toAbs .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]; rfl
  | true, _, _, .toAbsSymB .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]; rfl
  | true, _, _, .substSymBAt .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]
    dsimp only [synthStateRelGenITreeFanout]
    simp only [substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
      holeOrFallbackReaderITreeFan_taintAbsIds]
  | true, _, _, .substLoan .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]; rfl
  | true, _, _, .reborrowMutBorrow .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]
    simp only [synthStateRelGenITreeFanout,
      holeOrFallbackReaderITreeFan_subst_taint g_ids true tps θ hnc hnoImpStatic]
  | true, Ω_l, _, .absPerm (A := A) .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]
    dsimp only [synthStateRelGenITreeFanout]
    rw [taintGRegionAbsOf_absId,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic, taintAbsIds_findAbs?]
    cases (substGStateFanout tps θ Ω_l).findAbs? (fanoutAbsId A.absId 0) with
    | none => rfl
    | some A_c => simp
  | true, Ω_l, _, .absPermProjs (A := A) .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]
    dsimp only [synthStateRelGenITreeFanout]
    rw [taintGRegionAbsOf_isErased, taintGRegionAbsOf_isFannedOut, taintGRegionAbsOf_fanoutRegions,
      taintGRegionAbsOf_absId, substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
    split
    · rfl
    · split
      · induction (A.fanoutRegions tps θ).zipIdx with
        | nil => rfl
        | cons p ps ih =>
          dsimp only [List.foldr_cons]
          rw [ih, taintAbsIds_findAbs?]
          cases (substGStateFanout tps θ Ω_l).findAbs? (fanoutAbsId A.absId p.2) with
          | none => rfl
          | some A_c => simp
      · rw [taintAbsIds_findAbs?]
        cases (substGStateFanout tps θ Ω_l).findAbs? (fanoutAbsId A.absId 0) with
        | none => rfl
        | some A_c => simp
  | true, _, _, .absClearValue .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]; rfl
  | true, _, _, .absTaintNoPureShr (A := A) .., _, _ => by
    dsimp only [taintStateRelGen_fanout]
    by_cases hid : A.absId ∈ g_ids <;> simp only [hid, ↓reduceDIte] <;> rw [synthStateRelGenITreeFanout_cast] <;> rfl
  | true, _, _, .dropStaticMut .., _, _ => rfl
  | true, _, _, .dropStaticLoanMut .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]; rfl
  | true, _, _, .dropStaticShr .., _, _ => rfl
  | true, _, _, .dropStaticLoanShr .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]; rfl
  | true, _, _, .clearStaticAbs .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]; rfl
  | true, _, _, .introEmptyAbs .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]; rfl
  | true, Ω_l, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (A := A) .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]
    dsimp only [synthStateRelGenITreeFanout]
    rw [buildMergeTriplesFanout_taint g_ids tps θ hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
    exact synthMergeFoldFan_taint (expandFanoutAbsIds tps θ g_ids) false false _ _ _
  | true, Ω_l, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) (A := A) .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]
    dsimp only [synthStateRelGenITreeFanout]
    rw [buildMergeTriplesFanout_taint g_ids tps θ hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
    exact synthMergeFoldFan_taint (expandFanoutAbsIds tps θ g_ids) true false _ _ _
  | true, Ω_l, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A') .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [synthStateRelGenITreeFanout_cast]
    dsimp only [synthStateRelGenITreeFanout]
    rw [buildMergeTriplesFanout_taint g_ids tps θ hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
    exact synthMergeFoldFan_taint (expandFanoutAbsIds tps θ g_ids) false true _ _ _

private theorem singleMergeStepValidFan_taint (c_ids : List LLBCSharp.AbsId)
    {isWaits isParentChild : Bool} {S : LLBCSharp.State} {B₀ B₁ B : LLBCSharp.RegionAbs}
    (hstep : SingleMergeStepValidFan isWaits isParentChild S B₀ B₁ B)
    (hids : B.absId ∈ c_ids ↔ B₀.absId ∈ c_ids ∨ B₁.absId ∈ c_ids) :
    SingleMergeStepValidFan isWaits isParentChild (taintAbsIds c_ids true S)
      (taintAbsOf c_ids true B₀) (taintAbsOf c_ids true B₁) (taintAbsOf c_ids true B) := by
  rcases hstep with ⟨hA₀, hA₁, hne, hmerge, huniq₀, huniq₁, hfresh,
    hs, hm, hu, hp, hd, huc, hcb, hcl, hno, hw, hpc⟩
  have hfin : (if isParentChild = true then
      { taintAbsOf c_ids true B with edgeOutTys := (taintAbsOf c_ids true B₀).edgeOutTys }
      else taintAbsOf c_ids true B) =
      taintAbsOf c_ids true (if isParentChild = true then { B with edgeOutTys := B₀.edgeOutTys } else B) := by
    cases isParentChild
    · rfl
    · exact taintAbsOf_with_edgeOutTys_top c_ids true B B₀
  have hrem_eq : ((taintAbsIds c_ids true S).removeAbs (taintAbsOf c_ids true B₀).absId).removeAbs
      (taintAbsOf c_ids true B₁).absId =
      taintAbsIds c_ids true ((S.removeAbs B₀.absId).removeAbs B₁.absId) := by
    simp only [taintAbsOf_absId, ← taintAbsIds_removeAbs]
  refine ⟨by simp [taintAbsIds_findAbs?, hA₀], by simp [taintAbsIds_findAbs?, hA₁],
    by simpa using hne, taintAbsOf_mergeAbs c_ids true hmerge (fun _ => hids),
    by simpa [taintAbsIds_uniqueAbsAt] using huniq₀, by simpa [taintAbsIds_uniqueAbsAt] using huniq₁,
    by rw [hrem_eq]; simpa [taintAbsOf_absId, taintAbsIds_freshAbsId] using hfresh,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hb hnb; rw [taintAbsOf_containsBorrowShrRes] at hb; rw [hfin, taintAbsOf_containsBorrowShrRes] at hnb
    rw [hrem_eq, taintAbsIds_containsLoanShr]; exact hs ℓ hb hnb
  · intro ℓ hl hnl; rw [taintAbsOf_containsLoanMut] at hl; rw [hfin, taintAbsOf_containsLoanMut] at hnl
    rw [hrem_eq, hfin, taintAbsOf_containsLoan, taintAbsIds_freshLoan]; exact hm ℓ hl hnl
  · intro ℓ hl hb; rw [taintAbsOf_containsLoanMut] at hl; rw [taintAbsOf_containsBorrowMut] at hb
    rw [hfin, taintAbsOf_containsLoanMut]; exact hu ℓ hl hb
  · intro σ τ₀ τ₁ R₀ R₁ h0 h1; rw [hfin]; simpa using hp σ τ₀ τ₁ R₀ R₁ (by simpa using h0) (by simpa using h1)
  · intro p hp' q hq'; simpa using hd p (by simpa using hp') q (by simpa using hq')
  · simpa using huc
  · intro ℓ τ R hex hbm
    rcases hex with ⟨C, hC, hpl⟩
    simp only [taintAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
    rw [hfin]; simpa using hcb ℓ τ R ⟨C₀, hC₀, by simpa using hpl⟩ (by simpa using hbm)
  · intro ℓ τ R hex hlm
    rcases hex with ⟨C, hC, hpb⟩
    simp only [taintAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
    rw [hfin, taintAbsOf_containsLoanMut]; exact hcl ℓ τ R ⟨C₀, hC₀, by simpa using hpb⟩ (by simpa using hlm)
  · intro hiw hipc
    rcases hno hiw hipc with ⟨hw0, hw1, hc0, hc1, hp0, hp1, hc_w⟩
    refine ⟨by simpa using hw0, by simpa using hw1, by simpa using hc0, by simpa using hc1,
      fun p hp' => hp0 p (by simpa using hp'), fun p hp' => hp1 p (by simpa using hp'), ?_⟩
    intro C hC hne0 hne1
    simp only [taintAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
    simpa using hc_w C₀ hC₀ (by simpa using hne0) (by simpa using hne1)
  · intro hiw
    rcases hw hiw with ⟨hc_w, hdisj_w, hpl, hpb, hr01, hr10⟩
    refine ⟨?_, by simpa using hdisj_w, fun p hp' q hq' => hpl p (by simpa using hp') q (by simpa using hq'),
      fun p hp' q hq' => hpb p (by simpa using hp') q (by simpa using hq'),
      by simpa [taintAbsIds_waitsReachable] using hr01,
      by simpa [taintAbsIds_waitsReachable] using hr10⟩
    intro C hC hne0 hne1
    simp only [taintAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
    simpa using hc_w C₀ hC₀ (by simpa using hne0) (by simpa using hne1)
  · intro hipc
    rcases hpc hipc with ⟨hmem, hnd, hp0, hp1, hm_er, hc_w, hdisj_w, hr10⟩
    have hwith : { taintAbsOf c_ids true B₀ with waitsOn := (taintAbsOf c_ids true B₀).waitsOn.erase (taintAbsOf c_ids true B₁).absId } =
        taintAbsOf c_ids true { B₀ with waitsOn := B₀.waitsOn.erase B₁.absId } := by
      rw [taintAbsOf_absId]
      by_cases h0 : B₀.absId ∈ c_ids <;> simp [taintAbsOf, taintAbsNoPureShr, h0]
    refine ⟨by simpa using hmem, by simpa using hnd, fun p hp' => hp0 p (by simpa using hp'),
      fun p hp' => hp1 p (by simpa using hp'), ?_, ?_, by simpa using hdisj_w,
      by simpa [taintAbsIds_waitsReachable] using hr10⟩
    · rw [hwith]; exact taintAbsOf_mergeAbs c_ids true hm_er (fun _ => hids)
    · intro C hC hne0 hne1
      simp only [taintAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
      simpa using hc_w C₀ hC₀ (by simpa using hne0) (by simpa using hne1)

private theorem allMergeStepsValidFan_taint (c_ids : List LLBCSharp.AbsId)
    (isWaits isParentChild : Bool) :
    ∀ (triples : List (LLBCSharp.RegionAbs × LLBCSharp.RegionAbs × LLBCSharp.RegionAbs))
      (S : LLBCSharp.State),
      AllMergeStepsValidFan isWaits isParentChild S triples →
      (∀ p ∈ triples, p.2.2.absId ∈ c_ids ↔ p.1.absId ∈ c_ids ∨ p.2.1.absId ∈ c_ids) →
      AllMergeStepsValidFan isWaits isParentChild (taintAbsIds c_ids true S)
        (triples.map fun p => (taintAbsOf c_ids true p.1, taintAbsOf c_ids true p.2.1, taintAbsOf c_ids true p.2.2))
  | [], _, _, _ => trivial
  | (B₀, B₁, B) :: rest, S, ⟨hstep, hrest⟩, hids => by
    refine ⟨singleMergeStepValidFan_taint c_ids hstep (hids (B₀, B₁, B) List.mem_cons_self), ?_⟩
    rw [applyMergeStepFan_taint]
    exact allMergeStepsValidFan_taint c_ids isWaits isParentChild rest _ hrest
      (fun p hp => hids p (List.mem_cons_of_mem _ hp))

private theorem buildMergeTriplesFanout_mem_ids (g_ids : List LLBCSharp.AbsId)
    (tps : List TyParamDecl) (θ : TySubst) (m : List FanoutMeta) (Ω_c : LLBCSharp.State)
    (A₀ A₁ A_out : GRegionAbs)
    (hcnt : A_out.fanoutCount tps θ = A₀.fanoutCount tps θ)
    (hids : A_out.absId ∈ g_ids ↔ A₀.absId ∈ g_ids ∨ A₁.absId ∈ g_ids)
    (_hA₁_cnt : A₁.fanoutCount tps θ = A₀.fanoutCount tps θ ∨ A₁.absId = A₁.absId) :
    ∀ p ∈ buildMergeTriplesFanout tps θ m Ω_c A₀ A₁ A_out,
      p.2.2.absId ∈ expandFanoutAbsIds tps θ g_ids ↔
        p.1.absId ∈ expandFanoutAbsIds tps θ g_ids ∨ p.2.1.absId ∈ expandFanoutAbsIds tps θ g_ids := by
  dsimp only [buildMergeTriplesFanout]
  split
  · intro _ h; cases h
  · intro p hp
    rw [List.mem_filterMap] at hp
    obtain ⟨idx, hidx_rng, hp_eq⟩ := hp
    have hidx : idx < A₀.fanoutCount tps θ := List.mem_range.mp hidx_rng
    have hlt : idx < maxFanoutCount tps θ := Nat.lt_of_lt_of_le hidx (fanoutCount_le_maxFanoutCount tps θ A₀)
    cases h0 : Ω_c.findAbs? (fanoutAbsId A₀.absId idx) with
    | none => simp [h0] at hp_eq
    | some B₀ =>
      cases h1 : Ω_c.findAbs? (fanoutAbsId A₁.absId idx) with
      | none => simp [h0, h1] at hp_eq
      | some B₁ =>
        cases h2 : (substGRegionAbsFanout? false (fun _ => 0) tps θ m A_out)[idx]? with
        | none => simp [h0, h1, h2] at hp_eq
        | some B =>
          simp [h0, h1, h2] at hp_eq
          subst hp_eq
          have h0id : B₀.absId = fanoutAbsId A₀.absId idx := state_findAbs?_absId_fan h0
          have h1id : B₁.absId = fanoutAbsId A₁.absId idx := state_findAbs?_absId_fan h1
          have h2id : B.absId = fanoutAbsId A_out.absId idx := by
            clear h0 h1 h0id h1id
            dsimp only [substGRegionAbsFanout?] at h2
            split at h2
            · cases h2
            · split at h2
              · rw [List.getElem?_map] at h2
                cases hg : (A_out.fanoutRegions tps θ).zipIdx[idx]? with
                | none => simp [hg] at h2
                | some q =>
                  simp [hg] at h2; subst h2
                  have ⟨hlt', hq⟩ := List.getElem?_eq_some_iff.mp hg
                  rw [List.getElem_zipIdx] at hq
                  cases hq
                  dsimp only [substGRegionAbsOne]
                  simp
              · have h0lt : idx = 0 := by
                  have hcnt1 : A₀.fanoutCount tps θ = 1 := by
                    rw [← hcnt]; simp [GRegionAbs.fanoutCount, *]
                  omega
                subst h0lt; cases h2; rfl
          rw [h0id, h1id, h2id,
            fanoutAbsId_mem_expand_iff tps θ g_ids A_out.absId hlt,
            fanoutAbsId_mem_expand_iff tps θ g_ids A₀.absId hlt,
            fanoutAbsId_mem_expand_iff tps θ g_ids A₁.absId hlt]
          exact hids

private theorem mergeConcreteValidFanout_taint (g_ids : List LLBCSharp.AbsId)
    {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω_l : GState} {A₀ A₁ A_out : GRegionAbs}
    {isWaits isParentChild : Bool}
    (h : MergeConcreteValidFanout tps θ Ω_l A₀ A₁ A_out isWaits isParentChild)
    (hids : A_out.absId ∈ g_ids ↔ A₀.absId ∈ g_ids ∨ A₁.absId ∈ g_ids) :
    MergeConcreteValidFanout tps θ (taintGStateAbsIds g_ids true Ω_l)
      (taintGRegionAbsOf g_ids true A₀) (taintGRegionAbsOf g_ids true A₁)
      (taintGRegionAbsOf g_ids true A_out) isWaits isParentChild := by
  let c_ids := expandFanoutAbsIds tps θ g_ids
  rcases h with ⟨hnodup, hdisj⟩
  refine ⟨fun hwp B hB => ?_, ?_⟩
  · simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
    simpa [taintGRegionAbsOf_waitsOn] using hnodup hwp B₀ hB₀
  · rcases hdisj with ⟨h0, h1, hw, hpc, hfresh_out⟩ | ⟨h0, h1, hno01, hpair, hfresh_out, hpc_edge, hcnt, hbody⟩
    · refine Or.inl ⟨by simpa using h0, by simpa using h1, ?_, ?_, ?_⟩
      · intro hiw C hC hne0 hne1
        simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
        simpa using hw hiw C₀ hC₀ (by simpa using hne0) (by simpa using hne1)
      · intro hipc C hC hne0 hne1
        simp only [taintGStateAbsIds_abs, List.mem_map] at hC; rcases hC with ⟨C₀, hC₀, rfl⟩
        simpa using hpc hipc C₀ hC₀ (by simpa using hne0) (by simpa using hne1)
      · intro B hB
        simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
        simpa using hfresh_out B₀ hB₀
    · refine Or.inr ⟨by simpa using h0, by simpa using h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro B hB hb0 hb1
        simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
        simpa using hno01 B₀ hB₀ (by simpa using hb0) (by simpa using hb1)
      · intro B hB hb0 hb1
        simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
        simpa [isFanoutPipeMainPair] using hpair B₀ hB₀ (by simpa using hb0) (by simpa using hb1)
      · intro B hB
        simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
        simpa using hfresh_out B₀ hB₀
      · intro hipc; simpa using hpc_edge hipc
      · rcases hcnt with ⟨c0, c1, co⟩ | ⟨f0, f1, r01, co⟩
        · exact Or.inl ⟨by simpa using c0, by simpa using c1, by simpa using co⟩
        · exact Or.inr ⟨by simpa using f0, by simpa using f1, by simpa using r01, by simpa using co⟩
      · have hcnt_eq : A_out.fanoutCount tps θ = A₀.fanoutCount tps θ := by
          rcases hcnt with ⟨c0, _, co⟩ | ⟨_, _, _, co⟩ <;> omega
        dsimp only at hbody ⊢
        rcases hbody with ⟨hlen, hfold, hall⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [buildMergeTriplesFanout_taint g_ids tps θ hnc hnoImpStatic,
            List.length_map, taintGRegionAbsOf_fanoutCount]; exact hlen
        · rw [buildMergeTriplesFanout_taint g_ids tps θ hnc hnoImpStatic,
            substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
            foldl_applyMergeStepFan_taint]
          have hlhs :
              substGStateFanout tps θ (if (isWaits || isParentChild) = true then
                ((((taintGStateAbsIds g_ids true Ω_l).removeAbs (taintGRegionAbsOf g_ids true A₀).absId).removeAbs
                  (taintGRegionAbsOf g_ids true A₁).absId).rewriteWaitsOnAll
                  (taintGRegionAbsOf g_ids true A_out).absId (taintGRegionAbsOf g_ids true A₀).absId).rewriteWaitsOnAll
                  (taintGRegionAbsOf g_ids true A_out).absId (taintGRegionAbsOf g_ids true A₁).absId |>.pushAbs
                  (if isParentChild = true then
                    { taintGRegionAbsOf g_ids true A_out with edgeOutIds := (taintGRegionAbsOf g_ids true A₀).edgeOutIds }
                  else taintGRegionAbsOf g_ids true A_out)
              else (((taintGStateAbsIds g_ids true Ω_l).removeAbs (taintGRegionAbsOf g_ids true A₀).absId).removeAbs
                (taintGRegionAbsOf g_ids true A₁).absId).pushAbs (taintGRegionAbsOf g_ids true A_out)) =
              taintAbsIds c_ids true (substGStateFanout tps θ (if (isWaits || isParentChild) = true then
                ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
                  A_out.absId A₀.absId).rewriteWaitsOnAll A_out.absId A₁.absId).pushAbs
                  (if isParentChild = true then { A_out with edgeOutIds := A₀.edgeOutIds } else A_out)
              else (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_out))) := by
            dsimp only [c_ids]
            cases (isWaits || isParentChild)
            · simp only [Bool.false_eq_true, ↓reduceIte, taintGRegionAbsOf_absId,
                ← taintGStateAbsIds_removeAbs, ← taintGStateAbsIds_pushAbs_taint,
                substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
            · cases isParentChild
              · simp only [↓reduceIte, Bool.false_eq_true, taintGRegionAbsOf_absId,
                  ← taintGStateAbsIds_removeAbs, ← taintGStateAbsIds_rewriteWaitsOnAll,
                  ← taintGStateAbsIds_pushAbs_taint,
                  substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
              · simp only [↓reduceIte]
                have hsub_edge :
                    { taintGRegionAbsOf g_ids true A_out with edgeOutIds := (taintGRegionAbsOf g_ids true A₀).edgeOutIds } =
                      taintGRegionAbsOf g_ids true { A_out with edgeOutIds := A₀.edgeOutIds } := by
                  simp only [taintGRegionAbsOf_edgeOutIds, taintGRegionAbsOf_with_edgeOutIds]
                rw [hsub_edge]
                simp only [taintGRegionAbsOf_absId]
                rw [← taintGStateAbsIds_removeAbs, ← taintGStateAbsIds_removeAbs,
                  ← taintGStateAbsIds_rewriteWaitsOnAll, ← taintGStateAbsIds_rewriteWaitsOnAll,
                  ← taintGStateAbsIds_pushAbs_taint,
                  substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
          rw [hlhs, hfold]
        · rw [buildMergeTriplesFanout_taint g_ids tps θ hnc hnoImpStatic,
            substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
          exact allMergeStepsValidFan_taint c_ids isWaits isParentChild _ _ hall
            (buildMergeTriplesFanout_mem_ids g_ids tps θ _ (substGStateFanout tps θ Ω_l) A₀ A₁ A_out hcnt_eq hids (Or.inr rfl))

private theorem stateRelGen_validFanout_cast {tps : List TyParamDecl} {θ : TySubst}
    {Ω₀ Ω₁ Ω₁' : GState} (h : Ω₁' = Ω₁) (d : StateRelGen tps Ω₀ Ω₁') :
    (castStateRelGen h d).validFanout tps θ = d.validFanout tps θ := by
  dsimp only [castStateRelGen]; subst h; rfl

theorem stateRelGen_validFanout_taint {tps : List TyParamDecl} {θ : TySubst} (g_ids : List LLBCSharp.AbsId)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    (b : Bool) → {Ω₀ Ω₁ : GState} → (d : StateRelGen tps Ω₀ Ω₁) →
      (hok : StateRelGenTaintOk_fan g_ids b d) →
      d.validFanout tps θ → (taintStateRelGen_fanout g_ids b d hok).validFanout tps θ
  | false, _, _, d, _, hv => by cases d <;> exact hv
  | true, _, _, .refl _, _, _ => trivial
  | true, _, _, .trans h₀₁ h₁₂, hok, hv =>
    ⟨stateRelGen_validFanout_taint g_ids hnc hnoImpStatic true h₀₁ hok.1 hv.1,
     stateRelGen_validFanout_taint g_ids hnc hnoImpStatic true h₁₂ hok.2 hv.2⟩
  | true, _, _, .toSymbolic .., _, _ => trivial
  | true, _, _, .moveValue .., _, _ => trivial
  | true, Ω_l, _, .toAbs (As := As) .., _, hv => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]
    refine ⟨fun A hA B hB => ?_, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩
    simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
    simpa using hv.1 A hA B₀ hB₀
  | true, Ω_l, _, .toAbsSymB .., _, hv => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]
    refine ⟨fun B hB => ?_, hv.2⟩
    simp only [taintGStateAbsIds_abs, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
    simpa using hv.1 B₀ hB₀
  | true, _, _, .substSymBAt .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]; trivial
  | true, _, _, .substLoan .., _, hv => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]
    dsimp only [StateRelGen.validFanout]
    rw [substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
      taintAbsIds_validSubstLoan]; exact hv
  | true, _, _, .reborrowMutBorrow .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]; trivial
  | true, _, _, .absPerm .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]; trivial
  | true, Ω_l, _, .absPermProjs (A := A) .., _, hv => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]
    dsimp only [StateRelGen.validFanout]
    rw [taintGRegionAbsOf_absId,
      substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic]
    intro idx A_c hfind
    rw [taintAbsIds_findAbs?] at hfind
    simp only [Option.map_eq_some_iff] at hfind
    rcases hfind with ⟨A₀, hA₀, rfl⟩
    simpa using hv idx A₀ hA₀
  | true, _, _, .absClearValue .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]; trivial
  | true, _, _, .absTaintNoPureShr (A := A) .., _, _ => by
    dsimp only [taintStateRelGen_fanout]
    by_cases hid : A.absId ∈ g_ids <;> simp only [hid, ↓reduceDIte] <;> rw [stateRelGen_validFanout_cast] <;> trivial
  | true, _, _, .dropStaticMut .., _, _ => trivial
  | true, _, _, .dropStaticLoanMut .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]; trivial
  | true, _, _, .dropStaticShr .., _, _ => trivial
  | true, _, _, .dropStaticLoanShr .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]; trivial
  | true, _, _, .clearStaticAbs .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]; trivial
  | true, _, _, .introEmptyAbs .., _, _ => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]; trivial
  | true, _, _, .mergeAbs .., hok, hv => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]
    exact mergeConcreteValidFanout_taint g_ids hnc hnoImpStatic hv (hok rfl)
  | true, _, _, .mergeAbsWaits .., hok, hv => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]
    exact ⟨mergeConcreteValidFanout_taint g_ids hnc hnoImpStatic hv.1 (hok rfl), by simpa using hv.2⟩
  | true, _, _, .mergeParentChildWaits .., hok, hv => by
    dsimp only [taintStateRelGen_fanout]; rw [stateRelGen_validFanout_cast]
    exact ⟨mergeConcreteValidFanout_taint g_ids hnc hnoImpStatic hv.1 (hok rfl), by simpa using hv.2⟩

noncomputable def synthExitContsDagFanout {E : Effect} {gfd : GFunDecl}
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)))
    (finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀ := fun _ => none) :
    List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let b := fd.hasNonStaticMutSignature || !fd.isPureShrCallee
  let allAbsIds_c := ((substGStateFanout gfd.tyParams θ Ω₀).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId
  S.attach.map fun ⟨p, hp⟩ =>
    match h : p.1 with
    | .ret =>
      let w := pickFinalRet finalHint hexit hp h
      synthStateRelGenITreeFanout gfd.tyParams θ (finalSymRelOf w.2)
        (LLBCSharp.finalContDagITree fd allAbsIds_c (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ w.1)))
    | .panic =>
      let wp := pickFinalPanic finalPanicHint hexit hp h
      synthStateRelGenITreeFanout gfd.tyParams θ (SubstPanicFanout.finalPanicSymRelOf wp.2)
        (LLBCSharp.finalContDagPanicITree fd allAbsIds_c (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ wp.1)))
    | _ => fun _ => ITree.ub

/-! ## Section 4: Mutual Statement Lowering (`SymEvalStmtGen` / `SymEvalContGen`) -/

mutual

noncomputable def synthSymEvalStmtGenITreeFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalStmtGen tps gprog gexterns Ω s S →
      List (LLBCSharp.ContITree E R) → LLBCSharp.ContITree E R
  | _, _, _, .reorg hreorg heval, ks =>
    lowerReorgGenContFanout tps θ hreorg
      (synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval ks)
  | _, _, _, .skip _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .seq heval₀ hcont, ks =>
    let K₀ := synthSymEvalContGenITreeFanout reorgHint relHint prog fnEnv θ hcont ks
    synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval₀ K₀
  | _, _, _, .ifTrue _ heval, ks =>
    synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .ifFalse _ heval, ks =>
    synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .ifSymbolic (Ω := Ω) (op := op) (S₀ := S₀) _ _ heval₀ heval₁, ks =>
    let k₀ := synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval₀ (ks.take S₀.length)
    let k₁ := synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval₁ (ks.drop S₀.length)
    fun ρ => ITree.bind
      (LLBCSharp.translateOperandITree (substGStateFanout tps θ Ω) (substGOperandSym θ op) ρ) fun
        | .lit (.bool true) => k₀ ρ
        | .lit (.bool false) => k₁ ρ
        | _ => ITree.ub
  | _, _, _, .matchSumLeft _ _ heval, ks =>
    synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .matchSumRight _ _ heval, ks =>
    synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .output _ _, ks => ks.headD (fun _ => ITree.ub)
  | Ω, _, _, .assign (p := p) (rv := rv) (v := v) (v_p := v_p) (u := u) _ _ _, ks =>
    LLBCSharp.applyAssignITree (substGStateFanout tps θ Ω) (substGPlaceSym θ p)
      (substGRvalSym θ rv) (substGVal θ v) (substGVal θ v_p) u
      (ks.headD (fun _ => ITree.ub))
  | _, _, _, .ret _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .panic _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .abort _, _ => fun _ => ITree.abort
  | _, _, _, .brk _ _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .cont _ _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .callSymbolic .., _ => fun _ => ITree.ub
  | _, _, _, .callSymbolicWithPanic .., _ => fun _ => ITree.ub
  | _, _, _, .postReorg (S₀ := S₀) heval hreorg _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .join (S₀ := S₀) heval hjoin _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITreeFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .postSplitPendingAndClear (Ω := Ω) (Ω₂ := Ω₂) (aid := aid) (pre := pre)
      (h_borrow := h_borrow) (ℓ := ℓ) (τ_in := τ_in) (targets := targets) heval .., ks =>
    let k_r := ks.headD (fun _ => ITree.ub)
    let k_mid := synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r
    synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval [k_mid]

noncomputable def synthSymEvalContGenITreeFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalContGen tps gprog gexterns S₀ s S →
      List (LLBCSharp.ContITree E R) → List (LLBCSharp.ContITree E R)
  | _, _, _, .nil _, _ => []
  | _, _, _, .consUnit (S₁ := S₁) heval₁ hrest, ks =>
    let k_unit := synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval₁ (ks.take S₁.length)
    let K₀_rest := synthSymEvalContGenITreeFanout reorgHint relHint prog fnEnv θ hrest (ks.drop S₁.length)
    k_unit :: K₀_rest
  | _, _, _, .consOther _ hrest, ks =>
    let k := ks.headD (fun _ => ITree.ub)
    let K₀_rest := synthSymEvalContGenITreeFanout reorgHint relHint prog fnEnv θ hrest (ks.drop 1)
    k :: K₀_rest

end

mutual

def symEvalStmtGen_validFanout {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg hreorg heval =>
    hreorg.validFanout false tps θ ∧ symEvalStmtGen_validFanout reorgHint relHint θ heval
  | _, _, _, .skip _ => True
  | _, _, _, .seq heval₀ hcont =>
    symEvalStmtGen_validFanout reorgHint relHint θ heval₀ ∧
    symEvalContGen_validFanout reorgHint relHint θ hcont
  | _, _, _, .ifTrue hcond heval =>
    hcond.MoveTyEqFanout ∧ symEvalStmtGen_validFanout reorgHint relHint θ heval
  | _, _, _, .ifFalse hcond heval =>
    hcond.MoveTyEqFanout ∧ symEvalStmtGen_validFanout reorgHint relHint θ heval
  | _, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) hcond _ heval₀ heval₁ =>
    hcond.MoveTyEqFanout ∧ Ω'.noSymBFanout σ ∧
    Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool true)) ∧
    Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool false)) ∧
    symEvalStmtGen_validFanout reorgHint relHint θ heval₀ ∧
    symEvalStmtGen_validFanout reorgHint relHint θ heval₁
  | _, _, _, .matchSumLeft _ _ heval => symEvalStmtGen_validFanout reorgHint relHint θ heval
  | _, _, _, .matchSumRight _ _ heval => symEvalStmtGen_validFanout reorgHint relHint θ heval
  | _, _, _, .output _ _ => True
  | _, _, _, .assign hrv _ _ => hrv.MoveTyEqFanout
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .callSymbolic .. | _, _, _, .callSymbolicWithPanic .. => False
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback =>
    symEvalStmtGen_validFanout reorgHint relHint θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      (pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))).2.2.validFanout false tps θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      (pickReorgBack reorgHint (hback q hq)).2.2.2.validFanout false tps θ)
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback =>
    symEvalStmtGen_validFanout reorgHint relHint θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2.validFanout tps θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      (pickRelBack relHint (hback q hq)).2.2.2.validFanout tps θ)
  | _, _, _, .postSplitPendingAndClear (Ω₂ := Ω₂) (aid := aid) (pre := pre) (ℓ := ℓ)
      (τ_in := τ_in) (v_gb := v_gb) (targets := targets) heval .. =>
    symEvalStmtGen_validFanout reorgHint relHint θ heval ∧
    ((substGTySym θ τ_in).hasBorrows = true →
      ReorgGen.splitPendingValidFanout false tps θ Ω₂ (.inAbs aid pre.length .hole) ℓ τ_in v_gb targets)

def symEvalContGen_validFanout {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit heval₁ hrest =>
    symEvalStmtGen_validFanout reorgHint relHint θ heval₁ ∧
    symEvalContGen_validFanout reorgHint relHint θ hrest
  | _, _, _, .consOther _ hrest =>
    symEvalContGen_validFanout reorgHint relHint θ hrest

end

private theorem uniqueAbsAt_map_id_top {Ω : GState} {aid : LLBCSharp.AbsId}
    (huniq : Ω.UniqueAbsAt aid) (f : GRegionAbs → GRegionAbs) (hf : ∀ B, (f B).absId = B.absId) :
    ({ Ω with abs := Ω.abs.map f }).UniqueAbsAt aid := by
  dsimp only [GState.UniqueAbsAt] at huniq ⊢
  rw [List.filter_map]
  have hfn : ((fun B => B.absId == aid) ∘ f) = fun B => B.absId == aid :=
    funext fun B => by simp [hf B]
  simpa [hfn, List.length_map] using huniq

private theorem uniqueAbsAt_removeAbs_top {Ω : GState} {aid rid : LLBCSharp.AbsId}
    (huniq : Ω.UniqueAbsAt aid) : (Ω.removeAbs rid).UniqueAbsAt aid := by
  dsimp only [GState.UniqueAbsAt, GState.removeAbs] at huniq ⊢
  have hsub : ∀ xs : List GRegionAbs,
      ((xs.filter (fun B => B.absId != rid)).filter (fun B => B.absId == aid)).length ≤
        (xs.filter (fun B => B.absId == aid)).length := by
    intro xs; induction xs with
    | nil => simp
    | cons B Bs ih =>
      simp only [List.filter_cons]
      cases hne : B.absId != rid <;> cases heq : B.absId == aid <;>
        simp only [heq, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.length_cons] <;> omega
  exact Nat.le_trans (hsub Ω.abs) huniq

private theorem uniqueAbsAt_pushAbsList_top {Ω : GState} {As : List GRegionAbs} {aid : LLBCSharp.AbsId}
    (huniq : Ω.UniqueAbsAt aid) (hnd : (As.map GRegionAbs.absId).Nodup)
    (hfr : ∀ A ∈ As, Ω.FreshAbsId A.absId) :
    (Ω.pushAbsList As).UniqueAbsAt aid := by
  dsimp only [GState.UniqueAbsAt, GState.pushAbsList] at huniq ⊢
  rw [List.filter_append, List.length_append]
  have hle_As : ∀ xs : List GRegionAbs, (xs.map GRegionAbs.absId).Nodup →
      (xs.filter (fun B => B.absId == aid)).length ≤ 1 := by
    intro xs hnd'; induction xs with
    | nil => simp
    | cons B Bs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd'
      have ih' := ih hnd'.2
      simp only [List.filter_cons]
      cases hB : B.absId == aid
      · simpa using ih'
      · have hBeq : B.absId = aid := beq_iff_eq.mp hB
        have hnil : Bs.filter (fun C => C.absId == aid) = [] := by
          rw [List.filter_eq_nil_iff]
          intro C hC hc
          exact hnd'.1 (hBeq.trans (beq_iff_eq.mp hc).symm ▸ List.mem_map_of_mem hC)
        simp [hnil]
  by_cases hmem : ∃ A ∈ As, A.absId = aid
  · obtain ⟨A, hA, hAeq⟩ := hmem
    have hfrA := hfr A hA
    dsimp only [GState.FreshAbsId, GState.hasAbsId] at hfrA
    have hnil_Ω : Ω.abs.filter (fun B => B.absId == aid) = [] := by
      rw [List.filter_eq_nil_iff]
      intro B hB hb
      have hany : Ω.abs.any (fun B => B.absId == A.absId) = true :=
        List.any_eq_true.mpr ⟨B, hB, by rw [hAeq]; exact hb⟩
      simp [hany] at hfrA
    rw [hnil_Ω]; simp; exact hle_As As hnd
  · have hnil_As : As.filter (fun B => B.absId == aid) = [] := by
      rw [List.filter_eq_nil_iff]
      intro B hB hb
      exact hmem ⟨B, hB, beq_iff_eq.mp hb⟩
    rw [hnil_As]; simpa using huniq

private theorem uniqueAbsAt_pushAbs_top {Ω : GState} {A : GRegionAbs} {aid : LLBCSharp.AbsId}
    (huniq : Ω.UniqueAbsAt aid) (hfr : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).UniqueAbsAt aid :=
  uniqueAbsAt_pushAbsList_top huniq (by simp) (fun B hB => by simpa [List.mem_singleton.mp hB] using hfr)

private theorem uniqueAbsAt_setIdent_top {Ω : GState} {aid : LLBCSharp.AbsId}
    (id : LLBCSharp.Ident) (v : GVal) (huniq : Ω.UniqueAbsAt aid) :
    (Ω.setIdent id v).UniqueAbsAt aid := huniq

private theorem uniqueAbsAt_rewriteWaitsOnAll_top {Ω : GState} {aid a_new a_old : LLBCSharp.AbsId}
    (huniq : Ω.UniqueAbsAt aid) : (Ω.rewriteWaitsOnAll a_new a_old).UniqueAbsAt aid :=
  uniqueAbsAt_map_id_top huniq _ (fun _ => rfl)

private theorem freshAbsId_rewriteWaitsOnAll_top {Ω : GState} {aid a_new a_old : LLBCSharp.AbsId}
    (hfr : Ω.FreshAbsId aid) : (Ω.rewriteWaitsOnAll a_new a_old).FreshAbsId aid := by
  simpa [GState.FreshAbsId, GState.hasAbsId, GState.rewriteWaitsOnAll] using hfr

theorem stateRelGen_uniqueAbsAt_fan {tps : List TyParamDecl} :
    ∀ {Ω_l Ω_r : GState}, StateRelGen tps Ω_l Ω_r →
      (∀ aid, Ω_l.UniqueAbsAt aid) → ∀ aid, Ω_r.UniqueAbsAt aid
  | _, _, .refl _, h => h
  | _, _, .trans h₀₁ h₁₂, h => stateRelGen_uniqueAbsAt_fan h₁₂ (stateRelGen_uniqueAbsAt_fan h₀₁ h)
  | _, _, .toSymbolic (hupd := hupd) .., h => fun aid => uniqueAbsAt_updateHole? (h aid) hupd
  | _, _, .moveValue (u := u) (v := v) (hupd := hupd) .., h => fun aid =>
    uniqueAbsAt_setIdent_top (.unnamed u) v (uniqueAbsAt_updateHole? (h aid) hupd)
  | _, _, .toAbs (hnodup := hnodup) (hfresh := hfresh) .., h => fun aid =>
    uniqueAbsAt_pushAbsList_top (h aid) hnodup hfresh
  | _, _, .toAbsSymB (hfresh := hfresh) .., h => fun aid => uniqueAbsAt_pushAbs_top (h aid) hfresh
  | _, _, .substSymBAt .., h => fun aid => uniqueAbsAt_map_id_top (h aid) _ (fun _ => rfl)
  | _, _, .substLoan .., h => fun aid => uniqueAbsAt_map_id_top (h aid) _ (fun _ => rfl)
  | _, _, .reborrowMutBorrow (u := u) (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (τ := τ) (hupd := hupd) .., h => fun aid =>
    uniqueAbsAt_setIdent_top (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) (uniqueAbsAt_updateHole? (h aid) hupd)
  | _, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (hfreshAbs := hfreshAbs) .., h => fun aid =>
    uniqueAbsAt_pushAbs_top (uniqueAbsAt_removeAbs_top (uniqueAbsAt_removeAbs_top (h aid))) hfreshAbs
  | _, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) (hfreshAbs := hfreshAbs) .., h => fun aid =>
    uniqueAbsAt_pushAbs_top (uniqueAbsAt_rewriteWaitsOnAll_top (uniqueAbsAt_rewriteWaitsOnAll_top
      (uniqueAbsAt_removeAbs_top (uniqueAbsAt_removeAbs_top (h aid)))))
      (freshAbsId_rewriteWaitsOnAll_top (freshAbsId_rewriteWaitsOnAll_top hfreshAbs))
  | _, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (hfreshAbs := hfreshAbs) .., h => fun aid =>
    uniqueAbsAt_pushAbs_top (uniqueAbsAt_rewriteWaitsOnAll_top (uniqueAbsAt_rewriteWaitsOnAll_top
      (uniqueAbsAt_removeAbs_top (uniqueAbsAt_removeAbs_top (h aid)))))
      (by simpa [GState.FreshAbsId] using freshAbsId_rewriteWaitsOnAll_top (freshAbsId_rewriteWaitsOnAll_top hfreshAbs))
  | _, _, .absPerm (A := A) .., h => fun aid =>
    uniqueAbsAt_map_id_top (h aid) _ (fun B => by split <;> rfl)
  | _, _, .absPermProjs (A := A) .., h => fun aid =>
    uniqueAbsAt_map_id_top (h aid) _ (fun B => by split <;> rfl)
  | _, _, .absClearValue (A := A) .., h => fun aid =>
    uniqueAbsAt_map_id_top (h aid) _ (fun B => by split <;> rfl)
  | _, _, .absTaintNoPureShr (A := A) .., h => fun aid =>
    uniqueAbsAt_map_id_top (h aid) _ (fun B => by split <;> rfl)
  | _, _, .dropStaticMut (hupd := hupd) .., h => fun aid =>
    uniqueAbsAt_updateHole? (h aid) hupd
  | _, _, .dropStaticLoanMut .., h => fun aid =>
    uniqueAbsAt_map_id_top (h aid) _ (fun _ => by split <;> rfl)
  | _, _, .dropStaticShr (hupd := hupd) .., h => fun aid =>
    uniqueAbsAt_updateHole? (h aid) hupd
  | _, _, .dropStaticLoanShr .., h => fun aid =>
    uniqueAbsAt_map_id_top (h aid) _ (fun _ => by split <;> rfl)
  | _, _, .clearStaticAbs .., h => fun aid =>
    uniqueAbsAt_removeAbs_top (h aid)
  | _, _, .introEmptyAbs (hfresh := hfresh) .., h => fun aid =>
    uniqueAbsAt_pushAbs_top (h aid) hfresh

mutual

theorem symEvalStmtGen_invPreserved_fanout {tps : List TyParamDecl} {gprog : GProg}
    {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (θ : TySubst)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S),
      symEvalStmtGen_validFanout reorgHint relHint θ d → d.invPreservedFanout θ
  | _, _, _, .reorg hreorg heval, hv =>
    ⟨fun ⟨her, hadj, huniq⟩ =>
      ⟨erasedAbsEmptyVals_reorgGen tps θ hreorg her huniq hv.1,
       pipePairsAdjacent_reorgGen hreorg hadj,
       fun aid => uniqueAbsAt_reorgGen hreorg aid (huniq aid)⟩,
     symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hv.2⟩
  | _, _, _, .skip _, _ | _, _, _, .output _ _, _ | _, _, _, .assign _ _ _, _
  | _, _, _, .ret _, _ | _, _, _, .panic _, _ | _, _, _, .abort _, _ | _, _, _, .brk _ _, _
  | _, _, _, .cont _ _, _ => trivial
  | _, _, _, .callSymbolic .., hv | _, _, _, .callSymbolicWithPanic .., hv => False.elim hv
  | _, _, _, .seq heval₀ hcont, hv =>
    ⟨symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval₀ hv.1,
     symEvalContGen_invPreserved_fanout reorgHint relHint θ himp_uniq hcont hv.2⟩
  | _, _, _, .ifTrue _ heval, hv =>
    symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hv.2
  | _, _, _, .ifFalse _ heval, hv =>
    symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hv.2
  | _, _, _, .ifSymbolic _ _ heval₀ heval₁, hv =>
    ⟨symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval₀ hv.2.2.2.2.1,
     symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval₁ hv.2.2.2.2.2⟩
  | _, _, _, .matchSumLeft _ _ heval, hv =>
    symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hv
  | _, _, _, .matchSumRight _ _ heval, hv =>
    symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hv
  | _, _, _, .postReorg (S := S) heval _ hback, hv =>
    ⟨symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hv.1,
     fun q hq => by
      let w := pickReorgBack reorgHint (hback q hq)
      exact ⟨w.1, w.2.1.down, fun ⟨her, hadj, huniq⟩ =>
        ⟨erasedAbsEmptyVals_reorgGen tps θ w.2.2.2 her huniq (hv.2.2 q hq),
         pipePairsAdjacent_reorgGen w.2.2.2 hadj,
         fun aid => uniqueAbsAt_reorgGen w.2.2.2 aid (huniq aid)⟩⟩⟩
  | _, _, _, .join (S := S) heval _ hback, hv =>
    ⟨symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hv.1,
     fun q hq => by
      let w := pickRelBack relHint (hback q hq)
      exact ⟨w.1, w.2.1.down, fun ⟨her, hadj, huniq⟩ =>
        ⟨stateRelGen_erasedAbsEmptyVals_fan w.2.2.2 her,
         stateRelGen_pipePairsAdjacent_fan w.2.2.2 hadj (hv.2.2 q hq),
         stateRelGen_uniqueAbsAt_fan w.2.2.2 huniq⟩⟩⟩
  | _, _, _, .postSplitPendingAndClear heval htargets_ne htargets_nd htargets_disj _
      hA hA_vals huniqA hbor hnotInBor hnotInAbs hborTy _ _ hsize hty_gb hsplit_ign
      hupd₁ hupd₂ hpipes _ hfree_end _, hv =>
    ⟨symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hv.1,
     fun hinv =>
      postSplitPendingAndClear_fanoutInv htargets_ne htargets_nd htargets_disj hA hA_vals huniqA
        hbor hnotInBor hnotInAbs hborTy hsize hty_gb hupd₁ (hsplit_ign ▸ hupd₂)
        (fun t ht => let ⟨Ap, h1, h2, h3, _⟩ := hpipes t ht; ⟨Ap, h1, h2, h3⟩)
        hv.2 himp_uniq hfree_end hsplit_ign hinv⟩

theorem symEvalContGen_invPreserved_fanout {tps : List TyParamDecl} {gprog : GProg}
    {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (θ : TySubst)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S),
      symEvalContGen_validFanout reorgHint relHint θ c → c.invPreservedFanout θ
  | _, _, _, .nil _, _ => trivial
  | _, _, _, .consUnit heval hrest, hv =>
    ⟨symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hv.1,
     symEvalContGen_invPreserved_fanout reorgHint relHint θ himp_uniq hrest hv.2⟩
  | _, _, _, .consOther _ hrest, hv =>
    symEvalContGen_invPreserved_fanout reorgHint relHint θ himp_uniq hrest hv

end

mutual
def SymEvalStmtGenSplitTaintOk_fan {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (θ : TySubst) (g_ids : List LLBCSharp.AbsId) (b : Bool) :
    {Ω : GState} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg _ he => SymEvalStmtGenSplitTaintOk_fan θ g_ids b he
  | _, _, _, .skip _ => True
  | _, _, _, .seq he₀ hc =>
    SymEvalStmtGenSplitTaintOk_fan θ g_ids b he₀ ∧ SymEvalContGenSplitTaintOk_fan θ g_ids b hc
  | _, _, _, .ifTrue _ he => SymEvalStmtGenSplitTaintOk_fan θ g_ids b he
  | _, _, _, .ifFalse _ he => SymEvalStmtGenSplitTaintOk_fan θ g_ids b he
  | _, _, _, .ifSymbolic _ _ he₀ he₁ =>
    SymEvalStmtGenSplitTaintOk_fan θ g_ids b he₀ ∧ SymEvalStmtGenSplitTaintOk_fan θ g_ids b he₁
  | _, _, _, .matchSumLeft _ _ he => SymEvalStmtGenSplitTaintOk_fan θ g_ids b he
  | _, _, _, .matchSumRight _ _ he => SymEvalStmtGenSplitTaintOk_fan θ g_ids b he
  | _, _, _, .output _ _ | _, _, _, .assign _ _ _
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _
  | _, _, _, .callSymbolic .. => True
  | _, _, _, .callSymbolicWithPanic (hunw := hunw) .. =>
    SymEvalStmtGenSplitTaintOk_fan θ g_ids b hunw
  | _, _, _, .postReorg he _ _ => SymEvalStmtGenSplitTaintOk_fan θ g_ids b he
  | _, _, _, .join he _ _ => SymEvalStmtGenSplitTaintOk_fan θ g_ids b he
  | _, _, _, .postSplitPendingAndClear (Ω₂ := Ω₂) (τ_in := τ_in) (v_gb := v_gb)
      (targets := targets) he .. =>
    SymEvalStmtGenSplitTaintOk_fan θ g_ids b he ∧
    ((substGTySym θ τ_in).hasBorrows = true →
      (b = true → ∀ t ∈ targets, t.pipeId ∈ g_ids ∧
        ∀ A_p ∈ Ω₂.abs, A_p.absId = t.pipeId → A_p.regions.contains LLBCSharp.staticRegion = false) ∧
      (b = false → ReorgGen.splitPendingTaintOkFanout false tps θ Ω₂ τ_in v_gb targets))

def SymEvalContGenSplitTaintOk_fan {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (θ : TySubst) (g_ids : List LLBCSharp.AbsId) (b : Bool) :
    {S₀ : List (LLBCSharp.Outcome × GState)} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit he₁ hr =>
    SymEvalStmtGenSplitTaintOk_fan θ g_ids b he₁ ∧ SymEvalContGenSplitTaintOk_fan θ g_ids b hr
  | _, _, _, .consOther _ hr => SymEvalContGenSplitTaintOk_fan θ g_ids b hr
end

mutual

theorem symEvalStmtGen_substFanout_itree {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length →
      FanoutStmtInv tps θ Ω →
      symEvalStmtGen_validFanout reorgHint relHint θ d →
      SymEvalStmtGenSplitTaintOk_fan θ [] false d →
      LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω) (substGStmtSym θ s)
        (S.map fun p => (p.1, substGStateFanout tps θ p.2)) ks
        (synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ d ks)
  | _, _, _, .reorg hreorg heval, ks, hlen, ⟨her, hadj, huniq⟩, hv, hst => by
    have hinv₁ : FanoutStmtInv tps θ _ :=
      ⟨erasedAbsEmptyVals_reorgGen tps θ hreorg her huniq hv.1,
       pipePairsAdjacent_reorgGen hreorg hadj,
       fun aid => uniqueAbsAt_reorgGen hreorg aid (huniq aid)⟩
    have heval_c := symEvalStmtGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
      heval ks hlen hinv₁ hv.2 hst
    exact .reorg (reorgGen_substFanout_itree_comp hval false hreorg her huniq hadj hv.1 _) heval_c
  | Ω, _, _, .skip _, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_skip_fanout_lower tps θ Ω (ks.headD (fun _ => ITree.ub))
  | _, _, _, .seq heval₀ hcont, ks, hlen, hinv, hv, hst => by
    have hinv₀ := symEvalStmtGen_inv_fanout θ heval₀ hinv
      (symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval₀ hv.1)
    have hcont_c := symEvalContGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
      hcont ks hlen hinv₀ hv.2 hst.2
    have heval_c := symEvalStmtGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
      heval₀ (synthSymEvalContGenITreeFanout reorgHint relHint prog fnEnv θ hcont ks) hcont_c.1 hinv hv.1 hst.1
    exact symEvalStmtGen_seq_fanout_lower tps θ heval_c hcont_c.2
  | Ω, _, _, .ifTrue hcond heval, ks, hlen, ⟨her, hadj, huniq⟩, hv, hst => by
    have htys := evalOpGen_envTypesPreserved_fanout tps θ hcond her huniq hv.1
    have hinv' : FanoutStmtInv tps θ _ :=
      ⟨evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond,
       evalOpGen_pipePairsAdjacent_fanout hadj hcond,
       evalOpGen_uniqueAbsAt_fanout huniq hcond⟩
    have heval_c := symEvalStmtGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
      heval ks hlen hinv' hv.2 hst
    exact symEvalStmtGen_ifTrue_fanout_lower hval her huniq hcond htys heval_c
  | Ω, _, _, .ifFalse hcond heval, ks, hlen, ⟨her, hadj, huniq⟩, hv, hst => by
    have htys := evalOpGen_envTypesPreserved_fanout tps θ hcond her huniq hv.1
    have hinv' : FanoutStmtInv tps θ _ :=
      ⟨evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond,
       evalOpGen_pipePairsAdjacent_fanout hadj hcond,
       evalOpGen_uniqueAbsAt_fanout huniq hcond⟩
    have heval_c := symEvalStmtGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
      heval ks hlen hinv' hv.2 hst
    exact symEvalStmtGen_ifFalse_fanout_lower hval her huniq hcond htys heval_c
  | Ω, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) (S₀ := S₀) (S₁ := S₁) hcond hsym heval₀ heval₁,
      ks, hlen, ⟨her, hadj, huniq⟩, hv, hst => by
    simp only [List.length_append] at hlen
    have hlen₀ : (ks.take S₀.length).length = S₀.length := List.length_take_of_le (by omega)
    have hlen₁ : (ks.drop S₀.length).length = S₁.length := by rw [List.length_drop]; omega
    have htys := evalOpGen_envTypesPreserved_fanout tps θ hcond her huniq hv.1
    have her' := evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond
    have hadj' := evalOpGen_pipePairsAdjacent_fanout hadj hcond
    have huniq' := evalOpGen_uniqueAbsAt_fanout huniq hcond
    have hinv₀ : FanoutStmtInv tps θ (Ω'.substSym σ (.lit (.bool true))) :=
      ⟨erasedAbsEmptyVals_substSym_fanout tps θ _ _ _ her',
       pipePairsAdjacent_substSym_fanout hadj' _ _,
       uniqueAbsAt_substSym_fanout huniq' _ _⟩
    have hinv₁ : FanoutStmtInv tps θ (Ω'.substSym σ (.lit (.bool false))) :=
      ⟨erasedAbsEmptyVals_substSym_fanout tps θ _ _ _ her',
       pipePairsAdjacent_substSym_fanout hadj' _ _,
       uniqueAbsAt_substSym_fanout huniq' _ _⟩
    have heval₀_c := symEvalStmtGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
      heval₀ (ks.take S₀.length) hlen₀ hinv₀ hv.2.2.2.2.1 hst.1
    have heval₁_c := symEvalStmtGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
      heval₁ (ks.drop S₀.length) hlen₁ hinv₁ hv.2.2.2.2.2 hst.2
    have hif := symEvalStmtGen_ifSymbolic_fanout_lower hval her huniq hcond hsym
      hv.2.1 hv.2.2.1 hv.2.2.2.1 htys heval₀_c heval₁_c
    rw [List.take_append_drop, ← List.map_append] at hif
    exact hif
  | Ω, _, _, .matchSumLeft hread hleft heval, ks, hlen, hinv, hv, hst =>
    symEvalStmtGen_matchSumLeft_fanout_lower tps θ hinv.1 hinv.2.2 hread hleft
      (symEvalStmtGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
        heval ks hlen hinv hv hst)
  | Ω, _, _, .matchSumRight hread hright heval, ks, hlen, hinv, hv, hst =>
    symEvalStmtGen_matchSumRight_fanout_lower tps θ hinv.1 hinv.2.2 hread hright
      (symEvalStmtGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
        heval ks hlen hinv hv hst)
  | Ω, _, _, .output hread hcopy, ks, hlen, ⟨her, _, huniq⟩, _, _ => by
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_output_fanout_lower hval her huniq hread hcopy (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .assign hrv hupd hfresh, ks, hlen, ⟨her, _, huniq⟩, hv, _ => by
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen]
    have htys := evalRvalGen_envTypesPreserved_fanout tps θ hrv her huniq hv
    exact symEvalStmtGen_assign_fanout_lower hval her huniq hrv hupd hfresh htys (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .ret _, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_ret_fanout_lower tps θ Ω (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .panic _, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_panic_fanout_lower tps θ Ω (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .abort _, ks, hlen, _, _, _ => by
    cases ks with
    | nil => exact symEvalStmtGen_abort_fanout_lower tps θ Ω
    | cons _ _ => simp at hlen
  | _, _, _, .brk Ω i, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_brk_fanout_lower tps θ Ω i (ks.headD (fun _ => ITree.ub))
  | _, _, _, .cont Ω i, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_cont_fanout_lower tps θ Ω i (ks.headD (fun _ => ITree.ub))
  | _, _, _, .callSymbolic .., _, _, _, hv, _ => False.elim hv
  | _, _, _, .callSymbolicWithPanic .., _, _, _, hv, _ => False.elim hv
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback, ks, hlen, hinv, hv, hst => by
    let K₀ : List (LLBCSharp.ContITree E R) := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have hlen₀ : S₀.length = K₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
      heval K₀ hlen₀.symm hinv hv.1 hst
    have hinv_S₀ := symEvalStmtGen_inv_fanout θ heval hinv
      (symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hv.1)
    refine LLBCSharp.SymEvalStmtITree.postReorg heval_c (by simp [hlen₀]) (by simp [hlen]) ?_ ?_
    · intro i hi
      have hi₀ : i < S₀.length := by simpa using hi
      let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi₀) (List.getElem_mem hi₀))
      have hw_lt : w.1.1 < S.length := w.1.2
      have hinv_i := hinv_S₀ (S₀[i]'hi₀) (List.getElem_mem hi₀)
      have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
      have hget_K₀ : K₀[i]'(by omega) = lowerReorgGenContFanout tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
        dsimp only [K₀]; rw [List.getElem_map, List.getElem_finRange]
        exact congrArg (lowerReorgGenContFanout tps θ w.2.2) hget_ks
      have hre := reorgGen_substFanout_itree_comp hval false w.2.2 hinv_i.1 hinv_i.2.2 hinv_i.2.1
        (hv.2.1 i hi₀) (ks[w.1.1]'(by omega))
      rw [← hget_K₀] at hre
      exact ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, by simpa [taintFloorState] using hre⟩
    · intro r Ω₁_c hr_mem
      simp only [List.mem_map] at hr_mem
      rcases hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩
      cases hEq
      let w := pickReorgBack reorgHint (hback (r', Ω₁) hq_mem)
      have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
      have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
      have hinv_p := hinv_S₀ w.1 w.2.1.down
      have hre := reorgGen_substFanout_itree_comp (E := E) (R := R) hval false w.2.2.2
        hinv_p.1 hinv_p.2.2 hinv_p.2.1 (hv.2.2 (r', Ω₁) hq_mem) (fun _ => ITree.ub)
      exact ⟨substGStateFanout tps θ w.1.2, _, _, List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩,
        by simpa [taintFloorState] using hre⟩
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback, ks, hlen, hinv, hv, hst => by
    let K₀ : List (LLBCSharp.ContITree E R) := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITreeFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have hlen₀ : S₀.length = K₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
      heval K₀ hlen₀.symm hinv hv.1 hst
    have hinv_S₀ := symEvalStmtGen_inv_fanout θ heval hinv
      (symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hv.1)
    refine symEvalStmtGen_join_fanout_lower tps θ heval_c hlen₀ hlen.symm ?_ ?_
    · intro i hi₀
      let w := pickRelBranch relHint (hjoin (S₀[i]'hi₀) (List.getElem_mem hi₀))
      have hw_lt : w.1.1 < S.length := w.1.2
      have hinv_i := hinv_S₀ (S₀[i]'hi₀) (List.getElem_mem hi₀)
      have hsr := stateRelGen_substFanout hval himp_uniq
        (fun hta hi => toAbsGen_subst_fanout_explicit (fun _ htp => hval.not_containsStatic htp) hta hi)
        w.2.2 hinv_i.1 hinv_i.2.1 (hv.2.1 i hi₀) (ks[w.1.1]'(by omega))
      have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
      have hget_K₀ : K₀[i]'(by omega) =
          synthStateRelGenITreeFanout tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
        dsimp only [K₀]; rw [List.getElem_map, List.getElem_finRange]
        exact congrArg (synthStateRelGenITreeFanout tps θ w.2.2) hget_ks
      exact ⟨w.1.1, hw_lt, w.2.1.down, by simpa [hget_K₀] using hsr⟩
    · intro r Ω₁ hq_mem
      let w := pickRelBack relHint (hback (r, Ω₁) hq_mem)
      have hp_eq : (r, w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
      have hp_mem : (r, w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
      have hinv_p := hinv_S₀ w.1 w.2.1.down
      have hsr := stateRelGen_substFanout hval himp_uniq
        (fun hta hi => toAbsGen_subst_fanout_explicit (fun _ htp => hval.not_containsStatic htp) hta hi)
        w.2.2.2 hinv_p.1 hinv_p.2.1 (hv.2.2 (r, Ω₁) hq_mem) (fun _ => (ITree.ub : ITree (BaseE ⊕ₑ E) R))
      exact ⟨w.1.2, _, _, hp_mem, hsr⟩
  | Ω₀, s, _, .postSplitPendingAndClear (Ω := Ω) (Ω₂ := Ω₂) (r := r) (aid := aid) (A := A)
      (pre := pre) (suf := suf) (h_borrow := h_borrow) (ℓ := ℓ) (τ_in := τ_in) (v_gb := v_gb)
      (targets := targets) heval htargets_ne htargets_nd htargets_disj hpipe_ne hA hA_vals huniqA
      hbor hnotInBor hnotInAbs hborTy _ _ hsize hty_gb hsplit_ign hupd₁ hupd₂ hpipes hother_pend
      hfree_end hnotStatic, ks, hlen, hinv, hv, hst => by
    let k_r := ks.headD (fun _ => ITree.ub)
    let k_mid := synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r
    have heval_c := symEvalStmtGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
      heval [k_mid] rfl hinv hv.1 hst.1
    have hinv_mid := symEvalStmtGen_inv_fanout θ heval hinv
      (symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hv.1) _ List.mem_cons_self
    have hpsp := postSplitPendingAndClear_substFanout_itree
      (fun _ htp => hval.not_containsStatic htp) himp_uniq hinv_mid.1 hinv_mid.2.2
      htargets_ne htargets_nd htargets_disj hpipe_ne hA hA_vals huniqA hnotStatic
      hbor hnotInBor hnotInAbs
      hborTy hsize hty_gb hsplit_ign hupd₁ (hsplit_ign ▸ hupd₂) hpipes hother_pend hfree_end hv.2
      (fun hb => (hst.2 hb).2 rfl) k_r
    have heval_mid : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω₀)
        (substGStmtSym θ s)
        [(r, postSplitPendingClearMidStateFanout tps θ Ω₂ aid pre suf τ_in v_gb targets)] [k_r]
        (synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval [k_mid]) := by
      refine LLBCSharp.SymEvalStmtITree.postReorg heval_c rfl rfl ?_ ?_
      · intro i hi
        have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
        subst hi0; exact ⟨0, Nat.zero_lt_one, rfl, hpsp.1⟩
      · intro r' Ω' hm
        rw [List.mem_singleton] at hm; injection hm with hr' hΩ'; subst hr' hΩ'
        exact ⟨substGStateFanout tps θ Ω, k_r, k_mid, List.mem_singleton.mpr rfl, hpsp.1⟩
    have heval_fin : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω₀)
        (substGStmtSym θ s)
        [(r, substGStateFanout tps θ ((updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf)))]
        [k_r] (synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval [k_mid]) := by
      refine LLBCSharp.SymEvalStmtITree.join heval_mid rfl rfl ?_ ?_
      · intro i hi
        have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
        subst hi0; exact ⟨0, Nat.zero_lt_one, rfl, hpsp.2⟩
      · intro r' Ω' hm
        rw [List.mem_singleton] at hm; injection hm with hr' hΩ'; subst hr' hΩ'
        exact ⟨postSplitPendingClearMidStateFanout tps θ Ω₂ aid pre suf τ_in v_gb targets, k_r, k_r,
          List.mem_singleton.mpr rfl, hpsp.2⟩
    have hks : [k_r] = ks := list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen
    rw [hks] at heval_fin
    exact heval_fin

theorem symEvalContGen_substFanout_itree {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length →
      (∀ p ∈ S₀, FanoutStmtInv tps θ p.2) →
      symEvalContGen_validFanout reorgHint relHint θ c →
      SymEvalContGenSplitTaintOk_fan θ [] false c →
      (synthSymEvalContGenITreeFanout reorgHint relHint prog fnEnv θ c ks).length = S₀.length ∧
      LLBCSharp.SymEvalContITree prog fnEnv
        (S₀.map fun p => (p.1, substGStateFanout tps θ p.2))
        (substGStmtSym θ s)
        (S.map fun p => (p.1, substGStateFanout tps θ p.2))
        ks
        (synthSymEvalContGenITreeFanout reorgHint relHint prog fnEnv θ c ks)
  | _, _, _, .nil _, ks, hlen, _, _, _ => by
    cases ks with
    | nil => exact ⟨rfl, symEvalContGen_nil_fanout_lower tps θ _⟩
    | cons _ _ => simp at hlen
  | _, _, _, .consUnit (S₁ := S₁) (S := S_rest) heval₁ hrest, ks, hlen, hinv₀, hv, hst => by
    simp only [List.length_append] at hlen
    have hlen₁ : (ks.take S₁.length).length = S₁.length := List.length_take_of_le (by omega)
    have hlen₂ : (ks.drop S₁.length).length = S_rest.length := by rw [List.length_drop]; omega
    have h₁ := symEvalStmtGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
      heval₁ (ks.take S₁.length) hlen₁ (hinv₀ _ List.mem_cons_self) hv.1 hst.1
    have h₂ := symEvalContGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
      hrest (ks.drop S₁.length) hlen₂ (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq)) hv.2 hst.2
    refine ⟨by simp [synthSymEvalContGenITreeFanout, h₂.1], ?_⟩
    have hres := symEvalContGen_consUnit_fanout_lower tps θ h₁ h₂.2
    rw [List.take_append_drop] at hres
    exact hres
  | _, _, _, .consOther hne hrest, ks, hlen, hinv₀, hv, hst => by
    cases ks with
    | nil => simp at hlen
    | cons k ks' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h₂ := symEvalContGen_substFanout_itree reorgHint relHint prog fnEnv θ hval himp_uniq
        hrest ks' hlen (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq)) hv hst
      refine ⟨by simp [synthSymEvalContGenITreeFanout, h₂.1], ?_⟩
      exact symEvalContGen_consOther_fanout_lower tps θ hne h₂.2

end

/-! ### Tainted Lowering (`taintAbsIds` + `expandFanoutAbsIds`) -/

private theorem interleavePairs_mem_cases {α : Type _} :
    ∀ (xs ys : List α) {x : α}, x ∈ interleavePairs xs ys → x ∈ xs ∨ x ∈ ys
  | [], ys, x, h => Or.inr (by simpa [interleavePairs] using h)
  | a :: xs, [], x, h => Or.inl (by simpa [interleavePairs] using h)
  | a :: xs, b :: ys, x, h => by
    simp only [interleavePairs, List.mem_cons] at h
    rcases h with rfl | rfl | hrest
    · exact Or.inl List.mem_cons_self
    · exact Or.inr List.mem_cons_self
    · rcases interleavePairs_mem_cases xs ys hrest with hx | hy
      · exact Or.inl (List.mem_cons_of_mem _ hx)
      · exact Or.inr (List.mem_cons_of_mem _ hy)

private theorem mem_substGRegionAbsFanout?_absId_top (tps : List TyParamDecl) (θ : TySubst)
    (m : List FanoutMeta) (B : GRegionAbs) {C : LLBCSharp.RegionAbs}
    (hC : C ∈ substGRegionAbsFanout? false (fun _ => 0) tps θ m B) :
    ∃ idx < B.fanoutCount tps θ, C.absId = fanoutAbsId B.absId idx := by
  dsimp only [substGRegionAbsFanout?] at hC
  split at hC
  · cases hC
  · split at hC
    · rw [List.mem_map] at hC
      rcases hC with ⟨q, hq, rfl⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hq
      have hcnt : B.fanoutCount tps θ = (B.fanoutRegions tps θ).length := by
        simp [GRegionAbs.fanoutCount, *]
      have hzip := List.getElem_zipIdx (l := B.fanoutRegions tps θ) (i := idx) (j := 0) (by simpa using hidx)
      rw [hget] at hzip
      have hq2 : q.2 = idx := by simpa using congrArg Prod.snd hzip
      exact ⟨idx, by simpa [hcnt] using hidx, by simp [substGRegionAbsOne, hq2]⟩
    · simp only [List.mem_singleton] at hC; subst hC
      exact ⟨0, by simp [GRegionAbs.fanoutCount, *], rfl⟩

private theorem mem_substGAbsListFanoutAux_expand (tps : List TyParamDecl) (θ : TySubst)
    (g_ids : List LLBCSharp.AbsId) (m : List FanoutMeta) :
    ∀ (As : List GRegionAbs),
      (∀ B ∈ As, B.absId ∈ g_ids) →
      ∀ C ∈ substGAbsListFanoutAux false (fun _ => 0) tps θ m As,
        C.absId ∈ expandFanoutAbsIds tps θ g_ids
  | [], _, _, h => by cases h
  | [A], hsub, C, hC => by
    obtain ⟨idx, hidx, hid⟩ := mem_substGRegionAbsFanout?_absId_top tps θ m A hC
    rw [hid, fanoutAbsId_mem_expand_iff tps θ g_ids A.absId
      (Nat.lt_of_lt_of_le hidx (fanoutCount_le_maxFanoutCount tps θ A))]
    exact hsub A List.mem_cons_self
  | A₁ :: A₂ :: rest, hsub, C, hC => by
    dsimp only [substGAbsListFanoutAux] at hC
    split at hC
    · rw [List.mem_append] at hC
      rcases hC with hi | hr
      · rcases interleavePairs_mem_cases _ _ hi with h1 | h2
        · obtain ⟨idx, hidx, hid⟩ := mem_substGRegionAbsFanout?_absId_top tps θ m A₁ h1
          rw [hid, fanoutAbsId_mem_expand_iff tps θ g_ids A₁.absId
            (Nat.lt_of_lt_of_le hidx (fanoutCount_le_maxFanoutCount tps θ A₁))]
          exact hsub A₁ List.mem_cons_self
        · obtain ⟨idx, hidx, hid⟩ := mem_substGRegionAbsFanout?_absId_top tps θ m A₂ h2
          rw [hid, fanoutAbsId_mem_expand_iff tps θ g_ids A₂.absId
            (Nat.lt_of_lt_of_le hidx (fanoutCount_le_maxFanoutCount tps θ A₂))]
          exact hsub A₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact mem_substGAbsListFanoutAux_expand tps θ g_ids m rest
          (fun _B hB => hsub _B (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB))) C hr
    · rw [List.mem_append] at hC
      rcases hC with h1 | hr
      · obtain ⟨idx, hidx, hid⟩ := mem_substGRegionAbsFanout?_absId_top tps θ m A₁ h1
        rw [hid, fanoutAbsId_mem_expand_iff tps θ g_ids A₁.absId
          (Nat.lt_of_lt_of_le hidx (fanoutCount_le_maxFanoutCount tps θ A₁))]
        exact hsub A₁ List.mem_cons_self
      · exact mem_substGAbsListFanoutAux_expand tps θ g_ids m (A₂ :: rest)
          (fun _B hB => hsub _B (List.mem_cons_of_mem _ hB)) C hr

private theorem substGStateFanout_absIds_subset_expand (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) :
    ∀ C ∈ (substGStateFanout tps θ Ω).abs,
      C.absId ∈ expandFanoutAbsIds tps θ (Ω.abs.map GRegionAbs.absId) :=
  fun C hC => mem_substGAbsListFanoutAux_expand tps θ _ _ Ω.abs (fun _B hB => List.mem_map_of_mem hB) C hC

private theorem projOutputDag_taint_iff_fan {Ω₀ Ω₁ : LLBCSharp.State}
    (hsym : ∀ σ, Ω₀.FreshSym σ ↔ Ω₁.FreshSym σ)
    (hloan : ∀ ℓ, Ω₀.FreshLoan ℓ ↔ Ω₁.FreshLoan ℓ) :
    ∀ {τ : LLBCSharp.Ty} {v : LLBCSharp.Val} {A : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
      {P : LLBC.RegionVar → List LLBCSharp.AbsProj},
      LLBCSharp.ProjOutputDag Ω₀ τ v A P ↔ LLBCSharp.ProjOutputDag Ω₁ τ v A P := by
  have hfwd : ∀ (S₀ S₁ : LLBCSharp.State),
      (∀ σ, S₀.FreshSym σ → S₁.FreshSym σ) →
      (∀ ℓ, S₀.FreshLoan ℓ → S₁.FreshLoan ℓ) →
      ∀ {τ : LLBCSharp.Ty} {v : LLBCSharp.Val} {A : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
        {P : LLBC.RegionVar → List LLBCSharp.AbsProj},
        LLBCSharp.ProjOutputDag S₀ τ v A P → LLBCSharp.ProjOutputDag S₁ τ v A P := by
    intro S₀ S₁ hs hl τ v A P h
    induction h with
    | symbolic hnb hf => exact .symbolic hnb (hs _ hf)
    | pair _ _ hd ih₀ ih₁ => exact .pair ih₀ ih₁ hd
    | shared hfl hf hs_l hnr hnt => exact .shared hfl (hs _ hf) (hl _ hs_l) hnr hnt
    | sharedUnfold hbor hunf hfl _ hdisj ih => exact .sharedUnfold hbor hunf (hl _ hfl) ih hdisj
    | «mut» hnb hf hfl => exact .mut hnb (hs _ hf) (hl _ hfl)
    | refMutNested hbor hshape hns hfl hf hnr => exact .refMutNested hbor hshape hns (hl _ hfl) (hs _ hf) hnr
    | symProj hbor hfl hf hh hnr => exact .symProj hbor hfl (hs _ hf) hh hnr
  intro τ v A P
  exact ⟨hfwd Ω₀ Ω₁ (fun σ => (hsym σ).mp) (fun ℓ => (hloan ℓ).mp),
    hfwd Ω₁ Ω₀ (fun σ => (hsym σ).mpr) (fun ℓ => (hloan ℓ).mpr)⟩

private theorem finalSymDag_swap_mid_taint_fan (ids : List LLBCSharp.AbsId) (b : Bool)
    {fd : LLBCSharp.FunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {Ω₀ Ω' Ω₁ : LLBCSharp.State}
    (hfin : LLBCSharp.FinalSymDag fd absIds A_ext Ω₀ (taintAllNoPureShr b Ω') Ω₁) :
    LLBCSharp.FinalSymDag fd absIds A_ext Ω₀ (taintAbsIds ids b Ω') Ω₁ := by
  cases hfin with
  | @mk _ _ v_out A_out_ret_main A_out_ret_pipe _ _ _ _
      hdag hself hlenPipe hnodupAll hpipe₀ hret₀ hret' hlinksValid hlinkTys houter_links hlinksOrder
      houtlLinksValid houtlLinkTys houtlLinksOther houtlLinksOrder houtlOutLinksOrder houtlInLinksOrder
      hnoMutRem hA_sig hstaticDisj hnoStaticReg hretShape =>
    have hre_t := taintAbsIds_eq_taintAllNoPureShr_of_subset b (ids := Ω'.abs.map LLBCSharp.RegionAbs.absId)
      (fun _ hA => List.mem_map_of_mem hA)
    have hret'_0 : LLBCSharp.ProjOutputDag Ω' fd.retTy v_out A_out_ret_main A_out_ret_pipe :=
      (projOutputDag_taint_iff_fan
        (fun σ => (taintAbsIds_freshSym _ b Ω' σ))
        (fun ℓ => (taintAbsIds_freshLoan _ b Ω' ℓ))).mp (hre_t ▸ hret')
    have hret'_1 : LLBCSharp.ProjOutputDag (taintAbsIds ids b Ω') fd.retTy v_out A_out_ret_main A_out_ret_pipe :=
      (projOutputDag_taint_iff_fan
        (fun σ => (taintAbsIds_freshSym ids b Ω' σ).symm)
        (fun ℓ => (taintAbsIds_freshLoan ids b Ω' ℓ).symm)).mp hret'_0
    exact LLBCSharp.FinalSymDag.mk hdag hself hlenPipe hnodupAll hpipe₀ hret₀ hret'_1
      hlinksValid hlinkTys houter_links hlinksOrder houtlLinksValid houtlLinkTys
      houtlLinksOther houtlLinksOrder houtlOutLinksOrder houtlInLinksOrder hnoMutRem hA_sig
      hstaticDisj hnoStaticReg hretShape

private theorem finalSymDag_absIds_subset_init_fan {fd : LLBCSharp.FunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext₀ A_ext₁ : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {paramVals : List LLBCSharp.Val} {Ω₀ Ω' Ω₁ : LLBCSharp.State}
    (hinit : LLBCSharp.InitSymDag fd absIds A_ext₀ paramVals Ω₀)
    (hfin : LLBCSharp.FinalSymDag fd absIds A_ext₁ Ω₀ Ω' Ω₁) :
    ∀ A ∈ Ω₁.abs, A.isStatic = false → A.absId ∈ Ω₀.abs.map LLBCSharp.RegionAbs.absId := by
  cases hinit with
  | @mk pipeIds₀ A_out₀ P_ext₀ P_out₀ _ A_in₀ sid₀ _ _ _ _ _ _ _ _ _ hA_in _ hndReg _ _ _ _ =>
  cases hfin with
  | @mk pipeIds₁ _ _ _ _ _ _ _ _ _ _ hlenPipe₁ _ hpipe₀ _ _ _ _ _ _ _ _ _ _ _ _ _ hA_sig _ _ _ =>
  intro A hA hnotSt
  rw [LLBCSharp.FunDecl.finalSymState_abs, hA_sig, List.mem_append] at hA
  rcases hA with hA | hA_st
  · rcases LLBCSharp.buildDagAbsList_mem_cases hA with ⟨ρ, _, hρ_ni, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · have hndNi : fd.nestedInnerRegionsDag.Nodup := hndReg.filter _
      obtain ⟨id_p, _, hlk⟩ := LLBCSharp.lookupDagAbsId?_mem hlenPipe₁ hndNi hρ_ni
      obtain ⟨i, hi, hρ_eq, hid_eq⟩ := (LLBCSharp.lookupDagAbsId?_some_iff hlenPipe₁ hndNi).mp hlk
      have hzip : (id_p, ρ) ∈ pipeIds₁.zip fd.nestedInnerRegionsDag :=
        List.mem_iff_getElem.mpr ⟨i, by simp [hlenPipe₁, hi], by simp [List.getElem_zip, hid_eq, hρ_eq]⟩
      obtain ⟨B, hB_mem, hB_id, _⟩ := hpipe₀ (id_p, ρ) hzip
      refine List.mem_map.mpr ⟨B, hB_mem, ?_⟩
      dsimp only
      rw [hlk, Option.getD_some, hB_id]
    · have hm := LLBCSharp.buildDagAbsList_mem_main (pipeVals := fun _ => [])
        (pipeProjs := fun ρ => P_ext₀ ρ ++ P_out₀ ρ)
        (mainVals := fun ρ => (A_ext₀ ρ).1 ++ (A_out₀ ρ).1)
        (mainProjs := fun ρ => (A_ext₀ ρ).2 ++ (A_out₀ ρ).2)
        (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := fun _ _ => [])
        (outerOf := fd.outerRegionsOfInnerDag) (outlives := fd.outlives)
        (nestedInner := fd.nestedInnerRegionsDag) (absIds := absIds) (pipeIds := pipeIds₀)
        (noPureShr := (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) hρ
      have hm' : _ ∈ A_in₀ := hA_in ▸ List.mem_append_left (LLBCSharp.mkStaticOutAbs sid₀ (A_out₀ LLBCSharp.staticRegion).1) hm
      rw [← LLBCSharp.FunDecl.initSymState_abs fd paramVals A_in₀] at hm'
      exact List.mem_map.mpr ⟨_, hm', rfl⟩
  · obtain ⟨_, hA_eq⟩ := LLBCSharp.mem_mkStaticOutAbs hA_st
    have hst : A.isStatic = true := (LLBCSharp.RegionAbs.isStatic_iff A).mpr (by rw [hA_eq])
    rw [hst] at hnotSt; cases hnotSt

mutual
private def taintResolvePlaceGen_fan (ids : List LLBCSharp.AbsId) (b : Bool) :
    {Ω : GState} → {k : LLBCSharp.Cap} → {p : GPlace} → {h : GHole} →
      ResolvePlaceGen Ω k p h → ResolvePlaceGen (taintGStateAbsIds ids b Ω) k p h
  | _, _, _, _, .base hdom => .base (by simpa [GState.inDom, GState.lookupVar?, taintGStateAbsIds_lookupIdent?] using hdom)
  | _, _, _, _, .projPairFst hp hl =>
    .projPairFst (taintResolvePlaceInGen_fan ids b hp) (by simpa [taintGStateAbsIds_lookupHole?] using hl)
  | _, _, _, _, .projPairSnd hp hl hp0 hnt hfst =>
    .projPairSnd (taintResolvePlaceInGen_fan ids b hp)
      (by simpa [taintGStateAbsIds_lookupHole?] using hl) hp0 hnt hfst
  | _, _, _, _, .projSumLeft hp hl =>
    .projSumLeft (taintResolvePlaceInGen_fan ids b hp) (by simpa [taintGStateAbsIds_lookupHole?] using hl)
  | _, _, _, _, .projSumRight hp hl =>
    .projSumRight (taintResolvePlaceInGen_fan ids b hp) (by simpa [taintGStateAbsIds_lookupHole?] using hl)
  | _, _, _, _, .derefMutBorrow hk hp hl =>
    .derefMutBorrow hk (taintResolvePlaceInGen_fan ids b hp)
      (by simpa [taintGStateAbsIds_lookupHole?] using hl)
  | _, _, _, _, .derefSharedBorrow hp hl hln =>
    .derefSharedBorrow (taintResolvePlaceInGen_fan ids b hp)
      (by simpa [taintGStateAbsIds_lookupHole?] using hl)
      (by simpa [taintGStateAbsIds_lookupHole?] using hln)

private def taintResolvePlaceInGen_fan (ids : List LLBCSharp.AbsId) (b : Bool) :
    {Ω : GState} → {k : LLBCSharp.Cap} → {p : GPlace} → {h : GHole} →
      ResolvePlaceInGen Ω k p h → ResolvePlaceInGen (taintGStateAbsIds ids b Ω) k p h
  | _, _, _, _, .sub hp => .sub (taintResolvePlaceGen_fan ids b hp)
  | _, _, _, _, .sharedLoan hp hl =>
    .sharedLoan (taintResolvePlaceInGen_fan ids b hp) (by simpa [taintGStateAbsIds_lookupHole?] using hl)
end

private def taintReadPlaceGen_fan (ids : List LLBCSharp.AbsId) (b : Bool)
    {Ω : GState} {k : LLBCSharp.Cap} {p : GPlace} {v : GVal} :
    ReadPlaceGen Ω k p v → ReadPlaceGen (taintGStateAbsIds ids b Ω) k p v
  | .mk hnt hres hl hsz =>
    .mk hnt (taintResolvePlaceGen_fan ids b hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hsz

private def taintUpdatePlaceGen_fan (ids : List LLBCSharp.AbsId) (b : Bool)
    {Ω : GState} {p : GPlace} {w v_p : GVal} {Ω' : GState} :
    UpdatePlaceGen Ω p w v_p Ω' → UpdatePlaceGen (taintGStateAbsIds ids b Ω) p w v_p (taintGStateAbsIds ids b Ω')
  | .mk hnt hres hl hov hupd hszp hszw htyp htyw =>
    .mk hnt (taintResolvePlaceGen_fan ids b hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hov
      (by simp [taintGStateAbsIds_updateHole?, hupd]) hszp hszw htyp htyw

private def taintCopyValGen_fan (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl} {Ω : GState} :
    {v v' : GVal} → CopyValGen tps Ω v v' → CopyValGen tps (taintGStateAbsIds ids b Ω) v v'
  | _, _, .scalar l => .scalar l
  | _, _, .unit => .unit
  | _, _, .sharedBorrow ℓ τ => .sharedBorrow ℓ τ
  | _, _, .sharedLoan hc => .sharedLoan (taintCopyValGen_fan ids b hc)
  | _, _, .sumLeft hc => .sumLeft (taintCopyValGen_fan ids b hc)
  | _, _, .sumRight hc => .sumRight (taintCopyValGen_fan ids b hc)
  | _, _, .pair h0 h1 hd => .pair (taintCopyValGen_fan ids b h0) (taintCopyValGen_fan ids b h1) hd
  | _, _, .sym hfr hc => .sym (by simpa using hfr) hc

private def taintSharedLoanStepGen_fan (ids : List LLBCSharp.AbsId) (b : Bool) {Ω : GState} {v v' : GVal} {ℓ : LLBC.Loan} :
    SharedLoanStepGen Ω v v' ℓ → SharedLoanStepGen (taintGStateAbsIds ids b Ω) v v' ℓ
  | .reuse heq => .reuse heq
  | .fresh hnot hfr => .fresh hnot (by simpa using hfr)

private def taintEvalOpGen_fan (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl} :
    {Ω : GState} → {op : GOperand} → {v : GVal} → {Ω' : GState} →
      EvalOpGen tps Ω op v Ω' → EvalOpGen tps (taintGStateAbsIds ids b Ω) op v (taintGStateAbsIds ids b Ω')
  | _, _, _, _, .move hnt hres hl hv hupd hsz =>
    .move hnt (taintResolvePlaceGen_fan ids b hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hv
      (by simp [taintGStateAbsIds_updateHole?, hupd]) hsz
  | _, _, _, _, .copy hr hc => .copy (taintReadPlaceGen_fan ids b hr) (taintCopyValGen_fan ids b hc)
  | _, _, _, _, .const l => .const l
  | _, _, _, _, .unit => .unit
  | _, _, _, _, .sumLeft he => .sumLeft (taintEvalOpGen_fan ids b he)
  | _, _, _, _, .sumRight he => .sumRight (taintEvalOpGen_fan ids b he)
  | _, _, _, _, .pair h0 h1 hd =>
    .pair (taintEvalOpGen_fan ids b h0) (taintEvalOpGen_fan ids b h1) (fun σ hs hno => by
      apply hd σ hs
      intro id w hw; exact hno id w (by simpa using hw))

private def taintEvalRvalGen_fan (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl} :
    {Ω : GState} → {rv : GRval} → {v : GVal} → {Ω' : GState} →
      EvalRvalGen tps Ω rv v Ω' → EvalRvalGen tps (taintGStateAbsIds ids b Ω) rv v (taintGStateAbsIds ids b Ω')
  | _, _, _, _, .op he => .op (taintEvalOpGen_fan ids b he)
  | _, _, _, _, .mutBorrow hnt hres hl hv hfr hupd hsz hty =>
    .mutBorrow hnt (taintResolvePlaceGen_fan ids b hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hv
      (by simpa using hfr) (by simp [taintGStateAbsIds_updateHole?, hupd]) hsz hty
  | _, _, _, _, .sharedBorrow hnt hres hl hv hs hupd hunq =>
    .sharedBorrow hnt (taintResolvePlaceGen_fan ids b hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hv
      (taintSharedLoanStepGen_fan ids b hs) (by simp [taintGStateAbsIds_updateHole?, hupd])
      (by simpa [taintGStateAbsIds_uniqueAbsIn] using hunq)
  | _, _, _, _, .reservedBorrow hnt hres hl hv hs hupd =>
    .reservedBorrow hnt (taintResolvePlaceGen_fan ids b hres) (by simpa [taintGStateAbsIds_lookupHole?] using hl) hv
      (taintSharedLoanStepGen_fan ids b hs) (by simp [taintGStateAbsIds_updateHole?, hupd])
  | _, _, _, _, .unOpNeg he => .unOpNeg (taintEvalOpGen_fan ids b he)
  | _, _, _, _, .unOpNot he => .unOpNot (taintEvalOpGen_fan ids b he)
  | _, _, _, _, .binOpAdd h0 h1 => .binOpAdd (taintEvalOpGen_fan ids b h0) (taintEvalOpGen_fan ids b h1)
  | _, _, _, _, .binOpSub h0 h1 => .binOpSub (taintEvalOpGen_fan ids b h0) (taintEvalOpGen_fan ids b h1)
  | _, _, _, _, .binOpMul h0 h1 => .binOpMul (taintEvalOpGen_fan ids b h0) (taintEvalOpGen_fan ids b h1)
  | _, _, _, _, .binOpLe h0 h1 => .binOpLe (taintEvalOpGen_fan ids b h0) (taintEvalOpGen_fan ids b h1)
  | _, _, _, _, .binOpEq h0 h1 => .binOpEq (taintEvalOpGen_fan ids b h0) (taintEvalOpGen_fan ids b h1)

private theorem taintEvalOpGen_moveTyEq_fan (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl} :
    {Ω Ω' : GState} → {op : GOperand} → {v : GVal} → (he : EvalOpGen tps Ω op v Ω') →
      he.MoveTyEqFanout → (taintEvalOpGen_fan ids b he).MoveTyEqFanout
  | _, _, _, _, .move .., h => h
  | _, _, _, _, .copy .., _ => trivial
  | _, _, _, _, .const _, _ => trivial
  | _, _, _, _, .unit, _ => trivial
  | _, _, _, _, .sumLeft he, h => taintEvalOpGen_moveTyEq_fan ids b he h
  | _, _, _, _, .sumRight he, h => taintEvalOpGen_moveTyEq_fan ids b he h
  | _, _, _, _, .pair h0 h1 _, h => ⟨taintEvalOpGen_moveTyEq_fan ids b h0 h.1, taintEvalOpGen_moveTyEq_fan ids b h1 h.2⟩

private theorem taintEvalRvalGen_moveTyEq_fan (ids : List LLBCSharp.AbsId) (b : Bool) {tps : List TyParamDecl} :
    {Ω Ω' : GState} → {rv : GRval} → {v : GVal} → (he : EvalRvalGen tps Ω rv v Ω') →
      he.MoveTyEqFanout → (taintEvalRvalGen_fan ids b he).MoveTyEqFanout
  | _, _, _, _, .op he, h => taintEvalOpGen_moveTyEq_fan ids b he h
  | _, _, _, _, .mutBorrow .., _ => trivial
  | _, _, _, _, .sharedBorrow .., _ => trivial
  | _, _, _, _, .reservedBorrow .., _ => trivial
  | _, _, _, _, .unOpNeg he, h => taintEvalOpGen_moveTyEq_fan ids b he h
  | _, _, _, _, .unOpNot he, h => taintEvalOpGen_moveTyEq_fan ids b he h
  | _, _, _, _, .binOpAdd h0 h1, h => ⟨taintEvalOpGen_moveTyEq_fan ids b h0 h.1, taintEvalOpGen_moveTyEq_fan ids b h1 h.2⟩
  | _, _, _, _, .binOpSub h0 h1, h => ⟨taintEvalOpGen_moveTyEq_fan ids b h0 h.1, taintEvalOpGen_moveTyEq_fan ids b h1 h.2⟩
  | _, _, _, _, .binOpMul h0 h1, h => ⟨taintEvalOpGen_moveTyEq_fan ids b h0 h.1, taintEvalOpGen_moveTyEq_fan ids b h1 h.2⟩
  | _, _, _, _, .binOpLe h0 h1, h => ⟨taintEvalOpGen_moveTyEq_fan ids b h0 h.1, taintEvalOpGen_moveTyEq_fan ids b h1 h.2⟩
  | _, _, _, _, .binOpEq h0 h1, h => ⟨taintEvalOpGen_moveTyEq_fan ids b h0 h.1, taintEvalOpGen_moveTyEq_fan ids b h1 h.2⟩

private theorem taintGStateAbsIds_noSymBFanout (ids : List LLBCSharp.AbsId) (b : Bool) (σ : LLBCSharp.SymId) {Ω : GState} :
    (taintGStateAbsIds ids b Ω).noSymBFanout σ ↔ Ω.noSymBFanout σ := by
  simp [GState.noSymBFanout, taintGStateAbsIds_lookupIdent?, taintGStateAbsIds_abs]

private theorem taintGStateAbsIds_symSizeMatchesAtFanout (ids : List LLBCSharp.AbsId) (b : Bool) (θ : TySubst)
    (σ : LLBCSharp.SymId) (w : GVal) {Ω : GState} :
    (taintGStateAbsIds ids b Ω).symSizeMatchesAtFanout θ σ w ↔ Ω.symSizeMatchesAtFanout θ σ w := by
  simp [GState.symSizeMatchesAtFanout, taintGStateAbsIds_lookupIdent?, taintGStateAbsIds_abs]

private theorem taintGStateAbsIds_erasedAbsEmptyVals_fan (ids : List LLBCSharp.AbsId) (b : Bool)
    {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) :
    ErasedAbsEmptyVals tps θ (taintGStateAbsIds ids b Ω) := by
  cases b
  · exact her
  · intro A hA hAer
    simp only [taintGStateAbsIds_abs, List.mem_map] at hA
    rcases hA with ⟨A₀, hA₀, rfl⟩
    simp only [taintGRegionAbsOf_isErased] at hAer
    simpa using her A₀ hA₀ hAer

private theorem taintGStateAbsIds_pipePairsAdjacent_fan (ids : List LLBCSharp.AbsId) (b : Bool)
    {Ω : GState} (hadj : PipePairsAdjacent Ω.abs) :
    PipePairsAdjacent (taintGStateAbsIds ids b Ω).abs := by
  intro i j hij B₁ B₃ h1 h3
  simp only [taintGStateAbsIds_abs, List.getElem?_map, Option.map_eq_some_iff] at h1 h3
  rcases h1 with ⟨A₁, hA₁, rfl⟩
  rcases h3 with ⟨A₃, hA₃, rfl⟩
  simpa [isFanoutPipeMainPair] using hadj i j hij A₁ A₃ hA₁ hA₃

private theorem taintGStateAbsIds_fanoutStmtInv (ids : List LLBCSharp.AbsId) (b : Bool)
    {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} (hinv : FanoutStmtInv tps θ Ω) :
    FanoutStmtInv tps θ (taintGStateAbsIds ids b Ω) :=
  ⟨taintGStateAbsIds_erasedAbsEmptyVals_fan ids b hinv.1,
   taintGStateAbsIds_pipePairsAdjacent_fan ids b hinv.2.1,
   fun aid => (taintGStateAbsIds_uniqueAbsAt ids b Ω aid).mpr (hinv.2.2 aid)⟩

private theorem taintAbsIds_updateAbsListMulti_fan (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : LLBCSharp.State) (targets : List LLBCSharp.SplitPendingTarget) (v_gb : LLBCSharp.Val) (τ_in : LLBCSharp.Ty) :
    taintAbsIds ids b (LLBCSharp.updateAbsListMulti Ω targets v_gb τ_in) =
      LLBCSharp.updateAbsListMulti (taintAbsIds ids b Ω) targets v_gb τ_in := by
  cases b
  · rfl
  · simp only [taintAbsIds_true, LLBCSharp.updateAbsListMulti, List.map_map]
    congr 1
    refine List.map_congr_left fun A _ => ?_
    dsimp only [Function.comp_def]
    simp only [taintAbsOf_absId]
    cases hf : targets.find? (fun t => t.pipeId == A.absId) with
    | none => simp [taintAbsOf]
    | some t =>
      by_cases hid : A.absId ∈ ids
      · have hc : ids.contains A.absId = true := List.contains_iff_mem.mpr hid
        dsimp only [taintAbsOf, taintAbsNoPureShr]
        simp only [hc, Bool.true_and, ↓reduceIte, LLBCSharp.RegionAbs.mk.injEq, true_and]
        cases A.noPureShr <;> cases !LLBCSharp.noShrPipeSymB t.R_reg v_gb <;>
          cases !A.regions.contains LLBCSharp.staticRegion <;> rfl
      · simp [taintAbsOf, hid]

private theorem taintAbsIds_updateAbsListMultiKeepNoPureShr_fan (ids : List LLBCSharp.AbsId) (b : Bool)
    (Ω : LLBCSharp.State) (targets : List LLBCSharp.SplitPendingTarget) (v_gb : LLBCSharp.Val) (τ_in : LLBCSharp.Ty) :
    taintAbsIds ids b (updateAbsListMultiKeepNoPureShr Ω targets v_gb τ_in) =
      updateAbsListMultiKeepNoPureShr (taintAbsIds ids b Ω) targets v_gb τ_in := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, updateAbsListMultiKeepNoPureShr]
    congr 1
    simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun A _ => ?_
    simp only [taintAbsOf_absId]
    cases targets.find? (fun t => t.pipeId == A.absId) with
    | none => rfl
    | some t =>
      dsimp only [taintAbsOf, taintAbsNoPureShr]
      split <;> rfl

private theorem taintGStateAbsIds_updateGAbsListMulti_fan (ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (Ω : GState) (targets : List GSplitPendingTarget) (v_gb : GVal) (τ_in : GTy) :
    taintGStateAbsIds ids b (updateGAbsListMulti tps Ω targets v_gb τ_in) =
      updateGAbsListMulti tps (taintGStateAbsIds ids b Ω) targets v_gb τ_in :=
  taintGStateAbsIds_updateGAbsListMulti ids b tps Ω targets v_gb τ_in

private theorem expandGSplitTargets_taint_fan (ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (τ_in : GTy) (targets : List GSplitPendingTarget) :
    expandGSplitTargets tps θ (taintGStateAbsIds ids b Ω) τ_in targets =
      expandGSplitTargets tps θ Ω τ_in targets := by
  dsimp only [expandGSplitTargets]
  congr 1; funext t
  rw [taintGStateAbsIds_lookupAbs?]
  cases Ω.lookupAbs? t.pipeId with
  | none => rfl
  | some A_pipe => simp

private theorem splitPendingTaintOkFanout_taint_fan (g_ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω₂ : GState)
    (τ_in : GTy) (v_gb : GVal) (targets : List GSplitPendingTarget)
    (h : (b = true → ∀ t ∈ targets, t.pipeId ∈ g_ids ∧
            ∀ A_p ∈ Ω₂.abs, A_p.absId = t.pipeId → A_p.regions.contains LLBCSharp.staticRegion = false) ∧
         (b = false → ReorgGen.splitPendingTaintOkFanout false tps θ Ω₂ τ_in v_gb targets)) :
    ReorgGen.splitPendingTaintOkFanout false tps θ (taintGStateAbsIds g_ids b Ω₂) τ_in v_gb targets := by
  cases b
  · simpa [taintGStateAbsIds_false] using h.2 rfl
  · dsimp only [ReorgGen.splitPendingTaintOkFanout, taintFloorState]
    simp only [Bool.false_eq_true, ↓reduceIte, expandGSplitTargets_taint_fan]
    intro A hA tc hfind
    rw [substGStateFanout_taintGStateAbsIds_univ g_ids true tps θ hnc hnoImpStatic,
      taintAbsIds_abs, List.mem_map] at hA
    rcases hA with ⟨A₀, hA₀_mem, rfl⟩
    have hmem_c : tc ∈ expandGSplitTargets tps θ Ω₂ τ_in targets :=
      List.mem_of_find?_eq_some hfind
    have hid_eq : tc.pipeId = (taintAbsOf (expandFanoutAbsIds tps θ g_ids) true A₀).absId := by
      simpa [beq_iff_eq] using List.find?_some hfind
    dsimp only [expandGSplitTargets] at hmem_c
    rw [List.mem_flatMap] at hmem_c
    rcases hmem_c with ⟨t, ht, htc⟩
    cases hAp : Ω₂.lookupAbs? t.pipeId with
    | none => simp [hAp] at htc
    | some A_pipe =>
      simp only [hAp] at htc
      cases hAer : A_pipe.isErased tps θ with
      | true => simp [hAer] at htc
      | false =>
        simp only [hAer, Bool.false_eq_true, ↓reduceIte] at htc
        have ⟨ht_gid, ht_ns⟩ := h.1 rfl t ht
        have ⟨hmem_cids, ⟨idx_tc, htc_id⟩⟩ :
            tc.pipeId ∈ expandFanoutAbsIds tps θ g_ids ∧ ∃ idx, tc.pipeId = fanoutAbsId t.pipeId idx := by
          cases hAf : A_pipe.isFannedOut with
          | true =>
            simp only [hAf, ↓reduceIte, List.mem_filterMap] at htc
            rcases htc with ⟨⟨c, idx⟩, hzip, hif⟩
            split at hif <;> cases hif
            have hidx_lt : idx < (A_pipe.fanoutRegions tps θ).length := by
              simpa using (mem_zipIdx_reorg (A_pipe.fanoutRegions tps θ) 0 c idx hzip).2.1
            have hcnt_lt : idx < maxFanoutCount tps θ := by
              have hcnt : A_pipe.fanoutCount tps θ = (A_pipe.fanoutRegions tps θ).length := by
                simp [GRegionAbs.fanoutCount, hAer, hAf]
              exact Nat.lt_of_lt_of_le (hcnt ▸ hidx_lt) (fanoutCount_le_maxFanoutCount tps θ A_pipe)
            exact ⟨(fanoutAbsId_mem_expand_iff tps θ g_ids t.pipeId hcnt_lt).mpr ht_gid, ⟨idx, rfl⟩⟩
          | false =>
            simp only [hAf, Bool.false_eq_true, ↓reduceIte] at htc
            split at htc
            · cases htc
            · simp only [List.mem_singleton] at htc
              have hpipe_eq : tc.pipeId = fanoutAbsId t.pipeId 0 := by rw [htc]
              have hpos : 0 < maxFanoutCount tps θ := by dsimp only [maxFanoutCount]; omega
              exact ⟨hpipe_eq ▸ (fanoutAbsId_mem_expand_iff tps θ g_ids t.pipeId hpos).mpr ht_gid,
                ⟨0, hpipe_eq⟩⟩
        have hmem_A : A₀.absId ∈ expandFanoutAbsIds tps θ g_ids := by
          have h1 : (taintAbsOf (expandFanoutAbsIds tps θ g_ids) true A₀).absId = A₀.absId :=
            taintAbsOf_absId _ _ _
          rw [← h1, ← hid_eq]; exact hmem_cids
        have hA₀_ns : LLBCSharp.staticRegion ∉ A₀.regions := by
          dsimp only [substGStateFanout, substGStateFanoutWith] at hA₀_mem
          rw [mem_substGAbsListFanout_iff] at hA₀_mem
          obtain ⟨B, hB, hA₀_sub⟩ := hA₀_mem
          have hA₀_id : A₀.absId = fanoutAbsId t.pipeId idx_tc := by
            have h1 : (taintAbsOf (expandFanoutAbsIds tps θ g_ids) true A₀).absId = A₀.absId :=
              taintAbsOf_absId _ _ _
            rw [← h1, ← hid_eq, htc_id]
          obtain ⟨idx_B, _, hB_id⟩ := mem_substGRegionAbsFanout?_absId_top tps θ _ B hA₀_sub
          have hBeq : B.absId = t.pipeId := (fanoutAbsId_inj (hB_id.symm.trans hA₀_id)).1
          have hB_ns : B.regions.contains LLBCSharp.staticRegion = false := ht_ns B hB hBeq
          have hfan_ns := fanoutRegions_containsStatic_false hnc hB_ns
          dsimp only [substGRegionAbsFanout?] at hA₀_sub
          split at hA₀_sub
          · cases hA₀_sub
          · split at hA₀_sub
            · obtain ⟨⟨c, idx'⟩, hzip', rfl⟩ := List.mem_map.mp hA₀_sub
              dsimp only [substGRegionAbsOne]
              rw [List.mem_singleton]
              intro hc_st
              have hc_in : c ∈ B.fanoutRegions tps θ :=
                List.mem_of_getElem? (by simpa using (mem_zipIdx_reorg _ 0 c idx' hzip').2.2)
              rw [← hc_st] at hc_in
              rw [List.contains_iff_mem.mpr hc_in] at hfan_ns; cases hfan_ns
            · simp only [List.mem_singleton] at hA₀_sub
              subst hA₀_sub
              dsimp only [substGRegionAbsOne]
              intro hc_in
              rw [List.contains_iff_mem.mpr hc_in] at hfan_ns; cases hfan_ns
        left
        simp [taintAbsOf_noPureShr, hmem_A, hA₀_ns]

private theorem splitPendingValidFanout_taint_fan (g_ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω₂ : GState)
    (h_loan : GHole) (ℓ : LLBC.Loan) (τ_in : GTy) (v_gb : GVal) (targets : List GSplitPendingTarget)
    (h : ReorgGen.splitPendingValidFanout false tps θ Ω₂ h_loan ℓ τ_in v_gb targets) :
    ReorgGen.splitPendingValidFanout false tps θ (taintGStateAbsIds g_ids b Ω₂) h_loan ℓ τ_in v_gb targets := by
  let c_ids := expandFanoutAbsIds tps θ g_ids
  rcases h with ⟨hne, hnd, hdisj, hty, hval, hsp, hup, hner, hpipes, hok, hnoOv, hnoNest, hbm⟩
  have hup' :
      taintFloorState false (substGStateFanout tps θ (updateGAbsListMulti tps (taintGStateAbsIds g_ids b Ω₂) targets v_gb τ_in)) =
        taintFloorState false (updateAbsListMultiKeepNoPureShr
          (substGStateFanout tps θ (taintGStateAbsIds g_ids b Ω₂))
          (expandGSplitTargets tps θ (taintGStateAbsIds g_ids b Ω₂) τ_in targets)
          (substGVal θ v_gb) (substGTySym θ τ_in)) := by
    rw [expandGSplitTargets_taint_fan, ← taintGStateAbsIds_updateGAbsListMulti_fan,
      substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic]
    dsimp only [taintFloorState] at hup ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hup ⊢
    rw [hup, taintAbsIds_updateAbsListMultiKeepNoPureShr_fan]
  refine ⟨by rw [expandGSplitTargets_taint_fan]; exact hne,
    by rw [expandGSplitTargets_taint_fan]; exact hnd,
    by rw [expandGSplitTargets_taint_fan]; exact hdisj,
    hty, hval,
    by rw [expandGSplitTargets_taint_fan]; exact hsp,
    hup', ?_, ?_,
    by rw [expandGSplitTargets_taint_fan]; exact hok,
    ?_,
    by rw [expandGSplitTargets_taint_fan]; exact hnoNest,
    ?_⟩
  · intro t ht
    obtain ⟨Ap, hAp, hAp_ner⟩ := hner t ht
    exact ⟨taintGRegionAbsOf g_ids b Ap, by simp [taintGStateAbsIds_lookupAbs?, hAp], by simpa using hAp_ner⟩
  · rw [expandGSplitTargets_taint_fan,
      substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic]
    intro t ht
    obtain ⟨Ap, hAp, huniq, hprojs, hw⟩ := hpipes t ht
    exact ⟨taintAbsOf (expandFanoutAbsIds tps θ g_ids) b Ap, by simp [taintAbsIds_findAbs?, hAp],
      by simpa [taintAbsIds_uniqueAbsAt] using huniq,
      by simpa [taintAbsOf_projs] using hprojs,
      by simpa [taintAbsOf_waitsOn] using hw⟩
  · rw [expandGSplitTargets_taint_fan,
      substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic]
    intro B hB p hp
    rw [taintAbsIds_abs, List.mem_map] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    rw [taintAbsOf_absId, taintAbsOf_projs] at hp
    exact hnoOv B₀ hB₀ p hp
  · rw [substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic]
    intro ℓ_m hℓ B hB p hp
    rw [taintAbsIds_abs, List.mem_map] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    exact hbm ℓ_m hℓ B₀ hB₀ p (by simpa [taintAbsOf_projs] using hp)

private theorem postSplitPendingClearMidStateFanout_taint (g_ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω₂ : GState)
    (aid : LLBCSharp.AbsId) (pre suf : List GVal) (τ_in : GTy) (v_gb : GVal)
    (targets : List GSplitPendingTarget) :
    postSplitPendingClearMidStateFanout tps θ (taintGStateAbsIds g_ids b Ω₂) aid pre suf τ_in v_gb targets =
      taintAbsIds (expandFanoutAbsIds tps θ g_ids) b
        (postSplitPendingClearMidStateFanout tps θ Ω₂ aid pre suf τ_in v_gb targets) := by
  dsimp only [postSplitPendingClearMidStateFanout]
  split
  · rw [← taintGStateAbsIds_updateGAbsListMulti_fan,
      substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic]
  · rw [taintGStateAbsIds_updateAbsVals,
      substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic]

private theorem synthPostSplitPendingClearITreeFanout_taint {E : Effect} {R : Type}
    (g_ids : List LLBCSharp.AbsId) (b : Bool) (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (Ω Ω₂ : GState) (aid : LLBCSharp.AbsId) (idx : Nat) (h_borrow : GHole)
    (ℓ : LLBC.Loan) (τ_in : GTy) (targets : List GSplitPendingTarget) (k_r : LLBCSharp.ContITree E R) :
    synthPostSplitPendingClearITreeFanout tps θ (taintGStateAbsIds g_ids b Ω)
        (taintGStateAbsIds g_ids b Ω₂) aid idx h_borrow ℓ τ_in targets k_r =
      synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid idx h_borrow ℓ τ_in targets k_r := by
  dsimp only [synthPostSplitPendingClearITreeFanout]
  rw [substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic,
    expandGSplitTargets_taint_fan]
  split <;> simp

mutual
def SymEvalStmtGenTaintOk_fan {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (relHint : RelHint tps) (g_ids : List LLBCSharp.AbsId) (b : Bool) :
    {Ω : GState} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg _ he => SymEvalStmtGenTaintOk_fan relHint g_ids b he
  | _, _, _, .skip _ => True
  | _, _, _, .seq he₀ hc => SymEvalStmtGenTaintOk_fan relHint g_ids b he₀ ∧ SymEvalContGenTaintOk_fan relHint g_ids b hc
  | _, _, _, .ifTrue _ he => SymEvalStmtGenTaintOk_fan relHint g_ids b he
  | _, _, _, .ifFalse _ he => SymEvalStmtGenTaintOk_fan relHint g_ids b he
  | _, _, _, .ifSymbolic _ _ he₀ he₁ => SymEvalStmtGenTaintOk_fan relHint g_ids b he₀ ∧ SymEvalStmtGenTaintOk_fan relHint g_ids b he₁
  | _, _, _, .matchSumLeft _ _ he => SymEvalStmtGenTaintOk_fan relHint g_ids b he
  | _, _, _, .matchSumRight _ _ he => SymEvalStmtGenTaintOk_fan relHint g_ids b he
  | _, _, _, .output _ _ => True
  | _, _, _, .assign _ _ _ => True
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .callSymbolic .. => True
  | _, _, _, .callSymbolicWithPanic (hunw := hunw) .. => SymEvalStmtGenTaintOk_fan relHint g_ids b hunw
  | _, _, _, .postReorg he _ _ => SymEvalStmtGenTaintOk_fan relHint g_ids b he
  | _, _, _, .join (S₀ := S₀) (S := S) he hjoin hback =>
    SymEvalStmtGenTaintOk_fan relHint g_ids b he ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      StateRelGenTaintOk_fan g_ids b (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      StateRelGenTaintOk_fan g_ids b (pickRelBack relHint (hback q hq)).2.2.2)
  | _, _, _, .postSplitPendingAndClear he .. => SymEvalStmtGenTaintOk_fan relHint g_ids b he

def SymEvalContGenTaintOk_fan {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (relHint : RelHint tps) (g_ids : List LLBCSharp.AbsId) (b : Bool) :
    {S₀ : List (LLBCSharp.Outcome × GState)} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit he₁ hr => SymEvalStmtGenTaintOk_fan relHint g_ids b he₁ ∧ SymEvalContGenTaintOk_fan relHint g_ids b hr
  | _, _, _, .consOther _ hr => SymEvalContGenTaintOk_fan relHint g_ids b hr
end

private theorem map_taint_substGStateFanout_eq (g_ids : List LLBCSharp.AbsId) (b : Bool)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (S : List (LLBCSharp.Outcome × GState)) :
    (S.map fun p => (p.1, substGStateFanout tps θ (taintGStateAbsIds g_ids b p.2))) =
      S.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ p.2)) := by
  simp only [List.map_inj_left]; intro p _
  simp [substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic]

private theorem stateRelGenTaintOk_fan_of_false {tps : List TyParamDecl} (g_ids : List LLBCSharp.AbsId) :
    ∀ {Ω₀ Ω₁ : GState} (d : StateRelGen tps Ω₀ Ω₁), StateRelGenTaintOk_fan g_ids false d
  | _, _, .refl _ | _, _, .toSymbolic .. | _, _, .moveValue ..
  | _, _, .substSymBAt .. | _, _, .substLoan .. | _, _, .reborrowMutBorrow ..
  | _, _, .absPerm .. | _, _, .absPermProjs .. | _, _, .absClearValue ..
  | _, _, .absTaintNoPureShr ..
  | _, _, .dropStaticMut .. | _, _, .dropStaticLoanMut .. | _, _, .dropStaticShr ..
  | _, _, .dropStaticLoanShr .. | _, _, .clearStaticAbs .. => trivial
  | _, _, .trans h₀₁ h₁₂ => ⟨stateRelGenTaintOk_fan_of_false g_ids h₀₁, stateRelGenTaintOk_fan_of_false g_ids h₁₂⟩
  | _, _, .toAbs .. => fun hf => by cases hf
  | _, _, .toAbsSymB .. => fun hf => by cases hf
  | _, _, .introEmptyAbs .. => fun hf => by cases hf
  | _, _, .mergeAbs .. => fun hf => by cases hf
  | _, _, .mergeAbsWaits .. => fun hf => by cases hf
  | _, _, .mergeParentChildWaits .. => fun hf => by cases hf

mutual
theorem symEvalStmtGenTaintOk_fan_of_false {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (relHint : RelHint tps) (g_ids : List LLBCSharp.AbsId) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S), SymEvalStmtGenTaintOk_fan relHint g_ids false d
  | _, _, _, .reorg _ he => symEvalStmtGenTaintOk_fan_of_false relHint g_ids he
  | _, _, _, .skip _ => trivial
  | _, _, _, .seq he₀ hc => ⟨symEvalStmtGenTaintOk_fan_of_false relHint g_ids he₀, symEvalContGenTaintOk_fan_of_false relHint g_ids hc⟩
  | _, _, _, .ifTrue _ he => symEvalStmtGenTaintOk_fan_of_false relHint g_ids he
  | _, _, _, .ifFalse _ he => symEvalStmtGenTaintOk_fan_of_false relHint g_ids he
  | _, _, _, .ifSymbolic _ _ he₀ he₁ => ⟨symEvalStmtGenTaintOk_fan_of_false relHint g_ids he₀, symEvalStmtGenTaintOk_fan_of_false relHint g_ids he₁⟩
  | _, _, _, .matchSumLeft _ _ he => symEvalStmtGenTaintOk_fan_of_false relHint g_ids he
  | _, _, _, .matchSumRight _ _ he => symEvalStmtGenTaintOk_fan_of_false relHint g_ids he
  | _, _, _, .output _ _ => trivial | _, _, _, .assign _ _ _ => trivial
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => trivial
  | _, _, _, .callSymbolic .. => trivial
  | _, _, _, .callSymbolicWithPanic (hunw := hunw) .. => symEvalStmtGenTaintOk_fan_of_false relHint g_ids hunw
  | _, _, _, .postReorg he _ _ => symEvalStmtGenTaintOk_fan_of_false relHint g_ids he
  | _, _, _, .join he hjoin hback =>
    ⟨symEvalStmtGenTaintOk_fan_of_false relHint g_ids he,
     fun _i hi => stateRelGenTaintOk_fan_of_false g_ids (pickRelBranch relHint (hjoin _ (List.getElem_mem hi))).2.2,
     fun q hq => stateRelGenTaintOk_fan_of_false g_ids (pickRelBack relHint (hback q hq)).2.2.2⟩
  | _, _, _, .postSplitPendingAndClear he .. => symEvalStmtGenTaintOk_fan_of_false relHint g_ids he

theorem symEvalContGenTaintOk_fan_of_false {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (relHint : RelHint tps) (g_ids : List LLBCSharp.AbsId) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S), SymEvalContGenTaintOk_fan relHint g_ids false c
  | _, _, _, .nil _ => trivial
  | _, _, _, .consUnit he₁ hr => ⟨symEvalStmtGenTaintOk_fan_of_false relHint g_ids he₁, symEvalContGenTaintOk_fan_of_false relHint g_ids hr⟩
  | _, _, _, .consOther _ hr => symEvalContGenTaintOk_fan_of_false relHint g_ids hr
end

private theorem symEvalStmtGen_postSplit_fanout_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (g_ids : List LLBCSharp.AbsId) (b : Bool)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {gprog : GProg} {gexterns : List GFunSig}
    {Ω₀ Ω Ω₁ Ω₂ : GState} {s : GStmt} {r : LLBCSharp.Outcome}
    {aid : LLBCSharp.AbsId} {A : GRegionAbs} {pre suf : List GVal} {h_borrow : GHole}
    {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal} {targets : List GSplitPendingTarget}
    (heval : SymEvalStmtGen tps gprog gexterns Ω₀ s [(r, Ω)])
    (htargets_ne : targets ≠ []) (htargets_nd : (targets.map GSplitPendingTarget.pipeId).Nodup)
    (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hpipe_ne : ∀ t ∈ targets, t.pipeId ≠ aid)
    (hA : Ω.lookupAbs? aid = some A) (hA_vals : A.vals = pre ++ [.loanMut ℓ τ_in] ++ suf)
    (huniqA : Ω.UniqueAbsAt aid)
    (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false)
    (hbor : Ω.lookupHole? h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = false) (hnotInAbs : h_borrow.insideAbs = false)
    (hborTy : τ_in.hasBorrowsOf tps = true)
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
    (hinv₀ : FanoutStmtInv tps θ Ω₀)
    (hvalid₁ : symEvalStmtGen_validFanout reorgHint relHint θ heval)
    (hvalid₂ : (substGTySym θ τ_in).hasBorrows = true →
      ReorgGen.splitPendingValidFanout false tps θ Ω₂ (.inAbs aid pre.length .hole) ℓ τ_in v_gb targets)
    (hsplit_taint : (substGTySym θ τ_in).hasBorrows = true →
      (b = true → ∀ t ∈ targets, t.pipeId ∈ g_ids ∧
        ∀ A_p ∈ Ω₂.abs, A_p.absId = t.pipeId → A_p.regions.contains LLBCSharp.staticRegion = false) ∧
      (b = false → ReorgGen.splitPendingTaintOkFanout false tps θ Ω₂ τ_in v_gb targets))
    (k_r : LLBCSharp.ContITree E R)
    (heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ Ω₀))
      (substGStmtSym θ s)
      [(r, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ Ω))]
      [synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r]
      (synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval
        [synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r])) :
    LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ Ω₀))
      (substGStmtSym θ s)
      [(r, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b
        (substGStateFanout tps θ ((updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf))))]
      [k_r]
      (synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval
        [synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r]) := by
  have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
    fun _ htp => hval.not_containsStatic htp
  have hinv_mid := symEvalStmtGen_inv_fanout θ heval hinv₀
    (symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hvalid₁) _ List.mem_cons_self
  have hinv_t := taintGStateAbsIds_fanoutStmtInv g_ids b hinv_mid
  have hpsp := postSplitPendingAndClear_substFanout_itree hnc himp_uniq hinv_t.1 hinv_t.2.2
    htargets_ne htargets_nd htargets_disj hpipe_ne
    (A := taintGRegionAbsOf g_ids b A)
    (by simp [taintGStateAbsIds_lookupAbs?, hA])
    (by dsimp only [taintGRegionAbsOf]; split <;> exact hA_vals)
    (by simpa [taintGStateAbsIds_uniqueAbsAt] using huniqA)
    (by simpa using hnotStatic)
    (by simp [taintGStateAbsIds_lookupHole?, hbor]) hnotInBor hnotInAbs hborTy hsize hty_gb hsplit_ign
    (Ω₁ := taintGStateAbsIds g_ids b Ω₁) (by simp only [taintGStateAbsIds_updateHole?, hupd₁, Option.map_some])
    (Ω₂ := taintGStateAbsIds g_ids b Ω₂) (by simp only [taintGStateAbsIds_updateHole?, hupd₂, Option.map_some])
    (fun t ht => by
      obtain ⟨Ap, hl, hu, hp, hw⟩ := hpipes t ht
      exact ⟨taintGRegionAbsOf g_ids b Ap, by simp [taintGStateAbsIds_lookupAbs?, hl],
        by simpa [taintGStateAbsIds_uniqueAbsAt] using hu,
        by simpa [taintGRegionAbsOf_projs] using hp,
        by simpa [taintGRegionAbsOf_waitsOn] using hw⟩)
    (fun B hB p hp' => by
      simp only [taintGStateAbsIds_abs, List.mem_map] at hB
      rcases hB with ⟨B₀, hB₀, rfl⟩
      rw [taintGRegionAbsOf_absId, taintGRegionAbsOf_projs] at hp'
      exact hother_pend B₀ hB₀ p hp')
    (by
      rcases hfree_end with hx | ⟨hsb, hf⟩
      · exact Or.inl hx
      · refine Or.inr ⟨hsb, fun t ht => ?_⟩
        obtain ⟨Ap, hl, hi, hr⟩ := hf t ht
        exact ⟨taintGRegionAbsOf g_ids b Ap, by simp [taintGStateAbsIds_lookupAbs?, hl],
          by simpa [taintGRegionAbsOf_isImplicit] using hi,
          by simpa [taintGRegionAbsOf_regions] using hr⟩)
    (fun hb => splitPendingValidFanout_taint_fan g_ids b tps θ hnc hnoImpStatic Ω₂ _ ℓ τ_in v_gb targets (hvalid₂ hb))
    (fun hb => splitPendingTaintOkFanout_taint_fan g_ids b tps θ hnc hnoImpStatic Ω₂ τ_in v_gb targets (hsplit_taint hb)) k_r
  dsimp only at hpsp
  rw [postSplitPendingClearMidStateFanout_taint g_ids b tps θ hnc hnoImpStatic,
    synthPostSplitPendingClearITreeFanout_taint g_ids b tps θ hnc hnoImpStatic,
    ← taintGStateAbsIds_updateGAbsListMulti_fan, taintGStateAbsIds_updateAbsVals,
    substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic,
    substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic] at hpsp
  have heval_mid : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ Ω₀))
      (substGStmtSym θ s)
      [(r, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b
        (postSplitPendingClearMidStateFanout tps θ Ω₂ aid pre suf τ_in v_gb targets))]
      [k_r]
      (synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval
        [synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r]) := by
    refine LLBCSharp.SymEvalStmtITree.postReorg heval_c rfl rfl ?_ ?_
    · intro i hi; have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi); subst hi0
      exact ⟨0, Nat.zero_lt_one, rfl, hpsp.1⟩
    · intro r' Ω' hm; rw [List.mem_singleton] at hm; injection hm with hr' hΩ'; subst hr' hΩ'
      exact ⟨taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ Ω),
        k_r, _, List.mem_singleton.mpr rfl, hpsp.1⟩
  refine LLBCSharp.SymEvalStmtITree.join heval_mid rfl rfl ?_ ?_
  · intro i hi; have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi); subst hi0
    exact ⟨0, Nat.zero_lt_one, rfl, hpsp.2⟩
  · intro r' Ω' hm; rw [List.mem_singleton] at hm; injection hm with hr' hΩ'; subst hr' hΩ'
    exact ⟨taintAbsIds (expandFanoutAbsIds tps θ g_ids) b
      (postSplitPendingClearMidStateFanout tps θ Ω₂ aid pre suf τ_in v_gb targets),
      k_r, k_r, List.mem_singleton.mpr rfl, hpsp.2⟩

private theorem symEvalStmtGen_postReorg_fanout_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (g_ids : List LLBCSharp.AbsId) (b : Bool)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {gprog : GProg} {gexterns : List GFunSig}
    {Ω : GState} {s : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
    (heval : SymEvalStmtGen tps gprog gexterns Ω s S₀)
    (hreorg : ∀ p ∈ S₀, ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2))
    (hback : ∀ q ∈ S, ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2))
    (ks : List (LLBCSharp.ContITree E R)) (hlen : ks.length = S.length)
    (hinv : FanoutStmtInv tps θ Ω)
    (hval₁ : symEvalStmtGen_validFanout reorgHint relHint θ heval)
    (hval_reorg : ∀ (i : Nat) (hi : i < S₀.length),
      (pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))).2.2.validFanout false tps θ)
    (hval_back : ∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      (pickReorgBack reorgHint (hback q hq)).2.2.2.validFanout false tps θ)
    (K₀ : List (LLBCSharp.ContITree E R))
    (hK₀ : K₀ = (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub)))
    (heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ Ω))
      (substGStmtSym θ s)
      (S₀.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ p.2))) K₀
      (synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval K₀)) :
    LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ Ω))
      (substGStmtSym θ s)
      (S.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ p.2))) ks
      (synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval K₀) := by
  have hlen₀ : S₀.length = K₀.length := by simp [hK₀]
  have hinv_S₀ := symEvalStmtGen_inv_fanout θ heval hinv
    (symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hval₁)
  refine LLBCSharp.SymEvalStmtITree.postReorg heval_c (by simp [hlen₀]) (by simp [hlen]) ?_ ?_
  · intro i hi
    have hi₀ : i < S₀.length := by simpa using hi
    let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi₀) (List.getElem_mem hi₀))
    have hw_lt : w.1.1 < S.length := w.1.2
    have hinv_i := hinv_S₀ (S₀[i]'hi₀) (List.getElem_mem hi₀)
    have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
    have hget_K₀ : K₀[i]'(by omega) = lowerReorgGenContFanout tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
      subst hK₀; rw [List.getElem_map, List.getElem_finRange]
      exact congrArg (lowerReorgGenContFanout tps θ w.2.2) hget_ks
    have hre := taintAbsIds_reorgITreeM (expandFanoutAbsIds tps θ g_ids) b
      (reorgGen_substFanout_itree_comp hval false w.2.2 hinv_i.1 hinv_i.2.2 hinv_i.2.1
        (hval_reorg i hi₀) (ks[w.1.1]'(by omega)))
    refine ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, ?_⟩
    simpa [hget_K₀, taintFloorState] using hre
  · intro r Ω₁_c hr_mem
    simp only [List.mem_map] at hr_mem
    rcases hr_mem with ⟨⟨r', Ω₁⟩, hmem₁, hEq⟩; cases hEq
    let w := pickReorgBack reorgHint (hback (r', Ω₁) hmem₁)
    have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
    have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
    have hinv_p := hinv_S₀ w.1 w.2.1.down
    have hre := taintAbsIds_reorgITreeM (expandFanoutAbsIds tps θ g_ids) b
      (reorgGen_substFanout_itree_comp (E := E) (R := R) hval false w.2.2.2
        hinv_p.1 hinv_p.2.2 hinv_p.2.1 (hval_back (r', Ω₁) hmem₁) (fun _ => ITree.ub))
    exact ⟨taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ w.1.2), _, _,
      List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, by simpa [taintFloorState] using hre⟩

private theorem symEvalStmtGen_join_fanout_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (g_ids : List LLBCSharp.AbsId) (b : Bool)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {gprog : GProg} {gexterns : List GFunSig}
    {Ω : GState} {s : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
    (heval : SymEvalStmtGen tps gprog gexterns Ω s S₀)
    (hjoin : ∀ p ∈ S₀, ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    (hback : ∀ q ∈ S, ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    (ks : List (LLBCSharp.ContITree E R)) (hlen : ks.length = S.length)
    (hinv : FanoutStmtInv tps θ Ω)
    (hval₁ : symEvalStmtGen_validFanout reorgHint relHint θ heval)
    (hval_j : ∀ (i : Nat) (hi : i < S₀.length),
      (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2.validFanout tps θ)
    (hval_b : ∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      (pickRelBack relHint (hback q hq)).2.2.2.validFanout tps θ)
    (hok_j : ∀ (i : Nat) (hi : i < S₀.length),
      StateRelGenTaintOk_fan g_ids b (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2)
    (hok_b : ∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      StateRelGenTaintOk_fan g_ids b (pickRelBack relHint (hback q hq)).2.2.2)
    (K₀ : List (LLBCSharp.ContITree E R))
    (hK₀ : K₀ = (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITreeFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub)))
    (heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ Ω))
      (substGStmtSym θ s)
      (S₀.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ p.2))) K₀
      (synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval K₀)) :
    LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ Ω))
      (substGStmtSym θ s)
      (S.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ p.2))) ks
      (synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval K₀) := by
  have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
    fun _ htp => hval.not_containsStatic htp
  have hlen₀ : S₀.length = K₀.length := by simp [hK₀]
  have hinv_S₀ := symEvalStmtGen_inv_fanout θ heval hinv
    (symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hval₁)
  refine LLBCSharp.SymEvalStmtITree.join heval_c (by simp [hlen₀]) (by simp [hlen]) ?_ ?_
  · intro i hi
    have hi₀ : i < S₀.length := by simpa using hi
    let w := pickRelBranch relHint (hjoin (S₀[i]'hi₀) (List.getElem_mem hi₀))
    have hw_lt : w.1.1 < S.length := w.1.2
    have hinv_i := hinv_S₀ (S₀[i]'hi₀) (List.getElem_mem hi₀)
    have hsr := stateRelGen_substFanout hval himp_uniq
      (fun hta hi => toAbsGen_subst_fanout_explicit hnc hta hi)
      (taintStateRelGen_fanout g_ids b w.2.2 (hok_j i hi₀))
      (taintGStateAbsIds_erasedAbsEmptyVals_fan g_ids b hinv_i.1)
      ((taintGStateAbsIds_fanoutStmtInv g_ids b hinv_i).2.1)
      (stateRelGen_validFanout_taint g_ids hnc hnoImpStatic b w.2.2 (hok_j i hi₀) (hval_j i hi₀))
      (ks[w.1.1]'(by omega))
    rw [synthStateRelGenITreeFanout_taint g_ids hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic] at hsr
    have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
    have hget_K₀ : K₀[i]'(by omega) =
        synthStateRelGenITreeFanout tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
      subst hK₀; rw [List.getElem_map, List.getElem_finRange]
      exact congrArg (synthStateRelGenITreeFanout tps θ w.2.2) hget_ks
    refine ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, ?_⟩
    simpa [hget_K₀] using hsr
  · intro r Ω₁_c hr_mem
    simp only [List.mem_map] at hr_mem
    rcases hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩; cases hEq
    let w := pickRelBack relHint (hback (r', Ω₁) hq_mem)
    have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
    have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
    have hinv_p := hinv_S₀ w.1 w.2.1.down
    have hsr := stateRelGen_substFanout hval himp_uniq
      (fun hta hi => toAbsGen_subst_fanout_explicit hnc hta hi)
      (taintStateRelGen_fanout g_ids b w.2.2.2 (hok_b (r', Ω₁) hq_mem))
      (taintGStateAbsIds_erasedAbsEmptyVals_fan g_ids b hinv_p.1)
      ((taintGStateAbsIds_fanoutStmtInv g_ids b hinv_p).2.1)
      (stateRelGen_validFanout_taint g_ids hnc hnoImpStatic b w.2.2.2 (hok_b (r', Ω₁) hq_mem) (hval_b (r', Ω₁) hq_mem))
      (fun _ => (ITree.ub : ITree (BaseE ⊕ₑ E) R))
    rw [synthStateRelGenITreeFanout_taint g_ids hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic,
      substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic] at hsr
    exact ⟨taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ w.1.2), _, _,
      List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, hsr⟩

private theorem symEvalStmtGen_ifSym_fanout_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    (g_ids : List LLBCSharp.AbsId) (b : Bool)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω Ω' : GState} {op : GOperand} {v : GVal} {σ : LLBCSharp.SymId} {s₀ s₁ : GStmt}
    {S₀ S₁ : List (LLBCSharp.Outcome × GState)}
    (hcond : EvalOpGen tps Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
    (hmt : hcond.MoveTyEqFanout) (hnb : Ω'.noSymBFanout σ)
    (hsz₀ : Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool true)))
    (hsz₁ : Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool false)))
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (ks : List (LLBCSharp.ContITree E R)) (_hlen : ks.length = (S₀ ++ S₁).length)
    {k₀ k₁ : LLBCSharp.ContITree E R}
    (he₀ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ (Ω'.substSym σ (.lit (.bool true)))))
      (substGStmtSym θ s₀)
      (S₀.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ p.2)))
      (ks.take S₀.length) k₀)
    (he₁ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ (Ω'.substSym σ (.lit (.bool false)))))
      (substGStmtSym θ s₁)
      (S₁.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ p.2)))
      (ks.drop S₀.length) k₁) :
    LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ Ω))
      (substGStmtSym θ (.ite op s₀ s₁))
      ((S₀ ++ S₁).map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ p.2))) ks
      (fun ρ => ITree.bind (LLBCSharp.translateOperandITree (substGStateFanout tps θ Ω) (substGOperandSym θ op) ρ) fun
        | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub) := by
  have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
    fun _ htp => hval.not_containsStatic htp
  have her_t := taintGStateAbsIds_erasedAbsEmptyVals_fan g_ids b her
  have huniq_t : ∀ aid, (taintGStateAbsIds g_ids b Ω).UniqueAbsAt aid :=
    fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids b Ω aid).mpr (huniq aid)
  let hcond_t := taintEvalOpGen_fan g_ids b hcond
  have htys := evalOpGen_envTypesPreserved_fanout tps θ hcond_t her_t huniq_t (taintEvalOpGen_moveTyEq_fan g_ids b hcond hmt)
  have hif := symEvalStmtGen_ifSymbolic_fanout_lower hval her_t huniq_t hcond_t hsym
    ((taintGStateAbsIds_noSymBFanout g_ids b σ).mpr hnb)
    ((taintGStateAbsIds_symSizeMatchesAtFanout g_ids b θ σ _).mpr hsz₀)
    ((taintGStateAbsIds_symSizeMatchesAtFanout g_ids b θ σ _).mpr hsz₁) htys
    (by rw [← taintGStateAbsIds_substSym,
          substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic]; exact he₀)
    (by rw [← taintGStateAbsIds_substSym,
          substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic]; exact he₁)
  rw [List.take_append_drop, ← List.map_append,
    substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic,
    taintAbsIds_translateOperandITree] at hif
  exact hif

mutual
theorem symEvalStmtGen_substFanout_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (g_ids : List LLBCSharp.AbsId) (b : Bool)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length → FanoutStmtInv tps θ Ω →
      symEvalStmtGen_validFanout reorgHint relHint θ d →
      SymEvalStmtGenTaintOk_fan relHint g_ids b d →
      SymEvalStmtGenSplitTaintOk_fan θ g_ids b d →
      LLBCSharp.SymEvalStmtITree prog fnEnv
        (taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ Ω))
        (substGStmtSym θ s)
        (S.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ p.2))) ks
        (synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ d ks)
  | _, _, _, .reorg hreorg heval, ks, hlen, ⟨her, hadj, huniq⟩, hv, hok, hst => by
    have hinv₁ : FanoutStmtInv tps θ _ :=
      ⟨erasedAbsEmptyVals_reorgGen tps θ hreorg her huniq hv.1,
       pipePairsAdjacent_reorgGen hreorg hadj,
       fun aid => uniqueAbsAt_reorgGen hreorg aid (huniq aid)⟩
    have heval_c := symEvalStmtGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic heval ks hlen hinv₁ hv.2 hok hst
    exact LLBCSharp.SymEvalStmtITree.reorg
      (taintAbsIds_reorgITreeM (expandFanoutAbsIds tps θ g_ids) b
        (reorgGen_substFanout_itree_comp hval false hreorg her huniq hadj hv.1 _))
      heval_c
  | Ω, _, _, .skip _, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.skip _ (ks.headD (fun _ => ITree.ub))
  | _, _, _, .seq heval₀ hcont, ks, hlen, hinv, hv, hok, hst => by
    have hinv₀ := symEvalStmtGen_inv_fanout θ heval₀ hinv
      (symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval₀ hv.1)
    have hcont_c := symEvalContGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic hcont ks hlen hinv₀ hv.2 hok.2 hst.2
    have heval_c := symEvalStmtGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic heval₀ (synthSymEvalContGenITreeFanout reorgHint relHint prog fnEnv θ hcont ks)
      hcont_c.1 hinv hv.1 hok.1 hst.1
    exact LLBCSharp.SymEvalStmtITree.seq heval_c hcont_c.2
  | Ω, _, _, .ifTrue hcond heval, ks, hlen, ⟨her, hadj, huniq⟩, hv, hok, hst => by
    have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
      fun _ htp => hval.not_containsStatic htp
    have ht := taintGStateAbsIds_erasedAbsEmptyVals_fan g_ids b her
    have hu : ∀ aid, (taintGStateAbsIds g_ids b Ω).UniqueAbsAt aid :=
      fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids b Ω aid).mpr (huniq aid)
    let hc := taintEvalOpGen_fan g_ids b hcond
    have htys := evalOpGen_envTypesPreserved_fanout tps θ hc ht hu (taintEvalOpGen_moveTyEq_fan g_ids b hcond hv.1)
    have hinv' : FanoutStmtInv tps θ _ :=
      ⟨evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond,
       evalOpGen_pipePairsAdjacent_fanout hadj hcond,
       evalOpGen_uniqueAbsAt_fanout huniq hcond⟩
    have he_c := symEvalStmtGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic heval ks hlen hinv' hv.2 hok hst
    rw [← substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic,
      ← map_taint_substGStateFanout_eq g_ids b tps θ hnc hnoImpStatic] at he_c ⊢
    exact symEvalStmtGen_ifTrue_fanout_lower hval ht hu hc htys he_c
  | Ω, _, _, .ifFalse hcond heval, ks, hlen, ⟨her, hadj, huniq⟩, hv, hok, hst => by
    have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
      fun _ htp => hval.not_containsStatic htp
    have ht := taintGStateAbsIds_erasedAbsEmptyVals_fan g_ids b her
    have hu : ∀ aid, (taintGStateAbsIds g_ids b Ω).UniqueAbsAt aid :=
      fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids b Ω aid).mpr (huniq aid)
    let hc := taintEvalOpGen_fan g_ids b hcond
    have htys := evalOpGen_envTypesPreserved_fanout tps θ hc ht hu (taintEvalOpGen_moveTyEq_fan g_ids b hcond hv.1)
    have hinv' : FanoutStmtInv tps θ _ :=
      ⟨evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond,
       evalOpGen_pipePairsAdjacent_fanout hadj hcond,
       evalOpGen_uniqueAbsAt_fanout huniq hcond⟩
    have he_c := symEvalStmtGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic heval ks hlen hinv' hv.2 hok hst
    rw [← substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic,
      ← map_taint_substGStateFanout_eq g_ids b tps θ hnc hnoImpStatic] at he_c ⊢
    exact symEvalStmtGen_ifFalse_fanout_lower hval ht hu hc htys he_c
  | Ω, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) (S₀ := S₀) (S₁ := S₁) hcond hsym he₀ he₁,
      ks, hlen, ⟨her, hadj, huniq⟩, hv, hok, hst => by
    simp only [List.length_append] at hlen
    have her' := evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond
    have hadj' := evalOpGen_pipePairsAdjacent_fanout hadj hcond
    have huniq' := evalOpGen_uniqueAbsAt_fanout huniq hcond
    have hinv₀ : FanoutStmtInv tps θ (Ω'.substSym σ (.lit (.bool true))) :=
      ⟨erasedAbsEmptyVals_substSym_fanout tps θ _ _ _ her',
       pipePairsAdjacent_substSym_fanout hadj' _ _,
       uniqueAbsAt_substSym_fanout huniq' _ _⟩
    have hinv₁ : FanoutStmtInv tps θ (Ω'.substSym σ (.lit (.bool false))) :=
      ⟨erasedAbsEmptyVals_substSym_fanout tps θ _ _ _ her',
       pipePairsAdjacent_substSym_fanout hadj' _ _,
       uniqueAbsAt_substSym_fanout huniq' _ _⟩
    have h0 := symEvalStmtGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic he₀ (ks.take S₀.length) (List.length_take_of_le (by omega))
      hinv₀ hv.2.2.2.2.1 hok.1 hst.1
    have h1 := symEvalStmtGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic he₁ (ks.drop S₀.length) (by rw [List.length_drop]; omega)
      hinv₁ hv.2.2.2.2.2 hok.2 hst.2
    exact symEvalStmtGen_ifSym_fanout_tainted g_ids b prog fnEnv θ hval hnoImpStatic hcond hsym
      hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 her huniq ks (by simpa using hlen) h0 h1
  | Ω, _, _, .matchSumLeft hr hl he, ks, hlen, hinv, hv, hok, hst => by
    have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
      fun _ htp => hval.not_containsStatic htp
    have he_c := symEvalStmtGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic he ks hlen hinv hv hok hst
    rw [← substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic,
      ← map_taint_substGStateFanout_eq g_ids b tps θ hnc hnoImpStatic] at he_c ⊢
    exact symEvalStmtGen_matchSumLeft_fanout_lower tps θ
      (taintGStateAbsIds_erasedAbsEmptyVals_fan g_ids b hinv.1)
      (fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids b Ω aid).mpr (hinv.2.2 aid))
      (taintReadPlaceGen_fan g_ids b hr) hl he_c
  | Ω, _, _, .matchSumRight hr hrg he, ks, hlen, hinv, hv, hok, hst => by
    have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
      fun _ htp => hval.not_containsStatic htp
    have he_c := symEvalStmtGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic he ks hlen hinv hv hok hst
    rw [← substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic,
      ← map_taint_substGStateFanout_eq g_ids b tps θ hnc hnoImpStatic] at he_c ⊢
    exact symEvalStmtGen_matchSumRight_fanout_lower tps θ
      (taintGStateAbsIds_erasedAbsEmptyVals_fan g_ids b hinv.1)
      (fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids b Ω aid).mpr (hinv.2.2 aid))
      (taintReadPlaceGen_fan g_ids b hr) hrg he_c
  | Ω, _, _, .output hr hc, ks, hlen, ⟨her, _, huniq⟩, _, _, _ => by
    have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
      fun _ htp => hval.not_containsStatic htp
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen, List.map_singleton,
      ← substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic]
    exact symEvalStmtGen_output_fanout_lower hval
      (taintGStateAbsIds_erasedAbsEmptyVals_fan g_ids b her)
      (fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids b Ω aid).mpr (huniq aid))
      (taintReadPlaceGen_fan g_ids b hr) (taintCopyValGen_fan g_ids b hc) (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .assign hrv hupd hfr, ks, hlen, ⟨her, _, huniq⟩, hv, _, _ => by
    have hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
      fun _ htp => hval.not_containsStatic htp
    have ht := taintGStateAbsIds_erasedAbsEmptyVals_fan g_ids b her
    have hu : ∀ aid, (taintGStateAbsIds g_ids b Ω).UniqueAbsAt aid :=
      fun aid => (taintGStateAbsIds_uniqueAbsAt g_ids b Ω aid).mpr (huniq aid)
    let hr := taintEvalRvalGen_fan g_ids b hrv
    have htys := evalRvalGen_envTypesPreserved_fanout tps θ hr ht hu (taintEvalRvalGen_moveTyEq_fan g_ids b hrv hv)
    have ha := symEvalStmtGen_assign_fanout_lower (prog := prog) (fnEnv := fnEnv) hval ht hu hr
      (taintUpdatePlaceGen_fan g_ids b hupd)
      (by simpa [taintGStateAbsIds_lookupIdent?] using hfr) htys (ks.headD (fun _ => ITree.ub))
    rw [substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic,
      taintAbsIds_applyAssignITree,
      ← taintGStateAbsIds_setIdent,
      substGStateFanout_taintGStateAbsIds_univ g_ids b tps θ hnc hnoImpStatic] at ha
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen, List.map_singleton]
    exact ha
  | _, _, _, .ret _, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.ret _ (ks.headD (fun _ => ITree.ub))
  | _, _, _, .panic _, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.panic _ (ks.headD (fun _ => ITree.ub))
  | _, _, _, .abort _, ks, hlen, _, _, _, _ => by
    cases ks with
    | nil => exact LLBCSharp.SymEvalStmtITree.abort _
    | cons _ _ => simp at hlen
  | _, _, _, .brk _ i, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.brk _ i (ks.headD (fun _ => ITree.ub))
  | _, _, _, .cont _ i, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen]
    exact LLBCSharp.SymEvalStmtITree.cont _ i (ks.headD (fun _ => ITree.ub))
  | _, _, _, .callSymbolic .., _, _, _, hv, _, _ => False.elim hv
  | _, _, _, .callSymbolicWithPanic .., _, _, _, hv, _, _ => False.elim hv
  | _, _, _, .postReorg (S₀ := S₀) heval hreorg hback, ks, hlen, hinv, hv, hok, hst => by
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have he_c := symEvalStmtGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic heval K₀ (by simp [K₀]) hinv hv.1 hok hst
    exact symEvalStmtGen_postReorg_fanout_tainted g_ids b reorgHint relHint prog fnEnv θ hval himp_uniq
      heval hreorg hback ks hlen hinv hv.1 hv.2.1 hv.2.2 K₀ rfl he_c
  | _, _, _, .join (S₀ := S₀) heval hjoin hback, ks, hlen, hinv, hv, hok, hst => by
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITreeFanout tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have he_c := symEvalStmtGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic heval K₀ (by simp [K₀]) hinv hv.1 hok.1 hst
    exact symEvalStmtGen_join_fanout_tainted g_ids b reorgHint relHint prog fnEnv θ hval himp_uniq
      hnoImpStatic heval hjoin hback ks hlen hinv hv.1 hv.2.1 hv.2.2 hok.2.1 hok.2.2 K₀ rfl he_c
  | _, _, _, .postSplitPendingAndClear (Ω := Ω) (Ω₂ := Ω₂) (aid := aid) (pre := pre) (h_borrow := h_borrow)
      (ℓ := ℓ) (τ_in := τ_in) (v_gb := v_gb) (targets := targets) heval hne hnd hdisj hpipe_ne hA hA_vals huniqA
      hbor hnotInBor hnotInAbs hborTy _ _ hsize hty_gb hsplit_ign hupd₁ hupd₂ hpipes hother_pend
      hfree_end hnotStatic, ks, hlen, hinv, hv, hok, hst => by
    let k_r := ks.headD (fun _ => ITree.ub)
    let k_mid := synthPostSplitPendingClearITreeFanout tps θ Ω Ω₂ aid pre.length h_borrow ℓ τ_in targets k_r
    have he_c := symEvalStmtGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic heval [k_mid] rfl hinv hv.1 hok hst.1
    rw [← list_eq_singleton_headD_top ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_postSplit_fanout_tainted g_ids b reorgHint relHint prog fnEnv θ hval himp_uniq
      hnoImpStatic heval hne hnd hdisj hpipe_ne hA hA_vals huniqA hnotStatic hbor hnotInBor hnotInAbs
      hborTy hsize hty_gb hsplit_ign hupd₁ (hsplit_ign ▸ hupd₂) hpipes hother_pend hfree_end hinv hv.1 hv.2 hst.2 k_r he_c

theorem symEvalContGen_substFanout_tainted {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (g_ids : List LLBCSharp.AbsId) (b : Bool)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length → (∀ p ∈ S₀, FanoutStmtInv tps θ p.2) →
      symEvalContGen_validFanout reorgHint relHint θ c →
      SymEvalContGenTaintOk_fan relHint g_ids b c →
      SymEvalContGenSplitTaintOk_fan θ g_ids b c →
      (synthSymEvalContGenITreeFanout reorgHint relHint prog fnEnv θ c ks).length = S₀.length ∧
      LLBCSharp.SymEvalContITree prog fnEnv
        (S₀.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ p.2)))
        (substGStmtSym θ s)
        (S.map fun p => (p.1, taintAbsIds (expandFanoutAbsIds tps θ g_ids) b (substGStateFanout tps θ p.2)))
        ks
        (synthSymEvalContGenITreeFanout reorgHint relHint prog fnEnv θ c ks)
  | _, _, _, .nil _, ks, hlen, _, _, _, _ => by
    cases ks with
    | nil => exact ⟨rfl, .nil _⟩
    | cons _ _ => simp at hlen
  | _, _, _, .consUnit (S₁ := S₁) (S := S_rest) heval₁ hrest, ks, hlen, hinv₀, hv, hok, hst => by
    simp only [List.length_append] at hlen
    have hlen₁ : (ks.take S₁.length).length = S₁.length := List.length_take_of_le (by omega)
    have hlen₂ : (ks.drop S₁.length).length = S_rest.length := by rw [List.length_drop]; omega
    have h₁ := symEvalStmtGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic heval₁ (ks.take S₁.length) hlen₁ (hinv₀ _ List.mem_cons_self) hv.1 hok.1 hst.1
    have h₂ := symEvalContGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic hrest (ks.drop S₁.length) hlen₂
      (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq)) hv.2 hok.2 hst.2
    refine ⟨by simp [synthSymEvalContGenITreeFanout, h₂.1], ?_⟩
    have hres := LLBCSharp.SymEvalContITree.consUnit h₁ h₂.2
    rw [← List.map_append, List.take_append_drop] at hres
    exact hres
  | _, _, _, .consOther hne hrest, ks, hlen, hinv₀, hv, hok, hst => by
    cases ks with
    | nil => simp at hlen
    | cons k ks' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h₂ := symEvalContGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
        hval himp_uniq hnoImpStatic hrest ks' hlen (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq)) hv hok hst
      refine ⟨by simp [synthSymEvalContGenITreeFanout, h₂.1], ?_⟩
      exact LLBCSharp.SymEvalContITree.consNonUnit hne h₂.2
end

/-! ## Section 5: Top-Level Stage 2b DAG Fan-Out Assembly -/

def FunDeclDagSubstWFFanout (gfd : GFunDecl) (θ : TySubst) : Prop :=
  ValidTySubstMulti gfd.tyParams gfd.regions θ ∧
  (gfd.tyParams.map TyParamDecl.id).Nodup ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none) ∧
  (∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions) ∧
  (∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
    tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) ∧
  (∀ p ∈ gfd.params, SubstInitFinalDagFanout.tvarIn gfd.tyParams p.2 = true) ∧
  SubstInitFinalDagFanout.tvarIn gfd.tyParams gfd.retTy = true ∧
  (∀ p ∈ gfd.params, SubstInitFinalDagFanout.explicitRegsIn gfd.regions p.2 = true) ∧
  SubstInitFinalDagFanout.explicitRegsIn gfd.regions gfd.retTy = true ∧
  (∀ p ∈ gfd.params, SubstInitFinalDagFanout.gtyDagShapeOk gfd.tyParams p.2 = true) ∧
  SubstInitFinalDagFanout.gtyDagShapeOk gfd.tyParams gfd.retTy = true ∧
  (∀ p ∈ gfd.params, SubstInitFinalDagFanout.adtTyArgsNoBorrows gfd.tyParams p.2 = true) ∧
  SubstInitFinalDagFanout.adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true ∧
  SubstInitFinalDagFanout.explicitNotNestedInMut gfd = true ∧
  (∀ p ∈ gfd.params, SubstInitFinalDagFanout.tvarSymProjOk gfd.tyParams θ p.2 = true) ∧
  SubstInitFinalDagFanout.tvarSymProjOk gfd.tyParams θ gfd.retTy = true ∧
  gfd.outlives = [] ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∀ r_tp, tp.implicitRegion = some r_tp →
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
    ∀ rs ∈ tp.outlivesRegions, rs ∈ gfd.outerRegionsOfImplicit r_tp) ∧
  (let fd := (substGFunDecl θ gfd).toSymbolicFunDecl;
    ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = [])) ∧
  (let fd := (substGFunDecl θ gfd).toSymbolicFunDecl;
    LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true) ∧
  (let fd := (substGFunDecl θ gfd).toSymbolicFunDecl;
    fd.hasNonStaticMutSignature = false → fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = []) ∧
  (substGFunDecl θ gfd).toSymbolicFunDecl.isStage1bNested2Sig = false ∧
  gfd.regions.contains LLBCSharp.staticRegion = false ∧
  gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) = true ∧
  (∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true) ∧
  (∀ p ∈ gfd.locals, p.2.staticShapeOkOf gfd.tyParams = true) ∧
  gfd.retTy.staticShapeOkOf gfd.tyParams = true ∧
  gfd.body.staticShapeOkOf gfd.tyParams = true

def GenDerivDagExitValidFanout {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))) : Prop :=
  ∀ p, ∀ (hp : p ∈ S) (hret : p.1 = .ret),
    let w := pickFinalRet finalHint hexit hp hret
    SubstInitFinalDagFanout.finalMainImpIdsOf w.2 = SubstInitFinalDagFanout.initMainImpIdsOf hinit ∧
    (finalSymRelOf w.2).validFanout gfd.tyParams θ ∧
    (∀ q ∈ gfd.implicitRegions, ∀ c ∈ (LLBCSharp.toSymbolicTy (θ q.1.id)).allRegions,
      gfd.outerRegionsOfImplicit q.2 ≠ [] →
      ∀ l ∈ SubstInitFinalDagFanout.finalImpLinksOf w.2 q.2,
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature = true ∨
          (SubstInitFinalDagFanout.gLinkLLBCTy? θ c l).isSome = true) ∧
        (match l with
         | .symProj _ τ => (substGTySym θ τ).containsRegion c = true
         | .mutLoan _ _ => True)) ∧
    (∀ q ∈ gfd.implicitRegions,
      1 < (LLBCSharp.toSymbolicTy (θ q.1.id)).allRegions.eraseDups.length →
      ∀ l ∈ SubstInitFinalDagFanout.finalImpLinksOf w.2 q.2,
        match l with | .mutLoan _ _ => False | .symProj _ _ => True) ∧
    (∀ c ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegionsDag,
      (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTysFor c =
        ((SubstInitFinalDagFanout.lowerPipeLinks gfd.tyParams θ
          (SubstInitFinalDagFanout.finalImpLinksOf w.2) c).filterMap
            (LLBCSharp.InternalLink.dataTy c)))

def GenDerivDagPanicExitValidFanout {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))) : Prop :=
  ∀ p, ∀ (hp : p ∈ S) (hpan : p.1 = .panic),
    let wp := pickFinalPanic finalPanicHint hexit hp hpan
    SubstPanicFanout.finalPanicMainImpIdsOf wp.2 = SubstInitFinalDagFanout.initMainImpIdsOf hinit ∧
    (SubstPanicFanout.finalPanicSymRelOf wp.2).validFanout gfd.tyParams θ ∧
    (∀ q ∈ gfd.implicitRegions, ∀ c ∈ (LLBCSharp.toSymbolicTy (θ q.1.id)).allRegions,
      gfd.outerRegionsOfImplicit q.2 ≠ [] →
      ∀ l ∈ SubstPanicFanout.finalPanicImpLinksOf wp.2 q.2,
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature = true ∨
          (SubstInitFinalDagFanout.gLinkLLBCTy? θ c l).isSome = true) ∧
        (match l with
         | .symProj _ τ => (substGTySym θ τ).containsRegion c = true
         | .mutLoan _ _ => True)) ∧
    (∀ q ∈ gfd.implicitRegions,
      1 < (LLBCSharp.toSymbolicTy (θ q.1.id)).allRegions.eraseDups.length →
      ∀ l ∈ SubstPanicFanout.finalPanicImpLinksOf wp.2 q.2,
        match l with | .mutLoan _ _ => False | .symProj _ _ => True) ∧
    (∀ c ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegionsDag,
      (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTysPanicFor c =
        ((SubstInitFinalDagFanout.lowerPipeLinks gfd.tyParams θ
          (SubstPanicFanout.finalPanicImpLinksOf wp.2) c).filterMap
            (LLBCSharp.InternalLink.dataTy c)))

macro "substTopAutoPanicExitTaintFanout" : tactic => `(tactic| (
  intro p hp hpan
  dsimp only [GenDeriv.SOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf] at hp hpan ⊢
  (conv at hp => arg 1; whnf)
  try (simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp
       first | subst hp | (rcases hp with rfl | rfl) | (rcases hp with rfl | rfl | rfl))
  all_goals try (cases hpan; done)
  all_goals (
    first
    | (simp [pickFinalPanic, pickFinalPanicCore, SubstPanicFanout.finalPanicSymRelOf, StateRelGenTaintOk_fan]; done)
    | (dsimp only [pickFinalPanic]
       refine stateRelGenTaintOk_fan_pickFinalPanicCore_from_opt _ _ _ ?_
       try simp [SubstPanicFanout.finalPanicSymRelOf]
       try ((conv => arg 1; whnf); dsimp only [SubstPanicFanout.finalPanicSymRelOf])
       repeat' first
         | exact True.intro
         | (intro _; exact True.intro)
         | (intro _ _; decide)
         | rfl
         | (simp [GState.pushAbsList]; done)
         | apply And.intro
         | rw [stateRelGenTaintOk_fan_eq_rec_of_state_eq]
         | (simp only [StateRelGenTaintOk_fan, stateRelGenTaintOk_fan_eq_rec_gstate_right,
              stateRelGenTaintOk_fan_eq_rec_gstate_left];
            all_goals try (intro _; first | exact True.intro | (intro _; decide) | decide))
         | ((conv => arg 3; whnf);
            first
            | exact True.intro
            | apply And.intro
            | rw [stateRelGenTaintOk_fan_eq_rec_of_state_eq]
            | (simp only [StateRelGenTaintOk_fan, stateRelGenTaintOk_fan_eq_rec_gstate_right,
                 stateRelGenTaintOk_fan_eq_rec_gstate_left];
               all_goals try (intro _; first | exact True.intro | (intro _; decide) | decide)))
         | decide))))

noncomputable def synthGenFnSemDagFanout {E : Effect} {gprog : GProg} {gexterns : List GFunSig}
    {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none) :
    LLBCSharp.FnSem E :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let b := fd.hasNonStaticMutSignature || !fd.isPureShrCallee
  let Ω₀_c := taintAllNoPureShr b (substGStateFanout gfd.tyParams θ d.Ω₀Of)
  let K_exit := synthExitContsDagFanout finalHint θ d.hexitOf finalPanicHint
  let e_body := synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ d.hevalOf K_exit
  LLBCSharp.initSymWrapITree fd (Ω₀_c.abs.map LLBCSharp.RegionAbs.absId)
    (d.paramValsOf.map (substGVal θ)) Ω₀_c.abs e_body

theorem borrowChecksSemDag_of_genDeriv_dag_fanout_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hwf : FunDeclDagSubstWFFanout gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_validFanout reorgHint relHint θ d.hevalOf)
    (hexit_v : GenDerivDagExitValidFanout finalHint θ d.hinitOf d.hexitOf)
    (heval_taint : SymEvalStmtGenTaintOk_fan relHint
        (d.Ω₀Of.abs.map GRegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        d.hevalOf := by
      dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, SymEvalStmtGenTaintOk_fan, SymEvalContGenTaintOk_fan]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (simp [StateRelGenTaintOk_fan]; done)
        | (intro i hi
           try simp only [List.length_cons, List.length_nil] at hi
           rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
           all_goals first
             | omega
             | (dsimp only [pickRelBranch]
                split
                · next res hfind =>
                  dsimp only [findRelIdx?] at hfind
                  (conv at hfind => lhs; whnf)
                  injection hfind with hres; cases hres
                  simp [StateRelGenTaintOk_fan]
                · next hfind =>
                  exfalso; revert hfind
                  dsimp only [findRelIdx?]
                  (conv => arg 1; lhs; whnf)
                  intro h; cases h))
        | (intro a b hq
           try rcases hq with ⟨rfl, rfl⟩
           try ((conv at hq => arg 1; whnf)
                simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at hq
                first | (rcases hq with ⟨rfl, rfl⟩)
                      | (rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                      | (rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
           all_goals (
             dsimp only [pickRelBack]
             split
             · next res hfind =>
               dsimp only [findRelBack?] at hfind
               (conv at hfind => lhs; whnf)
               injection hfind with hres; cases hres
               simp [StateRelGenTaintOk_fan]
             · next hfind =>
               exfalso; revert hfind
               dsimp only [findRelBack?]
               (conv => arg 1; lhs; whnf)
               intro h; cases h)))
    (hexit_taint : ∀ p (hp : p ∈ d.SOf) (hret : p.1 = .ret),
      StateRelGenTaintOk_fan
        (d.Ω₀Of.abs.map GRegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        (finalSymRelOf (pickFinalRet finalHint d.hexitOf hp hret).2) := by
      intro p hp hret
      dsimp only [GenDeriv.SOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf] at hp hret ⊢
      (conv at hp => arg 1; whnf)
      try (simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp
           first | subst hp | (rcases hp with rfl | rfl) | (rcases hp with rfl | rfl | rfl))
      all_goals try (cases hret; done)
      all_goals simp [pickFinalRet, pickFinal, finalSymRelOf, StateRelGenTaintOk_fan])
    (hsplit_taint : SymEvalStmtGenSplitTaintOk_fan θ
        (d.Ω₀Of.abs.map GRegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        d.hevalOf := by
      dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, SymEvalStmtGenSplitTaintOk_fan,
        SymEvalContGenSplitTaintOk_fan]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (intro h; (conv at h => lhs; whnf); cases h)
        | (intro _; constructor
           · intro _ t ht
             try simp only [List.mem_singleton] at ht; try subst ht
             decide
           · intro hf
             first | cases hf | ((conv at hf => lhs; whnf); cases hf)
                   | (intro A hA t hfind; first | (cases hfind; decide) | ((conv at hfind => lhs; whnf); cases hfind; decide) | decide)))
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivDagPanicExitValidFanout finalPanicHint θ d.hinitOf d.hexitOf := by
      substTopAutoPanicExitValid)
    (hexit_panic_taint : ∀ p (hp : p ∈ d.SOf) (hpan : p.1 = .panic),
      StateRelGenTaintOk_fan
        (d.Ω₀Of.abs.map GRegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        (SubstPanicFanout.finalPanicSymRelOf (pickFinalPanic finalPanicHint d.hexitOf hp hpan).2) := by
      substTopAutoPanicExitTaintFanout) :
    LLBCSharp.BorrowChecksSemDag prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemDagFanout reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) := by
  obtain ⟨hval, hnd_id, himp, himp_none, himp_fn, himp_uniq,
    hparamTvars, hretTvars, hparamExp, hretExp, hparamDag, hretDag,
    hparamAdt, hretAdt, hexpNoNest, htvarSymParam, htvarSymRet,
    hout, htpOut, hdag, hwsDag, hnoMutRem, _,
    hnoStaticReg, htpOutlStatic, hparamShape, hlocalShape, hretShape, hbodyShape⟩ := hwf
  have himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true := by
    intro tp htp hnb
    obtain ⟨r_tp, hr⟩ := himp tp htp hnb
    simp [hr]
  have hnc : ∀ tp ∈ gfd.tyParams,
      (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
    fun _ htp => hval.not_containsStatic htp
  have hparamShape_all : (gfd.params.map Prod.snd).all (GTy.staticShapeOkOf gfd.tyParams) = true := by
    rw [List.all_eq_true]
    intro τ hτ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact hparamShape p hp
  rcases d with ⟨hinit, heval, hexit⟩
  rename_i absIds A_ext P_ext M_ext paramVals Ω₀ S
  dsimp only [GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf, GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hevalOf, GenDeriv.hexitOf] at finalHint finalPanicHint hvalid hexit_v hexit_panic_v heval_taint hexit_taint hexit_panic_taint hsplit_taint ⊢
  let hext := initExternOf hinit
  have ⟨hlenAbs, hnodupRegs, hnoImpStatic⟩ :
      absIds.length = gfd.regions.length ∧
      (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup ∧
      gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by
    have hinit_extract := hinit
    cases hinit_extract with
    | @mk _ _ _ _ _ _ _ h1 _ _ _ _ h2 _ _ _ _ _ _ _ _ h4 _ _ => exact ⟨h1, h2, h4⟩
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let b := fd.hasNonStaticMutSignature || !fd.isPureShrCallee
  let absIds_c := SubstInitFinalDagFanout.fanoutDagAbsIds gfd θ absIds (SubstInitFinalDagFanout.initMainImpIdsOf hinit)
  let A_ext_c := SubstInitFinalDagFanout.lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext
  let paramVals_c := paramVals.map (substGVal θ)
  let Ω₀_c := substGStateFanout gfd.tyParams θ Ω₀
  let g_ids := Ω₀.abs.map GRegionAbs.absId
  let c_ids := expandFanoutAbsIds gfd.tyParams θ g_ids
  let Ω₀_t := taintAbsIds c_ids b Ω₀_c
  let S_t := S.map fun p => (p.1, taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ p.2))
  let K_c : List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
    synthExitContsDagFanout finalHint θ hexit finalPanicHint
  let e_body := synthSymEvalStmtGenITreeFanout reorgHint relHint prog fnEnv θ heval K_c
  have hlenK : K_c.length = S.length := by simp [K_c, synthExitContsDagFanout]
  have hlen_c : S_t.length = K_c.length := by simp [S_t, hlenK]
  have hΩ₀_eq : Ω₀_t = taintAllNoPureShr b Ω₀_c :=
    taintAbsIds_eq_taintAllNoPureShr_of_subset (ids := c_ids) (b := b) (Ω := Ω₀_c)
      (substGStateFanout_absIds_subset_expand gfd.tyParams θ Ω₀)
  have hinit_raw := SubstInitFinalDagFanout.initSymGen_subst_dag_fanout gfd θ hinit
    hval hnd_id himp_none himp_complete hparamTvars hretTvars hparamExp hretExp
    hparamDag hretDag hparamAdt hretAdt hexpNoNest htvarSymParam hout htpOut hdag hwsDag
  have htaint_eq : ∀ s : LLBCSharp.State, SubstInitFinalDagFanout.taintAllNoPureShr b s = taintAllNoPureShr b s :=
    fun s => by
      cases b
      · rfl
      · simp [SubstInitFinalDagFanout.taintAllNoPureShr, taintAllNoPureShr_true, taintAbsNoPureShr]
  dsimp only at hinit_raw
  rw [htaint_eq] at hinit_raw
  have hinit_c : LLBCSharp.InitSymDag fd absIds_c A_ext_c paramVals_c Ω₀_t := hΩ₀_eq ▸ hinit_raw
  have hinv₀ : FanoutStmtInv gfd.tyParams θ Ω₀ :=
    ⟨initSymGen_erasedAbsEmptyVals_fan hinit,
     initSymGen_pipePairsAdjacent_fan hinit,
     initSymGen_uniqueAbsAt_fan hinit⟩
  have heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv Ω₀_t fd.body S_t K_c e_body :=
    symEvalStmtGen_substFanout_tainted reorgHint relHint prog fnEnv θ g_ids b
      hval himp_uniq hnoImpStatic heval K_c hlenK hinv₀ hvalid heval_taint hsplit_taint
  have hstaticWF : fd.regionsStaticWF = true :=
    regionsStaticWF_substGFunDecl_fanout gfd θ hval hnoStaticReg (by simp [hout])
      htpOutlStatic hparamTvars hretTvars hparamExp hretExp
      hparamShape hlocalShape hretShape hbodyShape
  have hids_map_eq : Ω₀_t.abs.map LLBCSharp.RegionAbs.absId = Ω₀_c.abs.map LLBCSharp.RegionAbs.absId := by
    cases b <;> simp [Ω₀_t]
  have hids_nonst_eq : ((Ω₀_t.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId) =
      ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId) := by
    rw [show Ω₀_t.abs = Ω₀_c.abs.map (taintAbsOf c_ids b) from taintAbsIds_abs c_ids b Ω₀_c,
      List.filter_map, List.map_map]
    have hf1 : ((!·.isStatic) ∘ taintAbsOf c_ids b) = (!·.isStatic) :=
      funext fun A => by simp
    have hf2 : (LLBCSharp.RegionAbs.absId ∘ taintAbsOf c_ids b) = LLBCSharp.RegionAbs.absId :=
      funext fun A => taintAbsOf_absId c_ids b A
    rw [hf1, hf2]
  refine ⟨absIds_c, A_ext_c, paramVals_c, Ω₀_t, S_t, K_c, e_body,
    hinit_c, heval_c, hlen_c, hstaticWF, ?_, ?_⟩
  · intro args
    dsimp only [synthGenFnSemDagFanout, GenDeriv.paramValsOf, GenDeriv.Ω₀Of,
      GenDeriv.hevalOf, GenDeriv.hexitOf, paramVals_c, e_body, K_c]
    rw [← hΩ₀_eq]
    rfl
  · intro i hi
    have hi_S : i < S.length := by simpa [S_t] using hi
    have hS_get : S_t[i]'hi =
        ((S[i]'hi_S).1, taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ (S[i]'hi_S).2)) := by
      simp [S_t]
    have hinv_exit := symEvalStmtGen_inv_fanout θ heval hinv₀
      (symEvalStmtGen_invPreserved_fanout reorgHint relHint θ himp_uniq heval hvalid)
      (S[i]'hi_S) (List.getElem_mem hi_S)
    rcases hexit (S[i]'hi_S) (List.getElem_mem hi_S) with ⟨_, hpan, _⟩ | ⟨_, hret, _⟩
    · left
      let wp := pickFinalPanic finalPanicHint hexit (List.getElem_mem hi_S) hpan
      have hv_pan := hexit_panic_v (S[i]'hi_S) (List.getElem_mem hi_S) hpan
      have hfin_p_raw := SubstPanicFanout.substFinalSymPanicFanout_dag gfd θ wp.2
        hlenAbs hnodupRegs hval hnd_id himp_none himp_complete hparamTvars hretTvars hparamExp hretExp
        hparamDag hretDag hparamAdt hretAdt hexpNoNest hout htpOut
        (SubstInitFinalDagFanout.initSymGen_pipe_isImplicit hinit hnodupRegs)
        hext hparamShape_all hdag hwsDag hv_pan.2.2.1 hv_pan.2.2.2.1 hv_pan.2.2.2.2
        (taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ (S[i]'hi_S).2))
      have habs_p_eq :
          SubstInitFinalDagFanout.fanoutDagAbsIds gfd θ absIds
            (SubstPanicFanout.finalPanicMainImpIdsOf wp.2) = absIds_c :=
        congrArg (SubstInitFinalDagFanout.fanoutDagAbsIds gfd θ absIds) hv_pan.1
      dsimp only at hfin_p_raw
      rw [habs_p_eq, ← hΩ₀_eq] at hfin_p_raw
      have hsub_fin_p := SubstPanicFanout.finalSymDagPanic_absIds_subset_init_fanout hinit_c hfin_p_raw
      have hΩ₁_p_eq : taintAllNoPureShr b (substGStateFanout gfd.tyParams θ wp.1) =
          taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ wp.1) := by
        symm
        apply taintAbsIds_eq_taintAllNoPureShr_of_nonStatic_subset (ids := c_ids) (b := b)
          (Ω := substGStateFanout gfd.tyParams θ wp.1)
        intro A hA hnotSt
        have hmem_t : taintAbsNoPureShr b A ∈
            (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ wp.1)).abs := by
          cases b
          · simpa [taintAbsNoPureShr] using hA
          · exact List.mem_map_of_mem hA
        have hid_t : A.absId ∈ Ω₀_t.abs.map LLBCSharp.RegionAbs.absId := by
          simpa [taintAbsNoPureShr] using hsub_fin_p (taintAbsNoPureShr b A) hmem_t (by simpa using hnotSt)
        rw [hids_map_eq, List.mem_map] at hid_t
        rcases hid_t with ⟨B₀, hB₀, hB₀_eq⟩
        rw [← hB₀_eq]
        exact substGStateFanout_absIds_subset_expand gfd.tyParams θ Ω₀ B₀ hB₀
      have hfin_p_c : LLBCSharp.FinalSymDagPanic fd absIds_c A_ext_c Ω₀_t
          (taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ (S[i]'hi_S).2))
          (taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ wp.1)) := hΩ₁_p_eq ▸ hfin_p_raw
      have hsr_p := stateRelGen_substFanout hval himp_uniq
        (fun hta hi => toAbsGen_subst_fanout_explicit hnc hta hi)
        (taintStateRelGen_fanout g_ids b (SubstPanicFanout.finalPanicSymRelOf wp.2)
          (hexit_panic_taint _ (List.getElem_mem hi_S) hpan))
        (taintGStateAbsIds_erasedAbsEmptyVals_fan g_ids b hinv_exit.1)
        ((taintGStateAbsIds_fanoutStmtInv g_ids b hinv_exit).2.1)
        (stateRelGen_validFanout_taint g_ids hnc hnoImpStatic b (SubstPanicFanout.finalPanicSymRelOf wp.2)
          (hexit_panic_taint _ (List.getElem_mem hi_S) hpan) hv_pan.2.1)
        (LLBCSharp.finalContDagPanicITree (E := E) fd
          ((Ω₀_t.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
          (taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ wp.1)))
      rw [synthStateRelGenITreeFanout_taint g_ids hnc hnoImpStatic,
        substGStateFanout_taintGStateAbsIds_univ g_ids b gfd.tyParams θ hnc hnoImpStatic,
        substGStateFanout_taintGStateAbsIds_univ g_ids b gfd.tyParams θ hnc hnoImpStatic] at hsr_p
      refine ⟨taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ (S[i]'hi_S).2),
        taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ wp.1), ?_, hfin_p_c, ?_⟩
      · rw [hS_get, hpan]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITreeFanout gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContDagITree fd
                  ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ w.1)))
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITreeFanout gfd.tyParams θ (SubstPanicFanout.finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContDagPanicITree fd
                  ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ wp.1)))
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · next hret' => cases hpan.symm.trans hret'
        · have hk1 :
              synthStateRelGenITreeFanout gfd.tyParams θ (SubstPanicFanout.finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContDagPanicITree (E := E) fd
                  ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ wp.1))) =
              synthStateRelGenITreeFanout gfd.tyParams θ (SubstPanicFanout.finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContDagPanicITree (E := E) fd
                  ((Ω₀_t.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ wp.1))) := by
            rw [hΩ₁_p_eq, ← hids_nonst_eq]
          rw [hk1]; exact hsr_p
        · next _ hne => exact absurd hpan hne
    · right
      let w := pickFinalRet finalHint hexit (List.getElem_mem hi_S) hret
      have hv_ex := hexit_v (S[i]'hi_S) (List.getElem_mem hi_S) hret
      have hfin_raw := SubstInitFinalDagFanout.finalSymGen_subst_dag_fanout gfd θ w.2
        hlenAbs hnodupRegs hval hnd_id himp_none himp_complete hparamTvars hretTvars hparamExp hretExp
        hparamDag hretDag hparamAdt hretAdt hexpNoNest htvarSymRet hout htpOut
        (SubstInitFinalDagFanout.initSymGen_pipe_isImplicit hinit hnodupRegs)
        hext hdag hwsDag hv_ex.2.2.1 hv_ex.2.2.2.1 hv_ex.2.2.2.2 hnoMutRem
      have habs_eq :
          SubstInitFinalDagFanout.fanoutDagAbsIds gfd θ absIds
            (SubstInitFinalDagFanout.finalMainImpIdsOf w.2) = absIds_c :=
        congrArg (SubstInitFinalDagFanout.fanoutDagAbsIds gfd θ absIds) hv_ex.1
      dsimp only at hfin_raw
      rw [habs_eq, htaint_eq, htaint_eq, htaint_eq, ← hΩ₀_eq] at hfin_raw
      have hfin_c := finalSymDag_swap_mid_taint_fan c_ids b hfin_raw
      have hsub_fin := finalSymDag_absIds_subset_init_fan hinit_c hfin_c
      have hΩ₁_eq : taintAllNoPureShr b (substGStateFanout gfd.tyParams θ w.1) =
          taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ w.1) := by
        symm
        apply taintAbsIds_eq_taintAllNoPureShr_of_nonStatic_subset (ids := c_ids) (b := b)
          (Ω := substGStateFanout gfd.tyParams θ w.1)
        intro A hA hnotSt
        have hmem_t : taintAbsNoPureShr b A ∈
            (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ w.1)).abs := by
          cases b
          · simpa [taintAbsNoPureShr] using hA
          · exact List.mem_map_of_mem hA
        have hid_t : A.absId ∈ Ω₀_t.abs.map LLBCSharp.RegionAbs.absId := by
          simpa [taintAbsNoPureShr] using hsub_fin (taintAbsNoPureShr b A) hmem_t (by simpa using hnotSt)
        rw [hids_map_eq, List.mem_map] at hid_t
        rcases hid_t with ⟨B₀, hB₀, hB₀_eq⟩
        rw [← hB₀_eq]
        exact substGStateFanout_absIds_subset_expand gfd.tyParams θ Ω₀ B₀ hB₀
      have hfin_c' : LLBCSharp.FinalSymDag fd absIds_c A_ext_c Ω₀_t
          (taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ (S[i]'hi_S).2))
          (taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ w.1)) := hΩ₁_eq ▸ hfin_c
      have hsr := stateRelGen_substFanout hval himp_uniq
        (fun hta hi => toAbsGen_subst_fanout_explicit hnc hta hi)
        (taintStateRelGen_fanout g_ids b (finalSymRelOf w.2) (hexit_taint _ (List.getElem_mem hi_S) hret))
        (taintGStateAbsIds_erasedAbsEmptyVals_fan g_ids b hinv_exit.1)
        ((taintGStateAbsIds_fanoutStmtInv g_ids b hinv_exit).2.1)
        (stateRelGen_validFanout_taint g_ids hnc hnoImpStatic b (finalSymRelOf w.2)
          (hexit_taint _ (List.getElem_mem hi_S) hret) hv_ex.2.1)
        (LLBCSharp.finalContDagITree (E := E) fd
          ((Ω₀_t.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
          (taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ w.1)))
      rw [synthStateRelGenITreeFanout_taint g_ids hnc hnoImpStatic,
        substGStateFanout_taintGStateAbsIds_univ g_ids b gfd.tyParams θ hnc hnoImpStatic,
        substGStateFanout_taintGStateAbsIds_univ g_ids b gfd.tyParams θ hnc hnoImpStatic] at hsr
      refine ⟨taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ (S[i]'hi_S).2),
        taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ w.1), ?_, hfin_c', ?_⟩
      · rw [hS_get, hret]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITreeFanout gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContDagITree fd
                  ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ w.1)))
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITreeFanout gfd.tyParams θ (SubstPanicFanout.finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContDagPanicITree fd
                  ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ wp.1)))
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · have hk1 :
              synthStateRelGenITreeFanout gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContDagITree (E := E) fd
                  ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ w.1))) =
              synthStateRelGenITreeFanout gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContDagITree (E := E) fd
                  ((Ω₀_t.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (taintAbsIds c_ids b (substGStateFanout gfd.tyParams θ w.1))) := by
            rw [hΩ₁_eq, ← hids_nonst_eq]
          rw [hk1]; exact hsr
        · next hpan' => cases hret.symm.trans hpan'
        · next hne _ => exact absurd hret hne

theorem borrowChecksSafeNested_of_genDeriv_dag_fanout_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hwf : FunDeclDagSubstWFFanout gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_validFanout reorgHint relHint θ d.hevalOf)
    (hexit_v : GenDerivDagExitValidFanout finalHint θ d.hinitOf d.hexitOf)
    (heval_taint : SymEvalStmtGenTaintOk_fan relHint
        (d.Ω₀Of.abs.map GRegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        d.hevalOf := by
      dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, SymEvalStmtGenTaintOk_fan, SymEvalContGenTaintOk_fan]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (simp [StateRelGenTaintOk_fan]; done)
        | (intro i hi
           try simp only [List.length_cons, List.length_nil] at hi
           rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
           all_goals first
             | omega
             | (dsimp only [pickRelBranch]
                split
                · next res hfind =>
                  dsimp only [findRelIdx?] at hfind
                  (conv at hfind => lhs; whnf)
                  injection hfind with hres; cases hres
                  simp [StateRelGenTaintOk_fan]
                · next hfind =>
                  exfalso; revert hfind
                  dsimp only [findRelIdx?]
                  (conv => arg 1; lhs; whnf)
                  intro h; cases h))
        | (intro a b hq
           try rcases hq with ⟨rfl, rfl⟩
           try ((conv at hq => arg 1; whnf)
                simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq] at hq
                first | (rcases hq with ⟨rfl, rfl⟩)
                      | (rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                      | (rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
           all_goals (
             dsimp only [pickRelBack]
             split
             · next res hfind =>
               dsimp only [findRelBack?] at hfind
               (conv at hfind => lhs; whnf)
               injection hfind with hres; cases hres
               simp [StateRelGenTaintOk_fan]
             · next hfind =>
               exfalso; revert hfind
               dsimp only [findRelBack?]
               (conv => arg 1; lhs; whnf)
               intro h; cases h)))
    (hexit_taint : ∀ p (hp : p ∈ d.SOf) (hret : p.1 = .ret),
      StateRelGenTaintOk_fan
        (d.Ω₀Of.abs.map GRegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        (finalSymRelOf (pickFinalRet finalHint d.hexitOf hp hret).2) := by
      intro p hp hret
      dsimp only [GenDeriv.SOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf] at hp hret ⊢
      (conv at hp => arg 1; whnf)
      try (simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp
           first | subst hp | (rcases hp with rfl | rfl) | (rcases hp with rfl | rfl | rfl))
      all_goals try (cases hret; done)
      all_goals simp [pickFinalRet, pickFinal, finalSymRelOf, StateRelGenTaintOk_fan])
    (hsplit_taint : SymEvalStmtGenSplitTaintOk_fan θ
        (d.Ω₀Of.abs.map GRegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        d.hevalOf := by
      dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, SymEvalStmtGenSplitTaintOk_fan,
        SymEvalContGenSplitTaintOk_fan]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (intro h; (conv at h => lhs; whnf); cases h)
        | (intro _; constructor
           · intro _ t ht
             try simp only [List.mem_singleton] at ht; try subst ht
             decide
           · intro hf
             first | cases hf | ((conv at hf => lhs; whnf); cases hf)
                   | (intro A hA t hfind; first | (cases hfind; decide) | ((conv at hfind => lhs; whnf); cases hfind; decide) | decide)))
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivDagPanicExitValidFanout finalPanicHint θ d.hinitOf d.hexitOf := by
      substTopAutoPanicExitValid)
    (hexit_panic_taint : ∀ p (hp : p ∈ d.SOf) (hpan : p.1 = .panic),
      StateRelGenTaintOk_fan
        (d.Ω₀Of.abs.map GRegionAbs.absId)
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee)
        (SubstPanicFanout.finalPanicSymRelOf (pickFinalPanic finalPanicHint d.hexitOf hp hpan).2) := by
      substTopAutoPanicExitTaintFanout) :
    BorrowChecksSafeNested prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemDagFanout reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) :=
  borrowChecksSafeNested_of_dag_compiled hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (borrowChecksSemDag_of_genDeriv_dag_fanout_with reorgHint relHint prog fnEnv θ
      hwf d finalHint hvalid hexit_v heval_taint hexit_taint hsplit_taint
      finalPanicHint hexit_panic_v hexit_panic_taint)

end LeanDev.LLBCSharp.Generic
