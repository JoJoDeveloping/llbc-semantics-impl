import LeanDev.LLBCSharp.IrisWP.StmtSoundNested

/-!
# Stage 1b Nested Call-Boundary Extraction, Installation, Bridges, & `callSymbolic` Soundness (`StmtSoundNestedCall`)

Companion module to `StmtSoundNested` completing:
1. `callArgsNested_extract` (per-region `ProjInputsNested` concrete/symbolic mut-slot alignment),
2. `RetOutBundleNested` & `ProjOutputNested` installation,
3. `ConcreteAbsInterp*NestedG → OwnAbsEntryNested` & `buildNestedAbsList → OwnAbsListNested`
   bridges plus local `OwnAbsListNested.congr_ctx_on`, and
4. `OwnIntermNested`, `evalArgs_lwp_sound_nested`, `symEvalStmt_call_nested_sound`,
   `symEvalStmt_call_flat_in_nested_sound`, and `box_leak_mut_wellShapedNested2Sig`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Nested Argument `ProjInputsNested` Mut-Slot Alignment & `callArgsNested_extract` -/

section NestedCallArgs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

theorem projInputNested_dir_eq_nil_of_giveBack_none {r : RegionVar} :
    ∀ {kpRegions : List RegionVar} {allowAny : Bool} {v : Val} {τ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested r kpRegions allowAny v τ dir nest projs pipe →
      giveBackDataTy? [r] τ = none →
      dir.flatMap activeBorrowMutTys = [] := by
  intro kpRegions allowAny v τ dir nest projs pipe hpi hg
  induction hpi with
  | base h => exact projInput_dir_eq_nil_of_giveBack_none h hg
  | pair _ _ iha ihb =>
    unfold giveBackDataTy? combinePairBackTy at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    rw [List.flatMap_append, iha hga, ihb hgb, List.nil_append]
  | sumLeft _ _ _ iha =>
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    exact iha hga
  | sumRight _ _ _ ihb =>
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    exact ihb hgb
  | @mutNested _ _ _ ρ' _ _ _ _ _ _ _ _ _ =>
    dsimp only [giveBackDataTy?] at hg
    by_cases hrr : (r == ρ') = Bool.true
    · have hc : ([r].contains ρ') = Bool.true := by simp [beq_iff_eq.mp hrr]
      rw [hc] at hg; cases hg
    · have hrf : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr hrr
      simp [hrf]
  | symProjInner _ _ _ _ => rfl

theorem projInputNested_noMutProjBorrows_of_giveBack_none {r : RegionVar} :
    ∀ {kpRegions : List RegionVar} {allowAny : Bool} {v : Val} {τ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested r kpRegions allowAny v τ dir nest projs pipe →
      τ.hasNestedMut = Bool.false →
      giveBackDataTy? [r] τ = none →
      ∀ p ∈ projs, p.isProjBorrows = Bool.false ∨
        ∃ σ τ_p R, p = .projBorrows σ τ_p R ∧ giveBackDataTy? R τ_p = none := by
  intro kpRegions allowAny v τ dir nest projs pipe hpi hnn hg p hp
  induction hpi with
  | base h => exact projInput_noMutProjBorrows_of_giveBack_none h hg p hp
  | pair _ _ iha ihb =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    unfold giveBackDataTy? combinePairBackTy at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    rcases List.mem_append.mp hp with hp0 | hp1
    · exact iha hnn.1 hga hp0
    · exact ihb hnn.2 hgb hp1
  | sumLeft _ _ _ iha =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    exact iha hnn.1 hga hp
  | sumRight _ _ _ ihb =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    unfold giveBackDataTy? at hg
    cases hga : giveBackDataTy? [r] _ <;> cases hgb : giveBackDataTy? [r] _ <;>
      rw [hga, hgb] at hg <;> try cases hg
    exact ihb hnn.2 hgb hp
  | mutNested hbor hflat _ _ _ => simp [Ty.hasNestedMut, hbor, hflat] at hnn
  | symProjInner _ _ _ _ =>
    simp only [List.mem_singleton] at hp; rw [hp]; exact .inr ⟨_, _, _, rfl, hg⟩

private theorem giveBackDataTy?_singleton_eq_none_of_containsRegion_false {r : RegionVar}
    {τ : Ty} (h : τ.containsRegion r = Bool.false) : giveBackDataTy? [r] τ = none :=
  giveBackDataTy?_eq_none_of_containsAnyRegion_false (R := [r]) (by simp [Ty.containsAnyRegion, h])

private theorem subHasMutAt_false_of_giveBack_none {r : RegionVar} :
    ∀ (v : Val) (τ : Ty), giveBackDataTy? [r] τ = none →
      subHasConcreteMutAt r v τ = Bool.false ∧ subHasSymMutAt r v τ = Bool.false := by
  intro v τ hg
  induction v generalizing τ with
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      unfold giveBackDataTy? combinePairBackTy at hg
      cases hga : giveBackDataTy? [r] τ₀ <;> cases hgb : giveBackDataTy? [r] τ₁ <;>
        rw [hga, hgb] at hg <;> try cases hg
      obtain ⟨hc0, hs0⟩ := ih₀ τ₀ hga
      obtain ⟨hc1, hs1⟩ := ih₁ τ₁ hgb
      exact ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hs0, hs1]⟩
    | _ => simp [subHasConcreteMutAt, subHasSymMutAt, hg]
  | symB _ _ => simp [subHasConcreteMutAt, subHasSymMutAt, hg]
  | lit _ | rawPtr _ _ _ | left _ _ | right _ _ | bot _ | loanMut _ _ | borrowMut _ _
  | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [subHasConcreteMutAt, subHasSymMutAt, hg]

private theorem absMutBorrowOutputsWithKPNested_single_plain {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S_sym : SymCtx} {ctx : NestedResCtx GF} {allProjs : List AbsProj}
    {ℓ : Loan} {τ_leaf : Ty} {hv : DataVal}
    (hnb : τ_leaf.hasBorrows = Bool.false)
    (hkp : absProjKeyPresFor? ℓ allProjs = none) :
    (iprop(∃ v_in_llbc : LLBC.Val,
      ⌜τ_leaf.hasBorrows = Bool.false ∧ OwnPlainValTy τ_leaf v_in_llbc hv⌝ ∗
      (L ℓ ↦mut[γt] v_in_llbc))) ⊢
      absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx allProjs [(ℓ, τ_leaf)] [hv] := by
  dsimp only [absMutBorrowOutputsWithKPNested]
  rw [hkp]
  have hn : isNestedMutSlot τ_leaf = Bool.false := by simp [isNestedMutSlot, hnb]
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨%vin, %hp, Hpt⟩
  isplitl [Hpt]
  · iexists vin; iframe Hpt; ipureintro; exact hp.2
  · ipureintro; trivial

private theorem projInput_inner_mutProj_match {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions kpRegions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {allowAny : Bool} {v_in : Val} {τ_in : Ty} {v_in_llbc : LLBC.Val}
      {innerDir : List Val} {innerProjs : List AbsProj},
      WellTypedArgNested Ω regions kpRegions allowAny v_in τ_in →
      WellTypedArgLLBCFacts L S_sym τ_in v_in v_in_llbc →
      τ_in.flatMut = Bool.true →
      τ_in.noNestedMutInSum = Bool.true →
      τ_in.noDualMutPairAt r = Bool.true →
      ProjInput r kpRegions v_in τ_in innerDir innerProjs →
      (giveBackDataTy? [r] τ_in = none →
        subHasConcreteMutAt r v_in τ_in = Bool.false ∧
        subHasSymMutAt r v_in τ_in = Bool.false ∧
        innerDir.flatMap activeBorrowMutTys = [] ∧
        innerProjs.filterMap AbsProj.projBorrowsSlotData? = [] ∧
        ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym innerProjs [])) ∧
      (∀ dty, giveBackDataTy? [r] τ_in = some dty →
        (subHasConcreteMutAt r v_in τ_in = Bool.true ∧
         subHasSymMutAt r v_in τ_in = Bool.false ∧
         innerProjs.filterMap AbsProj.projBorrowsSlotData? = [] ∧
         ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym innerProjs []) ∧
         (innerDir.flatMap activeBorrowMutTys).length = 1 ∧
         (∀ p ∈ innerDir.flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
         (∀ (ctx : NestedResCtx GF) allProjs hv,
           (∀ p ∈ innerDir.flatMap activeBorrowMutTys, absProjKeyPresFor? p.1 allProjs = none) →
           ProjResMut (GF := GF) γt [r] τ_in v_in_llbc hv ⊢
             absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx allProjs
               (innerDir.flatMap activeBorrowMutTys) [hv])) ∨
        (subHasConcreteMutAt r v_in τ_in = Bool.false ∧
         subHasSymMutAt r v_in τ_in = Bool.true ∧
         innerDir.flatMap activeBorrowMutTys = [] ∧
         (innerProjs.filterMap AbsProj.projBorrowsSlotData?).length = 1 ∧
         (∀ hv, ProjResMut (GF := GF) γt [r] τ_in v_in_llbc hv ⊢
           absProjMutOutputs (GF := GF) γt S_sym innerProjs [hv]))) := by
  intro allowAny v_in τ_in v_in_llbc innerDir innerProjs hwt hfacts hflat hnsum hclean hpi
  induction hpi generalizing allowAny v_in_llbc with
  | @ignore v_ig τ_ig hnoReg =>
    have hg := giveBackDataTy?_singleton_eq_none_of_containsRegion_false hnoReg
    obtain ⟨hsc, hss⟩ := subHasMutAt_false_of_giveBack_none v_ig τ_ig hg
    exact ⟨fun _ => ⟨hsc, hss, rfl, rfl, .rfl⟩, fun _ h => by rw [hg] at h; cases h⟩
  | @pair v₀ v₁ τ₀ τ₁ dir₀ dir₁ ps₀ ps₁ h₀ h₁ ih₀ ih₁ =>
    simp only [Ty.flatMut, Ty.noNestedMutInSum, Bool.and_eq_true] at hflat hnsum
    dsimp only [Ty.noDualMutPairAt] at hclean
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hclean
    have pairComb :
        ∀ (hw₀ : WellTypedArgNested Ω regions kpRegions allowAny v₀ τ₀)
          (hw₁ : WellTypedArgNested Ω regions kpRegions allowAny v₁ τ₁),
          (giveBackDataTy? [r] (.pair τ₀ τ₁) = none →
            subHasConcreteMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
            subHasSymMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
            (dir₀ ++ dir₁).flatMap activeBorrowMutTys = [] ∧
            (ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData? = [] ∧
            ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) [])) ∧
          (∀ dty, giveBackDataTy? [r] (.pair τ₀ τ₁) = some dty →
            (subHasConcreteMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.true ∧
             subHasSymMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
             (ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData? = [] ∧
             ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) []) ∧
             ((dir₀ ++ dir₁).flatMap activeBorrowMutTys).length = 1 ∧
             (∀ p ∈ (dir₀ ++ dir₁).flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
             (∀ (ctx : NestedResCtx GF) allProjs hv,
               (∀ p ∈ (dir₀ ++ dir₁).flatMap activeBorrowMutTys, absProjKeyPresFor? p.1 allProjs = none) →
               ProjResMut (GF := GF) γt [r] (.pair τ₀ τ₁) v_in_llbc hv ⊢
                 absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx allProjs
                   ((dir₀ ++ dir₁).flatMap activeBorrowMutTys) [hv])) ∨
            (subHasConcreteMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
             subHasSymMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.true ∧
             (dir₀ ++ dir₁).flatMap activeBorrowMutTys = [] ∧
             ((ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData?).length = 1 ∧
             (∀ hv, ProjResMut (GF := GF) γt [r] (.pair τ₀ τ₁) v_in_llbc hv ⊢
               absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) [hv]))) := by
      intro hw₀ hw₁
      obtain ⟨v0, v1, rfl, hf0, hf1⟩ := hfacts
      obtain ⟨hn0, hs0⟩ := ih₀ hw₀ hf0 hflat.1 hnsum.1 hclean.1.2
      obtain ⟨hn1, hs1⟩ := ih₁ hw₁ hf1 hflat.2 hnsum.2 hclean.2
      refine ⟨fun hg => ?_, fun dty hg => ?_⟩
      · unfold giveBackDataTy? combinePairBackTy at hg
        cases hga : giveBackDataTy? [r] τ₀ <;> cases hgb : giveBackDataTy? [r] τ₁ <;>
          rw [hga, hgb] at hg <;> try cases hg
        obtain ⟨hc0, hsym0, hd0, hf0', he0⟩ := hn0 hga
        obtain ⟨hc1, hsym1, hd1, hf1', he1⟩ := hn1 hgb
        refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
          by simp [List.flatMap_append, hd0, hd1],
          by simp [List.filterMap_append, hf0', hf1'], ?_⟩
        have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
          (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
        exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
      · unfold giveBackDataTy? combinePairBackTy at hg
        cases hga : giveBackDataTy? [r] τ₀ <;> cases hgb : giveBackDataTy? [r] τ₁ <;>
          rw [hga, hgb] at hg <;> try cases hg
        · obtain ⟨hc0, hsym0, hd0, hf0', he0⟩ := hn0 hga
          rcases hs1 dty hgb with ⟨hc1, hsym1, hf1', he1, hl1, hm1, hk1⟩ | ⟨hc1, hsym1, hd1, hf1', he1⟩
          · left
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.filterMap_append, hf0', hf1'], ?_, by simp [List.flatMap_append, hd0, hl1],
              fun p hp => by rw [List.flatMap_append, hd0] at hp; exact hm1 p hp, fun ctx allProjs hv hall => ?_⟩
            · have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
              exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
            · rw [List.flatMap_append, hd0, List.nil_append] at hall ⊢
              dsimp only [ProjResMut]; rw [hga, hgb]
              exact hk1 ctx allProjs hv hall
          · right
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.flatMap_append, hd0, hd1],
              by simp [List.filterMap_append, hf0', hf1'], fun hv => ?_⟩
            dsimp only [ProjResMut]; rw [hga, hgb]
            have := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
              (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := [hv]) (by rw [hf0']; rfl)
            exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 (he1 hv)).trans this.mpr)
        · obtain ⟨hc1, hsym1, hd1, hf1', he1⟩ := hn1 hgb
          rcases hs0 dty hga with ⟨hc0, hsym0, hf0', he0, hl0, hm0, hk0⟩ | ⟨hc0, hsym0, hd0, hf0', he0⟩
          · left
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.filterMap_append, hf0', hf1'], ?_, by simp [List.flatMap_append, hl0, hd1],
              fun p hp => by rw [List.flatMap_append, hd1, List.append_nil] at hp; exact hm0 p hp,
              fun ctx allProjs hv hall => ?_⟩
            · have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
              exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
            · rw [List.flatMap_append, hd1, List.append_nil] at hall ⊢
              dsimp only [ProjResMut]; rw [hga, hgb]
              exact hk0 ctx allProjs hv hall
          · right
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.flatMap_append, hd0, hd1],
              by simp [List.filterMap_append, hf0', hf1'], fun hv => ?_⟩
            dsimp only [ProjResMut]; rw [hga, hgb]
            have := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
              (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := [hv]) (hvs₁ := []) (by rw [hf0']; rfl)
            exact BI.sep_emp.mpr.trans ((BI.sep_mono (he0 hv) he1).trans this.mpr)
        · rcases hclean.1.1 with hna | hnb
          · simp [hga] at hna
          · simp [hgb] at hnb
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb
        obtain ⟨hsc, hss⟩ := subHasMutAt_false_of_giveBack_none (.pair v₀ v₁) (.pair τ₀ τ₁) hg
        obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
          (S_sym := S_sym) (projInput_noMutProjBorrows_of_giveBack_none (.pair h₀ h₁) hg)
        exact ⟨fun _ => ⟨hsc, hss, projInput_dir_eq_nil_of_giveBack_none (.pair h₀ h₁) hg, hf, hent⟩,
          fun _ h => by rw [hg] at h; cases h⟩
      | pair hw₀ hw₁ => exact pairComb (.base hw₀) (.base hw₁)
    | pair hw₀ hw₁ => exact pairComb hw₀ hw₁
  | @sumLeft _ _ τ₀ τ₁ _ _ h_s heq₁ hnm _ =>
    have hg : giveBackDataTy? [r] (.sum τ₀ τ₁) = none := hnm
    have hpi' : ProjInput r kpRegions _ (.sum τ₀ τ₁) _ _ := .sumLeft h_s heq₁ hnm
    obtain ⟨hsc, hss⟩ := subHasMutAt_false_of_giveBack_none _ _ hg
    obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
      (S_sym := S_sym) (projInput_noMutProjBorrows_of_giveBack_none hpi' hg)
    exact ⟨fun _ => ⟨hsc, hss, projInput_dir_eq_nil_of_giveBack_none hpi' hg, hf, hent⟩,
      fun _ h => by rw [hg] at h; cases h⟩
  | @sumRight _ _ τ₀ τ₁ _ _ h_s heq₀ hnm _ =>
    have hg : giveBackDataTy? [r] (.sum τ₀ τ₁) = none := hnm
    have hpi' : ProjInput r kpRegions _ (.sum τ₀ τ₁) _ _ := .sumRight h_s heq₀ hnm
    obtain ⟨hsc, hss⟩ := subHasMutAt_false_of_giveBack_none _ _ hg
    obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
      (S_sym := S_sym) (projInput_noMutProjBorrows_of_giveBack_none hpi' hg)
    exact ⟨fun _ => ⟨hsc, hss, projInput_dir_eq_nil_of_giveBack_none hpi' hg, hf, hent⟩,
      fun _ h => by rw [hg] at h; cases h⟩
  | shared _ =>
    exact ⟨fun _ => ⟨rfl, rfl, by simp [activeBorrowMutTys], rfl, .rfl⟩,
      fun _ h => by simp [giveBackDataTy?] at h⟩
  | sharedOpaque _ _ _ _ =>
    exact ⟨fun _ => ⟨rfl, rfl, by split <;> simp [activeBorrowMutTys], rfl, .rfl⟩,
      fun _ h => by simp [giveBackDataTy?] at h⟩
  | @«mut» ℓ v_leaf τ_leaf _ =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    obtain ⟨vin, rfl, _⟩ := hfacts
    have hc : ([r].contains r) = Bool.true := by simp
    refine ⟨fun hg => (by dsimp only [giveBackDataTy?] at hg; rw [hc] at hg; cases hg),
      fun dty _ => .inl ?_⟩
    refine ⟨?_, rfl, rfl, .rfl, rfl, ?_, fun ctx allProjs hv hall => ?_⟩
    · dsimp only [subHasConcreteMutAt, giveBackDataTy?]; rw [hc]; rfl
    · simp only [activeBorrowMutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_singleton, forall_eq, isNestedMutSlot, Bool.and_eq_false_iff, Val.ty]
      exact .inl hflat
    · dsimp only [ProjResMut]; rw [hc]
      have hall' : absProjKeyPresFor? ℓ allProjs = none :=
        hall (ℓ, (Val.ignored τ_leaf).ty) (by simp [activeBorrowMutTys])
      simpa [activeBorrowMutTys, Val.ty] using absMutBorrowOutputsWithKPNested_single_plain hflat hall'
  | @mutKeyPres _ _ _ _ _ _ _ _ hbor => simp [Ty.flatMut, hbor] at hflat
  | @symProj σ τ_sv τ hreg _ _ =>
    have ⟨shrOrig, _, hS, _⟩ : ∃ shrOrig hv_sb,
        S_sym σ = some (.owned v_in_llbc shrOrig) ∧
          SymShrTokMatch shrOrig (symShrLeaves τ_sv v_in_llbc hv_sb) := by
      cases τ <;> exact hfacts
    refine ⟨fun hg => ?_, fun dty hg => .inr ?_⟩
    · obtain ⟨hsc, hss⟩ := subHasMutAt_false_of_giveBack_none (.symB σ τ_sv) τ hg
      refine ⟨hsc, hss, rfl, by simp [AbsProj.projBorrowsSlotData?, hg], ?_⟩
      dsimp only [absProjMutOutputs]; simp only [hg]; exact .rfl
    · refine ⟨rfl, ?_, rfl, by simp [AbsProj.projBorrowsSlotData?, hg], fun hv => ?_⟩
      · dsimp only [subHasSymMutAt]; simp [hg]
      · dsimp only [absProjMutOutputs]; simp only [hg, projMutAtom, hS]; exact BI.sep_emp.mpr

private theorem projInputNested_inner_mutProj_match {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions kpRegions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {allowAny : Bool} {v_in : Val} {τ_in : Ty} {v_in_llbc : LLBC.Val}
      {innerDir innerNest : List Val} {innerProjs pipeInner : List AbsProj},
      WellTypedArgNested Ω regions kpRegions allowAny v_in τ_in →
      WellTypedArgLLBCFacts L S_sym τ_in v_in v_in_llbc →
      τ_in.hasNestedMut = Bool.false →
      τ_in.flatMut = Bool.true →
      τ_in.noNestedMutInSum = Bool.true →
      τ_in.noDualMutPairAt r = Bool.true →
      ProjInputNested r kpRegions allowAny v_in τ_in innerDir innerNest innerProjs pipeInner →
      (giveBackDataTy? [r] τ_in = none →
        subHasConcreteMutAt r v_in τ_in = Bool.false ∧
        subHasSymMutAt r v_in τ_in = Bool.false ∧
        innerDir.flatMap activeBorrowMutTys = [] ∧
        innerProjs.filterMap AbsProj.projBorrowsSlotData? = [] ∧
        ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym innerProjs [])) ∧
      (∀ dty, giveBackDataTy? [r] τ_in = some dty →
        (subHasConcreteMutAt r v_in τ_in = Bool.true ∧
         subHasSymMutAt r v_in τ_in = Bool.false ∧
         innerProjs.filterMap AbsProj.projBorrowsSlotData? = [] ∧
         ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym innerProjs []) ∧
         (innerDir.flatMap activeBorrowMutTys).length = 1 ∧
         (∀ p ∈ innerDir.flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
         (∀ (ctx : NestedResCtx GF) allProjs hv,
           (∀ p ∈ innerDir.flatMap activeBorrowMutTys, absProjKeyPresFor? p.1 allProjs = none) →
           ProjResMut (GF := GF) γt [r] τ_in v_in_llbc hv ⊢
             absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx allProjs
               (innerDir.flatMap activeBorrowMutTys) [hv])) ∨
        (subHasConcreteMutAt r v_in τ_in = Bool.false ∧
         subHasSymMutAt r v_in τ_in = Bool.true ∧
         innerDir.flatMap activeBorrowMutTys = [] ∧
         (innerProjs.filterMap AbsProj.projBorrowsSlotData?).length = 1 ∧
         (∀ hv, ProjResMut (GF := GF) γt [r] τ_in v_in_llbc hv ⊢
           absProjMutOutputs (GF := GF) γt S_sym innerProjs [hv]))) := by
  intro allowAny v_in τ_in v_in_llbc innerDir innerNest innerProjs pipeInner hwt hfacts hnn hflat hnsum hclean hpi
  induction hpi generalizing v_in_llbc with
  | base hb => exact projInput_inner_mutProj_match hwt hfacts hflat hnsum hclean hb
  | @pair allowAny' v₀ v₁ τ₀ τ₁ dir₀ dir₁ _ _ ps₀ ps₁ _ _ h₀ h₁ ih₀ ih₁ =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    simp only [Ty.flatMut, Ty.noNestedMutInSum, Bool.and_eq_true] at hflat hnsum
    dsimp only [Ty.noDualMutPairAt] at hclean
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hclean
    have pairComb :
        ∀ (hw₀ : WellTypedArgNested Ω regions kpRegions allowAny' v₀ τ₀)
          (hw₁ : WellTypedArgNested Ω regions kpRegions allowAny' v₁ τ₁),
          (giveBackDataTy? [r] (.pair τ₀ τ₁) = none →
            subHasConcreteMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
            subHasSymMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
            (dir₀ ++ dir₁).flatMap activeBorrowMutTys = [] ∧
            (ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData? = [] ∧
            ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) [])) ∧
          (∀ dty, giveBackDataTy? [r] (.pair τ₀ τ₁) = some dty →
            (subHasConcreteMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.true ∧
             subHasSymMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
             (ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData? = [] ∧
             ((emp : IProp GF) ⊢ absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) []) ∧
             ((dir₀ ++ dir₁).flatMap activeBorrowMutTys).length = 1 ∧
             (∀ p ∈ (dir₀ ++ dir₁).flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
             (∀ (ctx : NestedResCtx GF) allProjs hv,
               (∀ p ∈ (dir₀ ++ dir₁).flatMap activeBorrowMutTys, absProjKeyPresFor? p.1 allProjs = none) →
               ProjResMut (GF := GF) γt [r] (.pair τ₀ τ₁) v_in_llbc hv ⊢
                 absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx allProjs
                   ((dir₀ ++ dir₁).flatMap activeBorrowMutTys) [hv])) ∨
            (subHasConcreteMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.false ∧
             subHasSymMutAt r (.pair v₀ v₁) (.pair τ₀ τ₁) = Bool.true ∧
             (dir₀ ++ dir₁).flatMap activeBorrowMutTys = [] ∧
             ((ps₀ ++ ps₁).filterMap AbsProj.projBorrowsSlotData?).length = 1 ∧
             (∀ hv, ProjResMut (GF := GF) γt [r] (.pair τ₀ τ₁) v_in_llbc hv ⊢
               absProjMutOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) [hv]))) := by
      intro hw₀ hw₁
      obtain ⟨v0, v1, rfl, hf0, hf1⟩ := hfacts
      obtain ⟨hn0, hs0⟩ := ih₀ hw₀ hf0 hnn.1 hflat.1 hnsum.1 hclean.1.2
      obtain ⟨hn1, hs1⟩ := ih₁ hw₁ hf1 hnn.2 hflat.2 hnsum.2 hclean.2
      refine ⟨fun hg => ?_, fun dty hg => ?_⟩
      · unfold giveBackDataTy? combinePairBackTy at hg
        cases hga : giveBackDataTy? [r] τ₀ <;> cases hgb : giveBackDataTy? [r] τ₁ <;>
          rw [hga, hgb] at hg <;> try cases hg
        obtain ⟨hc0, hsym0, hd0, hf0', he0⟩ := hn0 hga
        obtain ⟨hc1, hsym1, hd1, hf1', he1⟩ := hn1 hgb
        refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
          by simp [List.flatMap_append, hd0, hd1],
          by simp [List.filterMap_append, hf0', hf1'], ?_⟩
        have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
          (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
        exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
      · unfold giveBackDataTy? combinePairBackTy at hg
        cases hga : giveBackDataTy? [r] τ₀ <;> cases hgb : giveBackDataTy? [r] τ₁ <;>
          rw [hga, hgb] at hg <;> try cases hg
        · obtain ⟨hc0, hsym0, hd0, hf0', he0⟩ := hn0 hga
          rcases hs1 dty hgb with ⟨hc1, hsym1, hf1', he1, hl1, hm1, hk1⟩ | ⟨hc1, hsym1, hd1, hf1', he1⟩
          · left
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.filterMap_append, hf0', hf1'], ?_, by simp [List.flatMap_append, hd0, hl1],
              fun p hp => by rw [List.flatMap_append, hd0] at hp; exact hm1 p hp, fun ctx allProjs hv hall => ?_⟩
            · have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
              exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
            · rw [List.flatMap_append, hd0, List.nil_append] at hall ⊢
              dsimp only [ProjResMut]; rw [hga, hgb]
              exact hk1 ctx allProjs hv hall
          · right
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.flatMap_append, hd0, hd1],
              by simp [List.filterMap_append, hf0', hf1'], fun hv => ?_⟩
            dsimp only [ProjResMut]; rw [hga, hgb]
            have := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
              (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := [hv]) (by rw [hf0']; rfl)
            exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 (he1 hv)).trans this.mpr)
        · obtain ⟨hc1, hsym1, hd1, hf1', he1⟩ := hn1 hgb
          rcases hs0 dty hga with ⟨hc0, hsym0, hf0', he0, hl0, hm0, hk0⟩ | ⟨hc0, hsym0, hd0, hf0', he0⟩
          · left
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.filterMap_append, hf0', hf1'], ?_, by simp [List.flatMap_append, hl0, hd1],
              fun p hp => by rw [List.flatMap_append, hd1, List.append_nil] at hp; exact hm0 p hp,
              fun ctx allProjs hv hall => ?_⟩
            · have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
                (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := []) (hvs₁ := []) (by rw [hf0']; rfl)
              exact BI.emp_sep.mpr.trans ((BI.sep_mono he0 he1).trans happ.mpr)
            · rw [List.flatMap_append, hd1, List.append_nil] at hall ⊢
              dsimp only [ProjResMut]; rw [hga, hgb]
              exact hk0 ctx allProjs hv hall
          · right
            refine ⟨by simp [subHasConcreteMutAt, hc0, hc1], by simp [subHasSymMutAt, hsym0, hsym1],
              by simp [List.flatMap_append, hd0, hd1],
              by simp [List.filterMap_append, hf0', hf1'], fun hv => ?_⟩
            dsimp only [ProjResMut]; rw [hga, hgb]
            have := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
              (ps₀ := ps₀) (ps₁ := ps₁) (hvs₀ := [hv]) (hvs₁ := []) (by rw [hf0']; rfl)
            exact BI.sep_emp.mpr.trans ((BI.sep_mono (he0 hv) he1).trans this.mpr)
        · rcases hclean.1.1 with hna | hnb
          · simp [hga] at hna
          · simp [hgb] at hnb
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb
        obtain ⟨hsc, hss⟩ := subHasMutAt_false_of_giveBack_none (.pair v₀ v₁) (.pair τ₀ τ₁) hg
        obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
          (S_sym := S_sym) (projInputNested_noMutProjBorrows_of_giveBack_none (.pair h₀ h₁)
            (hasNestedMut_false_of_hasBorrows_false _ hnb) hg)
        exact ⟨fun _ => ⟨hsc, hss, projInputNested_dir_eq_nil_of_giveBack_none (.pair h₀ h₁) hg, hf, hent⟩,
          fun _ h => by rw [hg] at h; cases h⟩
      | pair hw₀ hw₁ => exact pairComb (.base hw₀) (.base hw₁)
    | pair hw₀ hw₁ => exact pairComb hw₀ hw₁
  | @sumLeft _ _ _ τ₀ τ₁ _ _ _ _ h_s heq₁ hnm _ =>
    have hg : giveBackDataTy? [r] (.sum τ₀ τ₁) = none := hnm
    have hpi' : ProjInputNested r kpRegions _ _ (.sum τ₀ τ₁) _ _ _ _ := .sumLeft h_s heq₁ hnm
    obtain ⟨hsc, hss⟩ := subHasMutAt_false_of_giveBack_none _ _ hg
    obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
      (S_sym := S_sym) (projInputNested_noMutProjBorrows_of_giveBack_none hpi' hnn hg)
    exact ⟨fun _ => ⟨hsc, hss, projInputNested_dir_eq_nil_of_giveBack_none hpi' hg, hf, hent⟩,
      fun _ h => by rw [hg] at h; cases h⟩
  | @sumRight _ _ _ τ₀ τ₁ _ _ _ _ h_s heq₀ hnm _ =>
    have hg : giveBackDataTy? [r] (.sum τ₀ τ₁) = none := hnm
    have hpi' : ProjInputNested r kpRegions _ _ (.sum τ₀ τ₁) _ _ _ _ := .sumRight h_s heq₀ hnm
    obtain ⟨hsc, hss⟩ := subHasMutAt_false_of_giveBack_none _ _ hg
    obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
      (S_sym := S_sym) (projInputNested_noMutProjBorrows_of_giveBack_none hpi' hnn hg)
    exact ⟨fun _ => ⟨hsc, hss, projInputNested_dir_eq_nil_of_giveBack_none hpi' hg, hf, hent⟩,
      fun _ h => by rw [hg] at h; cases h⟩
  | mutNested hbor hflat_in _ _ _ => simp [Ty.hasNestedMut, hbor, hflat_in] at hnn
  | @symProjInner σ τ_sv τ hreg _ _ _ =>
    have ⟨shrOrig, _, hS, _⟩ : ∃ shrOrig hv_sb,
        S_sym σ = some (.owned v_in_llbc shrOrig) ∧
          SymShrTokMatch shrOrig (symShrLeaves τ_sv v_in_llbc hv_sb) := by
      cases hwt with
      | base hb =>
        cases hb with
        | symbolic _ hplain _ _ => simp [Val.isPlainVal] at hplain
        | symProj _ _ _ _ _ _ _ => cases τ <;> exact hfacts
      | symProjInner _ _ _ _ _ _ => cases τ <;> exact hfacts
    refine ⟨fun hg => ?_, fun dty hg => .inr ?_⟩
    · obtain ⟨hsc, hss⟩ := subHasMutAt_false_of_giveBack_none (.symB σ τ_sv) τ hg
      refine ⟨hsc, hss, rfl, by simp [AbsProj.projBorrowsSlotData?, hg], ?_⟩
      dsimp only [absProjMutOutputs]; simp only [hg]; exact .rfl
    · refine ⟨rfl, ?_, rfl, by simp [AbsProj.projBorrowsSlotData?, hg], fun hv => ?_⟩
      · dsimp only [subHasSymMutAt]; simp [hg]
      · dsimp only [absProjMutOutputs]; simp only [hg, projMutAtom, hS]; exact BI.sep_emp.mpr

private theorem llbcNestedParamMutSlotsAt_eq_nil_of_wellTypedArg {Ω : LLBCSharp.State}
    {regions kpRegions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {v_llbc : LLBC.Val},
      WellTypedArg Ω regions kpRegions v τ →
      WellTypedArgLLBCFacts L S_sym τ v v_llbc →
      τ.noNestedMutInSum = Bool.true →
      (τ.hasNestedMut = Bool.true → kpRegions = []) →
      llbcNestedParamMutSlotsAt r τ v_llbc = [] := by
  intro v τ v_llbc hwt hfacts hnsum hkp_clean
  induction hwt generalizing v_llbc with
  | symbolic hnb _ _ _ =>
    exact llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false (hasNestedMut_false_of_hasBorrows_false _ hnb)
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hnsum
    obtain ⟨v0, v1, rfl, hf0, hf1⟩ := hfacts
    simp [llbcNestedParamMutSlotsAt,
      ih₀ hf0 hnsum.1 (fun h => hkp_clean (by simp [Ty.hasNestedMut, h])),
      ih₁ hf1 hnsum.2 (fun h => hkp_clean (by simp [Ty.hasNestedMut, h]))]
  | sumLeft _ _ | sumRight _ _ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    exact llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false
      (by simp [Ty.hasNestedMut, hnsum.1.1.1, hnsum.1.1.2])
  | shared _ _ | sharedOpaque _ _ _ _ _ _ => rfl
  | «mut» _ hnb _ _ _ =>
    obtain ⟨_, rfl, _⟩ := hfacts
    simp [llbcNestedParamMutSlotsAt, hnb]
  | mutKeyPres _ hne _ _ hflat hbor _ _ _ _ _ =>
    exact absurd (hkp_clean (by simp [Ty.hasNestedMut, hbor, hflat])) hne
  | symProj _ hflat _ _ _ _ _ =>
    exact llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false
      (hasNestedMut_eq_false_of_flatMut_noSum hflat hnsum)

/-- Concrete nested mutable-borrow slots in `(τ, v, v_llbc)` at inner region `r`. -/
def llbcNestedParamMutSlotsConcrete (r : RegionVar) :
    Ty → Val → LLBC.Val → List (Ty × LLBC.Val)
  | .pair τ₀ τ₁, .pair v₀ v₁, .pair l₀ l₁ =>
      llbcNestedParamMutSlotsConcrete r τ₀ v₀ l₀ ++ llbcNestedParamMutSlotsConcrete r τ₁ v₁ l₁
  | .refMut ρ' τ_in, .borrowMut _ v_in, .borrowMut _ l_in =>
      if ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r then
        if (giveBackDataTy? [r] τ_in).isSome && subHasConcreteMutAt r v_in τ_in then
          [(τ_in, l_in)]
        else []
      else []
  | _, _, _ => []

/-- Symbolic nested mutable-borrow slots in `(τ, v, v_llbc)` at inner region `r`. -/
def llbcNestedParamMutSlotsSym (r : RegionVar) :
    Ty → Val → LLBC.Val → List (Ty × LLBC.Val)
  | .pair τ₀ τ₁, .pair v₀ v₁, .pair l₀ l₁ =>
      llbcNestedParamMutSlotsSym r τ₀ v₀ l₀ ++ llbcNestedParamMutSlotsSym r τ₁ v₁ l₁
  | .refMut ρ' τ_in, .borrowMut _ v_in, .borrowMut _ l_in =>
      if ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r then
        if (giveBackDataTy? [r] τ_in).isSome && subHasSymMutAt r v_in τ_in then
          [(τ_in, l_in)]
        else []
      else []
  | _, _, _ => []

private theorem llbcNestedParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false {r : RegionVar} :
    ∀ (τ : Ty) (v : Val) (v_llbc : LLBC.Val),
      valHasConcreteNestedMutAt r v τ = Bool.false →
      llbcNestedParamMutSlotsConcrete r τ v v_llbc = []
  | τ, v, v_llbc, h => by
    cases τ <;> cases v <;> cases v_llbc <;> try rfl
    case pair.pair.pair τ₀ τ₁ v₀ v₁ l₀ l₁ =>
      simp only [valHasConcreteNestedMutAt, Bool.or_eq_false_iff] at h
      simp [llbcNestedParamMutSlotsConcrete,
        llbcNestedParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false τ₀ v₀ l₀ h.1,
        llbcNestedParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false τ₁ v₁ l₁ h.2]
    case refMut.borrowMut.borrowMut ρ' τ_in _ v_in _ l_in =>
      dsimp only [valHasConcreteNestedMutAt] at h
      dsimp only [llbcNestedParamMutSlotsConcrete]
      split at h <;> rename_i hcond
      · simp only [hcond, ↓reduceIte, h, Bool.and_false, Bool.false_eq_true]
      · simp [hcond]

private theorem llbcNestedParamMutSlotsSym_eq_nil_of_valHasSym_false {r : RegionVar} :
    ∀ (τ : Ty) (v : Val) (v_llbc : LLBC.Val),
      valHasSymNestedMutAt r v τ = Bool.false →
      llbcNestedParamMutSlotsSym r τ v v_llbc = []
  | τ, v, v_llbc, h => by
    cases τ <;> cases v <;> cases v_llbc <;> try rfl
    case pair.pair.pair τ₀ τ₁ v₀ v₁ l₀ l₁ =>
      simp only [valHasSymNestedMutAt, Bool.or_eq_false_iff] at h
      simp [llbcNestedParamMutSlotsSym,
        llbcNestedParamMutSlotsSym_eq_nil_of_valHasSym_false τ₀ v₀ l₀ h.1,
        llbcNestedParamMutSlotsSym_eq_nil_of_valHasSym_false τ₁ v₁ l₁ h.2]
    case refMut.borrowMut.borrowMut ρ' τ_in _ v_in _ l_in =>
      dsimp only [valHasSymNestedMutAt] at h
      dsimp only [llbcNestedParamMutSlotsSym]
      split at h <;> rename_i hcond
      · simp only [hcond, ↓reduceIte, h, Bool.and_false, Bool.false_eq_true]
      · simp [hcond]

private theorem llbcNestedParamMutSlotsAt_eq_nil_of_tys_nil {r : RegionVar} :
    ∀ (τ : Ty) (v_llbc : LLBC.Val),
      τ.nestedMutInnerDataTysAt r = [] → llbcNestedParamMutSlotsAt r τ v_llbc = [] := by
  intro τ; induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc h; cases v_llbc with
    | pair v₀ v₁ =>
      simp only [Ty.nestedMutInnerDataTysAt, List.append_eq_nil_iff] at h
      simp [llbcNestedParamMutSlotsAt, ih₀ v₀ h.1, ih₁ v₁ h.2]
    | _ => rfl
  | refMut ρ' τ_in _ =>
    intro v_llbc h; cases v_llbc with
    | borrowMut _ l_in =>
      dsimp only [Ty.nestedMutInnerDataTysAt] at h
      dsimp only [llbcNestedParamMutSlotsAt]
      split at h <;> rename_i hcond
      · have : (giveBackDataTy? [r] τ_in).isSome = Bool.false := by
          cases hgb : giveBackDataTy? [r] τ_in <;> simp [hgb] at h ⊢
        simp [hcond, this]
      · simp [hcond]
    | _ => rfl
  | _ => intro _ _; rfl

private theorem valHasConcreteNestedMutAt_false_of_hasNestedMut_false {r : RegionVar} :
    ∀ (τ : Ty) (v : Val), τ.hasNestedMut = Bool.false → valHasConcreteNestedMutAt r v τ = Bool.false := by
  intro τ; induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hn; cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn
      simp [valHasConcreteNestedMutAt, ih₀ v₀ hn.1, ih₁ v₁ hn.2]
    | _ => rfl
  | refMut ρ' τ_in _ =>
    intro v hn; cases v with
    | borrowMut _ _ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
      rcases hn.1 with h | h <;> simp [valHasConcreteNestedMutAt, h]
    | _ => rfl
  | _ => intro v _; cases v <;> rfl

private theorem valHasSymNestedMutAt_false_of_hasNestedMut_false {r : RegionVar} :
    ∀ (τ : Ty) (v : Val), τ.hasNestedMut = Bool.false → valHasSymNestedMutAt r v τ = Bool.false := by
  intro τ; induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hn; cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn
      simp [valHasSymNestedMutAt, ih₀ v₀ hn.1, ih₁ v₁ hn.2]
    | _ => rfl
  | refMut ρ' τ_in _ =>
    intro v hn; cases v with
    | borrowMut _ _ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
      rcases hn.1 with h | h <;> simp [valHasSymNestedMutAt, h]
    | _ => rfl
  | _ => intro v _; cases v <;> rfl

private theorem llbcNestedParamMutSlots_split_of_wellTyped {Ω : LLBCSharp.State}
    {regions kpRegions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {v_llbc : LLBC.Val},
      WellTypedArgNested Ω regions kpRegions Bool.false v τ →
      WellTypedArgLLBCFacts L S_sym τ v v_llbc →
      τ.noNestedMutInSum = Bool.true →
      (τ.hasNestedMut = Bool.true → kpRegions = []) →
      τ.nestedParamInnerClean r = Bool.true →
      nestedArgMutOrderAux r v τ = Bool.true →
      llbcNestedParamMutSlotsAt r τ v_llbc =
        llbcNestedParamMutSlotsConcrete r τ v v_llbc ++
          llbcNestedParamMutSlotsSym r τ v v_llbc := by
  intro v τ v_llbc hwt hfacts hnsum hkp_clean hclean hord
  generalize ha : Bool.false = allowAny at hwt
  induction hwt generalizing v_llbc with
  | @base _ v τ h =>
    have hb_eq : llbcNestedParamMutSlotsAt r τ v_llbc = [] :=
      llbcNestedParamMutSlotsAt_eq_nil_of_wellTypedArg h hfacts hnsum hkp_clean
    rw [hb_eq]
    clear hb_eq
    induction h generalizing v_llbc with
    | @symbolic v_s τ_s hnb _ _ _ =>
      have hnn := hasNestedMut_false_of_hasBorrows_false _ hnb
      rw [llbcNestedParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false τ_s v_s v_llbc
          (valHasConcreteNestedMutAt_false_of_hasNestedMut_false τ_s v_s hnn),
        llbcNestedParamMutSlotsSym_eq_nil_of_valHasSym_false τ_s v_s v_llbc
          (valHasSymNestedMutAt_false_of_hasNestedMut_false τ_s v_s hnn)]
      rfl
    | pair h0 h1 ih0 ih1 =>
      obtain ⟨l0, l1, rfl, hf0, hf1⟩ := hfacts
      simp only [Ty.noNestedMutInSum, Ty.nestedParamInnerClean, nestedArgMutOrderAux,
        Bool.and_eq_true] at hnsum hclean hord
      have hc0 := ih0 hf0 hnsum.1 (fun h => hkp_clean (by simp [Ty.hasNestedMut, h])) hclean.1 hord.1.1
      have hc1 := ih1 hf1 hnsum.2 (fun h => hkp_clean (by simp [Ty.hasNestedMut, h])) hclean.2 hord.1.2
      rcases List.append_eq_nil_iff.mp hc0.symm with ⟨hc0a, hc0b⟩
      rcases List.append_eq_nil_iff.mp hc1.symm with ⟨hc1a, hc1b⟩
      simp [llbcNestedParamMutSlotsConcrete, llbcNestedParamMutSlotsSym, hc0a, hc0b, hc1a, hc1b]
    | sumLeft _ _ | sumRight _ _ | shared _ _ | sharedOpaque _ _ _ _ _ _ => rfl
    | «mut» _ hnb _ _ _ =>
      obtain ⟨_, rfl, _⟩ := hfacts
      simp [llbcNestedParamMutSlotsConcrete, llbcNestedParamMutSlotsSym, hnb]
    | mutKeyPres _ hne _ _ hflat hbor _ _ _ _ _ =>
      exact absurd (hkp_clean (by simp [Ty.hasNestedMut, hbor, hflat])) hne
    | @symProj _ _ τ_sp _ _ _ _ hhead _ _ =>
      cases τ_sp <;> simp [Ty.isSymProjHead] at hhead <;> rfl
  | pair h0 h1 ih0 ih1 =>
    obtain ⟨l0, l1, rfl, hf0, hf1⟩ := hfacts
    simp only [Ty.noNestedMutInSum, Ty.nestedParamInnerClean, nestedArgMutOrderAux,
      Bool.and_eq_true, Bool.not_eq_true'] at hnsum hclean hord
    have hh0 := ih0 hf0 hnsum.1 (fun h => hkp_clean (by simp [Ty.hasNestedMut, h])) hclean.1 hord.1.1 ha
    have hh1 := ih1 hf1 hnsum.2 (fun h => hkp_clean (by simp [Ty.hasNestedMut, h])) hclean.2 hord.1.2 ha
    dsimp only [llbcNestedParamMutSlotsAt, llbcNestedParamMutSlotsConcrete, llbcNestedParamMutSlotsSym]
    rw [hh0, hh1]
    rcases Bool.and_eq_false_iff.mp hord.2 with hsym0 | hconc1
    · rw [llbcNestedParamMutSlotsSym_eq_nil_of_valHasSym_false _ _ l0 hsym0]; simp
    · rw [llbcNestedParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false _ _ l1 hconc1]; simp
  | sumLeft _ _ _ | sumRight _ _ _ => rfl
  | @mutNested _ ℓ v_in ρ' τ_in _ hbor hflat _ _ =>
    obtain ⟨l_in, rfl, hf_in⟩ := hfacts
    dsimp only [llbcNestedParamMutSlotsAt, llbcNestedParamMutSlotsConcrete, llbcNestedParamMutSlotsSym]
    by_cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · simp only [hcond, ↓reduceIte]
      cases hgb : giveBackDataTy? [r] τ_in with
      | none => simp
      | some dty =>
        simp only [Option.isSome_some, Bool.true_and]
        simp only [Ty.nestedParamInnerClean, hcond, ↓reduceIte] at hclean
        have hdisj :
            ∀ (vi : Val) (τi : Ty),
              τi.noDualMutPairAt r = Bool.true →
              giveBackDataTy? [r] τi ≠ none →
              (subHasConcreteMutAt r vi τi = Bool.true ∧ subHasSymMutAt r vi τi = Bool.false) ∨
              (subHasConcreteMutAt r vi τi = Bool.false ∧ subHasSymMutAt r vi τi = Bool.true) := by
          intro vi; induction vi with
          | pair a b iha ihb =>
            intro τi hcl hg
            cases τi with
            | pair t0 t1 =>
              dsimp only [Ty.noDualMutPairAt] at hcl
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcl
              unfold giveBackDataTy? combinePairBackTy at hg
              cases hg0 : giveBackDataTy? [r] t0 <;> cases hg1 : giveBackDataTy? [r] t1
              · simp [hg0, hg1] at hg
              · obtain ⟨hc, hs⟩ := subHasMutAt_false_of_giveBack_none a t0 hg0
                rcases ihb t1 hcl.2 (by simp [hg1]) with ⟨hc1, hs1⟩ | ⟨hc1, hs1⟩
                · exact .inl ⟨by simp [subHasConcreteMutAt, hc, hc1], by simp [subHasSymMutAt, hs, hs1]⟩
                · exact .inr ⟨by simp [subHasConcreteMutAt, hc, hc1], by simp [subHasSymMutAt, hs, hs1]⟩
              · obtain ⟨hc, hs⟩ := subHasMutAt_false_of_giveBack_none b t1 hg1
                rcases iha t0 hcl.1.2 (by simp [hg0]) with ⟨hc0, hs0⟩ | ⟨hc0, hs0⟩
                · exact .inl ⟨by simp [subHasConcreteMutAt, hc0, hc], by simp [subHasSymMutAt, hs0, hs]⟩
                · exact .inr ⟨by simp [subHasConcreteMutAt, hc0, hc], by simp [subHasSymMutAt, hs0, hs]⟩
              · rcases hcl.1.1 with hna | hnb
                · simp [hg0] at hna
                · simp [hg1] at hnb
            | sum t0 t1 =>
              dsimp only [Ty.noDualMutPairAt] at hcl
              have : (giveBackDataTy? [r] (.sum t0 t1)) = none := by
                cases h_eq : giveBackDataTy? [r] (.sum t0 t1) <;> simp_all
              exact absurd this hg
            | refMut ρ_i t_i =>
              have hso : (giveBackDataTy? [r] (.refMut ρ_i t_i)).isSome = Bool.true := by
                cases h_eq : giveBackDataTy? [r] (.refMut ρ_i t_i) <;> simp_all
              exact .inl ⟨by simpa [subHasConcreteMutAt] using hso, rfl⟩
            | adt s =>
              have hso : (giveBackDataTy? [r] (.adt s)).isSome = Bool.true := by
                cases h_eq : giveBackDataTy? [r] (.adt s) <;> simp_all
              exact .inl ⟨by simpa [subHasConcreteMutAt] using hso, rfl⟩
            | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ =>
              simp [giveBackDataTy?] at hg
          | symB _ _ =>
            intro τi _ hg
            have hso : (giveBackDataTy? [r] τi).isSome = Bool.true := by
              cases h_eq : giveBackDataTy? [r] τi <;> simp_all
            exact .inr ⟨rfl, hso⟩
          | _ =>
            intro τi _ hg
            have hso : (giveBackDataTy? [r] τi).isSome = Bool.true := by
              cases h_eq : giveBackDataTy? [r] τi <;> simp_all
            exact .inl ⟨by cases τi <;> exact hso, by cases τi <;> rfl⟩
        rcases hdisj v_in τ_in hclean (by simp [hgb]) with ⟨hc, hs⟩ | ⟨hc, hs⟩
        · simp [hc, hs]
        · simp [hc, hs]
    · have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.false :=
        Bool.eq_false_iff.mpr hcond
      simp [hcf]
  | symProjInner _ _ _ _ _ _ => cases ha

private theorem absMutBorrowOutputsWithKPNested_append {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S_sym : SymCtx} {ctx : NestedResCtx GF} {projs : List AbsProj} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs : List DataVal},
      hvs.length = slots₀.length + slots₁.length →
      (∀ p ∈ slots₀ ++ slots₁, isNestedMutSlot p.2 = Bool.false) →
      absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx projs (slots₀ ++ slots₁) hvs ⊣⊢
        absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx projs slots₀ (hvs.take slots₀.length) ∗
        absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx projs slots₁ (hvs.drop slots₀.length)
  | [], slots₁, hvs, _, _ => by
    simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_zero, absMutBorrowOutputsWithKPNested]
    exact BI.emp_sep.symm
  | (ℓ, τ) :: slots₀, slots₁, hv :: hvs, hlen, hnn => by
    have hnn0 : isNestedMutSlot τ = Bool.false := hnn (ℓ, τ) (.head _)
    have htl := absMutBorrowOutputsWithKPNested_append (γt := γt) (L := L) (S_sym := S_sym)
      (ctx := ctx) (projs := projs) (slots₀ := slots₀) (slots₁ := slots₁)
      (hvs := hvs) (by simp at hlen; omega) (fun p hp => hnn p (.tail _ hp))
    dsimp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
      absMutBorrowOutputsWithKPNested]
    cases absProjKeyPresFor? ℓ projs
    · simp only [hnn0, Bool.false_eq_true, ↓reduceIte]
      exact (BI.sep_congr_right htl).trans BI.sep_assoc.symm
    · exact (BI.sep_congr_right htl).trans BI.sep_assoc.symm
  | _ :: _, _, [], hlen, _ => by simp at hlen; omega

private theorem llbcNestedSlotsConcSym_eq_nil_of_containsRegion_false {r : RegionVar} :
    ∀ (τ : Ty) (v : Val) (v_llbc : LLBC.Val),
      τ.containsRegion r = Bool.false →
      llbcNestedParamMutSlotsConcrete r τ v v_llbc = [] ∧
        llbcNestedParamMutSlotsSym r τ v v_llbc = [] := by
  intro τ; induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v v_llbc h; cases v with
    | pair v₀ v₁ =>
      cases v_llbc with
      | pair l₀ l₁ =>
        simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
        have h0 := ih₀ v₀ l₀ h.1
        have h1 := ih₁ v₁ l₁ h.2
        simp [llbcNestedParamMutSlotsConcrete, llbcNestedParamMutSlotsSym, h0.1, h0.2, h1.1, h1.2]
      | _ => exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | refMut ρ' τ_in _ =>
    intro v v_llbc h; cases v with
    | borrowMut _ _ =>
      cases v_llbc with
      | borrowMut _ _ =>
        simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
        simp [llbcNestedParamMutSlotsConcrete, llbcNestedParamMutSlotsSym, h.2]
      | _ => exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | _ => intro _ _ _; exact ⟨rfl, rfl⟩

private theorem llbcNestedSlotsConcSym_eq_nil_of_projInput {Ω : LLBCSharp.State}
    {regions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {kpRegions : List RegionVar} {allowAny : Bool} {v : Val} {τ : Ty} {v_llbc : LLBC.Val}
      {dir : List Val} {projs : List AbsProj},
      WellTypedArgNested Ω regions kpRegions allowAny v τ →
      WellTypedArgLLBCFacts L S_sym τ v v_llbc →
      (τ.hasNestedMut = Bool.true → kpRegions = []) →
      ProjInput r kpRegions v τ dir projs →
      llbcNestedParamMutSlotsConcrete r τ v v_llbc = [] ∧
        llbcNestedParamMutSlotsSym r τ v v_llbc = [] := by
  intro kpRegions allowAny v τ v_llbc dir projs hwt hfacts hkp_clean hpi
  induction hpi generalizing allowAny v_llbc with
  | ignore hnoReg => exact llbcNestedSlotsConcSym_eq_nil_of_containsRegion_false _ _ _ hnoReg
  | @pair v₀ v₁ τ₀ τ₁ _ _ _ _ h₀ h₁ ih₀ ih₁ =>
    obtain ⟨l₀, l₁, rfl, hf₀, hf₁⟩ := hfacts
    have hkp0 : τ₀.hasNestedMut = Bool.true → kpRegions = [] := fun h => hkp_clean (by simp [Ty.hasNestedMut, h])
    have hkp1 : τ₁.hasNestedMut = Bool.true → kpRegions = [] := fun h => hkp_clean (by simp [Ty.hasNestedMut, h])
    have comb : ∀ (hw₀ : WellTypedArgNested Ω regions kpRegions allowAny v₀ τ₀)
        (hw₁ : WellTypedArgNested Ω regions kpRegions allowAny v₁ τ₁),
        llbcNestedParamMutSlotsConcrete r (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair l₀ l₁) = [] ∧
          llbcNestedParamMutSlotsSym r (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair l₀ l₁) = [] := fun hw₀ hw₁ => by
      obtain ⟨ha0, hb0⟩ := ih₀ hw₀ hf₀ hkp0
      obtain ⟨ha1, hb1⟩ := ih₁ hw₁ hf₁ hkp1
      simp [llbcNestedParamMutSlotsConcrete, llbcNestedParamMutSlotsSym, ha0, hb0, ha1, hb1]
    cases hwt with
    | base hw =>
      cases hw with
      | symbolic hnb _ _ _ =>
        have hnn := hasNestedMut_false_of_hasBorrows_false _ hnb
        exact ⟨llbcNestedParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false _ _ _
            (valHasConcreteNestedMutAt_false_of_hasNestedMut_false _ _ hnn),
          llbcNestedParamMutSlotsSym_eq_nil_of_valHasSym_false _ _ _
            (valHasSymNestedMutAt_false_of_hasNestedMut_false _ _ hnn)⟩
      | pair hw₀ hw₁ => exact comb (.base hw₀) (.base hw₁)
    | pair hw₀ hw₁ => exact comb hw₀ hw₁
  | sumLeft _ _ _ | sumRight _ _ _ | shared _ | sharedOpaque _ _ _ _ => exact ⟨rfl, rfl⟩
  | «mut» _ =>
    obtain ⟨l_in, rfl, _⟩ := hfacts
    simp [llbcNestedParamMutSlotsConcrete, llbcNestedParamMutSlotsSym]
  | mutKeyPres hne _ hflat hbor _ _ _ _ =>
    exact absurd (hkp_clean (by simp [Ty.hasNestedMut, hbor, hflat])) hne
  | @symProj σ τ_sv τ _ _ _ _ _ =>
    cases τ <;> exact ⟨rfl, rfl⟩

private theorem projInput_dir_eq_nil_of_containsRegion_false {r : RegionVar} {kpRegions : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir : List Val} {projs : List AbsProj},
      τ.containsRegion r = Bool.false → ProjInput r kpRegions v τ dir projs → dir = [] := by
  intro v τ dir projs h hpi
  induction hpi with
  | ignore _ | symProj _ _ _ _ _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [ih₀ h.1, ih₁ h.2]
  | sumLeft _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h; exact ih h.1
  | sumRight _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h; exact ih h.2
  | @shared _ ρ' _ => simp [Ty.containsRegion] at h
  | @sharedOpaque _ ρ_b τ_b τ_in _ _ _ _ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    have hrb : (r == ρ_b) = Bool.false := Bool.eq_false_iff.mpr fun hrb => by
      have heq := beq_iff_eq.mp hrb; subst heq; simp at h
    simp [hrb]
  | «mut» _ => simp [Ty.containsRegion] at h
  | @mutKeyPres _ _ _ _ ρ_b _ _ _ _ _ _ _ _ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    have hrb : (r == ρ_b) = Bool.false := Bool.eq_false_iff.mpr fun hrb => by
      have heq := beq_iff_eq.mp hrb; subst heq; simp at h
    simp [hrb]

private theorem projInputNested_dir_eq_nil_of_containsRegion_false {r : RegionVar} {kpRegions : List RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      τ.containsRegion r = Bool.false → ProjInputNested r kpRegions allowAny v τ dir nest projs pipe → dir = [] := by
  intro allowAny v τ dir nest projs pipe h hpi
  induction hpi with
  | base hb => exact projInput_dir_eq_nil_of_containsRegion_false h hb
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    simp [ih₀ h.1, ih₁ h.2]
  | sumLeft _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h; exact ih h.1
  | sumRight _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h; exact ih h.2
  | @mutNested _ _ _ ρ' τ_in _ _ _ _ _ _ _ _ _ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    have hrb : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr fun hrb => by
      have heq := beq_iff_eq.mp hrb; subst heq; simp at h
    simp [hrb]
  | symProjInner _ _ _ _ => rfl

private theorem projInputNested_mutProj_match {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions kpRegions : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {v_llbc : LLBC.Val}
      {dir nest : List Val} {projs pipe : List AbsProj},
      WellTypedArgNested Ω regions kpRegions Bool.false v τ →
      WellTypedArgLLBCFacts L S_sym τ v v_llbc →
      τ.noNestedMutInSum = Bool.true →
      (τ.hasNestedMut = Bool.true → kpRegions = []) →
      τ.nestedParamInnerClean r = Bool.true →
      nestedArgMutOrderAux r v τ = Bool.true →
      (τ.nestedMutInnerDataTysAt r = [] ∨ τ.mayEmitDirectMutProj r = Bool.false) →
      ProjInputNested r kpRegions Bool.false v τ dir nest projs pipe →
      (nest.flatMap activeBorrowMutTys).length =
        (llbcNestedParamMutSlotsConcrete r τ v v_llbc).length ∧
      (∀ p ∈ nest.flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
      (∀ (ctx : NestedResCtx GF) (allProjs : List AbsProj) hvs,
        (∀ p ∈ nest.flatMap activeBorrowMutTys, absProjKeyPresFor? p.1 allProjs = none) →
        hvs.length = (llbcNestedParamMutSlotsConcrete r τ v v_llbc).length →
        concreteProjMut (GF := GF) γt r (llbcNestedParamMutSlotsConcrete r τ v v_llbc) hvs ⊢
          absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx allProjs
            (nest.flatMap activeBorrowMutTys) hvs) ∧
      (projs.filterMap AbsProj.projBorrowsSlotData?).length =
        (llbcMutProjSlotsAt r τ v_llbc ++ llbcNestedParamMutSlotsSym r τ v v_llbc).length ∧
      (∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ v_llbc ++ llbcNestedParamMutSlotsSym r τ v v_llbc).length →
        concreteProjMut (GF := GF) γt r
          (llbcMutProjSlotsAt r τ v_llbc ++ llbcNestedParamMutSlotsSym r τ v v_llbc) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs hvs) := by
  intro v τ v_llbc dir nest projs pipe hwt hfacts hnsum hkp_clean hclean hord hnoMix hpi
  generalize ha : Bool.false = allowAny at hwt hpi
  induction hpi generalizing v_llbc with
  | base hb =>
    subst ha
    obtain ⟨hconc_nil, hsym_nil⟩ := llbcNestedSlotsConcSym_eq_nil_of_projInput hwt hfacts hkp_clean hb
    rw [hconc_nil, hsym_nil, List.append_nil]
    obtain ⟨hpl, hpe⟩ := projInput_mutProj_match (GF := GF) hwt hfacts hkp_clean hb
    refine ⟨rfl, (fun _ hp => by cases hp), fun ctx allProjs hvs _ hlen => ?_, hpl, hpe⟩
    cases hvs with
    | cons => cases hlen
    | nil => exact BI.Affine.affine
  | @pair _ v₀ v₁ τ₀ τ₁ _ _ nest₀ nest₁ projs₀ projs₁ _ _ h₀ h₁ ih₀ ih₁ =>
    subst ha
    simp only [Ty.noNestedMutInSum, Ty.nestedParamInnerClean, nestedArgMutOrderAux,
      Bool.and_eq_true, Bool.not_eq_true'] at hnsum hclean hord
    have hkp0 : τ₀.hasNestedMut = Bool.true → kpRegions = [] := fun h => hkp_clean (by simp [Ty.hasNestedMut, h])
    have hkp1 : τ₁.hasNestedMut = Bool.true → kpRegions = [] := fun h => hkp_clean (by simp [Ty.hasNestedMut, h])
    have hmix0 : τ₀.nestedMutInnerDataTysAt r = [] ∨ τ₀.mayEmitDirectMutProj r = Bool.false := by
      rcases hnoMix with hm | hm
      · simp only [Ty.nestedMutInnerDataTysAt, List.append_eq_nil_iff] at hm; exact .inl hm.1
      · simp only [Ty.mayEmitDirectMutProj, Bool.or_eq_false_iff] at hm; exact .inr hm.1
    have hmix1 : τ₁.nestedMutInnerDataTysAt r = [] ∨ τ₁.mayEmitDirectMutProj r = Bool.false := by
      rcases hnoMix with hm | hm
      · simp only [Ty.nestedMutInnerDataTysAt, List.append_eq_nil_iff] at hm; exact .inl hm.2
      · simp only [Ty.mayEmitDirectMutProj, Bool.or_eq_false_iff] at hm; exact .inr hm.2
    have pairComb :
        ∀ (hw₀ : WellTypedArgNested Ω regions kpRegions Bool.false v₀ τ₀)
          (hw₁ : WellTypedArgNested Ω regions kpRegions Bool.false v₁ τ₁),
          ((nest₀ ++ nest₁).flatMap activeBorrowMutTys).length =
            (llbcNestedParamMutSlotsConcrete r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc).length ∧
          (∀ p ∈ (nest₀ ++ nest₁).flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
          (∀ (ctx : NestedResCtx GF) (allProjs : List AbsProj) hvs,
            (∀ p ∈ (nest₀ ++ nest₁).flatMap activeBorrowMutTys, absProjKeyPresFor? p.1 allProjs = none) →
            hvs.length = (llbcNestedParamMutSlotsConcrete r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc).length →
            concreteProjMut (GF := GF) γt r
              (llbcNestedParamMutSlotsConcrete r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc) hvs ⊢
              absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx allProjs
                ((nest₀ ++ nest₁).flatMap activeBorrowMutTys) hvs) ∧
          ((projs₀ ++ projs₁).filterMap AbsProj.projBorrowsSlotData?).length =
            (llbcMutProjSlotsAt r (.pair τ₀ τ₁) v_llbc ++
              llbcNestedParamMutSlotsSym r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc).length ∧
          (∀ hvs, hvs.length = (llbcMutProjSlotsAt r (.pair τ₀ τ₁) v_llbc ++
              llbcNestedParamMutSlotsSym r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc).length →
            concreteProjMut (GF := GF) γt r
              (llbcMutProjSlotsAt r (.pair τ₀ τ₁) v_llbc ++
                llbcNestedParamMutSlotsSym r (.pair τ₀ τ₁) (.pair v₀ v₁) v_llbc) hvs ⊢
              absProjMutOutputs (GF := GF) γt S_sym (projs₀ ++ projs₁) hvs) := by
      intro hw₀ hw₁
      obtain ⟨l₀, l₁, rfl, hf0, hf1⟩ := hfacts
      obtain ⟨hl0, hnn0, hc0, hpl0, hpe0⟩ := ih₀ hf0 hnsum.1 hkp0 hclean.1 hord.1.1 hmix0 rfl hw₀
      obtain ⟨hl1, hnn1, hc1, hpl1, hpe1⟩ := ih₁ hf1 hnsum.2 hkp1 hclean.2 hord.1.2 hmix1 rfl hw₁
      have hnn_all : ∀ p ∈ (nest₀ ++ nest₁).flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false := by
        rw [List.flatMap_append]
        intro p hp; rcases List.mem_append.mp hp with hp0 | hp1
        · exact hnn0 p hp0
        · exact hnn1 p hp1
      refine ⟨by simp [llbcNestedParamMutSlotsConcrete, List.flatMap_append, hl0, hl1],
        hnn_all, fun ctx allProjs hvs hall hlen => ?_, ?_, ?_⟩
      · dsimp only [llbcNestedParamMutSlotsConcrete] at hlen ⊢
        rw [List.flatMap_append] at hall ⊢
        rw [List.length_append] at hlen
        refine (concreteProjMut_append _ _ hvs).mp.trans ?_
        refine (BI.sep_mono (hc0 ctx allProjs _ (fun p hp => hall p (List.mem_append.mpr (.inl hp))) (by simp [hlen]))
          (hc1 ctx allProjs _ (fun p hp => hall p (List.mem_append.mpr (.inr hp))) (by simp [hlen]))).trans ?_
        have happ := absMutBorrowOutputsWithKPNested_append (GF := GF) (γt := γt) (L := L)
          (S_sym := S_sym) (ctx := ctx) (projs := allProjs)
          (slots₀ := nest₀.flatMap activeBorrowMutTys)
          (slots₁ := nest₁.flatMap activeBorrowMutTys) (hvs := hvs) (by simp [hl0, hl1, hlen])
          (by intro p hp; rcases List.mem_append.mp hp with hp0 | hp1; exact hnn0 p hp0; exact hnn1 p hp1)
        simpa [hl0] using happ.mpr
      · rcases hnoMix with hm | hm
        · simp only [Ty.nestedMutInnerDataTysAt, List.append_eq_nil_iff] at hm
          have hs0 := llbcNestedParamMutSlotsAt_eq_nil_of_tys_nil τ₀ l₀ hm.1
          have hs1 := llbcNestedParamMutSlotsAt_eq_nil_of_tys_nil τ₁ l₁ hm.2
          have hsp0 := llbcNestedParamMutSlots_split_of_wellTyped hw₀ hf0 hnsum.1 hkp0 hclean.1 hord.1.1
          have hsp1 := llbcNestedParamMutSlots_split_of_wellTyped hw₁ hf1 hnsum.2 hkp1 hclean.2 hord.1.2
          rw [hs0] at hsp0; rw [hs1] at hsp1
          have hsy0 := (List.append_eq_nil_iff.mp hsp0.symm).2
          have hsy1 := (List.append_eq_nil_iff.mp hsp1.symm).2
          rw [hsy0, List.append_nil] at hpl0
          rw [hsy1, List.append_nil] at hpl1
          simp [llbcMutProjSlotsAt, llbcNestedParamMutSlotsSym, hsy0, hsy1,
            List.filterMap_append, hpl0, hpl1]
        · simp only [Ty.mayEmitDirectMutProj, Bool.or_eq_false_iff] at hm
          have hd0 := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (v := l₀) hm.1
          have hd1 := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (v := l₁) hm.2
          rw [hd0, List.nil_append] at hpl0
          rw [hd1, List.nil_append] at hpl1
          simp [llbcMutProjSlotsAt, llbcNestedParamMutSlotsSym, hd0, hd1,
            List.filterMap_append, hpl0, hpl1]
      · intro hvs hlen
        rcases hnoMix with hm | hm
        · simp only [Ty.nestedMutInnerDataTysAt, List.append_eq_nil_iff] at hm
          have hs0 := llbcNestedParamMutSlotsAt_eq_nil_of_tys_nil τ₀ l₀ hm.1
          have hs1 := llbcNestedParamMutSlotsAt_eq_nil_of_tys_nil τ₁ l₁ hm.2
          have hsp0 := llbcNestedParamMutSlots_split_of_wellTyped hw₀ hf0 hnsum.1 hkp0 hclean.1 hord.1.1
          have hsp1 := llbcNestedParamMutSlots_split_of_wellTyped hw₁ hf1 hnsum.2 hkp1 hclean.2 hord.1.2
          rw [hs0] at hsp0; rw [hs1] at hsp1
          have hsy0 := (List.append_eq_nil_iff.mp hsp0.symm).2
          have hsy1 := (List.append_eq_nil_iff.mp hsp1.symm).2
          rw [hsy0, List.append_nil] at hpl0 hpe0
          rw [hsy1, List.append_nil] at hpl1 hpe1
          dsimp only [llbcMutProjSlotsAt, llbcNestedParamMutSlotsSym] at hlen ⊢
          rw [hsy0, hsy1, List.nil_append, List.append_nil] at hlen ⊢
          exact concreteProjMut_append_ent_absProjMutOutputs hpl0 hpe0 hpe1 hvs hlen
        · simp only [Ty.mayEmitDirectMutProj, Bool.or_eq_false_iff] at hm
          have hd0 := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (v := l₀) hm.1
          have hd1 := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (v := l₁) hm.2
          rw [hd0, List.nil_append] at hpl0 hpe0
          rw [hd1, List.nil_append] at hpl1 hpe1
          dsimp only [llbcMutProjSlotsAt, llbcNestedParamMutSlotsSym] at hlen ⊢
          rw [hd0, hd1, List.nil_append, List.nil_append] at hlen ⊢
          exact concreteProjMut_append_ent_absProjMutOutputs hpl0 hpe0 hpe1 hvs hlen
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have hnn := hasNestedMut_false_of_hasBorrows_false _ hnb
        obtain ⟨hn_nil, _⟩ := projInputNested_isNested_eq_nil_of_hasNestedMut_false hnn (.pair h₀ h₁)
        rw [hn_nil]
        have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb
        obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
          (S_sym := S_sym) (projInputNested_noMutProjBorrows_of_giveBack_none (.pair h₀ h₁) hnn hg)
        have hdm := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (r := r) (v := v_llbc)
          (mayEmitDirectMutProj_false_of_hasBorrows_false hnb)
        have hnm_nil := llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false (r := r) (v := v_llbc) hnn
        rw [llbcNestedParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false _ _ v_llbc
            (valHasConcreteNestedMutAt_false_of_hasNestedMut_false _ _ hnn),
          llbcNestedParamMutSlotsSym_eq_nil_of_valHasSym_false _ _ v_llbc
            (valHasSymNestedMutAt_false_of_hasNestedMut_false _ _ hnn),
          hdm, List.append_nil]
        refine ⟨rfl, (fun _ hp => by cases hp), fun ctx allProjs hvs _ hlen => ?_, by rw [hf]; rfl, fun hvs hlen => ?_⟩
        · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
        · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine.trans hent
      | pair hw₀ hw₁ => exact pairComb (.base hw₀) (.base hw₁)
    | pair hw₀ hw₁ => exact pairComb hw₀ hw₁
  | @sumLeft _ v_s τ₁' τ₀ τ₁ _ _ projs_in _ h_s heq₁ hnm _ =>
    subst ha
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have hnn_sum : (Ty.sum τ₀ τ₁).hasNestedMut = Bool.false := by
      simp [Ty.hasNestedMut, hnsum.1.1.1, hnsum.1.1.2]
    obtain ⟨hn_nil, _⟩ := projInputNested_isNested_eq_nil_of_hasNestedMut_false hnsum.1.1.1 h_s
    rw [hn_nil]
    have hpi' : ProjInputNested r kpRegions Bool.false _ (.sum τ₀ τ₁) _ _ projs_in _ :=
      .sumLeft h_s heq₁ hnm
    obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
      (S_sym := S_sym) (projInputNested_noMutProjBorrows_of_giveBack_none hpi' hnn_sum hnm)
    have hll : llbcMutProjSlotsAt r (.sum τ₀ τ₁) v_llbc = [] := by simp [llbcMutProjSlotsAt, hnm]
    have hc_nil : llbcNestedParamMutSlotsConcrete r (.sum τ₀ τ₁) (.left v_s τ₁') v_llbc = [] := rfl
    have hs_nil : llbcNestedParamMutSlotsSym r (.sum τ₀ τ₁) (.left v_s τ₁') v_llbc = [] := rfl
    rw [hc_nil, hs_nil, hll, List.append_nil]
    refine ⟨rfl, (fun _ hp => by cases hp), fun ctx allProjs hvs _ hlen => ?_, by rw [hf]; rfl, fun hvs hlen => ?_⟩
    · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
    · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine.trans hent
  | @sumRight _ v_s τ₀' τ₀ τ₁ _ _ projs_in _ h_s heq₀ hnm _ =>
    subst ha
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have hnn_sum : (Ty.sum τ₀ τ₁).hasNestedMut = Bool.false := by
      simp [Ty.hasNestedMut, hnsum.1.1.1, hnsum.1.1.2]
    obtain ⟨hn_nil, _⟩ := projInputNested_isNested_eq_nil_of_hasNestedMut_false hnsum.1.1.2 h_s
    rw [hn_nil]
    have hpi' : ProjInputNested r kpRegions Bool.false _ (.sum τ₀ τ₁) _ _ projs_in _ :=
      .sumRight h_s heq₀ hnm
    obtain ⟨hf, hent⟩ := absProjMutOutputs_of_noMutProjBorrows (hlc := hlc) (GF := GF) (γt := γt)
      (S_sym := S_sym) (projInputNested_noMutProjBorrows_of_giveBack_none hpi' hnn_sum hnm)
    have hll : llbcMutProjSlotsAt r (.sum τ₀ τ₁) v_llbc = [] := by simp [llbcMutProjSlotsAt, hnm]
    have hc_nil : llbcNestedParamMutSlotsConcrete r (.sum τ₀ τ₁) (.right v_s τ₀') v_llbc = [] := rfl
    have hs_nil : llbcNestedParamMutSlotsSym r (.sum τ₀ τ₁) (.right v_s τ₀') v_llbc = [] := rfl
    rw [hc_nil, hs_nil, hll, List.append_nil]
    refine ⟨rfl, (fun _ hp => by cases hp), fun ctx allProjs hvs _ hlen => ?_, by rw [hf]; rfl, fun hvs hlen => ?_⟩
    · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
    · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine.trans hent
  | @mutNested _ ℓ v_in ρ' τ_in innerDir innerNest innerProjs pipeInner hbor hflat hnoSelf hinner =>
    subst ha
    obtain ⟨l_in, rfl, hfin⟩ := hfacts
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    obtain ⟨hn_nil, _⟩ := projInputNested_isNested_eq_nil_of_hasNestedMut_false hnsum.1 hinner
    rw [hn_nil, List.append_nil]
    have hwt_in : WellTypedArgNested Ω regions kpRegions Bool.true v_in τ_in := by
      cases hwt with
      | base hb =>
        cases hb with
        | «mut» _ hnb _ _ _ => simp [hnb] at hbor
        | mutKeyPres _ hne _ _ _ _ _ _ _ _ _ =>
          exact absurd (hkp_clean (by simp [Ty.hasNestedMut, hbor, hflat])) hne
        | symbolic _ hplain _ _ => simp [Val.isPlainVal] at hplain
      | mutNested _ _ _ _ hw => exact hw
    have hdm : llbcMutProjSlotsAt r (.refMut ρ' τ_in) (.borrowMut (L ℓ) l_in) = [] := rfl
    rw [hdm, List.nil_append]
    by_cases hrr : r == ρ'
    · have hrp_false : (ρ' != r) = Bool.false := by
        simp [bne, beq_iff_eq.mp hrr]
      simp only [hrr, ↓reduceIte, hrp_false, Bool.false_and, Bool.false_eq_true,
        llbcNestedParamMutSlotsConcrete, llbcNestedParamMutSlotsSym,
        List.flatMap_nil, List.length_nil, List.filterMap_nil]
      refine ⟨trivial, ?_, fun _ _ hvs _ hlen => ?_, trivial, fun hvs hlen => ?_⟩
      · intro _ hp; cases hp
      · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
      · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
    · have hrp : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => hrr (beq_iff_eq.mpr h.symm)
      have hr_false : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr hrr
      simp only [hr_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hcr : τ_in.containsRegion r = Bool.true
      · have hcl_in : τ_in.noDualMutPairAt r = Bool.true := by
          dsimp only [Ty.nestedParamInnerClean] at hclean
          simpa [hrp, hbor, hflat, hcr] using hclean
        obtain ⟨hn0, hs0⟩ := projInputNested_inner_mutProj_match (GF := GF) hwt_in hfin hnsum.1 hflat hnsum.2 hcl_in hinner
        cases hgb : giveBackDataTy? [r] τ_in with
        | none =>
          obtain ⟨hc0, hsym0, hd0, hf0', he0⟩ := hn0 hgb
          dsimp only [llbcNestedParamMutSlotsConcrete, llbcNestedParamMutSlotsSym]
          simp only [hrp, hbor, hflat, hcr, hgb, Option.isSome_none, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          rw [hd0, hf0']
          refine ⟨rfl, (fun _ hp => by cases hp), fun _ _ hvs _ hlen => ?_, rfl, fun hvs hlen => ?_⟩
          · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
          · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine.trans he0
        | some dty =>
          rcases hs0 dty hgb with ⟨hc0, hsym0, hf0', he0, hl0, hm0, hk0⟩ |
              ⟨hc0, hsym0, hd0, hf0', hk0⟩
          · dsimp only [llbcNestedParamMutSlotsConcrete, llbcNestedParamMutSlotsSym]
            simp only [hrp, hbor, hflat, hcr, hgb, Option.isSome_some, hc0, hsym0,
              Bool.and_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hl0, hf0']
            refine ⟨rfl, hm0, fun ctx allProjs hvs hall hlen => ?_, rfl, fun hvs hlen => ?_⟩
            · cases hvs with
              | nil => cases hlen
              | cons hv tl =>
                cases tl with
                | cons => cases hlen
                | nil =>
                  dsimp only [concreteProjMut]
                  exact (BI.sep_mono .rfl BI.Affine.affine).trans
                    (BI.sep_emp.mp.trans (hk0 ctx allProjs hv hall))
            · cases hvs with
              | cons => cases hlen
              | nil => exact BI.Affine.affine.trans he0
          · dsimp only [llbcNestedParamMutSlotsConcrete, llbcNestedParamMutSlotsSym]
            simp only [hrp, hbor, hflat, hcr, hgb, Option.isSome_some, hc0, hsym0,
              Bool.and_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hd0]
            refine ⟨rfl, (fun _ hp => by cases hp), fun _ _ hvs _ hlen => ?_, hf0', fun hvs hlen => ?_⟩
            · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
            · cases hvs with
              | nil => cases hlen
              | cons hv tl =>
                cases tl with
                | cons => cases hlen
                | nil =>
                  dsimp only [concreteProjMut]
                  exact (BI.sep_mono .rfl BI.Affine.affine).trans
                    (BI.sep_emp.mp.trans (hk0 hv))
      · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        have hd_nil : innerDir = [] := projInputNested_dir_eq_nil_of_containsRegion_false hcf hinner
        obtain ⟨hp_nil, _⟩ := projInputNested_projs_eq_nil_of_containsRegion_false hcf hinner
        dsimp only [llbcNestedParamMutSlotsConcrete, llbcNestedParamMutSlotsSym]
        simp only [hrp, hbor, hflat, hcf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [hd_nil, hp_nil]
        refine ⟨rfl, (fun _ hp => by cases hp), fun _ _ hvs _ hlen => ?_, rfl, fun hvs hlen => ?_⟩
        · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
        · cases hvs with | cons => cases hlen | nil => exact BI.Affine.affine
  | symProjInner _ _ _ _ => cases ha

private theorem valHasShrAt_eq_of_projInput_base {r : RegionVar} {ℓ : Loan} :
    ∀ {kpRegions : List RegionVar} {v : Val} {τ : Ty} {dir : List Val} {projs : List AbsProj},
      ProjInput r kpRegions v τ dir projs →
      (dir.any (Val.containsBorrowShrRes ℓ) = Bool.true ↔ valHasShrAt r ℓ v τ = Bool.true) := by
  intro kpRegions v τ dir projs hpi
  induction hpi with
  | ignore hnoReg =>
    simp [valHasShrAt_eq_false_of_containsRegion_false hnoReg]
  | pair _ _ ih₀ ih₁ =>
    simp [List.any_append, valHasShrAt, ih₀, ih₁]
  | sumLeft _ _ _ ih => exact ih
  | sumRight _ _ _ ih => exact ih
  | @shared ℓ' τ' _ =>
    dsimp only [valHasShrAt, List.any_cons, List.any_nil, Bool.or_false, Val.containsBorrowShrRes]
    simp only [beq_self_eq_true, Bool.true_and, Bool.or_false, eq_comm]
  | @sharedOpaque ℓ' ρ_b τ_b τ_in _ _ _ _ =>
    dsimp only [valHasShrAt]
    by_cases hrr : r == ρ_b
    · simp only [hrr, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
        Val.containsBorrowShrRes, Bool.true_and, eq_comm]
    · have hrf : (r == ρ_b) = Bool.false := Bool.eq_false_iff.mpr hrr
      simp [hrf]
  | «mut» _ => simp [valHasShrAt, Val.containsBorrowShrRes]
  | mutKeyPres _ _ _ _ _ _ _ _ =>
    dsimp only [valHasShrAt]; split <;> simp [Val.containsBorrowShrRes]
  | symProj _ _ _ _ _ => simp [valHasShrAt]

private theorem valHasShrAt_eq_of_projInputNested {r : RegionVar} {ℓ : Loan} :
    ∀ {kpRegions : List RegionVar} {allowAny : Bool} {v : Val} {τ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested r kpRegions allowAny v τ dir nest projs pipe →
      ((dir ++ nest).any (Val.containsBorrowShrRes ℓ) = Bool.true ↔
        valHasShrAt r ℓ v τ = Bool.true) := by
  intro kpRegions allowAny v τ dir nest projs pipe hpi
  induction hpi with
  | base h =>
    rw [List.append_nil]
    exact valHasShrAt_eq_of_projInput_base h
  | pair _ _ ih₀ ih₁ =>
    have h0 := ih₀; have h1 := ih₁
    simp only [List.any_append, Bool.or_eq_true] at h0 h1
    simp only [List.any_append, valHasShrAt, Bool.or_eq_true]
    refine ⟨?_, ?_⟩
    · rintro ((h | h) | (h | h))
      · exact .inl (h0.mp (.inl h))
      · exact .inr (h1.mp (.inl h))
      · exact .inl (h0.mp (.inr h))
      · exact .inr (h1.mp (.inr h))
    · rintro (h | h)
      · rcases h0.mpr h with ha | hb
        · exact .inl (.inl ha)
        · exact .inr (.inl hb)
      · rcases h1.mpr h with ha | hb
        · exact .inl (.inr ha)
        · exact .inr (.inr hb)
  | sumLeft _ _ _ ih => exact ih
  | sumRight _ _ _ ih => exact ih
  | @mutNested _ _ _ ρ' τ_in _ _ _ _ hbor hflat _ _ ih =>
    dsimp only [valHasShrAt]
    by_cases hrr : r == ρ'
    · have hnp : (ρ' != r) = Bool.false := by simp [bne, beq_iff_eq.mp hrr]
      simp [hrr, hnp, Val.containsBorrowShrRes]
    · have hrf : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr hrr
      have hnp : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => hrr (beq_iff_eq.mpr h.symm)
      simp only [hrf, Bool.false_eq_true, ↓reduceIte, List.nil_append, hnp, hbor, hflat, Bool.and_self]
      exact ih
  | symProjInner _ _ _ _ => simp [valHasShrAt]

private theorem llbcShrLeaves_eq_nested_of_hasNestedMut_false :
    ∀ (τ : Ty) (v_llbc : LLBC.Val) (hv : DataVal),
      τ.hasNestedMut = Bool.false →
      llbcShrLeavesNested τ v_llbc hv = llbcShrLeaves τ v_llbc hv
  | τ, v_llbc, hv, hn => by
    cases τ <;> cases v_llbc <;> try rfl
    case pair.pair τ₀ τ₁ v₀ v₁ =>
      cases hv <;> try rfl
      case pair h₀ h₁ =>
        simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn
        simp [llbcShrLeavesNested, llbcShrLeaves,
          llbcShrLeaves_eq_nested_of_hasNestedMut_false τ₀ v₀ h₀ hn.1,
          llbcShrLeaves_eq_nested_of_hasNestedMut_false τ₁ v₁ h₁ hn.2]
    case sum.left τ₀ τ₁ v₀ _ =>
      cases hv <;> try rfl
      case inl h₀ =>
        simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn
        exact llbcShrLeaves_eq_nested_of_hasNestedMut_false τ₀ v₀ h₀ hn.1
    case sum.right τ₀ τ₁ v₁ _ =>
      cases hv <;> try rfl
      case inr h₁ =>
        simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn
        exact llbcShrLeaves_eq_nested_of_hasNestedMut_false τ₁ v₁ h₁ hn.2
    case refMut.borrowMut ρ' τ_in _ _ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
      rcases hn.1 with h | h <;> simp [llbcShrLeavesNested, llbcShrLeaves, h]

private theorem projInputsNested_keyPres_mem_countBorrowMut {r : RegionVar} {ℓ : Loan}
    {σ : SymId} {τ_kp : Ty} {paramKP : List (Nat × List RegionVar)} :
    ∀ {idx : Nat} {vs : List Val} {τs : List Ty}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested r paramKP idx vs τs dir nest projs pipe →
      AbsProj.keyPres ℓ σ τ_kp ∈ projs →
      0 < (vs.map (·.countBorrowMut ℓ)).sum
  | _, _, _, _, _, _, _, .nil _, h => by cases h
  | _, _, _, _, _, _, _, .cons hhd htl, h => by
    rcases List.mem_append.mp h with h0 | h1
    · have := projInputNested_keyPres_mem_countBorrowMut hhd h0
      simp only [List.map_cons, List.sum_cons]; omega
    · have := projInputsNested_keyPres_mem_countBorrowMut htl h1
      simp only [List.map_cons, List.sum_cons]; omega

private theorem projInputsNested_dir_mem_countBorrowMut {r : RegionVar} {ℓ : Loan} {τ_s : Ty}
    {paramKP : List (Nat × List RegionVar)} :
    ∀ {idx : Nat} {vs : List Val} {τs : List Ty}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested r paramKP idx vs τs dir nest projs pipe →
      (ℓ, τ_s) ∈ dir.flatMap activeBorrowMutTys →
      0 < (vs.map (·.countBorrowMut ℓ)).sum
  | _, _, _, _, _, _, _, .nil _, h => by cases h
  | _, _, _, _, _, _, _, .cons hhd htl, h => by
    rw [List.flatMap_append] at h
    rcases List.mem_append.mp h with h0 | h1
    · have := projInputNested_dir_mem_countBorrowMut hhd h0
      simp only [List.map_cons, List.sum_cons]; omega
    · have := projInputsNested_dir_mem_countBorrowMut htl h1
      simp only [List.map_cons, List.sum_cons]; omega

private theorem projInputsNested_nest_mem_countBorrowMut {r : RegionVar} {ℓ : Loan} {τ_s : Ty}
    {paramKP : List (Nat × List RegionVar)} :
    ∀ {idx : Nat} {vs : List Val} {τs : List Ty}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested r paramKP idx vs τs dir nest projs pipe →
      (ℓ, τ_s) ∈ nest.flatMap activeBorrowMutTys →
      0 < (vs.map (·.countBorrowMut ℓ)).sum
  | _, _, _, _, _, _, _, .nil _, h => by cases h
  | _, _, _, _, _, _, _, .cons hhd htl, h => by
    rw [List.flatMap_append] at h
    rcases List.mem_append.mp h with h0 | h1
    · have := projInputNested_nest_mem_countBorrowMut hhd h0
      simp only [List.map_cons, List.sum_cons]; omega
    · have := projInputsNested_nest_mem_countBorrowMut htl h1
      simp only [List.map_cons, List.sum_cons]; omega

private theorem llbcNestedParamMutSlotsSym_eq_nil_of_tys_nil {r : RegionVar} :
    ∀ (τ : Ty) (v : Val) (v_llbc : LLBC.Val),
      τ.nestedMutInnerDataTysAt r = [] → llbcNestedParamMutSlotsSym r τ v v_llbc = []
  | τ, v, v_llbc, h => by
    cases τ <;> cases v <;> cases v_llbc <;> try rfl
    case pair.pair.pair τ₀ τ₁ v₀ v₁ l₀ l₁ =>
      simp only [Ty.nestedMutInnerDataTysAt, List.append_eq_nil_iff] at h
      simp [llbcNestedParamMutSlotsSym,
        llbcNestedParamMutSlotsSym_eq_nil_of_tys_nil τ₀ v₀ l₀ h.1,
        llbcNestedParamMutSlotsSym_eq_nil_of_tys_nil τ₁ v₁ l₁ h.2]
    case refMut.borrowMut.borrowMut ρ' τ_in _ v_in _ l_in =>
      dsimp only [Ty.nestedMutInnerDataTysAt] at h
      dsimp only [llbcNestedParamMutSlotsSym]
      split at h <;> rename_i hcond
      · have : (giveBackDataTy? [r] τ_in).isSome = Bool.false := by
          cases hgb : giveBackDataTy? [r] τ_in <;> simp [hgb] at h ⊢
        simp [hcond, this]
      · simp [hcond]

private theorem list_countBorrowMut_sum_le_split {v : Val} {vs : List Val}
    (hsum : ∀ ℓ, ((v :: vs).map (·.countBorrowMut ℓ)).sum ≤ 1) :
    (∀ ℓ, v.countBorrowMut ℓ ≤ 1) ∧ (∀ ℓ, (vs.map (·.countBorrowMut ℓ)).sum ≤ 1) := by
  refine ⟨fun ℓ => ?_, fun ℓ => ?_⟩ <;> have h := hsum ℓ <;>
    simp only [List.map_cons, List.sum_cons] at h <;> omega

private theorem absProjShrOutputs_append_ns {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {p₀ p₁ : List AbsProj},
      absProjShrOutputs (GF := GF) γt S_sym p₀ ∗ absProjShrOutputs (GF := GF) γt S_sym p₁ ⊢
        absProjShrOutputs (GF := GF) γt S_sym (p₀ ++ p₁)
  | [], p₁ => BI.emp_sep.mp
  | p :: p₀, p₁ => by
    have ih := absProjShrOutputs_append_ns (γt := γt) (S_sym := S_sym) (p₀ := p₀) (p₁ := p₁)
    cases p <;> dsimp only [List.cons_append, absProjShrOutputs]
    · exact ih
    · exact BI.sep_assoc.mp.trans (BI.sep_mono .rfl ih)
    · exact ih
    · exact ih
    · exact ih

private theorem flatMap_llbcNestedParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false
    {r : RegionVar} :
    ∀ {ps : List (Var × Ty)} {vs : List Val} {llbcs : List LLBC.Val} {τs : List Ty},
      ps.map Prod.snd = τs →
      (vs.zip τs).any (fun p => valHasConcreteNestedMutAt r p.1 p.2) = Bool.false →
      (ps.zip (vs.zip llbcs)).flatMap (fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) = []
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, [], hps, _ => by cases hps
  | p :: ps, v :: vs, l :: llbcs, τ :: τs, hps, h => by
    simp only [List.map_cons, List.cons.injEq] at hps
    rcases hps with ⟨rfl, hps1⟩
    simp only [List.zip_cons_cons, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.zip_cons_cons, List.flatMap_cons,
      llbcNestedParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false p.2 v l h.1, List.nil_append]
    exact flatMap_llbcNestedParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false hps1 h.2

private theorem flatMap_llbcNestedParamMutSlotsSym_eq_nil_of_tys_nil {r : RegionVar} :
    ∀ {ps : List (Var × Ty)} {vs : List Val} {llbcs : List LLBC.Val} {τs : List Ty},
      ps.map Prod.snd = τs →
      τs.flatMap (Ty.nestedMutInnerDataTysAt r) = [] →
      (ps.zip (vs.zip llbcs)).flatMap (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = []
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, [], hps, _ => by cases hps
  | p :: ps, v :: vs, l :: llbcs, τ :: τs, hps, h => by
    simp only [List.map_cons, List.cons.injEq] at hps
    rcases hps with ⟨rfl, hps1⟩
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
    simp only [List.zip_cons_cons, List.flatMap_cons,
      llbcNestedParamMutSlotsSym_eq_nil_of_tys_nil p.2 v l h.1, List.nil_append]
    exact flatMap_llbcNestedParamMutSlotsSym_eq_nil_of_tys_nil hps1 h.2

private theorem flatMap_llbcMutProjSlotsAt_eq_nil_of_mayEmit_false {r : RegionVar} :
    ∀ {ps : List (Var × Ty)} {llbcs : List LLBC.Val} {τs : List Ty},
      ps.map Prod.snd = τs →
      τs.all (fun τ => !τ.mayEmitDirectMutProj r) = Bool.true →
      (ps.zip llbcs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2) = []
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | _ :: _, _ :: _, [], hps, _ => by cases hps
  | p :: ps, l :: llbcs, τ :: τs, hps, h => by
    simp only [List.map_cons, List.cons.injEq] at hps
    rcases hps with ⟨rfl, hps1⟩
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [List.zip_cons_cons, List.flatMap_cons,
      llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (r := r) (v := l) h.1, List.nil_append]
    exact flatMap_llbcMutProjSlotsAt_eq_nil_of_mayEmit_false hps1 h.2

private theorem projInput_no_keyPres_of_kpRegions_nil {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir : List Val} {projs : List AbsProj}
      {ℓ : Loan} {σ : SymId} {τ_kp : Ty},
      ProjInput r [] v τ dir projs → AbsProj.keyPres ℓ σ τ_kp ∈ projs → False := by
  intro v τ dir projs ℓ σ τ_kp hpi hm
  induction hpi with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ | «mut» _ => cases hm
  | symProj _ _ _ _ _ => simp at hm
  | pair _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hm with h0 | h1
    · exact ih₀ h0
    · exact ih₁ h1
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih hm
  | mutKeyPres hne _ _ _ _ _ _ _ => exact hne rfl

private theorem projInputNested_no_keyPres_of_kpRegions_nil {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
      {ℓ : Loan} {σ : SymId} {τ_kp : Ty},
      ProjInputNested r [] allowAny v τ dir nest projs pipe →
      AbsProj.keyPres ℓ σ τ_kp ∈ projs → False := by
  intro allowAny v τ dir nest projs pipe ℓ σ τ_kp hpi hm
  induction hpi with
  | base hb => exact projInput_no_keyPres_of_kpRegions_nil hb hm
  | pair _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hm with h0 | h1
    · exact ih₀ h0
    · exact ih₁ h1
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih hm
  | @mutNested _ _ _ ρ' _ _ _ _ _ _ _ _ _ ih =>
    split at hm
    · cases hm
    · exact ih hm
  | symProjInner _ _ _ _ => simp at hm

theorem callArgsNested_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions : List RegionVar} {paramKP : List (Nat × List RegionVar)}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ_s : DataEnv}
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ_s v_shr u_pl hv_s S_sym)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr) :
    ∀ {idx : Nat} {vs : List Val} {τs : List Ty},
      WellTypedArgsNested Ω regions paramKP idx vs τs →
      τs.all Ty.noNestedMutInSum = Bool.true →
      (∀ j (τ : Ty), τs[j]? = some τ → τ.hasNestedMut = Bool.true → keyPresRegionsFor paramKP (idx + j) = []) →
      (∀ ℓ, (vs.map (·.countBorrowMut ℓ)).sum ≤ 1) →
      (∀ r ∈ regions, τs.flatMap (Ty.nestedMutInnerDataTysAt r) = [] ∨
        τs.all (fun τ => !τ.mayEmitDirectMutProj r) = Bool.true) →
      (∀ r ∈ regions, τs.all (Ty.nestedParamInnerClean r) = Bool.true) →
      (∀ r ∈ regions, nestedArgMutOrderListAux r vs τs = Bool.true) →
    ∀ {fs : List FracMap} {llbcs : List LLBC.Val} {hvs : List DataVal} {pls : List PL.PLVal}
      {us : List LLBC.Unnamed},
      fs.length = vs.length → llbcs.length = vs.length → hvs.length = vs.length →
      pls.length = vs.length → us.length = vs.length →
      ([∗list] p ∈ vs.zip (fs.zip (llbcs.zip (hvs.zip (pls.zip us)))),
        LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗ (p.2.2.2.2.2 ↦anon[γt] p.2.2.1) ∗
        symRawShrBagOf γt S_sym (valAllSymBs p.1) ∗
        (∃ ρ_arg, OwnValFrac (GF := GF) γt L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1 S_sym)) ⊢
      ∃ (inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
        (symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
        ⌜List.Forall₂ (fun τ v_hv => TyMatchesLLBC τ v_hv.1 v_hv.2) τs (llbcs.zip hvs) ∧
          ShrTokMatch allShrs
            ((τs.zip (llbcs.zip hvs)).flatMap fun q => llbcShrLeavesNested q.1 q.2.1 q.2.2) ∧
          (τs.all (fun τ => !τ.hasNestedMut) = Bool.true →
            ShrTokMatch allShrs
              ((τs.zip (llbcs.zip hvs)).flatMap fun q => llbcShrLeaves q.1 q.2.1 q.2.2)) ∧
          allShrs.Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) ∧
          (∀ acc, fs.foldl FracMap.add acc = FracMap.add acc (shrFoldNested inShrs)) ∧
          (∀ r ∈ regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
            ps.map Prod.snd = τs →
            ProjInputsNested r paramKP idx vs τs ps_dir ps_nest projs_in pipe_in →
            List.Forall₂ (fun kp sl =>
              kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
              match kp.2.2 with
              | none => absProjKeyPresFor? sl.1 projs_in = none
              | some (v_in_l, shr_in) =>
                  ∃ σ_old r_old, absProjKeyPresFor? sl.1 projs_in = some (σ_old, sl.2) ∧
                    S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
              (llbcBorrowsOutKPListAtNested r paramKP idx ps llbcs)
              (ps_dir.flatMap activeBorrowMutTys) ∧
            ((ps.zip llbcs).flatMap fun q => llbcNestedPendingLoansAt r q.1.2 q.2) =
              pipe_in.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
            (∀ p ∈ pipe_in, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
            ((ps.zip llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) =
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) ∧
            (ps_nest.flatMap activeBorrowMutTys).length =
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length ∧
            (∀ p ∈ ps_nest.flatMap activeBorrowMutTys,
              isNestedMutSlot p.2 = Bool.false ∧ absProjKeyPresFor? p.1 projs_in = none) ∧
            (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
              (((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length) ∧
          (∀ r ps_dir ps_nest projs_in pipe_in,
            ProjInputsNested r paramKP idx vs τs ps_dir ps_nest projs_in pipe_in →
            ∀ ℓ, ((ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
              ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ) ∧
          (∀ x ∈ inShrs, x.1 ∈ regions ∧ Ω.containsLoanShr x.2.1 ∧
            ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
          (∀ x ∈ symShrs, x.1 ∈ regions)⌝ ∗
        ([∗list] p ∈ pls.zip (llbcs.zip us),
          LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon[γt] p.2.1)) ∗
        rawShrTokBag γt (allShrs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
        ⌜∀ r ∈ regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
          ps.map Prod.snd = τs →
          ProjInputsNested r paramKP idx vs τs ps_dir ps_nest projs_in pipe_in →
          ∀ (ctx : NestedResCtx GF) (allProjs : List AbsProj) hvs,
            (∀ p ∈ ps_nest.flatMap activeBorrowMutTys, absProjKeyPresFor? p.1 allProjs = none) →
            hvs.length =
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length →
            concreteProjMut (GF := GF) γt r
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) hvs ⊢
              absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx allProjs
                (ps_nest.flatMap activeBorrowMutTys) hvs⌝ ∗
        ⌜∀ r ∈ regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
          ps.map Prod.snd = τs →
          ProjInputsNested r paramKP idx vs τs ps_dir ps_nest projs_in pipe_in →
          ∀ hvs, hvs.length =
            (((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
            concreteProjMut (GF := GF) γt r
              (((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
              absProjMutOutputs (GF := GF) γt S_sym projs_in hvs⌝ ∗
        ⌜∀ r ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
          ps.map Prod.snd = τs →
          ProjInputsNested r paramKP idx vs τs ps_dir ps_nest projs_in pipe_in →
          rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
            concreteProjShr γt r
              ((ps.zip llbcs).flatMap fun q =>
                adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) ⊢
            absProjShrOutputs γt S_sym projs_in⌝ := by
  intro idx vs τs hwt
  induction hwt with
  | nil idx =>
    intro _ _ _ _ _ _ fs llbcs hvs pls us hlf hll hlh hlp hlu
    cases fs with | cons => cases hlf | nil => ?_
    cases llbcs with | cons => cases hll | nil => ?_
    cases hvs with | cons => cases hlh | nil => ?_
    cases pls with | cons => cases hlp | nil => ?_
    cases us with | cons => cases hlu | nil => ?_
    iintro _
    iexists [], [], []
    isplitl []
    · ipureintro
      refine ⟨.nil, .nil, (fun _ => .nil), List.Perm.nil, (fun acc => by simp [shrFoldNested, FracMap.add_empty]),
        ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
      · intro r _ ps_dir ps_nest projs_in pipe_in ps hps hpi
        cases ps with | cons => cases hps | nil => ?_
        cases hpi
        exact ⟨.nil, rfl, (fun _ h => by cases h), rfl, rfl, (fun _ h => by cases h), rfl⟩
      · intro r ps_dir ps_nest projs_in pipe_in hpi ℓ
        cases hpi; simp
    isplitl []; · (dsimp only [List.zip_nil_left, bigSepL]; exact .rfl)
    isplitl []; · exact .rfl
    isplitl []
    · ipureintro
      intro r _ ps_dir ps_nest projs_in pipe_in ps hps hpi ctx allProjs hvs_p _ hlen_p
      cases ps with | cons => cases hps | nil => ?_
      cases hpi; cases hvs_p with | cons => cases hlen_p | nil => exact BI.Affine.affine
    isplitl []
    · ipureintro
      intro r _ ps_dir ps_nest projs_in pipe_in ps hps hpi hvs_p hlen_p
      cases ps with | cons => cases hps | nil => ?_
      cases hpi; cases hvs_p with | cons => cases hlen_p | nil => exact BI.Affine.affine
    · ipureintro
      intro r ps_dir ps_nest projs_in pipe_in ps hps hpi
      cases ps with | cons => cases hps | nil => ?_
      cases hpi; exact BI.Affine.affine
  | @cons idx v vs τ τs hhead htail ih =>
    intro hnsum hkp_all hbms hnoMix hclean hord fs llbcs hvs pls us hlf hll hlh hlp hlu
    cases fs with | nil => cases hlf | cons f0 fs1 => ?_
    cases llbcs with | nil => cases hll | cons l0 llbcs1 => ?_
    cases hvs with | nil => cases hlh | cons hv0 hvs1 => ?_
    cases pls with | nil => cases hlp | cons pl0 pls1 => ?_
    cases us with | nil => cases hlu | cons u0 us1 => ?_
    simp only [List.all_cons, Bool.and_eq_true] at hnsum
    have hkp0 : τ.hasNestedMut = Bool.true → keyPresRegionsFor paramKP idx = [] := fun h => by
      have := hkp_all 0 τ rfl h; simpa using this
    have hkp1 : ∀ j (τ' : Ty), τs[j]? = some τ' → τ'.hasNestedMut = Bool.true →
        keyPresRegionsFor paramKP ((idx + 1) + j) = [] := fun j τ' hj h => by
      have hidx : idx + 1 + j = idx + (j + 1) := by omega
      rw [hidx]; exact hkp_all (j + 1) τ' (by simpa using hj) h
    obtain ⟨hbms0, hbms1⟩ := list_countBorrowMut_sum_le_split hbms
    have hnoMix0 : ∀ r ∈ regions, τ.nestedMutInnerDataTysAt r = [] ∨ τ.mayEmitDirectMutProj r = Bool.false := by
      intro r hr
      rcases hnoMix r hr with hm | hm
      · simp only [List.flatMap_cons, List.append_eq_nil_iff] at hm; exact .inl hm.1
      · simp only [List.all_cons, Bool.and_eq_true] at hm; exact .inr (by simpa using hm.1)
    have hnoMix1 : ∀ r ∈ regions, τs.flatMap (Ty.nestedMutInnerDataTysAt r) = [] ∨
        τs.all (fun τ' => !τ'.mayEmitDirectMutProj r) = Bool.true := by
      intro r hr
      rcases hnoMix r hr with hm | hm
      · simp only [List.flatMap_cons, List.append_eq_nil_iff] at hm; exact .inl hm.2
      · simp only [List.all_cons, Bool.and_eq_true] at hm; exact .inr hm.2
    have hclean0 : ∀ r ∈ regions, τ.nestedParamInnerClean r = Bool.true := fun r hr => by
      have := hclean r hr; simp only [List.all_cons, Bool.and_eq_true] at this; exact this.1
    have hclean1 : ∀ r ∈ regions, τs.all (Ty.nestedParamInnerClean r) = Bool.true := fun r hr => by
      have := hclean r hr; simp only [List.all_cons, Bool.and_eq_true] at this; exact this.2
    have hord0 : ∀ r ∈ regions, nestedArgMutOrderAux r v τ = Bool.true := fun r hr => by
      have := hord r hr; simp only [nestedArgMutOrderListAux, Bool.and_eq_true] at this; exact this.1.1
    have hord1 : ∀ r ∈ regions, nestedArgMutOrderListAux r vs τs = Bool.true := fun r hr => by
      have := hord r hr; simp only [nestedArgMutOrderListAux, Bool.and_eq_true] at this; exact this.2
    dsimp only [List.zip_cons_cons, bigSepL]
    iintro ⟨⟨Hconc0, Hanon0, Hsb0, ⟨%ρ0, Hov0⟩⟩, Hrest⟩
    icases (ownValFrac_peek_argFacts (τ := τ) (L := L) (S := S) (S_sym := S_sym)
        (f := f0) (v_llbc := l0) (hv := hv0)) $$ Hov0 with
      ⟨%hfacts0, Hov0⟩
    ihave H_ex := (ownValFrac_wellTypedArgNested_extract (f := f0) (v_llbc := l0) (hv := hv0)
        hval hall huniq hhead hnsum.1 hkp0) $$
      [Hov0 Hsb0]
    · isplitl [Hov0]; · iexact Hov0
      · iexact Hsb0
    icases H_ex with ⟨%in0, %sym0, %all0, ⟨%hm0, %hsm0, %hsm0_s, %hp0, %hf0, %hin0, %hsym0, %hsr0, %hsh0⟩, Hraw0⟩
    icases (ih hnsum.2 hkp1 hbms1 hnoMix1 hclean1 hord1
        (Nat.succ.inj hlf) (Nat.succ.inj hll) (Nat.succ.inj hlh)
        (Nat.succ.inj hlp) (Nat.succ.inj hlu)) $$ Hrest with
      ⟨%in1, %sym1, %all1,
        ⟨%hm1, %hsm1, %hsm1_s, %hp1, %hf1, %hreg1, %hsr1, %hin1, %hsym1⟩,
        Hlist1, Hraw1, %hconcMut1, %hprojMut1, %hprojShr1⟩
    iexists (in0 ++ in1), (sym0 ++ sym1), (all0 ++ all1)
    isplitl []
    · ipureintro
      refine ⟨.cons hm0 hm1, ?_, fun hnn => ?_, ?_, fun acc => ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.flatMap_cons]
        rw [ShrTokMatch]; exact List.Forall₂.append hsm0 hsm1
      · simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hnn
        simp only [List.flatMap_cons]
        rw [ShrTokMatch]; exact List.Forall₂.append (hsm0_s hnn.1) (hsm1_s hnn.2)
      · rw [List.map_append]
        refine (List.Perm.append hp0 hp1).trans ?_
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ (by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm)
      · rw [List.foldl_cons, hf1 (FracMap.add acc f0), hf0, shrFoldNested_append, FracMap.add_assoc]
      · intro r hr ps_dir ps_nest projs_in pipe_in ps hps hpi
        cases ps with | nil => cases hps | cons p0 ps1 => ?_
        simp only [List.map_cons, List.cons.injEq] at hps
        rcases hps with ⟨hp0_eq, hps1_eq⟩; subst hp0_eq
        cases hpi with
        | cons hpi0 hpi1 =>
          rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
          obtain ⟨hkp_tl, hpend_tl, hpendm_tl, hsplit_tl, hlen_tl, hnest_tl, hpm_tl⟩ :=
            hreg1 r hr dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1
          obtain ⟨hpend_hd, hpendm_hd⟩ :=
            projInputNested_pendingLoans_match hhead hfacts0 hnsum.1 hkp0 hpi0
          have hkp_hd := projInputNested_borrowsOutKP_match rfl hhead hfacts0 hnsum.1 hkp0 hbms0 hpi0
          have hn1 : ∀ sl ∈ dir0.flatMap activeBorrowMutTys, absProjKeyPresFor? sl.1 projs1 = none := by
            intro sl hsl
            refine absProjKeyPresFor?_none_of_noKeyPres fun q hq ℓ' σ' τ' heq => ?_
            subst heq
            have hc0 := projInputNested_dir_mem_countBorrowMut hpi0 hsl
            have hc1 := projInputsNested_keyPres_mem_countBorrowMut hpi1 hq
            have := hbms sl.1; simp only [List.map_cons, List.sum_cons] at this
            intro h_eq; rw [h_eq] at hc1; omega
          have hn0 : ∀ sl ∈ dir1.flatMap activeBorrowMutTys, absProjKeyPresFor? sl.1 projs0 = none := by
            intro sl hsl
            refine absProjKeyPresFor?_none_of_noKeyPres fun q hq ℓ' σ' τ' heq => ?_
            subst heq
            have hc1 := projInputsNested_dir_mem_countBorrowMut hpi1 hsl
            have hc0 := projInputNested_keyPres_mem_countBorrowMut hpi0 hq
            have := hbms sl.1; simp only [List.map_cons, List.sum_cons] at this
            intro h_eq; rw [h_eq] at hc0; omega
          obtain ⟨hl_c0, hnn_c0, _, hpl_c0, _⟩ := projInputNested_mutProj_match (GF := GF) (γt := γt)
            hhead hfacts0 hnsum.1 hkp0 (hclean0 r hr) (hord0 r hr) (hnoMix0 r hr) hpi0
          have hsp0 := llbcNestedParamMutSlots_split_of_wellTyped hhead hfacts0 hnsum.1 hkp0
            (hclean0 r hr) (hord0 r hr)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [llbcBorrowsOutKPListAtNested]; rw [List.flatMap_append]
            exact list_forall₂_append_ns
              (list_forall₂_borrowsKP_weaken_projs hkp_hd hn1)
              (list_forall₂_borrowsKP_weaken_projs_left hkp_tl hn0)
          · simp only [List.zip_cons_cons, List.flatMap_cons]
            rw [List.filterMap_append, hpend_hd, hpend_tl]; rfl
          · intro p hp
            rcases List.mem_append.mp hp with hp_a | hp_b
            · exact hpendm_hd p hp_a
            · exact hpendm_tl p hp_b
          · simp only [List.zip_cons_cons, List.flatMap_cons]
            rw [hsp0, hsplit_tl]
            have hord_r := hord r hr
            simp only [nestedArgMutOrderListAux, Bool.and_eq_true, Bool.not_eq_true'] at hord_r
            rcases Bool.and_eq_false_iff.mp hord_r.1.2 with hsym0_f | hconc1_f
            · rw [llbcNestedParamMutSlotsSym_eq_nil_of_valHasSym_false p0.2 v l0 hsym0_f]; simp
            · have hconc1_nil :=
                flatMap_llbcNestedParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false
                  (r := r) (llbcs := llbcs1) hps1_eq hconc1_f
              rw [hconc1_nil]; simp
          · simp only [List.zip_cons_cons, List.flatMap_cons, List.flatMap_append, List.length_append]
            rw [hl_c0, hlen_tl]
          · rw [List.flatMap_append]
            intro p hp
            rcases List.mem_append.mp hp with hp0_m | hp1_m
            · refine ⟨hnn_c0 p hp0_m, ?_⟩
              have hkp_p0 : absProjKeyPresFor? p.1 projs0 = none := by
                refine absProjKeyPresFor?_none_of_noKeyPres fun q hq ℓ' σ' τ' heq => ?_
                subst heq
                by_cases hnn_t : p0.2.hasNestedMut = Bool.true
                · have hkpe := hkp0 hnn_t
                  rw [hkpe] at hpi0
                  exact False.elim (projInputNested_no_keyPres_of_kpRegions_nil hpi0 hq)
                · have hnf := Bool.eq_false_iff.mpr hnn_t
                  rw [(projInputNested_isNested_eq_nil_of_hasNestedMut_false hnf hpi0).1] at hp0_m
                  cases hp0_m
              have hkp_p1 : absProjKeyPresFor? p.1 projs1 = none := by
                refine absProjKeyPresFor?_none_of_noKeyPres fun q hq ℓ' σ' τ' heq => ?_
                subst heq
                have hc_n := projInputNested_nest_mem_countBorrowMut hpi0 hp0_m
                have hc_k := projInputsNested_keyPres_mem_countBorrowMut hpi1 hq
                have := hbms p.1; simp only [List.map_cons, List.sum_cons] at this
                intro heq; rw [heq] at hc_k; omega
              exact (absProjKeyPresFor?_append_left_none hkp_p0).trans hkp_p1
            · refine ⟨(hnest_tl p hp1_m).1, ?_⟩
              have hkp_p0 : absProjKeyPresFor? p.1 projs0 = none := by
                refine absProjKeyPresFor?_none_of_noKeyPres fun q hq ℓ' σ' τ' heq => ?_
                subst heq
                have hc_n := projInputsNested_nest_mem_countBorrowMut hpi1 hp1_m
                have hc_k := projInputNested_keyPres_mem_countBorrowMut hpi0 hq
                have := hbms p.1; simp only [List.map_cons, List.sum_cons] at this
                intro heq; rw [heq] at hc_k; omega
              exact (absProjKeyPresFor?_append_left_none hkp_p0).trans (hnest_tl p hp1_m).2
          · simp only [List.filterMap_append, List.length_append, hpl_c0, hpm_tl]
            rcases hnoMix r hr with hm | hm
            · simp only [List.flatMap_cons, List.append_eq_nil_iff] at hm
              have hsy0 := llbcNestedParamMutSlotsSym_eq_nil_of_tys_nil p0.2 v l0 hm.1
              have hsy1 := flatMap_llbcNestedParamMutSlotsSym_eq_nil_of_tys_nil (r := r) (vs := vs) (llbcs := llbcs1) hps1_eq hm.2
              simp [List.zip_cons_cons, List.flatMap_cons, hsy0, hsy1]
            · simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hm
              have hd0 := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (r := r) (v := l0) hm.1
              have hd1 := flatMap_llbcMutProjSlotsAt_eq_nil_of_mayEmit_false (r := r) (llbcs := llbcs1) hps1_eq hm.2
              simp [List.zip_cons_cons, List.flatMap_cons, hd0, hd1]
      · intro r ps_dir ps_nest projs_in pipe_in hpi ℓ
        cases hpi with
        | cons hpi0 hpi1 =>
          rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
          have h_split :
              (((dir0 ++ dir1) ++ (nest0 ++ nest1)).any (Val.containsBorrowShrRes ℓ) = Bool.true) ↔
              (((dir0 ++ nest0).any (Val.containsBorrowShrRes ℓ) = Bool.true) ∨
                ((dir1 ++ nest1).any (Val.containsBorrowShrRes ℓ) = Bool.true)) := by
            simp only [List.any_append, Bool.or_eq_true]
            refine ⟨?_, ?_⟩
            · rintro ((h | h) | (h | h))
              · exact .inl (.inl h)
              · exact .inr (.inl h)
              · exact .inl (.inr h)
              · exact .inr (.inr h)
            · rintro ((h | h) | (h | h))
              · exact .inl (.inl h)
              · exact .inr (.inl h)
              · exact .inl (.inr h)
              · exact .inr (.inr h)
          rw [h_split, valHasShrAt_eq_of_projInputNested hpi0, hsr0 r ℓ, hsr1 r _ _ _ _ hpi1 ℓ]
          constructor
          · rintro (⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩)
            · exact ⟨x, List.mem_append.mpr (.inl hx), h1, h2⟩
            · exact ⟨x, List.mem_append.mpr (.inr hx), h1, h2⟩
          · rintro ⟨x, hx, h1, h2⟩
            rcases List.mem_append.mp hx with hx0 | hx1
            · exact .inl ⟨x, hx0, h1, h2⟩
            · exact .inr ⟨x, hx1, h1, h2⟩
      · intro x hx; rcases List.mem_append.mp hx with hx0 | hx1
        · exact ⟨(hin0 x hx0).1, (hin0 x hx0).2.2⟩
        · exact hin1 x hx1
      · intro x hx; rcases List.mem_append.mp hx with hx0 | hx1
        · exact hsym0 x hx0
        · exact hsym1 x hx1
    isplitl [Hconc0 Hanon0 Hlist1]
    · dsimp only [List.zip_cons_cons, bigSepL]; iframe Hconc0 Hanon0 Hlist1
    isplitl [Hraw0 Hraw1]
    · rw [List.map_append]; iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr; iframe Hraw0 Hraw1
    isplitl []
    · ipureintro
      intro r hr ps_dir ps_nest projs_in pipe_in ps hps hpi ctx allProjs hvs_p hall_p hlen_p
      cases ps with | nil => cases hps | cons p0 ps1 => ?_
      simp only [List.map_cons, List.cons.injEq] at hps
      rcases hps with ⟨hp0_eq, hps1_eq⟩; subst hp0_eq
      cases hpi with
      | cons hpi0 hpi1 =>
        rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
        obtain ⟨hl_c0, hnn_c0, hc_0, _, _⟩ := projInputNested_mutProj_match (GF := GF) hhead hfacts0 hnsum.1 hkp0
          (hclean0 r hr) (hord0 r hr) (hnoMix0 r hr) hpi0
        obtain ⟨_, _, _, _, hlen_tl, hnest_tl, _⟩ := hreg1 r hr dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1
        simp only [List.zip_cons_cons, List.flatMap_cons] at hlen_p ⊢
        rw [List.length_append] at hlen_p
        rw [List.flatMap_append] at hall_p ⊢
        refine (concreteProjMut_append _ _ hvs_p).mp.trans ?_
        refine (BI.sep_mono (hc_0 ctx allProjs _ (fun p hp => hall_p p (List.mem_append.mpr (.inl hp))) (by simp [hlen_p]))
          (hconcMut1 r hr dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1 ctx allProjs _
            (fun p hp => hall_p p (List.mem_append.mpr (.inr hp))) (by simp [hlen_p]))).trans ?_
        have happ := absMutBorrowOutputsWithKPNested_append (GF := GF) (γt := γt) (L := L)
          (S_sym := S_sym) (ctx := ctx) (projs := allProjs)
          (slots₀ := nest0.flatMap activeBorrowMutTys)
          (slots₁ := nest1.flatMap activeBorrowMutTys) (hvs := hvs_p) (by simp [hl_c0, hlen_tl, hlen_p])
          (fun p hp => by rcases List.mem_append.mp hp with ha | hb; exact hnn_c0 p ha; exact (hnest_tl p hb).1)
        simpa [hl_c0] using happ.mpr
    isplitl []
    · ipureintro
      intro r hr ps_dir ps_nest projs_in pipe_in ps hps hpi hvs_p hlen_p
      cases ps with | nil => cases hps | cons p0 ps1 => ?_
      simp only [List.map_cons, List.cons.injEq] at hps
      rcases hps with ⟨hp0_eq, hps1_eq⟩; subst hp0_eq
      cases hpi with
      | cons hpi0 hpi1 =>
        rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
        obtain ⟨_, _, _, hpl_c0, hpe_c0⟩ := projInputNested_mutProj_match (GF := GF) hhead hfacts0 hnsum.1 hkp0
          (hclean0 r hr) (hord0 r hr) (hnoMix0 r hr) hpi0
        have hpe_tl := hprojMut1 r hr dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1
        rcases hnoMix r hr with hm | hm
        · simp only [List.flatMap_cons, List.append_eq_nil_iff] at hm
          have hsy0 := llbcNestedParamMutSlotsSym_eq_nil_of_tys_nil p0.2 v l0 hm.1
          have hsy1 := flatMap_llbcNestedParamMutSlotsSym_eq_nil_of_tys_nil (r := r) (vs := vs) (llbcs := llbcs1) hps1_eq hm.2
          rw [hsy0, List.append_nil] at hpl_c0 hpe_c0
          simp only [List.zip_cons_cons, List.flatMap_cons] at hlen_p ⊢
          rw [hsy0, hsy1, List.append_nil, List.append_nil] at hlen_p ⊢
          have hpe_tl' : ∀ hvs', hvs'.length = ((ps1.zip llbcs1).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
              concreteProjMut (GF := GF) γt r ((ps1.zip llbcs1).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs' ⊢
                absProjMutOutputs (GF := GF) γt S_sym projs1 hvs' := fun hvs' hl' => by
            have := hpe_tl hvs' (by rw [hsy1, List.append_nil]; exact hl')
            rwa [hsy1, List.append_nil] at this
          exact concreteProjMut_append_ent_absProjMutOutputs hpl_c0 hpe_c0 hpe_tl' hvs_p hlen_p
        · simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hm
          have hd0 := llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false (r := r) (v := l0) hm.1
          have hd1 := flatMap_llbcMutProjSlotsAt_eq_nil_of_mayEmit_false (r := r) (llbcs := llbcs1) hps1_eq hm.2
          rw [hd0, List.nil_append] at hpl_c0 hpe_c0
          simp only [List.zip_cons_cons, List.flatMap_cons] at hlen_p ⊢
          rw [hd0, hd1, List.nil_append, List.nil_append] at hlen_p ⊢
          have hpe_tl' : ∀ hvs', hvs'.length =
                ((ps1.zip (vs.zip llbcs1)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2).length →
              concreteProjMut (GF := GF) γt r
                ((ps1.zip (vs.zip llbcs1)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) hvs' ⊢
                absProjMutOutputs (GF := GF) γt S_sym projs1 hvs' := fun hvs' hl' => by
            have := hpe_tl hvs' (by rw [hd1, List.nil_append]; exact hl')
            rwa [hd1, List.nil_append] at this
          exact concreteProjMut_append_ent_absProjMutOutputs hpl_c0 hpe_c0 hpe_tl' hvs_p hlen_p
    · ipureintro
      intro r ps_dir ps_nest projs_in pipe_in ps hps hpi
      cases ps with | nil => cases hps | cons p0 ps1 => ?_
      simp only [List.map_cons, List.cons.injEq] at hps
      rcases hps with ⟨hp0_eq, hps1_eq⟩; subst hp0_eq
      cases hpi with
      | cons hpi0 hpi1 =>
        rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
        simp only [List.zip_cons_cons, List.flatMap_cons]
        rw [shrTokAt_append_ns]
        iintro ⟨Hshr, Hcp⟩
        icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hshr with ⟨Hs0, Hs1⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hcp with ⟨Hc0, Hc1⟩
        ihave Hp0 := hsh0 r dir0 nest0 projs0 pipe0 hpi0 $$ [Hs0 Hc0]
        · iframe Hs0 Hc0
        ihave Hp1 := hprojShr1 r dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1 $$ [Hs1 Hc1]
        · iframe Hs1 Hc1
        iapply (absProjShrOutputs_append_ns (GF := GF) (γt := γt) (S_sym := S_sym))
        iframe Hp0 Hp1

private theorem projInputNested_to_projInput_of_wellTypedArg_noNestedMut
    {Ω : LLBCSharp.State} {regions kpRegions : List RegionVar} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      WellTypedArg Ω regions kpRegions v τ →
      τ.hasNestedMut = Bool.false →
      ProjInputNested r kpRegions allowAny v τ dir nest projs pipe →
      nest = [] ∧ pipe = [] ∧ ProjInput r kpRegions v τ dir projs := by
  intro allowAny v τ dir nest projs pipe hwt hnn hpi
  induction hpi with
  | base h => exact ⟨rfl, rfl, h⟩
  | @pair _ _ _ τ₀ τ₁ _ _ _ _ _ _ _ _ h₀ h₁ ih₀ ih₁ =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    cases hwt with
    | symbolic hnb hp _ _ =>
      obtain ⟨_, h_n, _, h_p, hp_out⟩ := projInputNested_isPlainVal_eq_nil hnb hp (.pair h₀ h₁)
      exact ⟨h_n, h_p, hp_out⟩
    | pair hw₀ hw₁ =>
      obtain ⟨rfl, rfl, hp₀⟩ := ih₀ hw₀ hnn.1
      obtain ⟨rfl, rfl, hp₁⟩ := ih₁ hw₁ hnn.2
      exact ⟨rfl, rfl, .pair hp₀ hp₁⟩
  | sumLeft h₀ heq₁ hnm ih₀ =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    cases hwt with
    | symbolic hnb hp _ _ =>
      obtain ⟨_, h_n, _, h_p, hp_out⟩ := projInputNested_isPlainVal_eq_nil hnb hp (.sumLeft h₀ heq₁ hnm)
      exact ⟨h_n, h_p, hp_out⟩
    | sumLeft hw₀ _ =>
      obtain ⟨rfl, rfl, hp₀⟩ := ih₀ hw₀ hnn.1
      exact ⟨rfl, rfl, .sumLeft hp₀ heq₁ hnm⟩
  | sumRight h₁ heq₀ hnm ih₁ =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    cases hwt with
    | symbolic hnb hp _ _ =>
      obtain ⟨_, h_n, _, h_p, hp_out⟩ := projInputNested_isPlainVal_eq_nil hnb hp (.sumRight h₁ heq₀ hnm)
      exact ⟨h_n, h_p, hp_out⟩
    | sumRight hw₁ _ =>
      obtain ⟨rfl, rfl, hp₁⟩ := ih₁ hw₁ hnn.2
      exact ⟨rfl, rfl, .sumRight hp₁ heq₀ hnm⟩
  | mutNested hbor hflat _ _ _ =>
    simp [Ty.hasNestedMut, hbor, hflat] at hnn
  | symProjInner hreg hflat heq hnr =>
    cases hwt with
    | symbolic _ hplain _ _ => simp [Val.isPlainVal] at hplain
    | symProj _ _ _ _ hhead _ _ => exact ⟨rfl, rfl, .symProj hreg hflat heq hhead hnr⟩

theorem callArgsFlatInNested_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions : List RegionVar} {paramKP : List (Nat × List RegionVar)}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ_s : DataEnv}
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ_s v_shr u_pl hv_s S_sym)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr) :
    ∀ {idx : Nat} {vs : List Val} {τs : List Ty},
      WellTypedArgs Ω regions paramKP idx vs τs →
      τs.all (fun τ => !τ.hasNestedMut) = Bool.true →
      (∀ ℓ, (vs.map (·.countBorrowMut ℓ)).sum ≤ 1) →
    ∀ {fs : List FracMap} {llbcs : List LLBC.Val} {hvs : List DataVal} {pls : List PL.PLVal}
      {us : List LLBC.Unnamed},
      fs.length = vs.length → llbcs.length = vs.length → hvs.length = vs.length →
      pls.length = vs.length → us.length = vs.length →
      ([∗list] p ∈ vs.zip (fs.zip (llbcs.zip (hvs.zip (pls.zip us)))),
        LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗ (p.2.2.2.2.2 ↦anon[γt] p.2.2.1) ∗
        symRawShrBagOf γt S_sym (valAllSymBs p.1) ∗
        (∃ ρ_arg, OwnValFrac (GF := GF) γt L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1 S_sym)) ⊢
      ∃ (inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
        (symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
        ⌜List.Forall₂ (fun τ v_hv => TyMatchesLLBC τ v_hv.1 v_hv.2) τs (llbcs.zip hvs) ∧
          ShrTokMatch allShrs
            ((τs.zip (llbcs.zip hvs)).flatMap fun q => llbcShrLeavesNested q.1 q.2.1 q.2.2) ∧
          (τs.all (fun τ => !τ.hasNestedMut) = Bool.true →
            ShrTokMatch allShrs
              ((τs.zip (llbcs.zip hvs)).flatMap fun q => llbcShrLeaves q.1 q.2.1 q.2.2)) ∧
          allShrs.Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) ∧
          (∀ acc, fs.foldl FracMap.add acc = FracMap.add acc (shrFoldNested inShrs)) ∧
          (∀ r ∈ regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
            ps.map Prod.snd = τs →
            ProjInputsNested r paramKP idx vs τs ps_dir ps_nest projs_in pipe_in →
            List.Forall₂ (fun kp sl =>
              kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
              match kp.2.2 with
              | none => absProjKeyPresFor? sl.1 projs_in = none
              | some (v_in_l, shr_in) =>
                  ∃ σ_old r_old, absProjKeyPresFor? sl.1 projs_in = some (σ_old, sl.2) ∧
                    S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
              (llbcBorrowsOutKPListAtNested r paramKP idx ps llbcs)
              (ps_dir.flatMap activeBorrowMutTys) ∧
            ((ps.zip llbcs).flatMap fun q => llbcNestedPendingLoansAt r q.1.2 q.2) =
              pipe_in.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
            (∀ p ∈ pipe_in, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
            ((ps.zip llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) =
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) ∧
            (ps_nest.flatMap activeBorrowMutTys).length =
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length ∧
            (∀ p ∈ ps_nest.flatMap activeBorrowMutTys,
              isNestedMutSlot p.2 = Bool.false ∧ absProjKeyPresFor? p.1 projs_in = none) ∧
            (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
              (((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length) ∧
          (∀ r ps_dir ps_nest projs_in pipe_in,
            ProjInputsNested r paramKP idx vs τs ps_dir ps_nest projs_in pipe_in →
            ∀ ℓ, ((ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
              ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ) ∧
          (∀ x ∈ inShrs, x.1 ∈ regions ∧ Ω.containsLoanShr x.2.1 ∧
            ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
          (∀ x ∈ symShrs, x.1 ∈ regions)⌝ ∗
        ([∗list] p ∈ pls.zip (llbcs.zip us),
          LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon[γt] p.2.1)) ∗
        rawShrTokBag γt (allShrs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
        ⌜∀ r ∈ regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
          ps.map Prod.snd = τs →
          ProjInputsNested r paramKP idx vs τs ps_dir ps_nest projs_in pipe_in →
          ∀ (ctx : NestedResCtx GF) (allProjs : List AbsProj) hvs,
            (∀ p ∈ ps_nest.flatMap activeBorrowMutTys, absProjKeyPresFor? p.1 allProjs = none) →
            hvs.length =
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length →
            concreteProjMut (GF := GF) γt r
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) hvs ⊢
              absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx allProjs
                (ps_nest.flatMap activeBorrowMutTys) hvs⌝ ∗
        ⌜∀ r ∈ regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
          ps.map Prod.snd = τs →
          ProjInputsNested r paramKP idx vs τs ps_dir ps_nest projs_in pipe_in →
          ∀ hvs, hvs.length =
            (((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
              ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
            concreteProjMut (GF := GF) γt r
              (((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                ((ps.zip (vs.zip llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
              absProjMutOutputs (GF := GF) γt S_sym projs_in hvs⌝ ∗
        ⌜∀ r ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
          ps.map Prod.snd = τs →
          ProjInputsNested r paramKP idx vs τs ps_dir ps_nest projs_in pipe_in →
          rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
            concreteProjShr γt r
              ((ps.zip llbcs).flatMap fun q =>
                adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) ⊢
            absProjShrOutputs γt S_sym projs_in⌝ := by
  intro idx vs τs hwt
  induction hwt with
  | nil idx =>
    intro _ _ fs llbcs hvs pls us hlf hll hlh hlp hlu
    cases fs with | cons => cases hlf | nil => ?_
    cases llbcs with | cons => cases hll | nil => ?_
    cases hvs with | cons => cases hlh | nil => ?_
    cases pls with | cons => cases hlp | nil => ?_
    cases us with | cons => cases hlu | nil => ?_
    iintro _
    iexists [], [], []
    isplitl []
    · ipureintro
      refine ⟨.nil, .nil, (fun _ => .nil), List.Perm.nil, (fun acc => by simp [shrFoldNested, FracMap.add_empty]),
        ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
      · intro r _ ps_dir ps_nest projs_in pipe_in ps hps hpi
        cases ps with | cons => cases hps | nil => ?_
        cases hpi
        exact ⟨.nil, rfl, (fun _ h => by cases h), rfl, rfl, (fun _ h => by cases h), rfl⟩
      · intro r ps_dir ps_nest projs_in pipe_in hpi ℓ
        cases hpi; simp
    isplitl []; · (dsimp only [List.zip_nil_left, bigSepL]; exact .rfl)
    isplitl []; · exact .rfl
    isplitl []
    · ipureintro
      intro r _ ps_dir ps_nest projs_in pipe_in ps hps hpi ctx allProjs hvs_p _ hlen_p
      cases ps with | cons => cases hps | nil => ?_
      cases hpi; cases hvs_p with | cons => cases hlen_p | nil => exact BI.Affine.affine
    isplitl []
    · ipureintro
      intro r _ ps_dir ps_nest projs_in pipe_in ps hps hpi hvs_p hlen_p
      cases ps with | cons => cases hps | nil => ?_
      cases hpi; cases hvs_p with | cons => cases hlen_p | nil => exact BI.Affine.affine
    · ipureintro
      intro r ps_dir ps_nest projs_in pipe_in ps hps hpi
      cases ps with | cons => cases hps | nil => ?_
      cases hpi; exact BI.Affine.affine
  | @cons idx v vs τ τs hhead htail ih =>
    intro hnn hbms fs llbcs hvs pls us hlf hll hlh hlp hlu
    cases fs with | nil => cases hlf | cons f0 fs1 => ?_
    cases llbcs with | nil => cases hll | cons l0 llbcs1 => ?_
    cases hvs with | nil => cases hlh | cons hv0 hvs1 => ?_
    cases pls with | nil => cases hlp | cons pl0 pls1 => ?_
    cases us with | nil => cases hlu | cons u0 us1 => ?_
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hnn
    have hkp0 : τ.hasNestedMut = Bool.true → keyPresRegionsFor paramKP idx = [] := fun h => by
      rw [hnn.1] at h; cases h
    obtain ⟨hbms0, hbms1⟩ := list_countBorrowMut_sum_le_split hbms
    dsimp only [List.zip_cons_cons, bigSepL]
    iintro ⟨⟨Hconc0, Hanon0, Hsb0, ⟨%ρ0, Hov0⟩⟩, Hrest⟩
    icases (ownValFrac_peek_argFacts (τ := τ) (L := L) (S := S) (S_sym := S_sym)
        (f := f0) (v_llbc := l0) (hv := hv0)) $$ Hov0 with
      ⟨%hfacts0, Hov0⟩
    ihave H_ex := (ownValFrac_wellTypedArg_extract_ns (f := f0) (v_llbc := l0) (hv := hv0)
        hval hall huniq hhead) $$
      [Hov0 Hsb0]
    · isplitl [Hov0]; · iexact Hov0
      · iexact Hsb0
    icases H_ex with ⟨%in0, %sym0, %all0, ⟨%hm0, %hsm0_flat, %hp0, %hf0, %hin0, %hsym0, %hsr0, %hsh0⟩, Hraw0⟩
    have hsm0 : ShrTokMatch all0 (llbcShrLeavesNested τ l0 hv0) := by
      rwa [llbcShrLeavesNested_eq_llbcShrLeaves_of_noNestedMut hnn.1]
    icases (ih hnn.2 hbms1
        (Nat.succ.inj hlf) (Nat.succ.inj hll) (Nat.succ.inj hlh)
        (Nat.succ.inj hlp) (Nat.succ.inj hlu)) $$ Hrest with
      ⟨%in1, %sym1, %all1,
        ⟨%hm1, %hsm1, %hsm1_s, %hp1, %hf1, %hreg1, %hsr1, %hin1, %hsym1⟩,
        Hlist1, Hraw1, %hconcMut1, %hprojMut1, %hprojShr1⟩
    iexists (in0 ++ in1), (sym0 ++ sym1), (all0 ++ all1)
    isplitl []
    · ipureintro
      refine ⟨.cons hm0 hm1, ?_, fun hnn_all => ?_, ?_, fun acc => ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.flatMap_cons]
        rw [ShrTokMatch]; exact List.Forall₂.append hsm0 hsm1
      · simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hnn_all
        simp only [List.flatMap_cons]
        rw [ShrTokMatch]; exact List.Forall₂.append hsm0_flat (hsm1_s hnn_all.2)
      · rw [List.map_append]
        refine (List.Perm.append hp0 hp1).trans ?_
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ (by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm)
      · rw [List.foldl_cons, hf1 (FracMap.add acc f0), hf0, shrFoldNested_append, FracMap.add_assoc]
      · intro r hr ps_dir ps_nest projs_in pipe_in ps hps hpi
        cases ps with | nil => cases hps | cons p0 ps1 => ?_
        simp only [List.map_cons, List.cons.injEq] at hps
        rcases hps with ⟨hp0_eq, hps1_eq⟩; subst hp0_eq
        cases hpi with
        | cons hpi0 hpi1 =>
          rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
          obtain ⟨hnest0_nil, hpipe0_nil, hpi0_base⟩ :=
            projInputNested_to_projInput_of_wellTypedArg_noNestedMut hhead hnn.1 hpi0
          subst hnest0_nil; subst hpipe0_nil
          obtain ⟨hkp_tl, hpend_tl, hpendm_tl, hsplit_tl, hlen_tl, hnest_tl, hpm_tl⟩ :=
            hreg1 r hr dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1
          have hkp_hd := projInput_borrowsOutKP_match rfl (.base hhead) hfacts0 hkp0 hbms0 hpi0_base
          have hn1 : ∀ sl ∈ dir0.flatMap activeBorrowMutTys, absProjKeyPresFor? sl.1 projs1 = none := by
            intro sl hsl
            refine absProjKeyPresFor?_none_of_noKeyPres fun q hq ℓ' σ' τ' heq => ?_
            subst heq
            have hc0 := projInputNested_dir_mem_countBorrowMut hpi0 hsl
            have hc1 := projInputsNested_keyPres_mem_countBorrowMut hpi1 hq
            have := hbms sl.1; simp only [List.map_cons, List.sum_cons] at this
            intro h_eq; rw [h_eq] at hc1; omega
          have hn0 : ∀ sl ∈ dir1.flatMap activeBorrowMutTys, absProjKeyPresFor? sl.1 projs0 = none := by
            intro sl hsl
            refine absProjKeyPresFor?_none_of_noKeyPres fun q hq ℓ' σ' τ' heq => ?_
            subst heq
            have hc1 := projInputsNested_dir_mem_countBorrowMut hpi1 hsl
            have hc0 := projInputNested_keyPres_mem_countBorrowMut hpi0 hq
            have := hbms sl.1; simp only [List.map_cons, List.sum_cons] at this
            intro h_eq; rw [h_eq] at hc0; omega
          obtain ⟨hpl_c0, _⟩ := projInput_mutProj_match (GF := GF) (γt := γt)
            (WellTypedArgNested.base (allowAny := Bool.false) hhead) hfacts0 hkp0 hpi0_base
          have hpend0_nil := llbcNestedPendingLoansAt_eq_nil_of_hasNestedMut_false (r := r) (v := l0) hnn.1
          have hslot0_nil := llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false (r := r) (v := l0) hnn.1
          have hc0_nil := llbcNestedParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false (r := r) p0.2 v l0
            (valHasConcreteNestedMutAt_false_of_hasNestedMut_false (r := r) p0.2 v hnn.1)
          have hs0_nil := llbcNestedParamMutSlotsSym_eq_nil_of_valHasSym_false (r := r) p0.2 v l0
            (valHasSymNestedMutAt_false_of_hasNestedMut_false (r := r) p0.2 v hnn.1)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [llbcBorrowsOutKPListAtNested]; rw [List.flatMap_append]
            exact list_forall₂_append_ns
              (list_forall₂_borrowsKP_weaken_projs hkp_hd hn1)
              (list_forall₂_borrowsKP_weaken_projs_left hkp_tl hn0)
          · simp only [List.zip_cons_cons, List.flatMap_cons, hpend0_nil, List.nil_append]
            exact hpend_tl
          · simpa using hpendm_tl
          · simp only [List.zip_cons_cons, List.flatMap_cons, hslot0_nil, hc0_nil, hs0_nil, List.nil_append]
            exact hsplit_tl
          · simp only [List.zip_cons_cons, List.flatMap_cons, hc0_nil, List.nil_append]
            exact hlen_tl
          · simp only [List.nil_append]
            intro p hp
            refine ⟨(hnest_tl p hp).1, ?_⟩
            have hkp_p0 : absProjKeyPresFor? p.1 projs0 = none := by
              refine absProjKeyPresFor?_none_of_noKeyPres fun q hq ℓ' σ' τ' heq => ?_
              subst heq
              have hc_n := projInputsNested_nest_mem_countBorrowMut hpi1 hp
              have hc_k := projInputNested_keyPres_mem_countBorrowMut hpi0 hq
              have := hbms p.1; simp only [List.map_cons, List.sum_cons] at this
              intro heq; rw [heq] at hc_k; omega
            exact (absProjKeyPresFor?_append_left_none hkp_p0).trans (hnest_tl p hp).2
          · simp only [List.zip_cons_cons, List.flatMap_cons, hs0_nil, List.nil_append,
              List.filterMap_append, List.length_append]
            rw [hpl_c0, hpm_tl]
            have hs1_nil : ((ps1.zip (vs.zip llbcs1)).flatMap fun q =>
                llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = [] := by
              apply List.flatMap_eq_nil_iff.mpr
              intro q hq
              have hq1 : q.1 ∈ ps1 := (List.of_mem_zip hq).1
              have hτ_mem : q.1.2 ∈ τs := hps1_eq ▸ List.mem_map_of_mem hq1
              have hnn_q : q.1.2.hasNestedMut = Bool.false := by
                have := List.all_eq_true.mp hnn.2 q.1.2 hτ_mem; simpa using this
              exact llbcNestedParamMutSlotsSym_eq_nil_of_valHasSym_false (r := r) q.1.2 q.2.1 q.2.2
                (valHasSymNestedMutAt_false_of_hasNestedMut_false (r := r) q.1.2 q.2.1 hnn_q)
            simp [hs1_nil]
      · intro r ps_dir ps_nest projs_in pipe_in hpi ℓ
        cases hpi with
        | cons hpi0 hpi1 =>
          rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
          have h_split :
              (((dir0 ++ dir1) ++ (nest0 ++ nest1)).any (Val.containsBorrowShrRes ℓ) = Bool.true) ↔
              (((dir0 ++ nest0).any (Val.containsBorrowShrRes ℓ) = Bool.true) ∨
                ((dir1 ++ nest1).any (Val.containsBorrowShrRes ℓ) = Bool.true)) := by
            simp only [List.any_append, Bool.or_eq_true]
            refine ⟨?_, ?_⟩
            · rintro ((h | h) | (h | h))
              · exact .inl (.inl h)
              · exact .inr (.inl h)
              · exact .inl (.inr h)
              · exact .inr (.inr h)
            · rintro ((h | h) | (h | h))
              · exact .inl (.inl h)
              · exact .inr (.inl h)
              · exact .inl (.inr h)
              · exact .inr (.inr h)
          rw [h_split, valHasShrAt_eq_of_projInputNested hpi0, hsr0 r ℓ, hsr1 r _ _ _ _ hpi1 ℓ]
          constructor
          · rintro (⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩)
            · exact ⟨x, List.mem_append.mpr (.inl hx), h1, h2⟩
            · exact ⟨x, List.mem_append.mpr (.inr hx), h1, h2⟩
          · rintro ⟨x, hx, h1, h2⟩
            rcases List.mem_append.mp hx with hx0 | hx1
            · exact .inl ⟨x, hx0, h1, h2⟩
            · exact .inr ⟨x, hx1, h1, h2⟩
      · intro x hx; rcases List.mem_append.mp hx with hx0 | hx1
        · exact ⟨(hin0 x hx0).1, (hin0 x hx0).2.2⟩
        · exact hin1 x hx1
      · intro x hx; rcases List.mem_append.mp hx with hx0 | hx1
        · exact hsym0 x hx0
        · exact hsym1 x hx1
    isplitl [Hconc0 Hanon0 Hlist1]
    · dsimp only [List.zip_cons_cons, bigSepL]; iframe Hconc0 Hanon0 Hlist1
    isplitl [Hraw0 Hraw1]
    · rw [List.map_append]; iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr; iframe Hraw0 Hraw1
    isplitl []
    · ipureintro
      intro r hr ps_dir ps_nest projs_in pipe_in ps hps hpi ctx allProjs hvs_p hall_p hlen_p
      cases ps with | nil => cases hps | cons p0 ps1 => ?_
      simp only [List.map_cons, List.cons.injEq] at hps
      rcases hps with ⟨hp0_eq, hps1_eq⟩; subst hp0_eq
      cases hpi with
      | cons hpi0 hpi1 =>
        rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
        obtain ⟨hnest0_nil, hpipe0_nil, _⟩ :=
          projInputNested_to_projInput_of_wellTypedArg_noNestedMut hhead hnn.1 hpi0
        subst hnest0_nil; subst hpipe0_nil
        have hc0_nil := llbcNestedParamMutSlotsConcrete_eq_nil_of_valHasConcrete_false (r := r) p0.2 v l0
          (valHasConcreteNestedMutAt_false_of_hasNestedMut_false (r := r) p0.2 v hnn.1)
        simp only [List.zip_cons_cons, List.flatMap_cons, hc0_nil, List.nil_append] at hlen_p ⊢
        exact hconcMut1 r hr dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1 ctx allProjs hvs_p hall_p hlen_p
    isplitl []
    · ipureintro
      intro r hr ps_dir ps_nest projs_in pipe_in ps hps hpi hvs_p hlen_p
      cases ps with | nil => cases hps | cons p0 ps1 => ?_
      simp only [List.map_cons, List.cons.injEq] at hps
      rcases hps with ⟨hp0_eq, hps1_eq⟩; subst hp0_eq
      cases hpi with
      | cons hpi0 hpi1 =>
        rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
        obtain ⟨hnest0_nil, hpipe0_nil, hpi0_base⟩ :=
          projInputNested_to_projInput_of_wellTypedArg_noNestedMut hhead hnn.1 hpi0
        subst hnest0_nil; subst hpipe0_nil
        obtain ⟨hpl_c0, hpe_c0⟩ := projInput_mutProj_match (GF := GF) (γt := γt)
          (WellTypedArgNested.base (allowAny := Bool.false) hhead) hfacts0 hkp0 hpi0_base
        have hpe_tl := hprojMut1 r hr dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1
        have hs0_nil := llbcNestedParamMutSlotsSym_eq_nil_of_valHasSym_false (r := r) p0.2 v l0
          (valHasSymNestedMutAt_false_of_hasNestedMut_false (r := r) p0.2 v hnn.1)
        have hs1_nil : ((ps1.zip (vs.zip llbcs1)).flatMap fun q =>
            llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro q hq
          have hq1 : q.1 ∈ ps1 := (List.of_mem_zip hq).1
          have hτ_mem : q.1.2 ∈ τs := hps1_eq ▸ List.mem_map_of_mem hq1
          have hnn_q : q.1.2.hasNestedMut = Bool.false := by
            have := List.all_eq_true.mp hnn.2 q.1.2 hτ_mem; simpa using this
          exact llbcNestedParamMutSlotsSym_eq_nil_of_valHasSym_false (r := r) q.1.2 q.2.1 q.2.2
            (valHasSymNestedMutAt_false_of_hasNestedMut_false (r := r) q.1.2 q.2.1 hnn_q)
        simp only [List.zip_cons_cons, List.flatMap_cons] at hlen_p ⊢
        rw [hs0_nil, hs1_nil, List.append_nil, List.append_nil] at hlen_p ⊢
        have hpe_tl' : ∀ hvs', hvs'.length = ((ps1.zip llbcs1).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
            concreteProjMut (GF := GF) γt r ((ps1.zip llbcs1).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs' ⊢
              absProjMutOutputs (GF := GF) γt S_sym projs1 hvs' := fun hvs' hl' => by
          have := hpe_tl hvs' (by rw [hs1_nil, List.append_nil]; exact hl')
          rwa [hs1_nil, List.append_nil] at this
        exact concreteProjMut_append_ent_absProjMutOutputs hpl_c0 hpe_c0 hpe_tl' hvs_p hlen_p
    · ipureintro
      intro r ps_dir ps_nest projs_in pipe_in ps hps hpi
      cases ps with | nil => cases hps | cons p0 ps1 => ?_
      simp only [List.map_cons, List.cons.injEq] at hps
      rcases hps with ⟨hp0_eq, hps1_eq⟩; subst hp0_eq
      cases hpi with
      | cons hpi0 hpi1 =>
        rename_i dir0 dir1 nest0 nest1 projs0 projs1 pipe0 pipe1
        obtain ⟨hnest0_nil, hpipe0_nil, hpi0_base⟩ :=
          projInputNested_to_projInput_of_wellTypedArg_noNestedMut hhead hnn.1 hpi0
        subst hnest0_nil; subst hpipe0_nil
        simp only [List.zip_cons_cons, List.flatMap_cons]
        rw [shrTokAt_append_ns]
        iintro ⟨Hshr, Hcp⟩
        icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hshr with ⟨Hs0, Hs1⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hcp with ⟨Hc0, Hc1⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r)
          (adtShrSlotsAt r p0.2 l0) (llbcNestedAdtShrSlotsAt r p0.2 l0)).mp $$ Hc0 with ⟨Hc0_d, _⟩
        ihave Hp0 := (hsh0 r dir0 projs0 hpi0_base) $$ [Hs0 Hc0_d]
        · iframe Hs0 Hc0_d
        ihave Hp1 := hprojShr1 r dir1 nest1 projs1 pipe1 ps1 hps1_eq hpi1 $$ [Hs1 Hc1]
        · iframe Hs1 Hc1
        iapply (absProjShrOutputs_append_ns (GF := GF) (γt := γt) (S_sym := S_sym))
        iframe Hp0 Hp1

end NestedCallArgs

/-! ## Section 2: `RetOutBundleNested` & `ProjOutputNested` Installation -/

section NestedRetInstall

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem llbcLoansAt_eq_nil_of_isSymProjHead {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val}
    (hhead : τ.isSymProjHead = Bool.true) : llbcLoansAt r τ v_llbc = [] := by
  cases τ <;> simp [Ty.isSymProjHead] at hhead <;> rfl

private theorem shrTokAt_eq_nil_of_containsRegion_false_ns {r : RegionVar}
    {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hsm : ShrTokMatch xs (llbcShrLeaves τ v_llbc hv))
    (hcf : τ.containsRegion r = Bool.false) : shrTokAt r xs = [] := by
  have hmem : ∀ x ∈ xs, τ.containsRegion x.1 = Bool.true := by
    clear hcf
    induction τ generalizing v_llbc hv xs with
    | pair τ₀ τ₁ ih₀ ih₁ =>
      cases v_llbc with
      | pair v₀ v₁ =>
        cases hv with
        | pair hv₀ hv₁ =>
          dsimp only [llbcShrLeaves] at hsm
          obtain ⟨xs₀, xs₁, rfl, h₀, h₁⟩ := hsm.split_append
          intro x hx; simp only [Ty.containsRegion, Bool.or_eq_true]
          rcases List.mem_append.mp hx with h | h
          · exact .inl (ih₀ h₀ x h)
          · exact .inr (ih₁ h₁ x h)
        | _ => cases hsm; intro _ hx; cases hx
      | _ => cases hsm; intro _ hx; cases hx
    | sum τ₀ τ₁ ih₀ ih₁ =>
      cases v_llbc with
      | left v₀ _ =>
        cases hv with
        | inl hv₀ =>
          dsimp only [llbcShrLeaves] at hsm
          intro x hx; simp only [Ty.containsRegion, Bool.or_eq_true]
          exact .inl (ih₀ hsm x hx)
        | _ => cases hsm; intro _ hx; cases hx
      | right v₁ _ =>
        cases hv with
        | inr hv₁ =>
          dsimp only [llbcShrLeaves] at hsm
          intro x hx; simp only [Ty.containsRegion, Bool.or_eq_true]
          exact .inr (ih₁ hsm x hx)
        | _ => cases hsm; intro _ hx; cases hx
      | _ => cases hsm; intro _ hx; cases hx
    | ref ρ' τ' =>
      cases v_llbc with
      | borrowShr _ =>
        dsimp only [llbcShrLeaves] at hsm
        cases hsm with | cons hhd htl =>
        cases htl
        intro x hx; simp only [List.mem_singleton] at hx; subst hx
        rw [hhd.1]; simp [Ty.containsRegion]
      | _ => cases hsm; intro _ hx; cases hx
    | bool | int | unit | refMut _ _ | rawPtr _ | unsafeCell _ | adt _ =>
      dsimp only [llbcShrLeaves] at hsm; cases hsm; intro _ hx; cases hx
  dsimp only [shrTokAt]
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro x hx hbeq
  have heq := beq_iff_eq.mp hbeq
  have hm := hmem x hx
  rw [heq, hcf] at hm; cases hm

private theorem llbcNestedAdtShrSlotsAt_eq_nil_of_noNestedMut {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val},
      τ.hasNestedMut = Bool.false → llbcNestedAdtShrSlotsAt r τ v_llbc = []
  | .pair τ₀ τ₁, v_llbc, h => by
    cases v_llbc with
    | pair v₀ v₁ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at h
      simp [llbcNestedAdtShrSlotsAt,
        llbcNestedAdtShrSlotsAt_eq_nil_of_noNestedMut h.1,
        llbcNestedAdtShrSlotsAt_eq_nil_of_noNestedMut h.2]
    | _ => rfl
  | .refMut _ τ_in, v_llbc, h => by
    cases v_llbc with
    | borrowMut _ _ =>
      cases h1 : τ_in.hasBorrows <;> cases h2 : τ_in.flatMut <;>
        simp [Ty.hasNestedMut, h1, h2] at h <;> simp [llbcNestedAdtShrSlotsAt, h1, h2]
    | _ => rfl
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .sum _ _, _, _ | .ref _ _, _, _
  | .rawPtr _, _, _ | .unsafeCell _, _, _ | .adt _, _, _ => rfl

private theorem llbcNestedPendingBorrowsAt_eq_nil_of_noNestedMut {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val},
      τ.hasNestedMut = Bool.false → llbcNestedPendingBorrowsAt r τ v_llbc = []
  | .pair τ₀ τ₁, v_llbc, h => by
    cases v_llbc with
    | pair v₀ v₁ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at h
      simp [llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt,
        llbcNestedPendingBorrowsAt_eq_nil_of_noNestedMut h.1,
        llbcNestedPendingBorrowsAt_eq_nil_of_noNestedMut h.2]
    | _ => rfl
  | .refMut _ τ_in, v_llbc, h => by
    cases v_llbc with
    | borrowMut _ _ =>
      cases h1 : τ_in.hasBorrows <;> cases h2 : τ_in.flatMut <;>
        simp [Ty.hasNestedMut, h1, h2] at h <;>
        simp [llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt, h1, h2]
    | _ => rfl
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .sum _ _, _, _ | .ref _ _, _, _
  | .rawPtr _, _, _ | .unsafeCell _, _, _ | .adt _, _, _ => rfl

private theorem llbcNestedRetMutProjSlotsAt_eq_nil_of_noNestedMut {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val},
      τ.hasNestedMut = Bool.false → llbcNestedRetMutProjSlotsAt r τ v_llbc = []
  | _, _, h => llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false h

private theorem projOutput_hasNestedMut_false {Ω : LLBCSharp.State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → τ.noNestedMutInSum = Bool.true → τ.hasNestedMut = Bool.false
  | _, _, _, .symbolic hnb _, _ => hasNestedMut_false_of_hasBorrows_false _ hnb
  | _, _, _, .pair h₀ h₁ _, hn => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hn
    simp [Ty.hasNestedMut, projOutput_hasNestedMut_false h₀ hn.1,
      projOutput_hasNestedMut_false h₁ hn.2]
  | _, _, _, .shared _ _ _ _ _, hn => by
    simp only [Ty.noNestedMutInSum, Bool.not_eq_true'] at hn
    exact hn
  | _, _, _, .mut hnb _ _, _ => by
    simp [Ty.hasNestedMut, hnb, hasNestedMut_false_of_hasBorrows_false _ hnb]
  | _, _, _, .symProj _ hflat _ _ _, hn => hasNestedMut_eq_false_of_flatMut_noSum hflat hn

private theorem tyMatchesLLBC_nested_mut_inv {ρ' : RegionVar} {τ_in : Ty}
    {v_llbc : LLBC.Val} {hv : DataVal}
    (hbor : τ_in.hasBorrows = Bool.true) (_hflat : τ_in.flatMut = Bool.true)
    (htm : TyMatchesLLBC (.refMut ρ' τ_in) v_llbc hv) :
    ∃ (ℓ_pl : LLBC.Loan) (v_in : LLBC.Val),
      v_llbc = .borrowMut ℓ_pl v_in ∧ SymTyMatchesOwn τ_in v_in hv := by
  cases htm with
  | plain hnb _ => simp [Ty.hasBorrows] at hnb
  | «mut» hnb _ => rw [hnb] at hbor; cases hbor
  | mutProj _ _ hsym => exact ⟨_, _, rfl, hsym⟩

private theorem nestedMutInnerDataTysForOuter_eq_nil_of_hasBorrows_false (ρ_out r : RegionVar) :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → Ty.nestedMutInnerDataTysForOuter ρ_out r τ = []
  | .pair τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.nestedMutInnerDataTysForOuter,
      nestedMutInnerDataTysForOuter_eq_nil_of_hasBorrows_false ρ_out r h.1,
      nestedMutInnerDataTysForOuter_eq_nil_of_hasBorrows_false ρ_out r h.2]
  | .refMut _ τ_in, h => by simp [Ty.hasBorrows] at h
  | .bool, _ | .int, _ | .unit, _ | .sum _ _, _ | .ref _ _, _
  | .rawPtr _, _ | .unsafeCell _, _ | .adt _, _ => rfl

structure RetMutLeafN where
  ρ : RegionVar
  ℓ_out : Loan
  ℓ_pl : LLBC.Loan
  τ : Ty
  σ_in? : Option SymId := none
  v_in_llbc? : Option LLBC.Val := none
  hv_in? : Option DataVal := none

structure RetShrLeafN where
  ρ : RegionVar
  ℓ_out : Loan
  ℓ_pl : LLBC.Loan
  q : PosFrac
  u_pl : LLBC.Val
  hv : DataVal
  σ : SymId
  τ : Ty

structure RetSymLeafN where
  σ : SymId
  τ : Ty
  hv : DataVal

structure RetSymBLeafN where
  σ : SymId
  τ : Ty
  hv : DataVal
  real : SymReal
  shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  isOwned : Bool
  noRefInRef : τ.noRefInRef = Bool.true
  flatMut : τ.flatMut = Bool.true
  hasBorrows : τ.hasBorrows = Bool.true
  real_wf : match real with
    | .owned lv shrOrig =>
      SymTyMatchesOwn τ lv hv ∧ SymShrTokMatch shrOrig (symShrLeaves τ lv hv) ∧
        ShrTokMatch shrRets (llbcShrLeaves τ lv hv) ∧
        shrOrig = shrRets.map (fun x => (x.2.1, x.2.2.1, x.2.2.2)) ∧
        isOwned = Bool.true
    | .shared u_pl shrOrig =>
      τ.hasTopRef = Bool.false ∧ shrOrig = [] ∧ shrRets = [] ∧
        SymTyMatchesShr τ u_pl hv ∧ u_pl.sizeof = τ.sizeof ∧ isOwned = Bool.false

structure RetOutBundleNested (τ : Ty) (v_out : Val)
    (A_main : RegionVar → List Val × List AbsProj) (A_pipe : RegionVar → List AbsProj)
    (v_llbc : LLBC.Val) (hv : DataVal)
    (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List RetMutLeafN) (shrs : List RetShrLeafN) (syms : List RetSymLeafN)
    (symBs : List RetSymBLeafN) : Prop where
  shrRets_perm : shrRets.Perm
    ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap RetSymBLeafN.shrRets)
  shr_match : ∀ e ∈ shrs,
    e.τ.flatMut = Bool.true ∧ e.τ.noRefInRef = Bool.true ∧ e.u_pl.sizeof = e.τ.sizeof ∧
      (e.σ, e.τ, e.hv) ∈ syms.map (fun s => (s.σ, s.τ, s.hv)) ∧
      (if e.τ.hasBorrows = Bool.true then
        SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
          ∃ b ∈ symBs, b.σ = e.σ ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
      else ShrPlainValTy e.τ e.u_pl e.hv)
  sym_ty : ∀ s ∈ syms, DataValHasTy s.hv (eraseTyData s.τ)
  symB_sub_syms : ∀ b ∈ symBs,
    (b.σ, b.τ, b.hv) ∈ syms.map (fun s => (s.σ, s.τ, s.hv)) ∨
      ∃ m ∈ muts, isNestedMutSlot m.τ = Bool.true ∧ m.σ_in? = some b.σ ∧ m.τ = b.τ
  mut_wf : ∀ m ∈ muts,
    if isNestedMutSlot m.τ then
      m.τ.hasBorrows = Bool.true ∧ m.τ.flatMut = Bool.true ∧ m.τ.noRefInRef = Bool.true ∧
      m.τ.containsRegion m.ρ = Bool.false ∧
      ∃ σ_in v_in_llbc hv_in shr_in,
        m.σ_in? = some σ_in ∧ m.v_in_llbc? = some v_in_llbc ∧ m.hv_in? = some hv_in ∧
        ∃ b ∈ symBs, b.σ = σ_in ∧ b.τ = m.τ ∧ b.hv = hv_in ∧
          b.real = .owned v_in_llbc shr_in ∧ b.isOwned = Bool.true
    else m.τ.hasBorrows = Bool.false
  mut_out : ∀ r, (A_main r).1.flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)
  mut_llbc : ∀ r, llbcLoansAt r τ v_llbc =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)
  pipe_eq : ∀ r, A_pipe r =
    (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).map
      fun m => .pendingProjBorrows m.ℓ_out m.τ [r]
  pipe_llbc : ∀ r, llbcNestedPendingBorrowsAt r τ v_llbc =
    (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).map
      fun m => (m.ℓ_pl, m.τ)
  outer_child_tys_eq : ∀ ρ_out r,
    Ty.nestedMutInnerDataTysForOuter ρ_out r τ =
      (muts.filter (fun m => m.ρ == ρ_out && m.ρ != r && isNestedMutSlot m.τ && m.τ.containsRegion r)).filterMap
        (fun m => giveBackDataTy? [r] m.τ)
  out_mem : ∀ r w, w ∈ (A_main r).1 ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_out (Val.mkSym e.σ e.τ)) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_out m.τ)
  out_projs_mem : ∀ r p, p ∈ (A_main r).2 ↔
    ∃ b ∈ symBs, b.isOwned = Bool.true ∧ b.τ.containsRegion r = Bool.true ∧ p = .projLoans b.σ b.τ [r]
  out_projs_wf : ∀ r p, p ∈ (A_main r).2 →
    ∃ σ_p τ_p, p = .projLoans σ_p τ_p [r] ∧ τ_p.containsRegion r = Bool.true ∧
      τ_p.noRefInRef = Bool.true ∧ τ_p.flatMut = Bool.true
  sym_occurs : ∀ s ∈ syms, v_out.containsSym s.σ = Bool.true ∨ AbsMap.containsSym A_main s.σ
  muts_out_nodup : (muts.map RetMutLeafN.ℓ_out).Nodup
  shrs_out_nodup : (shrs.map RetShrLeafN.ℓ_out).Nodup
  out_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_out ≠ e.ℓ_out
  syms_nodup : (syms.map RetSymLeafN.σ).Nodup
  symBs_nodup : (symBs.map RetSymBLeafN.σ).Nodup
  bind_syms : ∀ (As : List RegionAbs) (ρ : DataEnv),
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some (Val.mkSym e.σ e.τ)) →
    (∀ s ∈ syms, (bindValSymsData (v_out.expandShrLoans As) hv ρ).lookup? (.sym s.σ) = some s.hv) ∧
    (∀ y, (∀ s ∈ syms, y ≠ .sym s.σ) →
      (bindValSymsData (v_out.expandShrLoans As) hv ρ).lookup? y = ρ.lookup? y)
  valAllSymBs_perm : ∀ (As : List RegionAbs),
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some (Val.mkSym e.σ e.τ)) →
    (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeafN.σ)
  projLoans_len : ∀ r, ((A_main r).2.filterMap AbsProj.projLoansSlotData?).length =
    (llbcMutProjSlotsAt r τ v_llbc ++ llbcNestedRetMutProjSlotsAt r τ v_llbc).length

private theorem RetOutBundleNested.of_symbolic {τ : Ty} {σ : SymId} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeavesNested τ v_llbc hv)) :
    RetOutBundleNested τ (.sym σ τ) (fun _ => ([], [])) (fun _ => []) v_llbc hv shrRets
      [] [] [⟨σ, τ, hv⟩] [] := by
  have hp := htm.inv_plain hnb
  have hnn := hasNestedMut_false_of_hasBorrows_false _ hnb
  rw [llbcShrLeavesNested_eq_nil_of_hasBorrows_false hnb] at hsm; cases hsm
  refine ⟨.nil, (by nofun), ?_, (by nofun), (by nofun), fun _ => rfl,
    fun _ => llbcLoansAt_eq_nil_of_hasBorrows_false hnb, fun _ => rfl,
    fun _ => llbcNestedPendingBorrowsAt_eq_nil_of_noNestedMut hnn,
    fun ρ' r => nestedMutInnerDataTysForOuter_eq_nil_of_hasBorrows_false ρ' r hnb,
    fun _ _ => by simp, fun _ _ => by simp, (by nofun),
    fun s hs => ?_, .nil, .nil, (by nofun), by simp, by simp, fun As ρ _ => ?_, fun _ _ => .nil,
    fun _ => ?_⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hp.valHasType
  · simp only [List.mem_singleton] at hs; subst hs; exact .inl (by simp [Val.containsSym])
  · refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set]
    · have hne : y ≠ .sym σ := hy _ (.head _)
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set, hne]
  · rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb),
      llbcNestedRetMutProjSlotsAt_eq_nil_of_noNestedMut hnn]; rfl

private theorem RetOutBundleNested.of_mut {ρ₀ : RegionVar} {τ : Ty} {σ : SymId} {ℓ_out : Loan}
    {v_llbc : LLBC.Val} {hv : DataVal} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (htm : TyMatchesLLBC (.refMut ρ₀ τ) v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeavesNested (.refMut ρ₀ τ) v_llbc hv)) :
    ∃ (ℓ_pl : LLBC.Loan) (_ : LLBC.Val),
      RetOutBundleNested (.refMut ρ₀ τ) (.borrowMut ℓ_out (.sym σ τ))
        (fun r => (if r == ρ₀ then [.loanMut ℓ_out τ] else [], [])) (fun _ => [])
        v_llbc hv shrRets [⟨ρ₀, ℓ_out, ℓ_pl, τ, none, none, none⟩] [] [⟨σ, τ, hv⟩] [] := by
  obtain ⟨ℓ_pl, v_in, rfl, hp⟩ := htm.inv_mut_plain hnb
  have hflat : τ.flatMut = Bool.true := Ty.flatMut_of_hasBorrows_false hnb
  dsimp only [llbcShrLeavesNested] at hsm
  simp only [hnb, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsm
  cases hsm
  have hnm : isNestedMutSlot τ = Bool.false := by simp [isNestedMutSlot, hnb]
  refine ⟨ℓ_pl, v_in, .nil, (by nofun), ?_, (by nofun), ?_, fun r => ?_, fun r => ?_,
    (fun _ => by simp; intro h; rw [hnm] at h; cases h),
    (fun _ => by simp [llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt, hnb]; intro h; rw [hnm] at h; cases h),
    (fun ρ_out r => by
      dsimp only [Ty.nestedMutInnerDataTysForOuter]
      simp [isNestedMutSlot, hnb]),
    fun r w => ?_, fun _ _ => by simp, (by nofun),
    fun s hs => ?_, by simp, .nil, (by nofun), by simp, by simp, fun As ρ _ => ?_, fun _ _ => .nil,
    fun _ => by simp [llbcMutProjSlotsAt, llbcNestedRetMutProjSlotsAt,
      llbcNestedParamMutSlotsAt, hnb]⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hp.valHasType
  · intro m hm; simp only [List.mem_singleton] at hm; subst hm
    simp [hnm, hnb]
  · by_cases hr : r == ρ₀
    · have hr' : (ρ₀ == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
      simp [hr, hr', activeLoanMutTys]
    · have hr' : (ρ₀ == r) = Bool.false := beq_false_of_ne fun heq => hr (beq_iff_eq.mpr heq.symm)
      simp [hr, hr']
  · by_cases hr : ρ₀ == r <;> simp [llbcLoansAt, hr]
  · by_cases hr : r == ρ₀
    · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
    · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm); simp [hr, h_ne]
  · simp only [List.mem_singleton] at hs; subst hs; exact .inl (by simp [Val.containsSym])
  · refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set]
    · have hne : y ≠ .sym σ := hy _ (.head _)
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set, hne]

private theorem RetOutBundleNested.of_shared_aux {ρ₀ : RegionVar} {τ : Ty} {σ : SymId} {ℓ_out : Loan}
    (hflat : τ.flatMut = Bool.true) (hnoRefInRef : τ.noRefInRef = Bool.true) (hnoTopRef : τ.hasTopRef = Bool.false)
    (_hnn : τ.hasNestedMut = Bool.false)
    {v_llbc : LLBC.Val} {hv : DataVal} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBC (.ref ρ₀ τ) v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeavesNested (.ref ρ₀ τ) v_llbc hv)) :
    ∃ (ℓ_pl : LLBC.Loan) (q : PosFrac) (u_pl : LLBC.Val) (symBs : List RetSymBLeafN),
      (if τ.hasBorrows = Bool.true then
        SymTyMatchesShr τ u_pl hv ∧
          ∃ (hbor : τ.hasBorrows = Bool.true) (hsym_shr : SymTyMatchesShr τ u_pl hv) (hsz : u_pl.sizeof = τ.sizeof),
            symBs = [⟨σ, τ, hv, .shared u_pl [], [], false, hnoRefInRef, hflat, hbor,
              ⟨hnoTopRef, rfl, rfl, hsym_shr, hsz, rfl⟩⟩]
      else ShrPlainValTy τ u_pl hv ∧ u_pl.sizeof = τ.sizeof ∧ symBs = []) ∧
      RetOutBundleNested (.ref ρ₀ τ) (.borrowShr ℓ_out τ)
        (fun r => (if r == ρ₀ then [.loanShr ℓ_out (Val.mkSym σ τ)] else [], [])) (fun _ => [])
        v_llbc hv shrRets [] [⟨ρ₀, ℓ_out, ℓ_pl, q, u_pl, hv, σ, τ⟩] [⟨σ, τ, hv⟩] symBs := by
  obtain ⟨ℓ_pl, rfl, _⟩ := htm.inv_shr_ref
  dsimp only [llbcShrLeavesNested] at hsm
  cases hsm with
  | @cons x _ _ _ hx hrest =>
    cases hrest
    rcases x with ⟨r_x, ℓ_x, q, u_pl⟩
    rcases hx with ⟨hr_eq, hℓ_eq, hp, hsz⟩
    cases hr_eq; cases hℓ_eq
    have hval_ty : DataValHasTy hv (eraseTyData τ) := by
      cases hbor : τ.hasBorrows
      · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hp; exact hp.valHasType
      · simp only [hbor, ↓reduceIte] at hp; exact hp.1.valHasType
    have hspec : ∃ symBs : List RetSymBLeafN,
        (if τ.hasBorrows = Bool.true then
          SymTyMatchesShr τ u_pl hv ∧
            ∃ (hbor : τ.hasBorrows = Bool.true) (hsym_shr : SymTyMatchesShr τ u_pl hv) (hsz' : u_pl.sizeof = τ.sizeof),
              symBs = [⟨σ, τ, hv, .shared u_pl [], [], false, hnoRefInRef, hflat, hbor,
                ⟨hnoTopRef, rfl, rfl, hsym_shr, hsz', rfl⟩⟩]
        else ShrPlainValTy τ u_pl hv ∧ u_pl.sizeof = τ.sizeof ∧ symBs = []) ∧
        symBs.flatMap RetSymBLeafN.shrRets = [] ∧
        (∀ b ∈ symBs, (b.σ, b.τ, b.hv) ∈ ([⟨σ, τ, hv⟩] : List RetSymLeafN).map fun s => (s.σ, s.τ, s.hv)) ∧
        (valAllSymBs (Val.mkSym σ τ)).Perm (symBs.map RetSymBLeafN.σ) := by
      by_cases hbor : τ.hasBorrows = Bool.true
      · simp only [hbor, ↓reduceIte] at hp ⊢
        refine ⟨[⟨σ, τ, hv, .shared u_pl [], [], false, hnoRefInRef, hflat, hbor,
            ⟨hnoTopRef, rfl, rfl, hp.1, hsz, rfl⟩⟩],
          ⟨hp.1, trivial, hp.1, hsz, rfl⟩, rfl, ?_, ?_⟩
        · intro b hb; simp only [List.mem_singleton] at hb; subst hb; simp
        · simp [Val.mkSym, hbor, valAllSymBs]
      · have hbf : τ.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hbor
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        refine ⟨[], ⟨hp, hsz, rfl⟩, rfl, (by nofun), ?_⟩
        simp [Val.mkSym, hbf, valAllSymBs]
    obtain ⟨symBs, hsb_spec, hsb_rets, hsb_sub, hsb_perm⟩ := hspec
    have hsb_not_owned : ∀ x ∈ symBs, x.isOwned = Bool.true → False := fun x hx hown => by
      by_cases hbor : τ.hasBorrows = Bool.true
      · simp only [hbor, ↓reduceIte] at hsb_spec
        rcases hsb_spec with ⟨_, _, _, _, rfl⟩
        simp only [List.mem_singleton] at hx; subst hx; cases hown
      · have hbf : τ.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hbor
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hsb_spec
        rcases hsb_spec with ⟨_, _, rfl⟩; cases hx
    refine ⟨ℓ_pl, q, u_pl, symBs, hsb_spec, ?_, ?_, ?_, fun b hb => .inl (hsb_sub b hb), (by nofun),
      fun r => by by_cases hr : r == ρ₀ <;> simp [hr, activeLoanMutTys, Val.mkSym] <;> split <;> rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun r w => ?_,
      fun _ _ => ⟨by nofun, fun ⟨x, hx, hown, _⟩ => False.elim (hsb_not_owned x hx hown)⟩,
      (by nofun), fun s hs => ?_, .nil, by simp, (by nofun),
      by simp, ?_, fun As ρ hexp => ?_, fun As hexp => ?_, fun _ => by
        simp [llbcMutProjSlotsAt, llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt]⟩
    · rw [hsb_rets, List.append_nil]; exact .refl _
    · intro e he; simp only [List.mem_singleton] at he; subst he
      refine ⟨hflat, hnoRefInRef, hsz, .head _, ?_⟩
      cases hbor : τ.hasBorrows
      · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hsb_spec ⊢; exact hsb_spec.1
      · simp only [hbor, ↓reduceIte] at hsb_spec ⊢
        obtain ⟨hs, hbor', hs', hsz', rfl⟩ := hsb_spec
        exact ⟨hs, hnoTopRef, ⟨_, .head _, rfl, rfl, rfl, rfl⟩⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hval_ty
    · by_cases hr : r == ρ₀
      · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
      · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm); simp [hr, h_ne]
    · simp only [List.mem_singleton] at hs; subst hs
      refine .inr ⟨ρ₀, .inl ⟨.loanShr ℓ_out (Val.mkSym σ τ), by simp, ?_⟩⟩
      cases hbor : τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsSym]
    · cases hbor : τ.hasBorrows
      · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hsb_spec
        obtain ⟨_, _, rfl⟩ := hsb_spec; simp
      · simp only [hbor, ↓reduceIte] at hsb_spec
        obtain ⟨_, _, _, _, rfl⟩ := hsb_spec; simp
    · have hfs := hexp _ (.head _)
      dsimp only [Val.expandShrLoans]; rw [hfs]
      refine ⟨fun s hs => ?_, fun y hy => ?_⟩
      · simp only [List.mem_singleton] at hs; subst hs
        cases hbor : τ.hasBorrows <;> simp [Val.mkSym, hbor, bindValSymsData, DataEnv.lookup?_set]
      · have hne : y ≠ .sym σ := hy _ (.head _)
        cases hbor : τ.hasBorrows <;> simp [Val.mkSym, hbor, bindValSymsData, DataEnv.lookup?_set, hne]
    · have hfs := hexp _ (.head _)
      dsimp only [Val.expandShrLoans]; rw [hfs]; exact hsb_perm

private theorem RetOutBundleNested.of_symProj {τ : Ty} {σ : SymId}
    (hbor : τ.hasBorrows = Bool.true) (hflat : τ.flatMut = Bool.true)
    (hhead : τ.isSymProjHead = Bool.true) (hnoRefInRef : τ.noRefInRef = Bool.true)
    (hnn : τ.hasNestedMut = Bool.false)
    {v_llbc : LLBC.Val} {hv : DataVal} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBC τ v_llbc hv) (hsm : ShrTokMatch shrRets (llbcShrLeavesNested τ v_llbc hv)) :
    let shrOrig := shrRets.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
    RetOutBundleNested τ (.symB σ τ)
      (fun r => ([], if τ.containsRegion r then [.projLoans σ τ [r]] else [])) (fun _ => [])
      v_llbc hv shrRets [] [] [⟨σ, τ, hv⟩]
      [⟨σ, τ, hv, .owned v_llbc shrOrig, shrRets, true, hnoRefInRef, hflat, hbor,
        ⟨htm.to_symTyMatchesOwn_of_shrTokMatch hflat (by
          rwa [← llbcShrLeavesNested_eq_llbcShrLeaves_of_noNestedMut hnn]),
         (by rw [llbcShrLeavesNested_eq_llbcShrLeaves_of_noNestedMut hnn] at hsm
             exact hsm.to_symShrTokMatch hflat),
         (by rwa [← llbcShrLeavesNested_eq_llbcShrLeaves_of_noNestedMut hnn]),
         rfl, rfl⟩⟩] := by
  intro shrOrig
  have hsm' : ShrTokMatch shrRets (llbcShrLeaves τ v_llbc hv) := by
    rwa [← llbcShrLeavesNested_eq_llbcShrLeaves_of_noNestedMut hnn]
  have hsym := htm.to_symTyMatchesOwn_of_shrTokMatch hflat hsm'
  refine ⟨by simp, (by nofun), ?_, fun b hb => .inl (by simp only [List.mem_singleton] at hb; subst hb; simp),
    (by nofun), fun _ => rfl,
    fun _ => llbcLoansAt_eq_nil_of_isSymProjHead hhead, fun _ => rfl,
    fun _ => llbcNestedPendingBorrowsAt_eq_nil_of_noNestedMut hnn,
    fun _ _ => by cases τ <;> simp [Ty.isSymProjHead] at hhead <;> rfl,
    fun _ _ => by simp, fun r p => ?_, fun r p hp => ?_, fun s hs => ?_, .nil, .nil, (by nofun),
    by simp, by simp, fun As ρ _ => ?_, fun As _ => by simp [Val.expandShrLoans, valAllSymBs],
    fun r => ?_⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hsym.valHasType
  · by_cases hcr : τ.containsRegion r = Bool.true
    · simp [hcr]
    · have hcf : τ.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
      simp [hcf]
  · by_cases hcr : τ.containsRegion r = Bool.true
    · simp only [hcr, ↓reduceIte, List.mem_singleton] at hp; subst hp
      exact ⟨σ, τ, rfl, hcr, hnoRefInRef, hflat⟩
    · simp [hcr] at hp
  · simp only [List.mem_singleton] at hs; subst hs; exact .inl (by simp [Val.containsSym])
  · refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set]
    · have hne : y ≠ .sym σ := hy _ (.head _)
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set, hne]
  · rw [llbcNestedRetMutProjSlotsAt_eq_nil_of_noNestedMut hnn, List.append_nil]
    by_cases hcr : τ.containsRegion r = Bool.true
    · cases τ with
      | adt s =>
        have hsb : s.hasBorrows = Bool.true := hbor
        simp only [hcr, ↓reduceIte, AbsProj.projLoansSlotData?, llbcMutProjSlotsAt, hsb, Bool.true_and,
          List.filterMap_cons, List.filterMap_nil]
        cases giveBackDataTy? [r] (.adt s) <;> rfl
      | sum τ₀ τ₁ =>
        have hsb : (τ₀.sum τ₁).hasBorrows = Bool.true := hbor
        simp only [hcr, ↓reduceIte, AbsProj.projLoansSlotData?, llbcMutProjSlotsAt, hsb, Bool.true_and,
          List.filterMap_cons, List.filterMap_nil]
        cases giveBackDataTy? [r] (.sum τ₀ τ₁) <;> rfl
      | _ => simp [Ty.isSymProjHead] at hhead
    · have hcf : τ.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.filterMap_nil, List.length_nil]
      rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hcf]; rfl

private theorem RetOutBundleNested.of_refMutNested {ρ' : RegionVar} {τ_in : Ty} {ℓ_out : Loan} {σ : SymId}
    (hbor : τ_in.hasBorrows = Bool.true) (hflat : τ_in.flatMut = Bool.true)
    (hnoSelf : τ_in.containsRegion ρ' = Bool.false) (hnoRefInRef : τ_in.noRefInRef = Bool.true)
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {hv : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hsym_in : SymTyMatchesOwn τ_in v_in_llbc hv)
    (hsm_in : ShrTokMatch shrRets (llbcShrLeaves τ_in v_in_llbc hv)) :
    let htm_in : TyMatchesLLBC τ_in v_in_llbc hv := TyMatchesLLBC.of_symTyMatchesOwn hsym_in hflat
    let shrOrig := shrRets.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
    RetOutBundleNested (.refMut ρ' τ_in) (.borrowMut ℓ_out (.symB σ τ_in))
      (fun r => (if r == ρ' then [.loanMut ℓ_out τ_in] else [],
                 if τ_in.containsRegion r then [.projLoans σ τ_in [r]] else []))
      (fun r => if τ_in.containsRegion r then [.pendingProjBorrows ℓ_out τ_in [r]] else [])
      (.borrowMut ℓ_pl v_in_llbc) hv shrRets
      [⟨ρ', ℓ_out, ℓ_pl, τ_in, some σ, some v_in_llbc, some hv⟩]
      [] [⟨σ, τ_in, hv⟩]
      [⟨σ, τ_in, hv, .owned v_in_llbc shrOrig, shrRets, true, hnoRefInRef, hflat, hbor,
        ⟨htm_in.to_symTyMatchesOwn_of_shrTokMatch hflat hsm_in,
         hsm_in.to_symShrTokMatch hflat, hsm_in, rfl, rfl⟩⟩] := by
  intro htm_in shrOrig
  let b : RetSymBLeafN := ⟨σ, τ_in, hv, .owned v_in_llbc shrOrig, shrRets, true, hnoRefInRef, hflat, hbor,
    ⟨htm_in.to_symTyMatchesOwn_of_shrTokMatch hflat hsm_in,
     hsm_in.to_symShrTokMatch hflat, hsm_in, rfl, rfl⟩⟩
  refine ⟨by simp, (by nofun), ?_, ?_, ?_, fun r => ?_, fun r => ?_,
    fun r => ?_, fun r => ?_, fun ρ_out r => ?_, fun r w => ?_, fun r p => ?_, fun r p hp => ?_,
    fun s hs => ?_, by simp, .nil, (by nofun), by simp, by simp, fun As ρ _ => ?_, fun As _ => ?_, fun r => ?_⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hsym_in.valHasType
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact .inl (by simp)
  · intro m hm; simp only [List.mem_singleton] at hm; subst hm
    have hn : isNestedMutSlot τ_in = Bool.true := by simp [isNestedMutSlot, hbor, hflat]
    simp only [hn, ↓reduceIte]
    exact ⟨hbor, hflat, hnoRefInRef, hnoSelf, σ, v_in_llbc, hv, shrOrig, rfl, rfl, rfl,
      b, .head _, rfl, rfl, rfl, rfl, rfl⟩
  · by_cases hr : r == ρ'
    · have hr' : (ρ' == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
      simp [hr, hr', activeLoanMutTys]
    · have hr' : (ρ' == r) = Bool.false := beq_false_of_ne fun h => hr (beq_iff_eq.mpr h.symm)
      simp [hr, hr']
  · by_cases hr : ρ' == r <;> simp [llbcLoansAt, hr]
  · simp only [List.filter_cons, List.filter_nil]
    have hm : isNestedMutSlot τ_in = Bool.true := by simp [isNestedMutSlot, hbor, hflat]
    cases τ_in.containsRegion r <;> simp [hm]
  · by_cases hcr : τ_in.containsRegion r = Bool.true
    · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by subst h; rw [hnoSelf] at hcr; cases hcr
      have hm : isNestedMutSlot τ_in = Bool.true := by simp [isNestedMutSlot, hbor, hflat]
      simp [llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt, hne, hbor, hflat, hcr, hm]
    · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
      simp [llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt, hcf]
  · dsimp only [Ty.nestedMutInnerDataTysForOuter]
    by_cases hcond : (ρ' == ρ_out && ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · simp only [hcond, ↓reduceIte, List.filter_cons, List.filter_nil]
      simp only [Bool.and_eq_true] at hcond
      have hro : (ρ' == ρ_out) = Bool.true := hcond.1.1.1.1
      have hrr : (ρ' != r) = Bool.true := hcond.1.1.1.2
      have hcr : τ_in.containsRegion r = Bool.true := hcond.2
      have hm : isNestedMutSlot τ_in = Bool.true := by simp [isNestedMutSlot, hbor, hflat]
      simp only [hro, hrr, hm, hcr, Bool.and_self, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]
      cases giveBackDataTy? [r] τ_in <;> rfl
    · have hcf : (ρ' == ρ_out && ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      have hf' : (ρ' == ρ_out && ρ' != r && (τ_in.hasBorrows && τ_in.flatMut) && τ_in.containsRegion r) = Bool.false := by
        simpa [Bool.and_assoc] using hcf
      simp [isNestedMutSlot, hf']
  · by_cases hr : r == ρ'
    · have h_eq : r = ρ' := beq_iff_eq.mp hr; subst h_eq; simp
    · have h_ne : ρ' ≠ r := fun h => hr (beq_iff_eq.mpr h.symm); simp [hr, h_ne]
  · cases hcr : τ_in.containsRegion r <;> simp [hcr]
  · by_cases hcr : τ_in.containsRegion r = Bool.true
    · simp only [hcr, ↓reduceIte, List.mem_singleton] at hp; subst hp
      exact ⟨σ, τ_in, rfl, hcr, hnoRefInRef, hflat⟩
    · simp [hcr] at hp
  · simp only [List.mem_singleton] at hs; subst hs; exact .inl (by simp [Val.containsSym])
  · refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set]
    · have hne : y ≠ .sym σ := hy _ (.head _)
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set, hne]
  · simp [Val.expandShrLoans, valAllSymBs]
  · have hdm : llbcMutProjSlotsAt r (.refMut ρ' τ_in) (.borrowMut ℓ_pl v_in_llbc) = [] := rfl
    rw [hdm, List.nil_append]
    by_cases hcr : τ_in.containsRegion r = Bool.true
    · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by subst h; rw [hnoSelf] at hcr; cases hcr
      simp only [hcr, ↓reduceIte, AbsProj.projLoansSlotData?, llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt,
        hne, hbor, hflat, Bool.and_self, List.filterMap_cons, List.filterMap_nil]
      cases giveBackDataTy? [r] τ_in <;> rfl
    · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
      simp [hcf, llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt]

mutual
private theorem llbc_ty_containsRegion_of_hasBorrows :
    ∀ (τ : LLBC.Ty), τ.hasBorrows = Bool.true → ∃ r, τ.containsRegion r = Bool.true
  | .pair τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · obtain ⟨r, hr⟩ := llbc_ty_containsRegion_of_hasBorrows τ₀ h0
      exact ⟨r, by simp [LLBC.Ty.containsRegion, hr]⟩
    · obtain ⟨r, hr⟩ := llbc_ty_containsRegion_of_hasBorrows τ₁ h1
      exact ⟨r, by simp [LLBC.Ty.containsRegion, hr]⟩
  | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · obtain ⟨r, hr⟩ := llbc_ty_containsRegion_of_hasBorrows τ₀ h0
      exact ⟨r, by simp [LLBC.Ty.containsRegion, hr]⟩
    · obtain ⟨r, hr⟩ := llbc_ty_containsRegion_of_hasBorrows τ₁ h1
      exact ⟨r, by simp [LLBC.Ty.containsRegion, hr]⟩
  | .ref r _, _ => ⟨r, by simp [LLBC.Ty.containsRegion]⟩
  | .refMut r _, _ => ⟨r, by simp [LLBC.Ty.containsRegion]⟩
  | .unsafeCell τ', h => by
    obtain ⟨r, hr⟩ := llbc_ty_containsRegion_of_hasBorrows τ' h
    exact ⟨r, by simpa [LLBC.Ty.containsRegion] using hr⟩
  | .adt (.mk _ args _ _ _ rs _), h => by
    dsimp only [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at h
    rw [Bool.or_eq_true] at h
    rcases h with hne | hargs
    · have hne' : rs ≠ [] := by simpa [List.isEmpty_iff] using hne
      cases hr : rs with
      | nil => exact False.elim (hne' hr)
      | cons r _ => exact ⟨r, by simp [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion]⟩
    · obtain ⟨r, hr⟩ := llbc_tyList_containsRegion_of_hasBorrows args hargs
      exact ⟨r, by simp [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion, hr]⟩
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [LLBC.Ty.hasBorrows] at h

private theorem llbc_tyList_containsRegion_of_hasBorrows :
    ∀ (τs : LLBC.TyList), τs.hasBorrows = Bool.true → ∃ r, τs.containsRegion r = Bool.true
  | .nil, h => by simp [LLBC.TyList.hasBorrows] at h
  | .cons τ τs, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · obtain ⟨r, hr⟩ := llbc_ty_containsRegion_of_hasBorrows τ h0
      exact ⟨r, by simp [LLBC.TyList.containsRegion, hr]⟩
    · obtain ⟨r, hr⟩ := llbc_tyList_containsRegion_of_hasBorrows τs h1
      exact ⟨r, by simp [LLBC.TyList.containsRegion, hr]⟩
end

private theorem ty_containsRegion_of_hasBorrows :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.true → ∃ r, τ.containsRegion r = Bool.true
  | .pair τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · obtain ⟨r, hr⟩ := ty_containsRegion_of_hasBorrows h0
      exact ⟨r, by simp [Ty.containsRegion, hr]⟩
    · obtain ⟨r, hr⟩ := ty_containsRegion_of_hasBorrows h1
      exact ⟨r, by simp [Ty.containsRegion, hr]⟩
  | .sum τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · obtain ⟨r, hr⟩ := ty_containsRegion_of_hasBorrows h0
      exact ⟨r, by simp [Ty.containsRegion, hr]⟩
    · obtain ⟨r, hr⟩ := ty_containsRegion_of_hasBorrows h1
      exact ⟨r, by simp [Ty.containsRegion, hr]⟩
  | .ref r _, _ => ⟨r, by simp [Ty.containsRegion]⟩
  | .refMut r _, _ => ⟨r, by simp [Ty.containsRegion]⟩
  | .adt s, h => by
    simpa [Ty.hasBorrows, Ty.containsRegion] using llbc_ty_containsRegion_of_hasBorrows (.adt s) h
  | .unsafeCell τ', h => by
    obtain ⟨r, hr⟩ := ty_containsRegion_of_hasBorrows (τ := τ') h
    exact ⟨r, by simpa [Ty.containsRegion] using hr⟩
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by
    simp [Ty.hasBorrows] at h

private theorem RetOutBundleNested.of_pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val}
    {A₀ A₁ : RegionVar → List Val × List AbsProj} {P₀ P₁ : RegionVar → List AbsProj}
    {v₀_l v₁_l : LLBC.Val} {hv₀ hv₁ : DataVal}
    {xs₀ xs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List RetMutLeafN} {sh₀ sh₁ : List RetShrLeafN}
    {sy₀ sy₁ : List RetSymLeafN} {sb₀ sb₁ : List RetSymBLeafN}
    (hdisj : DisjProjOutputNested v₀ A₀ P₀ v₁ A₁ P₁)
    (hb₀ : RetOutBundleNested τ₀ v₀ A₀ P₀ v₀_l hv₀ xs₀ m₀ sh₀ sy₀ sb₀)
    (hb₁ : RetOutBundleNested τ₁ v₁ A₁ P₁ v₁_l hv₁ xs₁ m₁ sh₁ sy₁ sb₁) :
    RetOutBundleNested (.pair τ₀ τ₁) (.pair v₀ v₁)
      (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (.pair v₀_l v₁_l) (.pair hv₀ hv₁) (xs₀ ++ xs₁)
      (m₀ ++ m₁) (sh₀ ++ sh₁) (sy₀ ++ sy₁) (sb₀ ++ sb₁) := by
  have hperm_rets : (xs₀ ++ xs₁).Perm
      (((sh₀ ++ sh₁).map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++
        (sb₀ ++ sb₁).flatMap RetSymBLeafN.shrRets) := by
    rw [List.map_append, List.flatMap_append]
    refine (List.Perm.append hb₀.shrRets_perm hb₁.shrRets_perm).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ (by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm)
  have hm_disj : ∀ m ∈ m₀, ∀ m' ∈ m₁, m.ℓ_out ≠ m'.ℓ_out := fun m hm m' hm' heq => by
    have hm_abs0 : .loanMut m.ℓ_out m.τ ∈ (A₀ m.ρ).1 :=
      (hb₀.out_mem m.ρ (.loanMut m.ℓ_out m.τ)).mpr (.inr ⟨m, hm, rfl, rfl⟩)
    have hm_abs1 : .loanMut m'.ℓ_out m'.τ ∈ (A₁ m'.ρ).1 :=
      (hb₁.out_mem m'.ρ (.loanMut m'.ℓ_out m'.τ)).mpr (.inr ⟨m', hm', rfl, rfl⟩)
    exact (hdisj.2 m.ℓ_out (.inr (.inl ⟨m.ρ, .inl ⟨_, hm_abs0, by simp [Val.containsLoan]⟩⟩))).2.1
      ⟨m'.ρ, .inl ⟨_, hm_abs1, by simp [Val.containsLoan, heq]⟩⟩
  have he_disj : ∀ e ∈ sh₀, ∀ e' ∈ sh₁, e.ℓ_out ≠ e'.ℓ_out := fun e he e' he' heq => by
    have ha0 : .loanShr e.ℓ_out (Val.mkSym e.σ e.τ) ∈ (A₀ e.ρ).1 :=
      (hb₀.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)
    have ha1 : .loanShr e'.ℓ_out (Val.mkSym e'.σ e'.τ) ∈ (A₁ e'.ρ).1 :=
      (hb₁.out_mem e'.ρ _).mpr (.inl ⟨e', he', rfl, rfl⟩)
    exact (hdisj.2 e.ℓ_out (.inr (.inl ⟨e.ρ, .inl ⟨_, ha0, by simp [Val.containsLoan]⟩⟩))).2.1
      ⟨e'.ρ, .inl ⟨_, ha1, by simp [Val.containsLoan, heq]⟩⟩
  have hme_disj : ∀ m ∈ m₀ ++ m₁, ∀ e ∈ sh₀ ++ sh₁, m.ℓ_out ≠ e.ℓ_out := by
    intro m hm e he heq
    rcases List.mem_append.mp hm with hm0 | hm1 <;> rcases List.mem_append.mp he with he0 | he1
    · exact hb₀.out_mut_shr_disj m hm0 e he0 heq
    · have ha0 : .loanMut m.ℓ_out m.τ ∈ (A₀ m.ρ).1 := (hb₀.out_mem m.ρ _).mpr (.inr ⟨m, hm0, rfl, rfl⟩)
      have ha1 : .loanShr e.ℓ_out (Val.mkSym e.σ e.τ) ∈ (A₁ e.ρ).1 := (hb₁.out_mem e.ρ _).mpr (.inl ⟨e, he1, rfl, rfl⟩)
      exact (hdisj.2 m.ℓ_out (.inr (.inl ⟨m.ρ, .inl ⟨_, ha0, by simp [Val.containsLoan]⟩⟩))).2.1
        ⟨e.ρ, .inl ⟨_, ha1, by simp [Val.containsLoan, heq]⟩⟩
    · have ha0 : .loanShr e.ℓ_out (Val.mkSym e.σ e.τ) ∈ (A₀ e.ρ).1 := (hb₀.out_mem e.ρ _).mpr (.inl ⟨e, he0, rfl, rfl⟩)
      have ha1 : .loanMut m.ℓ_out m.τ ∈ (A₁ m.ρ).1 := (hb₁.out_mem m.ρ _).mpr (.inr ⟨m, hm1, rfl, rfl⟩)
      exact (hdisj.2 e.ℓ_out (.inr (.inl ⟨e.ρ, .inl ⟨_, ha0, by simp [Val.containsLoan]⟩⟩))).2.1
        ⟨m.ρ, .inl ⟨_, ha1, by simp [Val.containsLoan, heq]⟩⟩
    · exact hb₁.out_mut_shr_disj m hm1 e he1 heq
  have hsym_disj_pairs : ∀ s0 s1 : SymId,
      (v₀.containsSym s0 = Bool.true ∨ AbsMap.containsSym A₀ s0) →
      (v₁.containsSym s1 = Bool.true ∨ AbsMap.containsSym A₁ s1) →
      s0 ≠ s1 := fun s0 s1 hmem0 hmem1 heq => by
    have h0' : v₀.containsSym s0 = Bool.true ∨ AbsMap.containsSym A₀ s0 ∨ PipeProjMap.containsSym P₀ s0 := by
      rcases hmem0 with hv | ha
      · exact .inl hv
      · exact .inr (.inl ha)
    have ⟨hv1_f, ha1_f, _⟩ := hdisj.1 s0 h0'
    rcases hmem1 with hv1 | ha1
    · rw [← heq, hv1_f] at hv1; cases hv1
    · exact ha1_f (heq ▸ ha1)
  have hs_disj : ∀ s ∈ sy₀, ∀ s' ∈ sy₁, s.σ ≠ s'.σ := fun s hs s' hs' heq =>
    hsym_disj_pairs s.σ s'.σ (hb₀.sym_occurs s hs) (hb₁.sym_occurs s' hs') heq
  have hsymB_occurs : ∀ {τp vp Ap Pp vlp hvp srp mp shp syp sbp},
      RetOutBundleNested τp vp Ap Pp vlp hvp srp mp shp syp sbp →
      ∀ b ∈ sbp, vp.containsSym b.σ = Bool.true ∨ AbsMap.containsSym Ap b.σ := by
    intro τp vp Ap Pp vlp hvp srp mp shp syp sbp hbp b hb
    rcases hbp.symB_sub_syms b hb with hm | ⟨m, hm, hnst, hsig, _⟩
    · rw [List.mem_map] at hm
      obtain ⟨s, hs, hseq⟩ := hm
      have hσ : s.σ = b.σ := congrArg (fun x => x.1) hseq
      exact hσ ▸ hbp.sym_occurs s hs
    · have hwf := hbp.mut_wf m hm
      simp only [hnst, ↓reduceIte] at hwf
      rcases hwf with ⟨hbor, _, _, _, σ_in, v_in_l, hv_in, shr_in, hsig', _, _, b0, hb0, hb0σ, hb0τ, _, _, hb0own⟩
      have hσ : b0.σ = b.σ := by rw [hb0σ]; exact Option.some.inj (hsig'.symm.trans hsig)
      obtain ⟨r, hcr⟩ := ty_containsRegion_of_hasBorrows hbor
      have hp_mem : .projLoans b0.σ b0.τ [r] ∈ (Ap r).2 :=
        (hbp.out_projs_mem r (.projLoans b0.σ b0.τ [r])).mpr ⟨b0, hb0, hb0own, hb0τ ▸ hcr, rfl⟩
      exact .inr ⟨r, .inr ⟨_, hp_mem, by simp [AbsProj.containsSym, hσ]⟩⟩
  refine ⟨hperm_rets, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hme_disj, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; rcases List.mem_append.mp he with h | h
    · obtain ⟨hf, hr, hsz, hm, hbr⟩ := hb₀.shr_match e h
      refine ⟨hf, hr, hsz, ?_, ?_⟩
      · rw [List.map_append]; exact List.mem_append_left _ hm
      · cases hb : e.τ.hasBorrows
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbr ⊢; exact hbr
        · simp only [hb, ↓reduceIte] at hbr ⊢
          obtain ⟨hs, ht, b, hbm, hbeq⟩ := hbr
          exact ⟨hs, ht, b, List.mem_append_left _ hbm, hbeq⟩
    · obtain ⟨hf, hr, hsz, hm, hbr⟩ := hb₁.shr_match e h
      refine ⟨hf, hr, hsz, ?_, ?_⟩
      · rw [List.map_append]; exact List.mem_append_right _ hm
      · cases hb : e.τ.hasBorrows
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbr ⊢; exact hbr
        · simp only [hb, ↓reduceIte] at hbr ⊢
          obtain ⟨hs, ht, b, hbm, hbeq⟩ := hbr
          exact ⟨hs, ht, b, List.mem_append_right _ hbm, hbeq⟩
  · intro s hs; exact (List.mem_append.mp hs).elim (hb₀.sym_ty s) (hb₁.sym_ty s)
  · intro b hb; rcases List.mem_append.mp hb with h | h
    · rcases hb₀.symB_sub_syms b h with hs | ⟨m, hm, hnm⟩
      · exact .inl (by rw [List.map_append]; exact List.mem_append_left _ hs)
      · exact .inr ⟨m, List.mem_append_left _ hm, hnm⟩
    · rcases hb₁.symB_sub_syms b h with hs | ⟨m, hm, hnm⟩
      · exact .inl (by rw [List.map_append]; exact List.mem_append_right _ hs)
      · exact .inr ⟨m, List.mem_append_right _ hm, hnm⟩
  · intro m hm; rcases List.mem_append.mp hm with h | h
    · have hwf := hb₀.mut_wf m h
      by_cases hnest : isNestedMutSlot m.τ = Bool.true <;> simp only [hnest, ↓reduceIte] at hwf ⊢
      · obtain ⟨h1, h2, h3, h4, σ_i, v_i, hv_i, shr_i, he1, he2, he3, b, hbm, hbs⟩ := hwf
        exact ⟨h1, h2, h3, h4, σ_i, v_i, hv_i, shr_i, he1, he2, he3, b, List.mem_append_left _ hbm, hbs⟩
      · exact hwf
    · have hwf := hb₁.mut_wf m h
      by_cases hnest : isNestedMutSlot m.τ = Bool.true <;> simp only [hnest, ↓reduceIte] at hwf ⊢
      · obtain ⟨h1, h2, h3, h4, σ_i, v_i, hv_i, shr_i, he1, he2, he3, b, hbm, hbs⟩ := hwf
        exact ⟨h1, h2, h3, h4, σ_i, v_i, hv_i, shr_i, he1, he2, he3, b, List.mem_append_right _ hbm, hbs⟩
      · exact hwf
  · intro r; simp [List.flatMap_append, List.filter_append, List.map_append, hb₀.mut_out r, hb₁.mut_out r]
  · intro r; simp [llbcLoansAt, List.filter_append, List.map_append, hb₀.mut_llbc r, hb₁.mut_llbc r]
  · intro r; simp [List.filter_append, List.map_append, hb₀.pipe_eq r, hb₁.pipe_eq r]
  · intro r; simp [llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt, List.filter_append, List.map_append,
      hb₀.pipe_llbc r, hb₁.pipe_llbc r]
  · intro ρ_out r; simp [Ty.nestedMutInnerDataTysForOuter, List.filter_append, List.filterMap_append,
      hb₀.outer_child_tys_eq ρ_out r, hb₁.outer_child_tys_eq ρ_out r]
  · intro r w; simp only [List.mem_append, hb₀.out_mem r, hb₁.out_mem r]
    constructor
    · rintro ((⟨e, he, h⟩ | ⟨m, hm, h⟩) | (⟨e, he, h⟩ | ⟨m, hm, h⟩))
      · exact .inl ⟨e, .inl he, h⟩
      · exact .inr ⟨m, .inl hm, h⟩
      · exact .inl ⟨e, .inr he, h⟩
      · exact .inr ⟨m, .inr hm, h⟩
    · rintro (⟨e, he, h⟩ | ⟨m, hm, h⟩)
      · rcases he with h0 | h1
        · exact .inl (.inl ⟨e, h0, h⟩)
        · exact .inr (.inl ⟨e, h1, h⟩)
      · rcases hm with h0 | h1
        · exact .inl (.inr ⟨m, h0, h⟩)
        · exact .inr (.inr ⟨m, h1, h⟩)
  · intro r p; simp only [List.mem_append, hb₀.out_projs_mem r, hb₁.out_projs_mem r]
    constructor
    · rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
      · exact ⟨b, .inl hb, h⟩
      · exact ⟨b, .inr hb, h⟩
    · rintro ⟨b, hb, h⟩; rcases hb with h0 | h1
      · exact .inl ⟨b, h0, h⟩
      · exact .inr ⟨b, h1, h⟩
  · intro r p hp; rcases List.mem_append.mp hp with hp0 | hp1
    · exact hb₀.out_projs_wf r p hp0
    · exact hb₁.out_projs_wf r p hp1
  · intro s hs; rcases List.mem_append.mp hs with hs0 | hs1
    · rcases hb₀.sym_occurs s hs0 with hv | ⟨r, hr⟩
      · exact .inl (by simp [Val.containsSym, hv])
      · refine .inr ⟨r, ?_⟩
        rcases hr with ⟨w, hw, hcw⟩ | ⟨p, hp, hcp⟩
        · exact .inl ⟨w, List.mem_append_left _ hw, hcw⟩
        · exact .inr ⟨p, List.mem_append_left _ hp, hcp⟩
    · rcases hb₁.sym_occurs s hs1 with hv | ⟨r, hr⟩
      · exact .inl (by simp [Val.containsSym, hv])
      · refine .inr ⟨r, ?_⟩
        rcases hr with ⟨w, hw, hcw⟩ | ⟨p, hp, hcp⟩
        · exact .inl ⟨w, List.mem_append_right _ hw, hcw⟩
        · exact .inr ⟨p, List.mem_append_right _ hp, hcp⟩
  · rw [List.map_append, List.nodup_append]
    exact ⟨hb₀.muts_out_nodup, hb₁.muts_out_nodup, fun _ ha _ hb' heq => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha; obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hb'
      exact hm_disj m hm m' hm' heq⟩
  · rw [List.map_append, List.nodup_append]
    exact ⟨hb₀.shrs_out_nodup, hb₁.shrs_out_nodup, fun _ ha _ hb' heq => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha; obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb'
      exact he_disj e he e' he' heq⟩
  · rw [List.map_append, List.nodup_append]
    exact ⟨hb₀.syms_nodup, hb₁.syms_nodup, fun _ ha _ hb' heq => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha; obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hb'
      exact hs_disj s hs s' hs' heq⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.symBs_nodup, hb₁.symBs_nodup, fun _ ha _ hb' heq => ?_⟩
    obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b', hb'_m, rfl⟩ := List.mem_map.mp hb'
    exact hsym_disj_pairs b.σ b'.σ (hsymB_occurs hb₀ b hb_m) (hsymB_occurs hb₁ b' hb'_m) heq
  · intro As ρ hexp
    have h0 := hb₀.bind_syms As ρ fun e he => hexp e (List.mem_append_left _ he)
    have h1 := hb₁.bind_syms As (bindValSymsData (v₀.expandShrLoans As) hv₀ ρ) fun e he =>
      hexp e (List.mem_append_right _ he)
    dsimp only [Val.expandShrLoans, bindValSymsData]
    refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · rcases List.mem_append.mp hs with hs0 | hs1
      · rw [h1.2 (.sym s.σ) fun s' hs' heq => by
          injection heq with heq'; exact hs_disj s hs0 s' hs' heq']
        exact h0.1 s hs0
      · exact h1.1 s hs1
    · rw [h1.2 y fun s' hs' => hy s' (List.mem_append_right _ hs'),
        h0.2 y fun s' hs' => hy s' (List.mem_append_left _ hs')]
  · intro As hexp
    dsimp only [Val.expandShrLoans, valAllSymBs]
    rw [List.map_append]
    exact List.Perm.append
      (hb₀.valAllSymBs_perm As fun e he => hexp e (List.mem_append_left _ he))
      (hb₁.valAllSymBs_perm As fun e he => hexp e (List.mem_append_right _ he))
  · intro r
    simp [List.filterMap_append, llbcMutProjSlotsAt, llbcNestedRetMutProjSlotsAt,
      llbcNestedParamMutSlotsAt, hb₀.projLoans_len r, hb₁.projLoans_len r]
    omega

private theorem llbcMutProjSlotsAt_nil_or_nested_nil_pair_left {r : RegionVar} {τ₀ τ₁ : Ty}
    {v₀ v₁ : LLBC.Val}
    (h : llbcMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀ v₁) = [] ∨
      llbcNestedRetMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀ v₁) = []) :
    llbcMutProjSlotsAt r τ₀ v₀ = [] ∨ llbcNestedRetMutProjSlotsAt r τ₀ v₀ = [] := by
  rcases h with h | h
  · left; exact (List.append_eq_nil_iff.mp h).1
  · right; exact (List.append_eq_nil_iff.mp h).1

private theorem llbcMutProjSlotsAt_nil_or_nested_nil_pair_right {r : RegionVar} {τ₀ τ₁ : Ty}
    {v₀ v₁ : LLBC.Val}
    (h : llbcMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀ v₁) = [] ∨
      llbcNestedRetMutProjSlotsAt r (.pair τ₀ τ₁) (.pair v₀ v₁) = []) :
    llbcMutProjSlotsAt r τ₁ v₁ = [] ∨ llbcNestedRetMutProjSlotsAt r τ₁ v₁ = [] := by
  rcases h with h | h
  · left; exact (List.append_eq_nil_iff.mp h).2
  · right; exact (List.append_eq_nil_iff.mp h).2

theorem RetOutBundleNested.exists_of_projOutput_base {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hout : ProjOutput Ω τ v_out A_out) (hnn : τ.hasNestedMut = Bool.false)
    (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeavesNested τ v_llbc hv)) :
    ∃ muts shrs syms symBs,
      RetOutBundleNested τ v_out A_out (fun _ => []) v_llbc hv shrRets muts shrs syms symBs ∧
      (∀ m ∈ muts, m.ρ ∈ τ.allRegions ∧ Ω.FreshLoan m.ℓ_out) ∧
      (∀ e ∈ shrs, e.ρ ∈ τ.allRegions ∧ Ω.FreshLoan e.ℓ_out) ∧
      (∀ s ∈ syms, Ω.FreshSym s.σ) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ v_llbc ++ llbcNestedRetMutProjSlotsAt r τ v_llbc).length →
          absProjMutInputs (GF := GF) γt S_sym' (A_out r).2 hvs ⊢
            concreteProjMut γt r (llbcMutProjSlotsAt r τ v_llbc ++ llbcNestedRetMutProjSlotsAt r τ v_llbc) hvs) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        absProjShrInputs (GF := GF) γt S_sym' (A_out r).2 ⊢
          rawShrTokBag (GF := GF) γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗
            concreteProjShr γt r (adtShrSlotsAt r τ v_llbc ++ llbcNestedAdtShrSlotsAt r τ v_llbc)) ∧
      (∀ (L' : Loan → LLBC.Loan) (S' : ShrCtx) (S_sym' : SymCtx) (ρ_abs : DataEnv),
        (∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl) →
        (∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl ∧ S' e.ℓ_out = some (e.u_pl, e.hv)) →
        (∀ s ∈ syms, ρ_abs.lookup? (.sym s.σ) = some s.hv) →
        (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        rawShrTokBag (GF := GF) γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ⊢
          OwnValFrac γt L' S' ρ_abs
            (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)))
            v_out v_llbc hv S_sym') := by
  induction hout generalizing v_llbc hv shrRets with
  | @symbolic τ₀ σ hnb hfs =>
    have hb := RetOutBundleNested.of_symbolic (σ := σ) hnb htm hsm
    have hnn_sym := hasNestedMut_false_of_hasBorrows_false _ hnb
    refine ⟨[], [], [⟨σ, τ₀, hv⟩], [], hb, (by nofun), (by nofun), ?_,
      fun r S_sym' _ hvs hlen => ?_, fun r S_sym' _ => ?_,
      fun L' S' S_sym' ρ_abs _ _ hsy _ => ?_⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfs
    · rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb),
        llbcNestedRetMutProjSlotsAt_eq_nil_of_noNestedMut hnn_sym, List.nil_append] at hlen ⊢
      cases hvs with
      | nil => dsimp only [absProjMutInputs, concreteProjMut]; iintro _; ipureintro; trivial
      | cons _ _ => simp at hlen
    · rw [adtShrSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb),
        llbcNestedAdtShrSlotsAt_eq_nil_of_noNestedMut hnn_sym, List.nil_append]
      simp only [List.flatMap_nil, shrTokAt, List.filter_nil, List.map_nil]
      dsimp only [absProjShrInputs, rawShrTokBag, concreteProjShr]
      iintro _; isplitl [] <;> (ipureintro; trivial)
    · iintro _; exact OwnValFrac.of_sym (hsy _ (.head _)) (htm.inv_plain hnb)
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ hout₀ hout₁ hdisj ih₀ ih₁ =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    have hnn₀ := hnn.1
    have hnn₁ := hnn.2
    obtain ⟨v₀_l, v₁_l, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    dsimp only [llbcShrLeavesNested] at hsm
    obtain ⟨xs₀, xs₁, rfl, hs₀, hs₁⟩ := hsm.split_append
    obtain ⟨m₀, sh₀, sy₀, sb₀, hb₀, hm_r₀, he_r₀, hsy_f₀, hpm₀, hps₀, hval₀⟩ := ih₀ hnn₀ hm₀ hs₀
    obtain ⟨m₁, sh₁, sy₁, sb₁, hb₁, hm_r₁, he_r₁, hsy_f₁, hpm₁, hps₁, hval₁⟩ := ih₁ hnn₁ hm₁ hs₁
    have hdisjN : DisjProjOutputNested v₀ A₀ (fun _ => []) v₁ A₁ (fun _ => []) := by
      refine ⟨fun σ h => ?_, fun ℓ h => ?_⟩
      · have hp1 : ¬ PipeProjMap.containsSym (fun _ => []) σ := by rintro ⟨_, _, hp', _⟩; cases hp'
        rcases h with hv | ha | ⟨_, _, hp', _⟩
        · exact ⟨(hdisj.1 σ (.inl hv)).1, (hdisj.1 σ (.inl hv)).2, hp1⟩
        · exact ⟨(hdisj.1 σ (.inr ha)).1, (hdisj.1 σ (.inr ha)).2, hp1⟩
        · cases hp'
      · have hp1 : ¬ PipeProjMap.containsLoan (fun _ => []) ℓ := by rintro ⟨_, _, hp', _⟩; cases hp'
        rcases h with hv | ha | ⟨_, _, hp', _⟩
        · exact ⟨(hdisj.2 ℓ (.inl hv)).1, (hdisj.2 ℓ (.inl hv)).2, hp1⟩
        · exact ⟨(hdisj.2 ℓ (.inr ha)).1, (hdisj.2 ℓ (.inr ha)).2, hp1⟩
        · cases hp'
    refine ⟨m₀ ++ m₁, sh₀ ++ sh₁, sy₀ ++ sy₁, sb₀ ++ sb₁,
      RetOutBundleNested.of_pair hdisjN hb₀ hb₁, ?_, ?_, ?_,
      fun r S_sym' hSb hvs hlen => ?_,
      fun r S_sym' hSb => ?_,
      fun L' S' S_sym' ρ_abs hL_m hLS_e hsy hSb => ?_⟩
    · intro m hm; rcases List.mem_append.mp hm with h | h
      · exact ⟨List.mem_append_left _ (hm_r₀ m h).1, (hm_r₀ m h).2⟩
      · exact ⟨List.mem_append_right _ (hm_r₁ m h).1, (hm_r₁ m h).2⟩
    · intro e he; rcases List.mem_append.mp he with h | h
      · exact ⟨List.mem_append_left _ (he_r₀ e h).1, (he_r₀ e h).2⟩
      · exact ⟨List.mem_append_right _ (he_r₁ e h).1, (he_r₁ e h).2⟩
    · intro s hs; exact (List.mem_append.mp hs).elim (hsy_f₀ s) (hsy_f₁ s)
    · have hnr₀ := llbcNestedRetMutProjSlotsAt_eq_nil_of_noNestedMut (r := r) (v_llbc := v₀_l) hnn₀
      have hnr₁ := llbcNestedRetMutProjSlotsAt_eq_nil_of_noNestedMut (r := r) (v_llbc := v₁_l) hnn₁
      have hmut_eq : llbcMutProjSlotsAt r (τ₀.pair τ₁) (v₀_l.pair v₁_l) ++
          llbcNestedRetMutProjSlotsAt r (τ₀.pair τ₁) (v₀_l.pair v₁_l) =
          (llbcMutProjSlotsAt r τ₀ v₀_l ++ llbcNestedRetMutProjSlotsAt r τ₀ v₀_l) ++
          (llbcMutProjSlotsAt r τ₁ v₁_l ++ llbcNestedRetMutProjSlotsAt r τ₁ v₁_l) := by
        dsimp only [llbcMutProjSlotsAt, llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt]
        simp [hnr₀, hnr₁]
      rw [hmut_eq] at hlen ⊢
      exact absProjMutInputs_append_ent_concreteProjMut (hb₀.projLoans_len r)
        (hpm₀ r S_sym' fun b hb => hSb b (List.mem_append_left _ hb))
        (hpm₁ r S_sym' fun b hb => hSb b (List.mem_append_right _ hb)) hvs hlen
    · have hns₀ := llbcNestedAdtShrSlotsAt_eq_nil_of_noNestedMut (r := r) (v_llbc := v₀_l) hnn₀
      have hns₁ := llbcNestedAdtShrSlotsAt_eq_nil_of_noNestedMut (r := r) (v_llbc := v₁_l) hnn₁
      have hshr_eq : adtShrSlotsAt r (τ₀.pair τ₁) (v₀_l.pair v₁_l) ++
          llbcNestedAdtShrSlotsAt r (τ₀.pair τ₁) (v₀_l.pair v₁_l) =
          (adtShrSlotsAt r τ₀ v₀_l ++ llbcNestedAdtShrSlotsAt r τ₀ v₀_l) ++
          (adtShrSlotsAt r τ₁ v₁_l ++ llbcNestedAdtShrSlotsAt r τ₁ v₁_l) := by
        dsimp only [adtShrSlotsAt, llbcNestedAdtShrSlotsAt]
        simp [hns₀, hns₁]
      rw [hshr_eq, List.flatMap_append,
        show shrTokAt r (sb₀.flatMap RetSymBLeafN.shrRets ++ sb₁.flatMap RetSymBLeafN.shrRets) =
          shrTokAt r (sb₀.flatMap RetSymBLeafN.shrRets) ++ shrTokAt r (sb₁.flatMap RetSymBLeafN.shrRets)
          from by simp [shrTokAt]]
      iintro H
      icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H with ⟨H₀, H₁⟩
      icases (hps₀ r S_sym' fun b hb => hSb b (List.mem_append_left _ hb)) $$ H₀ with ⟨Hs₀, Hp₀⟩
      icases (hps₁ r S_sym' fun b hb => hSb b (List.mem_append_right _ hb)) $$ H₁ with ⟨Hs₁, Hp₁⟩
      isplitl [Hs₀ Hs₁]
      · iapply (rawShrTokBag_append _ _).mpr; iframe Hs₀ Hs₁
      · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Hp₀ Hp₁
    · rw [List.map_append, List.map_append, shrFoldNested_append]
      iintro Hbag; icases (rawShrTokBag_append _ _).mp $$ Hbag with ⟨Hb₀, Hb₁⟩
      ihave Hv₀' := (hval₀ L' S' S_sym' ρ_abs (fun m h => hL_m m (List.mem_append_left _ h))
        (fun e h => hLS_e e (List.mem_append_left _ h))
        (fun s h => hsy s (List.mem_append_left _ h))
        (fun b h => hSb b (List.mem_append_left _ h))) $$ Hb₀
      ihave Hv₁' := (hval₁ L' S' S_sym' ρ_abs (fun m h => hL_m m (List.mem_append_right _ h))
        (fun e h => hLS_e e (List.mem_append_right _ h))
        (fun s h => hsy s (List.mem_append_right _ h))
        (fun b h => hSb b (List.mem_append_right _ h))) $$ Hb₁
      irevert Hv₀' Hv₁'; unfold OwnValFrac; iintro ⟨%fl₀, Hv₀⟩ ⟨%fl₁, Hv₁⟩
      iexists (FracMap.add fl₀ fl₁); dsimp only [OwnValLoanFrac]
      iexists v₀_l, v₁_l, hv₀, hv₁, _, _, fl₀, fl₁
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      · iframe Hv₀ Hv₁
  | @shared ρ₀ τ₀ σ ℓ_out hflat hfs hfl hnoRefInRef hnoTopRef =>
    have hnn_ref : (Ty.ref ρ₀ τ₀).hasNestedMut = Bool.false := hnn
    have hnn₀ : τ₀.hasNestedMut = Bool.false := hnn
    obtain ⟨ℓ_pl, q, u_pl, symBs, hspec, hb⟩ :=
      RetOutBundleNested.of_shared_aux (σ := σ) (ℓ_out := ℓ_out) hflat hnoRefInRef hnoTopRef hnn₀ htm hsm
    obtain ⟨ℓ_pl', rfl, _⟩ := htm.inv_shr_ref
    have hℓ_eq : ℓ_pl' = ℓ_pl := by
      have hperm := hb.shrRets_perm
      have hsr : symBs.flatMap RetSymBLeafN.shrRets = [] := by
        cases hbor : τ₀.hasBorrows
        · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hspec; obtain ⟨_, _, rfl⟩ := hspec; rfl
        · simp only [hbor, ↓reduceIte] at hspec; obtain ⟨_, _, _, _, rfl⟩ := hspec; rfl
      rw [hsr, List.append_nil] at hperm
      dsimp only [llbcShrLeavesNested] at hsm
      have hmem : (ρ₀, ℓ_pl, q, u_pl) ∈ shrRets := hperm.symm.mem_iff.mp (.head _)
      cases hsm with | cons hx hnil =>
      cases hnil; rw [List.mem_singleton] at hmem; cases hmem; exact hx.2.1.symm
    rw [hℓ_eq] at hb ⊢
    refine ⟨[], [⟨ρ₀, ℓ_out, ℓ_pl, q, u_pl, hv, σ, τ₀⟩], [⟨σ, τ₀, hv⟩], symBs, hb, (by nofun), ?_, ?_,
      fun r S_sym' _ hvs hlen => ?_, fun r S_sym' _ => ?_,
      fun L' S' S_sym' ρ_abs _ hLS_e _ _ => ?_⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨.head _, hfl⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfs
    · simp only [llbcMutProjSlotsAt, llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt, List.append_nil]
        at hlen ⊢
      cases hvs with
      | nil => dsimp only [absProjMutInputs, concreteProjMut]; iintro _; ipureintro; trivial
      | cons _ _ => simp at hlen
    · have hsr : symBs.flatMap RetSymBLeafN.shrRets = [] := by
        cases hbor : τ₀.hasBorrows
        · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hspec; obtain ⟨_, _, rfl⟩ := hspec; rfl
        · simp only [hbor, ↓reduceIte] at hspec; obtain ⟨_, _, _, _, rfl⟩ := hspec; rfl
      rw [hsr]
      simp only [shrTokAt, List.filter_nil, List.map_nil, adtShrSlotsAt, llbcNestedAdtShrSlotsAt, List.append_nil]
      dsimp only [absProjShrInputs, rawShrTokBag, concreteProjShr]
      iintro _; isplitl [] <;> (ipureintro; trivial)
    · obtain ⟨hL_e, hS_e⟩ := hLS_e _ (.head _)
      dsimp only [List.map, rawShrTokBag, rawShrTok, shrFoldNested, List.foldr]
      rw [FracMap.add_empty]; unfold OwnValFrac
      iintro ⟨⟨%a_pl, Hshr, Haddr⟩, _⟩
      iexists FracMap.empty; dsimp only [OwnValLoanFrac]
      iexists q.half, a_pl, u_pl, hv
      isplitl []; · ipureintro; exact ⟨hL_e.symm ▸ rfl, hS_e, rfl, rfl, rfl⟩
      · rw [hL_e]; iframe Hshr Haddr
  | @«mut» ρ₀ τ₀ σ ℓ_out hnb hfs hfl =>
    obtain ⟨ℓ_pl, v_in, hb⟩ := RetOutBundleNested.of_mut (σ := σ) (ℓ_out := ℓ_out) hnb htm hsm
    obtain ⟨ℓ_pl', v_in', rfl, hp⟩ := htm.inv_mut_plain hnb
    have hℓ_eq : ℓ_pl' = ℓ_pl := by
      have hml := hb.mut_llbc ρ₀; simp [llbcLoansAt] at hml; exact hml
    rw [hℓ_eq] at hb ⊢
    refine ⟨[⟨ρ₀, ℓ_out, ℓ_pl, τ₀, none, none, none⟩], [], [⟨σ, τ₀, hv⟩], [], hb, ?_, (by nofun), ?_,
      fun r S_sym' _ hvs hlen => ?_, fun r S_sym' _ => ?_,
      fun L' S' S_sym' ρ_abs hL_m _ hsy _ => ?_⟩
    · intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact ⟨.head _, hfl⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfs
    · simp only [llbcMutProjSlotsAt, llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt,
        hnb, Bool.and_false, Bool.false_and] at hlen ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at hlen ⊢
      cases hvs with
      | nil => dsimp only [absProjMutInputs, concreteProjMut]; iintro _; ipureintro; trivial
      | cons _ _ => simp at hlen
    · simp only [List.flatMap_nil, shrTokAt, List.filter_nil, List.map_nil,
        adtShrSlotsAt, llbcNestedAdtShrSlotsAt, hnb, Bool.and_false, Bool.false_and]
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      dsimp only [absProjShrInputs, rawShrTokBag, concreteProjShr]
      iintro _; isplitl [] <;> (ipureintro; trivial)
    · unfold OwnValFrac; iintro _; iexists FracMap.empty
      dsimp only [OwnValLoanFrac, List.map, shrFoldNested, List.foldr]
      iexists v_in'; isplitl []
      · ipureintro; rw [hL_m _ (.head _)]
      · exact OwnValLoanFrac.of_sym (γt := γt) (L := L') (S := S') (S_sym := S_sym') (hsy _ (.head _)) hp
  | @symProj τ₀ σ hbor hflat hfs hhead hnoRefInRef =>
    have hb := RetOutBundleNested.of_symProj (σ := σ) hbor hflat hhead hnoRefInRef hnn htm hsm
    let shrOrig := shrRets.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
    have hsm' : ShrTokMatch shrRets (llbcShrLeaves τ₀ v_llbc hv) := by
      rwa [← llbcShrLeavesNested_eq_llbcShrLeaves_of_noNestedMut hnn]
    let b : RetSymBLeafN := ⟨σ, τ₀, hv, .owned v_llbc shrOrig, shrRets, true, hnoRefInRef, hflat, hbor,
      ⟨htm.to_symTyMatchesOwn_of_shrTokMatch hflat hsm', hsm'.to_symShrTokMatch hflat, hsm', rfl, rfl⟩⟩
    have hA_eq : (fun ρ => if Ty.containsRegion ρ τ₀ = Bool.true then (([] : List Val), [AbsProj.projLoans σ τ₀ [ρ]]) else ([], [])) =
        (fun r => (([] : List Val), if Ty.containsRegion r τ₀ = Bool.true then [AbsProj.projLoans σ τ₀ [r]] else [])) :=
      funext fun ρ => by cases Ty.containsRegion ρ τ₀ <;> rfl
    rw [hA_eq]
    refine ⟨[], [], [⟨σ, τ₀, hv⟩], [b], hb, (by nofun), (by nofun), ?_,
      fun r S_sym' hSb hvs hlen => ?_, fun r S_sym' hSb => ?_,
      fun L' S' S_sym' ρ_abs _ _ hsy hSb => ?_⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfs
    · have hSb0 := hSb b (.head _)
      rw [llbcNestedRetMutProjSlotsAt_eq_nil_of_noNestedMut hnn, List.append_nil] at hlen ⊢
      by_cases hcr : τ₀.containsRegion r = Bool.true
      · simp only [hcr, ↓reduceIte]
        cases τ₀ with
        | adt s =>
          have hsb : s.hasBorrows = Bool.true := hbor
          simp only [llbcMutProjSlotsAt, hsb, Bool.true_and] at hlen ⊢
          cases hgb : giveBackDataTy? [r] (.adt s) with
          | none =>
            simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => dsimp only [concreteProjMut]; iintro _; ipureintro; trivial
            | cons _ _ => simp at hlen
          | some _ =>
            simp only [hgb, Option.isSome_some, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => simp at hlen
            | cons dv rest =>
              cases rest with
              | cons _ _ => simp at hlen
              | nil =>
                dsimp only [absProjMutInputs, projMutAtom, concreteProjMut]
                rw [hSb0, hgb]; dsimp only [SymReal.lv]
                iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
                · ipureintro; trivial
        | sum τ_l τ_r =>
          have hsb : (τ_l.sum τ_r).hasBorrows = Bool.true := hbor
          simp only [llbcMutProjSlotsAt, hsb, Bool.true_and] at hlen ⊢
          cases hgb : giveBackDataTy? [r] (.sum τ_l τ_r) with
          | none =>
            simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => dsimp only [concreteProjMut]; iintro _; ipureintro; trivial
            | cons _ _ => simp at hlen
          | some _ =>
            simp only [hgb, Option.isSome_some, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => simp at hlen
            | cons dv rest =>
              cases rest with
              | cons _ _ => simp at hlen
              | nil =>
                dsimp only [absProjMutInputs, projMutAtom, concreteProjMut]
                rw [hSb0, hgb]; dsimp only [SymReal.lv]
                iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
                · ipureintro; trivial
        | _ => simp [Ty.isSymProjHead] at hhead
      · have hcf : τ₀.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hcf] at hlen ⊢
        cases hvs with | nil => dsimp only [concreteProjMut]; iintro _; ipureintro; trivial | cons _ _ => simp at hlen
    · have hSb0 := hSb b (.head _)
      rw [llbcNestedAdtShrSlotsAt_eq_nil_of_noNestedMut hnn, List.append_nil]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hcr : τ₀.containsRegion r = Bool.true
      · simp only [hcr, ↓reduceIte, absProjShrInputs, projShrAtom]
        rw [hSb0]; dsimp only [SymReal.shrOrig, SymReal.lv]
        iintro ⟨Hres, _⟩
        iapply (projResShr_iff_rawShrTokBag_concreteProjShr (γt := γt) (r := r) htm hflat hsm').mp
        iexact Hres
      · have hcf : τ₀.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        rw [shrTokAt_eq_nil_of_containsRegion_false_ns hsm' hcf,
          adtShrSlotsAt_eq_nil_of_containsRegion_false hcf]
        dsimp only [rawShrTokBag, concreteProjShr]
        iintro _; isplitl [] <;> (ipureintro; trivial)
    · iintro _; unfold OwnValFrac; iexists FracMap.empty
      dsimp only [OwnValLoanFrac, List.map, shrFoldNested, List.foldr]
      iexists shrOrig
      ipureintro
      exact ⟨hsy _ (.head _), hSb b (.head _),
        htm.to_symTyMatchesOwn_of_shrTokMatch hflat hsm', hsm'.to_symShrTokMatch hflat,
        htm.sizeof_eq, rfl, rfl⟩

private theorem concreteProjShr_pair_join {γt : LLBC.ThreadId} {r : RegionVar}
    (a₀ b₀ a₁ b₁ : List (Ty × LLBC.Val)) :
    concreteProjShr (GF := GF) γt r (a₀ ++ b₀) ∗ concreteProjShr (GF := GF) γt r (a₁ ++ b₁) ⊢
      concreteProjShr (GF := GF) γt r ((a₀ ++ a₁) ++ (b₀ ++ b₁)) := by
  iintro ⟨H₀, H₁⟩
  icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) a₀ b₀).mp $$ H₀ with ⟨Ha₀, Hb₀⟩
  icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) a₁ b₁).mp $$ H₁ with ⟨Ha₁, Hb₁⟩
  iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr
  isplitl [Ha₀ Ha₁]
  · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Ha₀ Ha₁
  · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Hb₀ Hb₁

theorem RetOutBundleNested.exists_of_projOutputNested {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hout : ProjOutputNested Ω τ v_out A_out P_out) (hn : τ.noNestedMutInSum = Bool.true)
    (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeavesNested τ v_llbc hv)) :
    ∃ muts shrs syms symBs,
      RetOutBundleNested τ v_out A_out P_out v_llbc hv shrRets muts shrs syms symBs ∧
      (∀ m ∈ muts, m.ρ ∈ τ.allRegions ∧ Ω.FreshLoan m.ℓ_out) ∧
      (∀ e ∈ shrs, e.ρ ∈ τ.allRegions ∧ Ω.FreshLoan e.ℓ_out) ∧
      (∀ s ∈ syms, Ω.FreshSym s.σ) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        (llbcMutProjSlotsAt r τ v_llbc = [] ∨ llbcNestedRetMutProjSlotsAt r τ v_llbc = []) →
        ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ v_llbc ++ llbcNestedRetMutProjSlotsAt r τ v_llbc).length →
          absProjMutInputs (GF := GF) γt S_sym' (A_out r).2 hvs ⊢
            concreteProjMut γt r (llbcMutProjSlotsAt r τ v_llbc ++ llbcNestedRetMutProjSlotsAt r τ v_llbc) hvs) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        absProjShrInputs (GF := GF) γt S_sym' (A_out r).2 ⊢
          rawShrTokBag (GF := GF) γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗
            concreteProjShr γt r (adtShrSlotsAt r τ v_llbc ++ llbcNestedAdtShrSlotsAt r τ v_llbc)) ∧
      (∀ (L' : Loan → LLBC.Loan) (S' : ShrCtx) (S_sym' : SymCtx) (ρ_abs : DataEnv),
        (∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl) →
        (∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl ∧ S' e.ℓ_out = some (e.u_pl, e.hv)) →
        (∀ s ∈ syms, ρ_abs.lookup? (.sym s.σ) = some s.hv) →
        (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        rawShrTokBag (GF := GF) γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ⊢
          OwnValFrac γt L' S' ρ_abs
            (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)))
            v_out v_llbc hv S_sym') := by
  induction hout generalizing v_llbc hv shrRets with
  | @base τ₀ v₀ A₀ hout₀ =>
    obtain ⟨m, sh, sy, sb, hb, hm_r, he_r, hsy_f, hpm, hps, hval⟩ :=
      RetOutBundleNested.exists_of_projOutput_base (GF := GF) (γt := γt) hout₀
        (projOutput_hasNestedMut_false hout₀ hn) htm hsm
    exact ⟨m, sh, sy, sb, hb, hm_r, he_r, hsy_f, fun r S_sym' hSb _ => hpm r S_sym' hSb, hps, hval⟩
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ P₀ P₁ _ _ hdisj ih₀ ih₁ =>
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hn
    obtain ⟨v₀_l, v₁_l, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    dsimp only [llbcShrLeavesNested] at hsm
    obtain ⟨xs₀, xs₁, rfl, hs₀, hs₁⟩ := hsm.split_append
    obtain ⟨m₀, sh₀, sy₀, sb₀, hb₀, hm_r₀, he_r₀, hsy_f₀, hpm₀, hps₀, hval₀⟩ := ih₀ hn.1 hm₀ hs₀
    obtain ⟨m₁, sh₁, sy₁, sb₁, hb₁, hm_r₁, he_r₁, hsy_f₁, hpm₁, hps₁, hval₁⟩ := ih₁ hn.2 hm₁ hs₁
    refine ⟨m₀ ++ m₁, sh₀ ++ sh₁, sy₀ ++ sy₁, sb₀ ++ sb₁,
      RetOutBundleNested.of_pair hdisj hb₀ hb₁, ?_, ?_, ?_,
      fun r S_sym' hSb hm_or hvs hlen => ?_,
      fun r S_sym' hSb => ?_,
      fun L' S' S_sym' ρ_abs hL_m hLS_e hsy hSb => ?_⟩
    · intro m hm; rcases List.mem_append.mp hm with h | h
      · exact ⟨List.mem_append_left _ (hm_r₀ m h).1, (hm_r₀ m h).2⟩
      · exact ⟨List.mem_append_right _ (hm_r₁ m h).1, (hm_r₁ m h).2⟩
    · intro e he; rcases List.mem_append.mp he with h | h
      · exact ⟨List.mem_append_left _ (he_r₀ e h).1, (he_r₀ e h).2⟩
      · exact ⟨List.mem_append_right _ (he_r₁ e h).1, (he_r₁ e h).2⟩
    · intro s hs; exact (List.mem_append.mp hs).elim (hsy_f₀ s) (hsy_f₁ s)
    · have hm0 := llbcMutProjSlotsAt_nil_or_nested_nil_pair_left hm_or
      have hm1 := llbcMutProjSlotsAt_nil_or_nested_nil_pair_right hm_or
      have hmut_eq : llbcMutProjSlotsAt r (τ₀.pair τ₁) (v₀_l.pair v₁_l) ++
          llbcNestedRetMutProjSlotsAt r (τ₀.pair τ₁) (v₀_l.pair v₁_l) =
          (llbcMutProjSlotsAt r τ₀ v₀_l ++ llbcNestedRetMutProjSlotsAt r τ₀ v₀_l) ++
          (llbcMutProjSlotsAt r τ₁ v₁_l ++ llbcNestedRetMutProjSlotsAt r τ₁ v₁_l) := by
        dsimp only [llbcMutProjSlotsAt, llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt]
        rcases hm_or with hl | hr
        · have := List.append_eq_nil_iff.mp hl; simp [this.1, this.2]
        · have := List.append_eq_nil_iff.mp hr; simp [this.1, this.2]
      rw [hmut_eq] at hlen ⊢
      exact absProjMutInputs_append_ent_concreteProjMut (hb₀.projLoans_len r)
        (hpm₀ r S_sym' (fun b hb => hSb b (List.mem_append_left _ hb)) hm0)
        (hpm₁ r S_sym' (fun b hb => hSb b (List.mem_append_right _ hb)) hm1) hvs hlen
    · dsimp only [adtShrSlotsAt, llbcNestedAdtShrSlotsAt]
      rw [List.flatMap_append,
        show shrTokAt r (sb₀.flatMap RetSymBLeafN.shrRets ++ sb₁.flatMap RetSymBLeafN.shrRets) =
          shrTokAt r (sb₀.flatMap RetSymBLeafN.shrRets) ++ shrTokAt r (sb₁.flatMap RetSymBLeafN.shrRets)
          from by simp [shrTokAt]]
      iintro H
      icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H with ⟨H₀, H₁⟩
      icases (hps₀ r S_sym' fun b hb => hSb b (List.mem_append_left _ hb)) $$ H₀ with ⟨Hs₀, Hp₀⟩
      icases (hps₁ r S_sym' fun b hb => hSb b (List.mem_append_right _ hb)) $$ H₁ with ⟨Hs₁, Hp₁⟩
      isplitl [Hs₀ Hs₁]
      · iapply (rawShrTokBag_append _ _).mpr; iframe Hs₀ Hs₁
      · iapply concreteProjShr_pair_join; iframe Hp₀ Hp₁
    · rw [List.map_append, List.map_append, shrFoldNested_append]
      iintro Hbag; icases (rawShrTokBag_append _ _).mp $$ Hbag with ⟨Hb₀, Hb₁⟩
      ihave Hv₀' := (hval₀ L' S' S_sym' ρ_abs (fun m h => hL_m m (List.mem_append_left _ h))
        (fun e h => hLS_e e (List.mem_append_left _ h))
        (fun s h => hsy s (List.mem_append_left _ h))
        (fun b h => hSb b (List.mem_append_left _ h))) $$ Hb₀
      ihave Hv₁' := (hval₁ L' S' S_sym' ρ_abs (fun m h => hL_m m (List.mem_append_right _ h))
        (fun e h => hLS_e e (List.mem_append_right _ h))
        (fun s h => hsy s (List.mem_append_right _ h))
        (fun b h => hSb b (List.mem_append_right _ h))) $$ Hb₁
      irevert Hv₀' Hv₁'; unfold OwnValFrac; iintro ⟨%fl₀, Hv₀⟩ ⟨%fl₁, Hv₁⟩
      iexists (FracMap.add fl₀ fl₁); dsimp only [OwnValLoanFrac]
      iexists v₀_l, v₁_l, hv₀, hv₁, _, _, fl₀, fl₁
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      · iframe Hv₀ Hv₁
  | @refMutNested ρ' τ_in ℓ_out σ hbor hflat hnoSelf hfl hfs hnoRefInRef =>
    obtain ⟨ℓ_pl, v_in_llbc, rfl, hsym_in⟩ := tyMatchesLLBC_nested_mut_inv hbor hflat htm
    have htm_in : TyMatchesLLBC τ_in v_in_llbc hv := TyMatchesLLBC.of_symTyMatchesOwn hsym_in hflat
    have hsm_in : ShrTokMatch shrRets (llbcShrLeaves τ_in v_in_llbc hv) := by
      simpa [llbcShrLeavesNested, hbor, hflat] using hsm
    have hb := RetOutBundleNested.of_refMutNested (σ := σ) (ℓ_out := ℓ_out) (ℓ_pl := ℓ_pl)
      hbor hflat hnoSelf hnoRefInRef hsym_in hsm_in
    let shrOrig := shrRets.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
    let b : RetSymBLeafN := ⟨σ, τ_in, hv, .owned v_in_llbc shrOrig, shrRets, true, hnoRefInRef, hflat, hbor,
      ⟨htm_in.to_symTyMatchesOwn_of_shrTokMatch hflat hsm_in,
       hsm_in.to_symShrTokMatch hflat, hsm_in, rfl, rfl⟩⟩
    refine ⟨[⟨ρ', ℓ_out, ℓ_pl, τ_in, some σ, some v_in_llbc, some hv⟩], [], [⟨σ, τ_in, hv⟩], [b],
      hb, ?_, (by nofun), ?_,
      fun r S_sym' hSb _ hvs hlen => ?_,
      fun r S_sym' hSb => ?_,
      fun L' S' S_sym' ρ_abs hL_m _ hsy hSb => ?_⟩
    · intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact ⟨by simp [Ty.allRegions], hfl⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfs
    · have hSb0 := hSb b (.head _)
      have hdm : llbcMutProjSlotsAt r (.refMut ρ' τ_in) (.borrowMut ℓ_pl v_in_llbc) = [] := rfl
      rw [hdm, List.nil_append] at hlen ⊢
      by_cases hcr : τ_in.containsRegion r = Bool.true
      · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by subst h; rw [hnoSelf] at hcr; cases hcr
        simp only [hcr, ↓reduceIte, llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt,
          hne, hbor, hflat, Bool.and_self] at hlen ⊢
        cases hgb : giveBackDataTy? [r] τ_in with
        | none =>
          simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
          cases hvs with
          | nil => dsimp only [concreteProjMut]; iintro _; ipureintro; trivial
          | cons _ _ => simp at hlen
        | some _ =>
          simp only [hgb, Option.isSome_some, ↓reduceIte] at hlen ⊢
          cases hvs with
          | nil => simp at hlen
          | cons dv rest =>
            cases rest with
            | cons _ _ => simp at hlen
            | nil =>
              dsimp only [absProjMutInputs, projMutAtom, concreteProjMut]
              rw [hSb0, hgb]; dsimp only [SymReal.lv]
              iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
              · ipureintro; trivial
      · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, llbcNestedRetMutProjSlotsAt,
          llbcNestedParamMutSlotsAt, Bool.and_false] at hlen ⊢
        cases hvs with | nil => dsimp only [concreteProjMut]; iintro _; ipureintro; trivial | cons _ _ => simp at hlen
    · have hSb0 := hSb b (.head _)
      have had : adtShrSlotsAt r (.refMut ρ' τ_in) (.borrowMut ℓ_pl v_in_llbc) = [] := rfl
      rw [had, List.nil_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, b]
      by_cases hcr : τ_in.containsRegion r = Bool.true
      · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun h => by subst h; rw [hnoSelf] at hcr; cases hcr
        simp only [hcr, ↓reduceIte, absProjShrInputs, projShrAtom, llbcNestedAdtShrSlotsAt,
          hne, hbor, hflat, Bool.and_self]
        rw [hSb0]; dsimp only [SymReal.shrOrig, SymReal.lv]
        iintro ⟨Hres, _⟩
        iapply (projResShr_iff_rawShrTokBag_concreteProjShr (γt := γt) (r := r) htm_in hflat hsm_in).mp
        iexact Hres
      · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, llbcNestedAdtShrSlotsAt, Bool.and_false]
        rw [shrTokAt_eq_nil_of_containsRegion_false_ns hsm_in hcf]
        dsimp only [absProjShrInputs, rawShrTokBag, concreteProjShr]
        iintro _; isplitl [] <;> (ipureintro; trivial)
    · iintro _; unfold OwnValFrac; iexists FracMap.empty
      dsimp only [OwnValLoanFrac, List.map, shrFoldNested, List.foldr]
      iexists v_in_llbc; isplitl []
      · ipureintro; rw [hL_m _ (.head _)]
      · exact OwnValLoanFrac.of_symB (γt := γt) (L := L') (S := S') (S_sym := S_sym')
          (hsy _ (.head _)) (hSb b (.head _))
          (htm_in.to_symTyMatchesOwn_of_shrTokMatch hflat hsm_in)
          (hsm_in.to_symShrTokMatch hflat)

theorem rawShrTokBag_split_half_ns {γt : LLBC.ThreadId} (shrs : List RetShrLeafN) :
    rawShrTokBag (GF := GF) γt (shrs.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ∗
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) := by
  induction shrs with
  | nil => dsimp only [List.map, rawShrTokBag]; iintro _; isplitl [] <;> (ipureintro; trivial)
  | cons e rest ih =>
    dsimp only [List.map, rawShrTokBag, rawShrTok]
    iintro ⟨⟨%a_pl, Hshr, #Haddr⟩, Hrest⟩
    icases (shrLoanTokFrac_half (GF := GF) (γt := γt) (ℓ := e.ℓ_pl) (f := e.q.toShrFrac) (v := e.u_pl)).mp $$ Hshr
      with ⟨H₁, H₂⟩
    icases ih $$ Hrest with ⟨Hr₁, Hr₂⟩
    isplitl [H₁ Hr₁]
    · isplitl [H₁]
      · iexists a_pl; rw [PosFrac.half_toShrFrac]; iframe H₁ Haddr
      · iexact Hr₁
    · isplitl [H₂]
      · iexists a_pl; rw [PosFrac.half_toShrFrac]; iframe H₂ Haddr
      · iexact Hr₂

def overrideShrCtxN (S : ShrCtx) (shrs : List RetShrLeafN) (ℓ : Loan) :
    Option (LLBC.Val × DataVal) :=
  match shrs.find? (fun e => e.ℓ_out == ℓ) with
  | some e => some (e.u_pl, e.hv)
  | none => S ℓ

theorem overrideShrCtxN_mem {S : ShrCtx} {shrs : List RetShrLeafN}
    (hnd : (shrs.map RetShrLeafN.ℓ_out).Nodup) {e : RetShrLeafN} (he : e ∈ shrs) :
    overrideShrCtxN S shrs e.ℓ_out = some (e.u_pl, e.hv) := by
  induction shrs with
  | nil => cases he
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp he with rfl | he'
    · simp [overrideShrCtxN]
    · have hne : a.ℓ_out ≠ e.ℓ_out := fun h => hnd.1 ⟨e, he', h.symm⟩
      simp only [overrideShrCtxN, List.find?_cons, beq_false_of_ne hne]; exact ih hnd.2 he'

theorem overrideShrCtxN_not_mem {S : ShrCtx} {shrs : List RetShrLeafN} {ℓ : Loan}
    (hnot : ℓ ∉ shrs.map RetShrLeafN.ℓ_out) : overrideShrCtxN S shrs ℓ = S ℓ := by
  induction shrs with
  | nil => rfl
  | cons a rest ih =>
    have hne : a.ℓ_out ≠ ℓ := fun h => hnot (by simp [h])
    simp only [overrideShrCtxN, List.find?_cons, beq_false_of_ne hne]
    exact ih fun hm => hnot (by simp [hm])

theorem shrFoldNested_filter_le (shrs : List RetShrLeafN) (p : RetShrLeafN → Bool) (ℓ : Loan) :
    optQpLe (shrFoldNested ((shrs.filter p).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ)
      (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ) := by
  induction shrs with
  | nil => exact optQpLe_refl _
  | cons e rest ih =>
    by_cases hp : p e = Bool.true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons]
      have hbc := (optQpLe_iff_nfrac _ _).mp ih
      rw [optQpLe_iff_nfrac]
      intro q
      change ((optToNFrac (FracMap.add (FracMap.single e.ℓ_out e.q.toShrFrac)
        (shrFoldNested ((rest.filter p).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))) ℓ)).fn q).val ≤
        ((optToNFrac (FracMap.add (FracMap.single e.ℓ_out e.q.toShrFrac)
        (shrFoldNested (rest.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))) ℓ)).fn q).val
      simp only [FracMap.add_apply, optToNFrac_add, NFrac.add_fn, Qnn.add_val]
      exact Rat.add_le_add_left.mpr (hbc q)
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        shrFoldNested, List.foldr, FracMap.add_apply]
      exact optQpLe_trans ih (optQpLe_add_right _ _)

end NestedRetInstall

end LeanDev.LLBCSharp.IrisWP
