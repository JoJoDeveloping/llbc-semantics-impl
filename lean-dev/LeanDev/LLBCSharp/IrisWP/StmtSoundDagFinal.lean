import LeanDev.LLBCSharp.IrisWP.StmtSoundDagPre
import LeanDev.LLBCSharp.IrisWP.StmtSoundDagPost2
import LeanDev.LLBCSharp.IrisWP.FnCallSoundStatic

/-!
# Stage 2b General-DAG Symbolic Function-Call Soundness (`StmtSoundDagFinal`)

Final assembly module for Stage 2b general-DAG symbolic function calls:
1. **Section 1 (`DagFinalHelpers`):** local flattening, disjointness (`pipe_in` vs `A_in_nest`),
   non-inner vanishing (`r ∉ nestedInnerRegionsDag`), `hasMutSignature = false` alignment,
   and `ProjOutputDag` / `ProjInputDag` freshness/partition helpers;
2. **Section 2 (`DagCallPostHookProof`):** proves `dag_call_post_hook : DagCallPostHook`,
   connecting `funSpecPostNested` (Branch 2 → Branch 3 via `funSpecPostNested_to_dag_branch`,
   Branch 1 impossible via `isStage1aFlatSig_false_of_instSigDag`), `RetOutBundleDag.exists_of_projOutputDag`,
   `callDagCtxExt`, `funSpecPostNested_dag_to_ownAbsList`, `callSymbolicDag_wf`, and
   `call_post_assign_core_dag`;
3. **Section 3 (`stmt_callSymbolic_dag_sound`):** closes `CallDagSoundProp` via
   `stmt_callSymbolicDag_of_postHook`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure & Iris Helpers for DAG Post-Call Assembly -/

section DagFinalHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projPartitionOk_not_fresh_dag {Ω : State} {inProjs : List AbsProj}
    (hpart : InstSig.projPartitionOk Ω inProjs = Bool.true)
    {σ : SymId} {τ' : Ty} {R' : List RegionVar} (hm : AbsProj.projBorrows σ τ' R' ∈ inProjs) :
    ¬ Ω.FreshSym σ :=
  InstSig.projPartitionOk_not_fresh hpart hm

private theorem projResMut_tyMatchesFlatten_dag {γt : LLBC.ThreadId} {r : RegionVar} :
    ∀ {τ : Ty} {ts : List DataTy} {hm : TyFlattenTargetMatchDag r τ ts}
      (v_llbc : LLBC.Val) (hv : DataVal),
      ProjResMut (GF := GF) γt [r] τ v_llbc hv ⊢
        ⌜DataValMatchesFlatten hm.toData hv⌝ ∗
        ProjResMut (GF := GF) γt [r] τ v_llbc hv
  | _, _, .exact τ, _, hv => by
    iintro H; isplitl []; · ipureintro; exact .exact _ hv
    · iexact H
  | .pair τ₀ τ₁, _, .pair hg₀ hg₁ h₀ h₁, v_llbc, hv => by
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg₀
    · cases hg₀
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg₁
    · cases hg₁
    have hgd : DataTy.pair (giveBackDataTy [r] τ₀) (giveBackDataTy [r] τ₁) =
        giveBackDataTy [r] (.pair τ₀ τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hga, hgb]
    dsimp only [ProjResMut]; rw [hga, hgb]
    cases v_llbc with
    | pair v₀ v₁ =>
      cases hv with
      | pair gb₀ gb₁ =>
        iintro ⟨H0, H1⟩
        icases projResMut_tyMatchesFlatten_dag (hm := h₀) v₀ gb₀ $$ H0 with ⟨%hs0, H0'⟩
        icases projResMut_tyMatchesFlatten_dag (hm := h₁) v₁ gb₁ $$ H1 with ⟨%hs1, H1'⟩
        isplitl []; · ipureintro; exact DataValMatchesFlatten_cast hgd (.pair hs0 hs1)
        · isplitl [H0']; · iexact H0'
          · iexact H1'
      | _ => iintro Hfalse; iexfalso; iexact Hfalse
    | _ => iintro Hfalse; iexfalso; iexact Hfalse
  | .pair τ₀ τ₁, _, .pairLeft hg₀ hg₁ h₀, v_llbc, hv => by
    cases hga : giveBackDataTy? [r] τ₀ <;> rw [hga] at hg₀
    · cases hg₀
    have hgd : giveBackDataTy [r] τ₀ = giveBackDataTy [r] (.pair τ₀ τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hga, hg₁]
    dsimp only [ProjResMut]; rw [hga, hg₁]
    cases v_llbc with
    | pair v₀ v₁ =>
      iintro H0
      icases projResMut_tyMatchesFlatten_dag (hm := h₀) v₀ hv $$ H0 with ⟨%hs0, H0'⟩
      isplitl []; · ipureintro; exact DataValMatchesFlatten_cast hgd hs0
      · iexact H0'
    | _ => iintro Hfalse; iexfalso; iexact Hfalse
  | .pair τ₀ τ₁, _, .pairRight hg₀ hg₁ h₁, v_llbc, hv => by
    cases hgb : giveBackDataTy? [r] τ₁ <;> rw [hgb] at hg₁
    · cases hg₁
    have hgd : giveBackDataTy [r] τ₁ = giveBackDataTy [r] (.pair τ₀ τ₁) := by
      simp [giveBackDataTy, giveBackDataTy?, combinePairBackTy, hg₀, hgb]
    dsimp only [ProjResMut]; rw [hg₀, hgb]
    cases v_llbc with
    | pair v₀ v₁ =>
      iintro H1
      icases projResMut_tyMatchesFlatten_dag (hm := h₁) v₁ hv $$ H1 with ⟨%hs1, H1'⟩
      isplitl []; · ipureintro; exact DataValMatchesFlatten_cast hgd hs1
      · iexact H1'
    | _ => iintro Hfalse; iexfalso; iexact Hfalse
  | .refMut ρ' τ_in, _, .refMut hne hg h₀, v_llbc, hv => by
    have hnc : ([r].contains ρ') = Bool.false := by simp [hne]
    cases hgi : giveBackDataTy? [r] τ_in <;> rw [hgi] at hg
    · cases hg
    have hgd : giveBackDataTy [r] τ_in = giveBackDataTy [r] (.refMut ρ' τ_in) := by
      simp [giveBackDataTy, giveBackDataTy?, hne]
    dsimp only [ProjResMut]; simp only [hnc, Bool.false_eq_true, ↓reduceIte, hgi]
    cases v_llbc with
    | borrowMut _ v_snap =>
      iintro H0
      icases projResMut_tyMatchesFlatten_dag (hm := h₀) v_snap hv $$ H0 with ⟨%hs0, H0'⟩
      isplitl []; · ipureintro; exact DataValMatchesFlatten_cast hgd hs0
      · iexact H0'
    | _ => iintro Hfalse; iexfalso; iexact Hfalse

private theorem concreteProjMut_tyMatchesFlatten_dag {γt : LLBC.ThreadId} {r : RegionVar} :
    ∀ (slots : List (Ty × LLBC.Val)) {tgtTys : List DataTy}
      {hm : TyFlattenTargetMatchDagList r (slots.map Prod.fst) tgtTys}
      (hvs : List DataVal),
      concreteProjMut (GF := GF) γt r slots hvs ⊢
        ⌜DataValsMatchFlattenList hm.toData hvs⌝ ∗
        concreteProjMut (GF := GF) γt r slots hvs
  | [], _, hm, [] => by
    cases hm; dsimp only [concreteProjMut]
    iintro Htr; isplitl []; · ipureintro; exact .nil
    · iexact Htr
  | [], _, _, _ :: _ | _ :: _, _, _, [] => by
    dsimp only [concreteProjMut]; iintro Hfalse; iexfalso; iexact Hfalse
  | (τ, v_llbc) :: slots, _, .cons hm₀ hm₁, hv :: hvs => by
    dsimp only [concreteProjMut]
    iintro ⟨H0, H1⟩
    icases projResMut_tyMatchesFlatten_dag (hm := hm₀) v_llbc hv $$ H0 with ⟨%hs0, H0'⟩
    icases concreteProjMut_tyMatchesFlatten_dag slots (hm := hm₁) hvs $$ H1 with ⟨%hs1, H1'⟩
    isplitl []; · ipureintro; exact .cons hs0 hs1
    · isplitl [H0']; · iexact H0'
      · iexact H1'

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem mem_eraseDups_dag {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {a : α} {xs : List α}, a ∈ xs → a ∈ xs.eraseDups := by
  intro a xs ha
  have hmem : ∀ (l acc : List α), (a ∈ l ∨ a ∈ acc) →
      a ∈ List.eraseDupsBy.loop (· == ·) l acc := by
    intro l
    induction l with
    | nil =>
      intro acc h; rcases h with h | h
      · cases h
      · simpa [List.eraseDupsBy.loop] using h
    | cons x xs ih =>
      intro acc h
      dsimp only [List.eraseDupsBy.loop]
      split
      · rename_i hany
        apply ih
        rcases h with h | h
        · rcases List.mem_cons.mp h with rfl | htl
          · obtain ⟨y, hy, hbeq⟩ := List.any_eq_true.mp hany
            simp only [beq_iff_eq] at hbeq; subst hbeq; exact .inr hy
          · exact .inl htl
        · exact .inr h
      · apply ih
        rcases h with h | h
        · rcases List.mem_cons.mp h with rfl | htl
          · exact .inr List.mem_cons_self
          · exact .inl htl
        · exact .inr (List.mem_cons_of_mem _ h)
  exact hmem xs [] (.inl ha)

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem eraseDups_eq_nil_iff_dag {α : Type _} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups = [] ↔ xs = [] := by
  constructor
  · intro h
    cases hx : xs with
    | nil => rfl
    | cons a _ =>
      have hm : a ∈ xs.eraseDups := mem_eraseDups_dag (hx ▸ List.mem_cons_self)
      rw [h] at hm; cases hm
  · intro h; subst h; rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem collectNestedOuterRegionsDag_empty_of_not_inner
    {fd : FunDecl} {r : RegionVar} (hr : r ∈ fd.regions) (hni : r ∉ fd.nestedInnerRegionsDag) :
    (∀ p ∈ fd.params, p.2.collectNestedOuterRegionsDag r = []) ∧
    fd.retTy.collectNestedOuterRegionsDag r = [] := by
  have he : outerRegionsOfInnerDag fd.params fd.retTy r = [] := by
    by_cases hne : outerRegionsOfInnerDag fd.params fd.retTy r = []
    · exact hne
    · exfalso
      have hmap : ((fd.params.map Prod.snd).map (fun τ => ("", τ))).flatMap
          (fun (_, τ) => τ.collectNestedOuterRegionsDag r) =
          fd.params.flatMap (fun (_, τ) => τ.collectNestedOuterRegionsDag r) := by
        have hgo : ∀ ps : List (Var × Ty),
            ((ps.map Prod.snd).map (fun τ => ("", τ))).flatMap
              (fun (_, τ) => τ.collectNestedOuterRegionsDag r) =
            ps.flatMap (fun (_, τ) => τ.collectNestedOuterRegionsDag r) := fun ps => by
          induction ps with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.map_cons, List.flatMap_cons]
            exact congrArg (hd.2.collectNestedOuterRegionsDag r ++ ·) ih
        exact hgo fd.params
      have his : isNestedInnerRegionDag ((fd.params.map Prod.snd).map (fun τ => ("", τ))) fd.retTy r = Bool.true := by
        dsimp only [isNestedInnerRegionDag, outerRegionsOfInnerDag]
        rw [hmap]
        dsimp only [outerRegionsOfInnerDag] at hne
        cases hl : (fd.params.flatMap (fun (_, τ) => τ.collectNestedOuterRegionsDag r) ++
            fd.retTy.collectNestedOuterRegionsDag r).eraseDups with
        | nil => exact False.elim (hne hl)
        | cons _ _ => rfl
      exact hni (List.mem_filter.mpr ⟨hr, his⟩)
  dsimp only [outerRegionsOfInnerDag] at he
  rw [eraseDups_eq_nil_iff_dag, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at he
  exact ⟨fun p hp => he.1 p hp, he.2⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem not_inner_vanish_ty {r : RegionVar} :
    ∀ {τ : Ty}, τ.collectNestedOuterRegionsDag r = [] →
      (∀ v_l, llbcDagParamMutSlotsAt r τ v_l = []) ∧
      (∀ v_l, llbcDagAdtShrSlotsAt r τ v_l = []) ∧
      (∀ v_l, llbcDagPendingLoansAt r τ v_l = []) ∧
      τ.nestedMutInnerDataTysAtDag r = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .adt _, _
  | .ref _ _, _ | .sum _ _, _ => ⟨fun v => by cases v <;> rfl, fun v => by cases v <;> rfl,
      fun v => by cases v <;> rfl, rfl⟩
  | .pair τ₀ τ₁, h => by
    dsimp only [Ty.collectNestedOuterRegionsDag] at h
    rw [eraseDups_eq_nil_iff_dag, List.append_eq_nil_iff] at h
    have ih₀ := not_inner_vanish_ty h.1
    have ih₁ := not_inner_vanish_ty h.2
    refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, ?_⟩
    · cases v with
      | pair v₀ v₁ => simp [llbcDagParamMutSlotsAt, ih₀.1 v₀, ih₁.1 v₁]
      | _ => rfl
    · cases v with
      | pair v₀ v₁ => simp [llbcDagAdtShrSlotsAt, ih₀.2.1 v₀, ih₁.2.1 v₁]
      | _ => rfl
    · cases v with
      | pair v₀ v₁ => simp [llbcDagPendingLoansAt, ih₀.2.2.1 v₀, ih₁.2.2.1 v₁]
      | _ => rfl
    · simp [Ty.nestedMutInnerDataTysAtDag, ih₀.2.2.2, ih₁.2.2.2]
  | .refMut ρ' τ_in, h => by
    dsimp only [Ty.collectNestedOuterRegionsDag] at h
    split at h
    · rw [eraseDups_eq_nil_iff_dag] at h; cases h
    · rename_i hnf
      have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.false :=
        Bool.eq_false_iff.mpr hnf
      refine ⟨fun v => by cases v <;> simp [llbcDagParamMutSlotsAt, hcf],
        fun v => by cases v <;> simp [llbcDagAdtShrSlotsAt, hcf],
        fun v => by cases v <;> simp [llbcDagPendingLoansAt, hcf],
        by simp [Ty.nestedMutInnerDataTysAtDag, hcf]⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem not_inner_vanish_ret {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val}
    (hc : τ.collectNestedOuterRegionsDag r = []) :
    llbcDagRetMutProjSlotsAt r τ v_llbc = [] ∧
    llbcDagAdtShrSlotsAt r τ v_llbc = [] ∧
    llbcDagPendingBorrowsAt r τ v_llbc = [] :=
  ⟨(not_inner_vanish_ty hc).1 v_llbc, (not_inner_vanish_ty hc).2.1 v_llbc, (not_inner_vanish_ty hc).2.2.1 v_llbc⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputDag_hasMutBorrows_false_pipe_nest_nil {Ω : State} {r : RegionVar}
    {aa : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω r aa v τ dir nest projs pipe)
    (hm : τ.hasMutBorrows = Bool.false) :
    pipe = [] ∧ (dir ++ nest).flatMap activeBorrowMutTys = [] := by
  induction h with
  | ignore _ | shared _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ => exact ⟨rfl, rfl⟩
  | sharedOpaque _ _ _ _ _ =>
    refine ⟨rfl, ?_⟩
    split <;> rfl
  | «mut» _ | mutNested _ _ _ _ => simp [Ty.hasMutBorrows] at hm
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    have r₀ := ih₀ hm.1; have r₁ := ih₁ hm.2
    rw [List.flatMap_append, List.append_eq_nil_iff] at r₀ r₁
    refine ⟨by simp [r₀.1, r₁.1], ?_⟩
    simp only [List.flatMap_append, List.append_eq_nil_iff]
    exact ⟨⟨r₀.2.1, r₁.2.1⟩, ⟨r₀.2.2, r₁.2.2⟩⟩
  | sumLeft _ _ _ ih₀ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm; exact ih₀ hm.1
  | sumRight _ _ _ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm; exact ih₁ hm.2
  | sharedNested _ hunf _ _ _ ih₀ =>
    have r0 := ih₀ (Ty.canUnfoldShared_hasMutBorrows_false hunf)
    rw [List.flatMap_append, List.append_eq_nil_iff] at r0
    refine ⟨r0.1, ?_⟩
    simp only [List.flatMap_append, List.append_eq_nil_iff]
    refine ⟨⟨?_, r0.2.1⟩, r0.2.2⟩
    split <;> rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputDag_pipe_countBorrowMut_pos {Ω : State} {r : RegionVar} {allowAny : Bool}
    {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω r allowAny v τ dir nest projs pipe) :
    ∀ p ∈ pipe, ∃ ℓ τ_in R, p = .pendingProjLoans ℓ τ_in R ∧ 1 ≤ v.countBorrowMut ℓ := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ =>
    intro _ hp; cases hp
  | pair _ _ ih₀ ih₁ =>
    intro p hp; rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨ℓ, τ_in, R, rfl, hc⟩ := ih₀ p hp₀; exact ⟨ℓ, τ_in, R, rfl, by simp [Val.countBorrowMut]; omega⟩
    · obtain ⟨ℓ, τ_in, R, rfl, hc⟩ := ih₁ p hp₁; exact ⟨ℓ, τ_in, R, rfl, by simp [Val.countBorrowMut]; omega⟩
  | sumLeft _ _ _ ih₀ =>
    intro p hp; obtain ⟨ℓ, τ_in, R, rfl, hc⟩ := ih₀ p hp
    exact ⟨ℓ, τ_in, R, rfl, by simp [Val.countBorrowMut]; omega⟩
  | sumRight _ _ _ ih₁ =>
    intro p hp; obtain ⟨ℓ, τ_in, R, rfl, hc⟩ := ih₁ p hp
    exact ⟨ℓ, τ_in, R, rfl, by simp [Val.countBorrowMut]; omega⟩
  | sharedNested _ hunf _ _ hinner _ =>
    intro p hp
    have hnil := (projInputDag_hasMutBorrows_false_pipe_nest_nil hinner
      (Ty.canUnfoldShared_hasMutBorrows_false hunf)).1
    rw [hnil] at hp; cases hp
  | @mutNested _ ℓ₀ _ ρ' τ_in _ _ _ _ _ _ _ _ =>
    intro p hp
    by_cases hc : (r != ρ' && τ_in.containsRegion r) = Bool.true
    · simp only [hc, ↓reduceIte, List.mem_singleton] at hp; subst hp
      exact ⟨ℓ₀, τ_in, [r], rfl, by simp [Val.countBorrowMut]⟩
    · have hcf : (r != ρ' && τ_in.containsRegion r) = Bool.false := Bool.eq_false_iff.mpr hc
      simp [hcf] at hp

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputDag_dir_countBorrowMut_pos {Ω : State} {r : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω r allowAny v τ dir nest projs pipe) :
    ∀ p ∈ dir.flatMap activeBorrowMutTys, 1 ≤ v.countBorrowMut p.1 := by
  induction h with
  | ignore _ | shared _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ =>
    intro _ hp; cases hp
  | @sharedOpaque _ _ ρ_b _ _ _ _ _ _ _ =>
    intro p hp
    by_cases hrr : (r == ρ_b) = Bool.true
    · simp only [hrr, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        activeBorrowMutTys] at hp
      cases hp
    · simp [Bool.eq_false_iff.mpr hrr] at hp
  | @«mut» allowAny_c _ _ _ _ =>
    intro p hp
    by_cases haa : allowAny_c = Bool.true
    · simp [haa] at hp
    · simp [Bool.eq_false_iff.mpr haa, activeBorrowMutTys] at hp; subst hp; simp [Val.countBorrowMut]
  | pair _ _ ih₀ ih₁ =>
    intro p hp; rw [List.flatMap_append] at hp; rcases List.mem_append.mp hp with hp₀ | hp₁
    · have := ih₀ p hp₀; simp [Val.countBorrowMut]; omega
    · have := ih₁ p hp₁; simp [Val.countBorrowMut]; omega
  | sumLeft _ _ _ ih₀ =>
    intro p hp; have := ih₀ p hp; simp [Val.countBorrowMut]; omega
  | sumRight _ _ _ ih₁ =>
    intro p hp; have := ih₁ p hp; simp [Val.countBorrowMut]; omega
  | @sharedNested _ _ _ _ _ _ _ _ _ _ _ hunf _ _ hinner _ =>
    intro p hp; rw [List.flatMap_append] at hp; rcases List.mem_append.mp hp with hp_s | hp_t
    · split at hp_s
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, activeBorrowMutTys] at hp_s
        cases hp_s
      · cases hp_s
    · have hnil := (projInputDag_hasMutBorrows_false_pipe_nest_nil hinner
        (Ty.canUnfoldShared_hasMutBorrows_false hunf)).2
      rw [List.flatMap_append, List.append_eq_nil_iff] at hnil
      rw [hnil.1] at hp_t; cases hp_t
  | @mutNested allowAny_c _ _ ρ' _ _ _ _ _ _ _ _ _ _ =>
    intro p hp
    by_cases hc : (r == ρ' && !allowAny_c) = Bool.true
    · simp only [hc, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        activeBorrowMutTys, List.mem_singleton] at hp
      subst hp; simp [Val.countBorrowMut]
    · simp [Bool.eq_false_iff.mpr hc] at hp

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputDag_nest_countBorrowMut_pos {Ω : State} {r : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω r allowAny v τ dir nest projs pipe) :
    ∀ p ∈ nest.flatMap activeBorrowMutTys, 1 ≤ v.countBorrowMut p.1 := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ =>
    intro _ hp; cases hp
  | @«mut» allowAny_c _ _ _ _ =>
    intro p hp
    cases ha : allowAny_c with
    | false => simp [ha] at hp
    | true =>
      simp only [ha, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        activeBorrowMutTys, List.mem_singleton] at hp
      subst hp; simp [Val.countBorrowMut]
  | pair _ _ ih₀ ih₁ =>
    intro p hp; rw [List.flatMap_append] at hp; rcases List.mem_append.mp hp with hp₀ | hp₁
    · have := ih₀ p hp₀; simp [Val.countBorrowMut]; omega
    · have := ih₁ p hp₁; simp [Val.countBorrowMut]; omega
  | sumLeft _ _ _ ih₀ =>
    intro p hp; have := ih₀ p hp; simp [Val.countBorrowMut]; omega
  | sumRight _ _ _ ih₁ =>
    intro p hp; have := ih₁ p hp; simp [Val.countBorrowMut]; omega
  | sharedNested _ hunf _ _ hinner _ =>
    intro p hp
    have hnil := (projInputDag_hasMutBorrows_false_pipe_nest_nil hinner
      (Ty.canUnfoldShared_hasMutBorrows_false hunf)).2
    rw [List.flatMap_append, List.append_eq_nil_iff] at hnil
    rw [hnil.2] at hp; cases hp
  | @mutNested allowAny_c _ _ ρ' _ _ _ _ _ _ _ _ hinner ih =>
    intro p hp
    by_cases hrr : (r == ρ') = Bool.true
    · simp only [hrr, ↓reduceIte] at hp
      cases ha : allowAny_c with
      | false => simp [ha] at hp
      | true =>
        simp only [ha, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          activeBorrowMutTys, List.mem_singleton] at hp
        subst hp; simp [Val.countBorrowMut]
    · have hrf : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr hrr
      simp only [hrf, Bool.false_eq_true, ↓reduceIte, List.flatMap_append] at hp
      rcases List.mem_append.mp hp with hp_dir | hp_nest
      · have ih' := projInputDag_dir_countBorrowMut_pos hinner p hp_dir
        simp [Val.countBorrowMut]; omega
      · have ih' := ih p hp_nest
        simp [Val.countBorrowMut]; omega

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputDag_pipe_nest_disjoint_val {Ω : State} {r₁ r₂ : RegionVar} {ℓ : Loan}
    {v : Val} {τ : Ty} {aa₁ aa₂ : Bool}
    {dir₁ nest₁ : List Val} {projs₁ pipe₁ : List AbsProj}
    {dir₂ nest₂ : List Val} {projs₂ pipe₂ : List AbsProj}
    (hv : v.countBorrowMut ℓ ≤ 1) (ha₁ : aa₁ = Bool.false) (ha₂ : aa₂ = Bool.false)
    (h1 : ProjInputDag Ω r₁ aa₁ v τ dir₁ nest₁ projs₁ pipe₁)
    (h2 : ProjInputDag Ω r₂ aa₂ v τ dir₂ nest₂ projs₂ pipe₂)
    (hp : ∃ p ∈ pipe₁, ∃ τ_p R, p = .pendingProjLoans ℓ τ_p R) :
    ¬ ∃ q ∈ nest₂.flatMap activeBorrowMutTys, q.1 = ℓ := by
  induction h1 generalizing aa₂ dir₂ nest₂ projs₂ pipe₂ with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ =>
    obtain ⟨_, hp, _⟩ := hp; cases hp
  | sharedNested _ hunf _ _ hinner _ =>
    obtain ⟨p, hp, _⟩ := hp
    have hnil := (projInputDag_hasMutBorrows_false_pipe_nest_nil hinner
      (Ty.canUnfoldShared_hasMutBorrows_false hunf)).1
    rw [hnil] at hp; cases hp
  | @pair _ v₀ v₁ τ₀ τ₁ d1a d1b n1a n1b pj1a pj1b pp1a pp1b h1a h1b ih₀ ih₁ =>
    rintro ⟨q, hq, hqeq⟩
    obtain ⟨p, hp, τ_p, R, hpeq⟩ := hp
    simp only [Val.countBorrowMut] at hv
    cases h2 with
    | ignore _ => cases hq
    | @pair _ _ _ _ _ d2a d2b n2a n2b pj2a pj2b pp2a pp2b h2a h2b =>
      rw [List.flatMap_append] at hq
      rcases List.mem_append.mp hp with hp₀ | hp₁ <;> rcases List.mem_append.mp hq with hq₀ | hq₁
      · exact ih₀ (by omega) ha₁ ha₂ h2a ⟨p, hp₀, τ_p, R, hpeq⟩ ⟨q, hq₀, hqeq⟩
      · obtain ⟨ℓ', _, _, heq, hc0⟩ := projInputDag_pipe_countBorrowMut_pos h1a p hp₀
        rw [hpeq] at heq; cases heq
        have hc1 := projInputDag_nest_countBorrowMut_pos h2b q hq₁
        rw [hqeq] at hc1; omega
      · obtain ⟨ℓ', _, _, heq, hc1⟩ := projInputDag_pipe_countBorrowMut_pos h1b p hp₁
        rw [hpeq] at heq; cases heq
        have hc0 := projInputDag_nest_countBorrowMut_pos h2a q hq₀
        rw [hqeq] at hc0; omega
      · exact ih₁ (by omega) ha₁ ha₂ h2b ⟨p, hp₁, τ_p, R, hpeq⟩ ⟨q, hq₁, hqeq⟩
  | sumLeft _ _ _ ih₀ =>
    rintro ⟨q, hq, hqeq⟩
    cases h2 with
    | ignore _ => cases hq
    | sumLeft h2a _ _ => exact ih₀ hv ha₁ ha₂ h2a hp ⟨q, hq, hqeq⟩
  | sumRight _ _ _ ih₁ =>
    rintro ⟨q, hq, hqeq⟩
    cases h2 with
    | ignore _ => cases hq
    | sumRight h2b _ _ => exact ih₁ hv ha₁ ha₂ h2b hp ⟨q, hq, hqeq⟩
  | @mutNested _ ℓ₀ v_in ρ' τ_in _ _ _ _ _ _ _ hinner₁ _ =>
    rintro ⟨q, hq, hqeq⟩
    obtain ⟨p, hp, τ_p, R, hpeq⟩ := hp
    by_cases hc : (r₁ != ρ' && τ_in.containsRegion r₁) = Bool.true
    · simp only [hc, ↓reduceIte, List.mem_singleton] at hp
      rw [hp] at hpeq; cases hpeq
      simp only [Val.countBorrowMut, beq_self_eq_true, ↓reduceIte] at hv
      have hv_in : v_in.countBorrowMut ℓ = 0 := by omega
      cases h2 with
      | ignore _ => cases hq
      | «mut» _ => simp [ha₂] at hq
      | mutNested _ _ _ hinner₂ =>
        by_cases hrr : (r₂ == ρ') = Bool.true
        · simp [hrr, ha₂] at hq
        · have hrf : (r₂ == ρ') = Bool.false := Bool.eq_false_iff.mpr hrr
          simp only [hrf, Bool.false_eq_true, ↓reduceIte, List.flatMap_append] at hq
          rcases List.mem_append.mp hq with hq_d | hq_n
          · have hcpos := projInputDag_dir_countBorrowMut_pos hinner₂ q hq_d
            rw [hqeq] at hcpos; omega
          · have hcpos := projInputDag_nest_countBorrowMut_pos hinner₂ q hq_n
            rw [hqeq] at hcpos; omega
    · simp [Bool.eq_false_iff.mpr hc] at hp

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputsDag_pipe_countBorrowMut_pos {Ω : State} {r : RegionVar}
    {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsDag Ω r vs τs dir nest projs pipe) :
    ∀ p ∈ pipe, ∃ ℓ τ_in R, p = .pendingProjLoans ℓ τ_in R ∧ 1 ≤ (vs.map (Val.countBorrowMut ℓ)).sum := by
  induction h with
  | nil => intro _ hp; cases hp
  | cons h₀ _ ih =>
    intro p hp; rcases List.mem_append.mp hp with hp₀ | hptl
    · obtain ⟨ℓ, τ_in, R, rfl, hc⟩ := projInputDag_pipe_countBorrowMut_pos h₀ p hp₀
      exact ⟨ℓ, τ_in, R, rfl, by simp only [List.map_cons, List.sum_cons]; omega⟩
    · obtain ⟨ℓ, τ_in, R, rfl, hc⟩ := ih p hptl
      exact ⟨ℓ, τ_in, R, rfl, by simp only [List.map_cons, List.sum_cons]; omega⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputsDag_nest_countBorrowMut_pos {Ω : State} {r : RegionVar}
    {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsDag Ω r vs τs dir nest projs pipe) :
    ∀ p ∈ nest.flatMap activeBorrowMutTys, 1 ≤ (vs.map (Val.countBorrowMut p.1)).sum := by
  induction h with
  | nil => intro _ hp; cases hp
  | cons h₀ _ ih =>
    intro p hp; rw [List.flatMap_append] at hp; rcases List.mem_append.mp hp with hp₀ | hptl
    · have := projInputDag_nest_countBorrowMut_pos h₀ p hp₀; simp only [List.map_cons, List.sum_cons]; omega
    · have := ih p hptl; simp only [List.map_cons, List.sum_cons]; omega

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputsDag_pipe_nest_disjoint
    {Ω : State} {r₁ r₂ : RegionVar} {vs : List Val} {τs : List Ty}
    {dir₁ nest₁ : List Val} {projs₁ pipe₁ : List AbsProj}
    {dir₂ nest₂ : List Val} {projs₂ pipe₂ : List AbsProj}
    (h1 : ProjInputsDag Ω r₁ vs τs dir₁ nest₁ projs₁ pipe₁)
    (h2 : ProjInputsDag Ω r₂ vs τs dir₂ nest₂ projs₂ pipe₂)
    (hnd : ∀ ℓ, (vs.map (Val.countBorrowMut ℓ)).sum ≤ 1) :
    ∀ ℓ, (∃ p ∈ pipe₁, ∃ τ_p R, p = .pendingProjLoans ℓ τ_p R) →
      ¬ ∃ p ∈ nest₂.flatMap activeBorrowMutTys, p.1 = ℓ := by
  induction h1 generalizing dir₂ nest₂ projs₂ pipe₂ with
  | nil => intro ℓ ⟨_, hp, _⟩; cases hp
  | @cons v vs τ τs d1a d1b n1a n1b pj1a pj1b pp1a pp1b h1₀ _ ih =>
    intro ℓ ⟨p, hp, τ_p, R, hpeq⟩ ⟨q, hq, hqeq⟩
    cases h2 with
    | @cons _ _ _ _ d2a d2b n2a n2b pj2a pj2b pp2a pp2b h2₀ h2tl =>
      have hsum := hnd ℓ
      simp only [List.map_cons, List.sum_cons] at hsum
      rw [List.flatMap_append] at hq
      rcases List.mem_append.mp hp with hp₀ | hptl <;> rcases List.mem_append.mp hq with hq₀ | hqtl
      · exact projInputDag_pipe_nest_disjoint_val (by omega) rfl rfl h1₀ h2₀ ⟨p, hp₀, τ_p, R, hpeq⟩ ⟨q, hq₀, hqeq⟩
      · obtain ⟨ℓ', _, _, heq, hc0⟩ := projInputDag_pipe_countBorrowMut_pos h1₀ p hp₀
        rw [hpeq] at heq; cases heq
        have hctl := projInputsDag_nest_countBorrowMut_pos h2tl q hqtl
        rw [hqeq] at hctl; omega
      · obtain ⟨ℓ', _, _, heq, hctl⟩ := projInputsDag_pipe_countBorrowMut_pos ‹_› p hptl
        rw [hpeq] at heq; cases heq
        have hc0 := projInputDag_nest_countBorrowMut_pos h2₀ q hq₀
        rw [hqeq] at hc0; omega
      · exact ih h2tl (fun ℓ' => by have := hnd ℓ'; simp only [List.map_cons, List.sum_cons] at this; omega)
          ℓ ⟨p, hptl, τ_p, R, hpeq⟩ ⟨q, hqtl, hqeq⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputDag_eq_nil_of_containsRegion_false {Ω : State} {r : RegionVar}
    {aa : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hno : τ.containsRegion r = Bool.false)
    (h : ProjInputDag Ω r aa v τ dir nest projs pipe) :
    dir = [] ∧ nest = [] ∧ projs = [] ∧ pipe = [] := by
  induction h with
  | ignore _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    have r₀ := ih₀ hno.1; have r₁ := ih₁ hno.2
    exact ⟨by simp [r₀.1, r₁.1], by simp [r₀.2.1, r₁.2.1], by simp [r₀.2.2.1, r₁.2.2.1], by simp [r₀.2.2.2, r₁.2.2.2]⟩
  | sumLeft _ _ _ ih₀ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno; exact ih₀ hno.1
  | sumRight _ _ _ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno; exact ih₁ hno.2
  | @shared _ _ => simp [Ty.containsRegion] at hno
  | @sharedOpaque _ _ ρ_b _ _ hmem _ _ _ _ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hno
    rcases hmem with rfl | hc
    · exact absurd rfl hno.1
    · rw [hc] at hno; cases hno.2
  | @sharedNested _ _ ρ_b _ _ _ _ _ _ _ _ _ _ _ _ ih₀ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hno
    have r0 := ih₀ hno.2
    have hne : (r == ρ_b) = Bool.false := beq_false_of_ne hno.1
    simp [hne, r0.1, r0.2.1, r0.2.2.1, r0.2.2.2]
  | «mut» _ => simp [Ty.containsRegion] at hno
  | @mutNested _ _ _ ρ' _ _ _ _ _ _ _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hno
    have r0 := ih hno.2
    have hne : (r == ρ') = Bool.false := beq_false_of_ne hno.1
    have hne' : (r != ρ') = Bool.true := bne_iff_ne.mpr hno.1
    simp [hne, hne', hno.2, r0.1, r0.2.1, r0.2.2.1]
  | @symProj _ _ _ _ hreg _ _ _ _ | @symProjInner _ _ _ hreg _ _ _ =>
    rw [hreg] at hno; cases hno

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputDag_nest_pipe_empty_of_collect_empty {Ω : State} {r : RegionVar}
    {aa : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (haa : aa = Bool.false) (hτ : τ.collectNestedOuterRegionsDag r = [])
    (h1 : ProjInputDag Ω r aa v τ dir nest projs pipe) :
    nest = [] ∧ pipe = [] := by
  induction h1 with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ =>
    exact ⟨rfl, rfl⟩
  | «mut» _ => simp [haa]
  | pair _ _ ih₀ ih₁ =>
    dsimp only [Ty.collectNestedOuterRegionsDag] at hτ
    rw [eraseDups_eq_nil_iff_dag, List.append_eq_nil_iff] at hτ
    have r₀ := ih₀ haa hτ.1; have r₁ := ih₁ haa hτ.2
    exact ⟨by simp [r₀.1, r₁.1], by simp [r₀.2, r₁.2]⟩
  | sumLeft _ _ _ ih₀ =>
    dsimp only [Ty.collectNestedOuterRegionsDag] at hτ
    rw [eraseDups_eq_nil_iff_dag, List.append_eq_nil_iff] at hτ
    exact ih₀ haa hτ.1
  | sumRight _ _ _ ih₁ =>
    dsimp only [Ty.collectNestedOuterRegionsDag] at hτ
    rw [eraseDups_eq_nil_iff_dag, List.append_eq_nil_iff] at hτ
    exact ih₁ haa hτ.2
  | sharedNested _ _ _ _ _ ih₀ => exact ih₀ rfl hτ
  | @mutNested _ _ _ ρ' τ_in _ _ _ _ hbor hshape _ hinner _ =>
    dsimp only [Ty.collectNestedOuterRegionsDag] at hτ
    split at hτ
    · rw [eraseDups_eq_nil_iff_dag] at hτ; cases hτ
    · rename_i hnf
      have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.false :=
        Bool.eq_false_iff.mpr hnf
      rw [hbor, hshape, Bool.and_true, Bool.and_true] at hcf
      by_cases hrr : r = ρ'
      · subst hrr; simp [haa]
      · have hne_sym : (ρ' != r) = Bool.true := bne_iff_ne.mpr (Ne.symm hrr)
        rw [hne_sym, Bool.true_and] at hcf
        have r0 := projInputDag_eq_nil_of_containsRegion_false hcf hinner
        have hne' : (r == ρ') = Bool.false := beq_false_of_ne hrr
        have hne'' : (r != ρ') = Bool.true := bne_iff_ne.mpr hrr
        simp [hne', hne'', hcf, r0.1, r0.2.1]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputsDag_nest_pipe_empty_of_not_inner
    {fd : FunDecl} {Ω : State} {r : RegionVar} {vs : List Val}
    {dir nest : List Val} {projs pipe : List AbsProj}
    (hr : r ∈ fd.regions) (hni : r ∉ fd.nestedInnerRegionsDag)
    (hpin : ProjInputsDag Ω r vs (fd.params.map Prod.snd) dir nest projs pipe) :
    nest = [] ∧ pipe = [] := by
  have hcoll := (collectNestedOuterRegionsDag_empty_of_not_inner hr hni).1
  have hgo : ∀ {ws : List Val} {τs : List Ty} {d n : List Val} {pj pp : List AbsProj},
      (∀ τ ∈ τs, τ.collectNestedOuterRegionsDag r = []) →
      ProjInputsDag Ω r ws τs d n pj pp → n = [] ∧ pp = [] := by
    intro ws τs d n pj pp hc hp
    induction hp with
    | nil => exact ⟨rfl, rfl⟩
    | cons h0 _ ih =>
      have h0np := projInputDag_nest_pipe_empty_of_collect_empty rfl (hc _ List.mem_cons_self) h0
      have iht := ih (fun τ' hτ' => hc τ' (List.mem_cons_of_mem _ hτ'))
      exact ⟨by simp [h0np.1, iht.1], by simp [h0np.2, iht.2]⟩
  exact hgo (fun τ hτ => let ⟨p, hp, hpeq⟩ := List.mem_map.mp hτ; hpeq ▸ hcoll p hp) hpin

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputDag_vals_clean {Ω : State} {r : RegionVar}
    {aa : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω r aa v τ dir nest projs pipe) :
    ∀ w ∈ dir ++ nest,
      (∀ ℓ, w.findSharedLoan? ℓ = none) ∧
      (∀ ℓ, w.containsLoanMut ℓ = Bool.false) ∧
      valAllSymBs w = [] ∧
      (∀ σ τ', valContainsSymWithTy w σ τ' = Bool.false) := by
  induction h with
  | ignore _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ => intro _ hw; cases hw
  | shared _ =>
    intro w hw; simp only [List.append_nil, List.mem_singleton] at hw; subst hw
    exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
  | sharedOpaque _ _ _ _ _ =>
    intro w hw; split at hw
    · simp only [List.append_nil, List.mem_singleton] at hw; subst hw
      exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
    · cases hw
  | «mut» _ =>
    intro w hw; split at hw <;> simp at hw <;> subst hw <;>
      exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
  | pair _ _ ih₀ ih₁ =>
    intro w hw; rw [List.mem_append] at hw
    rcases hw with hw | hw
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ih₀ w (List.mem_append_left _ hw₀)
      · exact ih₁ w (List.mem_append_left _ hw₁)
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ih₀ w (List.mem_append_right _ hw₀)
      · exact ih₁ w (List.mem_append_right _ hw₁)
  | sumLeft _ _ _ ih₀ => exact ih₀
  | sumRight _ _ _ ih₁ => exact ih₁
  | sharedNested _ _ _ _ _ ih₀ =>
    intro w hw; rcases List.mem_append.mp hw with hw_d | hw_n
    · rw [List.mem_append] at hw_d; rcases hw_d with hw_hd | hw_tl
      · split at hw_hd
        · simp only [List.mem_singleton] at hw_hd; subst hw_hd
          exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
        · cases hw_hd
      · exact ih₀ w (List.mem_append_left _ hw_tl)
    · exact ih₀ w (List.mem_append_right _ hw_n)
  | mutNested _ _ _ _ ih =>
    intro w hw; rcases List.mem_append.mp hw with hw_d | hw_n
    · split at hw_d
      · simp only [List.mem_singleton] at hw_d; subst hw_d
        exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
      · cases hw_d
    · split at hw_n
      · split at hw_n
        · simp only [List.mem_singleton] at hw_n; subst hw_n
          exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
        · cases hw_n
      · exact ih w hw_n

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputsDag_vals_clean {Ω : State} {r : RegionVar}
    {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsDag Ω r vs τs dir nest projs pipe) :
    ∀ w ∈ dir ++ nest,
      (∀ ℓ, w.findSharedLoan? ℓ = none) ∧
      (∀ ℓ, w.containsLoanMut ℓ = Bool.false) ∧
      valAllSymBs w = [] ∧
      (∀ σ τ', valContainsSymWithTy w σ τ' = Bool.false) := by
  induction h with
  | nil => intro _ hw; cases hw
  | cons h₀ _ ih =>
    intro w hw; rw [List.mem_append] at hw; rcases hw with hw_d | hw_n
    · rcases List.mem_append.mp hw_d with hw₀ | hwtl
      · exact projInputDag_vals_clean h₀ w (List.mem_append_left _ hw₀)
      · exact ih w (List.mem_append_left _ hwtl)
    · rcases List.mem_append.mp hw_n with hw₀ | hwtl
      · exact projInputDag_vals_clean h₀ w (List.mem_append_right _ hw₀)
      · exact ih w (List.mem_append_right _ hwtl)

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem llbcMutProjSlotsAt_eq_nil_of_hasBorrows_false_dag {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val},
      τ.hasBorrows = Bool.false → llbcMutProjSlotsAt r τ v_llbc = []
  | .bool, v_llbc, _ | .int, v_llbc, _ | .unit, v_llbc, _
  | .rawPtr _, v_llbc, _ | .unsafeCell _, v_llbc, _ => by cases v_llbc <;> rfl
  | .ref _ _, _, h | .refMut _ _, _, h => by simp [Ty.hasBorrows] at h
  | .pair τ₀ τ₁, v_llbc, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    cases v_llbc with
    | pair v₀ v₁ =>
      simp [llbcMutProjSlotsAt,
        llbcMutProjSlotsAt_eq_nil_of_hasBorrows_false_dag h.1,
        llbcMutProjSlotsAt_eq_nil_of_hasBorrows_false_dag h.2]
    | _ => rfl
  | .sum τ₀ τ₁, v_llbc, h => by
    have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] h
    cases v_llbc <;> simp [llbcMutProjSlotsAt, hg]
  | .adt s, v_llbc, h => by
    have hg := giveBackDataTy?_eq_none_of_hasBorrows_false [r] h
    cases v_llbc <;> simp [llbcMutProjSlotsAt, hg]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem forall₂_getElem_dag {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), R xs[i] ys[i]
  | _ :: _, _ :: _, .cons h0 _, 0, _, _ => h0
  | _ :: _, _ :: _, .cons _ htl, i + 1, hx, hy =>
    forall₂_getElem_dag htl i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProjDag_false {r : RegionVar}
    {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBCDag τ v_llbc hv) (hmay : τ.mayEmitDirectMutProjDag r = Bool.false) :
    llbcMutProjSlotsAt r τ v_llbc = [] := by
  induction htm with
  | plain hnb _ => exact llbcMutProjSlotsAt_eq_nil_of_hasBorrows_false_dag hnb
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.mayEmitDirectMutProjDag, Bool.or_eq_false_iff] at hmay
    simp [llbcMutProjSlotsAt, ih₀ hmay.1, ih₁ hmay.2]
  | «mut» _ _ | mutProj _ _ _ | shr _ | shrProj _ _ _ => rfl
  | @left τ₀ τ₁ _ _ _ _ _ _ =>
    dsimp only [Ty.mayEmitDirectMutProjDag, giveBackDataTyDag?] at hmay
    cases hg : giveBackDataTy? [r] (.sum τ₀ τ₁) with
    | none => simp [llbcMutProjSlotsAt, hg]
    | some _ => rw [hg] at hmay; cases hmay
  | @right τ₀ τ₁ _ _ _ _ _ _ =>
    dsimp only [Ty.mayEmitDirectMutProjDag, giveBackDataTyDag?] at hmay
    cases hg : giveBackDataTy? [r] (.sum τ₀ τ₁) with
    | none => simp [llbcMutProjSlotsAt, hg]
    | some _ => rw [hg] at hmay; cases hmay
  | @adt s _ _ _ =>
    have hbor : s.hasBorrows = Bool.true := by assumption
    dsimp only [Ty.mayEmitDirectMutProjDag, giveBackDataTyDag?] at hmay
    rw [hbor, Bool.true_and] at hmay
    cases hg : giveBackDataTy? [r] (.adt s) with
    | none => simp [llbcMutProjSlotsAt, hg]
    | some _ => rw [hg] at hmay; cases hmay

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem instSigDag_hasNoMix {r : RegionVar}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {As : List RegionAbs} {v_out : Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    (hinst : InstSigDag Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As v_out)
    (htm_args : List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) (fd.params.map Prod.snd)
      (arg_llbcs.zip arg_hvs))
    (_hr : r ∈ fd.regions) (hni : r ∈ fd.nestedInnerRegionsDag) :
    ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] ∨
    ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) = [] := by
  cases hinst with
  | mk hdag _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwsDag _ _ _ _ =>
    have hws := wellShapedDagSig_unfold_ne hdag hwsDag
    have hfa_len := htm_args.length_eq
    simp only [List.length_map, List.length_zip] at hfa_len
    rcases (hws.2.2.2.2.2.1 r hni).2.2.2.1 with hnest_nil | hmay_f
    · right
      rw [List.isEmpty_iff, List.flatMap_eq_nil_iff] at hnest_nil
      rw [List.flatMap_eq_nil_iff]
      intro q hq
      obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hq
      simp only [List.length_zip] at hlt
      have htm_raw := forall₂_getElem_dag htm_args idx (by simp; omega) (by simp [List.length_zip]; omega)
      simp only [List.getElem_map, List.getElem_zip] at htm_raw
      have hm := hnest_nil (fd.params[idx]'(by omega)).2 (List.mem_map_of_mem (List.getElem_mem (by omega)))
      have hslot := htm_raw.llbcDagParamMutSlotsAt_map_giveBackDataTy (r := r)
      rw [hm] at hslot
      simpa [List.getElem_zip] using List.map_eq_nil_iff.mp hslot
    · left
      rw [List.flatMap_eq_nil_iff]
      intro q hq
      obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hq
      simp only [List.length_zip] at hlt
      have htm_raw := forall₂_getElem_dag htm_args idx (by simp; omega) (by simp [List.length_zip]; omega)
      simp only [List.getElem_map, List.getElem_zip] at htm_raw
      have hm_i : (fd.params[idx]'(by omega)).2.mayEmitDirectMutProjDag r = Bool.false :=
        hmay_f _ (List.mem_map_of_mem (List.getElem_mem (by omega)))
      simpa [List.getElem_zip] using
        llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProjDag_false htm_raw hm_i

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem expandShrLoansAux_freshSym_dag {Ω : State} {As : List RegionAbs}
    (hfsl_inv : ∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∀ σ, w.containsSym σ = Bool.true → Ω.FreshSym σ) :
    ∀ (fuel : Nat) (v : Val) (σ : SymId),
      (∀ σ', v.containsSym σ' = Bool.true → Ω.FreshSym σ') →
      (v.expandShrLoansAux As fuel).containsSym σ = Bool.true → Ω.FreshSym σ
  | 0, _, σ, hv, hc => by rw [Val.expandShrLoansAux_zero] at hc; exact hv σ hc
  | fuel + 1, v, σ, hv, hc => by
    induction v with
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowRes _ _ | ignored _ =>
      simp [Val.expandShrLoansAux, Val.expandShrLoansStep, Val.containsSym] at hc
    | sym σ' _ =>
      rw [Val.expandShrLoansAux_sym] at hc
      simp only [Val.containsSym, beq_iff_eq] at hc; exact hv σ (hc ▸ by simp [Val.containsSym])
    | symB σ' _ =>
      rw [Val.expandShrLoansAux_symB] at hc
      simp only [Val.containsSym, beq_iff_eq] at hc; exact hv σ (hc ▸ by simp [Val.containsSym])
    | left v₀ _ ih =>
      rw [Val.expandShrLoansAux_left] at hc
      exact ih (fun σ' h => hv σ' (by simpa [Val.containsSym] using h)) hc
    | right v₀ _ ih =>
      rw [Val.expandShrLoansAux_right] at hc
      exact ih (fun σ' h => hv σ' (by simpa [Val.containsSym] using h)) hc
    | pair v₀ v₁ ih₀ ih₁ =>
      rw [Val.expandShrLoansAux_pair] at hc
      simp only [Val.containsSym, Bool.or_eq_true] at hc
      exact hc.elim
        (ih₀ (fun σ' h => hv σ' (by simp [Val.containsSym, h])))
        (ih₁ (fun σ' h => hv σ' (by simp [Val.containsSym, h])))
    | borrowMut _ v₀ ih =>
      rw [Val.expandShrLoansAux_borrowMut] at hc
      exact ih (fun σ' h => hv σ' (by simpa [Val.containsSym] using h)) hc
    | loanShr _ v₀ ih =>
      rw [Val.expandShrLoansAux_loanShr] at hc
      exact ih (fun σ' h => hv σ' (by simpa [Val.containsSym] using h)) hc
    | borrowShr ℓ τ_b =>
      cases hfs : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) with
      | none =>
        rw [Val.expandShrLoansAux_borrowShr_of_none hfs] at hc; simp [Val.containsSym] at hc
      | some w =>
        rw [Val.expandShrLoansAux_borrowShr_of_some hfs] at hc
        exact expandShrLoansAux_freshSym_dag hfsl_inv fuel w σ (hfsl_inv ℓ w hfs) hc

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputDag_projBorrows_eq_nil_of_hasMutBorrows_false {Ω : State} {r : RegionVar}
    {aa : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hm : τ.hasMutBorrows = Bool.false)
    (h : ProjInputDag Ω r aa v τ dir nest projs pipe) :
    projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    simp [List.filterMap_append, ih₀ hm.1, ih₁ hm.2]
  | sumLeft _ _ _ ih₀ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm; exact ih₀ hm.1
  | sumRight _ _ _ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm; exact ih₁ hm.2
  | sharedNested _ hunf _ _ _ ih₀ => exact ih₀ (Ty.canUnfoldShared_hasMutBorrows_false hunf)
  | mutNested _ _ _ _ => simp [Ty.hasMutBorrows] at hm
  | symProj _ _ _ _ _ | symProjInner _ _ _ _ =>
    simp [List.filterMap, AbsProj.projBorrowsSlotData?,
      giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false r hm]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputsDag_projBorrows_eq_nil_of_hasMutBorrows_false {Ω : State} {r : RegionVar}
    {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hm : ∀ τ ∈ τs, τ.hasMutBorrows = Bool.false)
    (h : ProjInputsDag Ω r vs τs dir nest projs pipe) :
    projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | nil => rfl
  | cons h₀ _ ih =>
    simp [List.filterMap_append,
      projInputDag_projBorrows_eq_nil_of_hasMutBorrows_false (hm _ (.head _)) h₀,
      ih (fun τ hτ => hm τ (.tail _ hτ))]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputDag_dir_hasNoBorrows_mut_eq_nil_of_hasMutBorrows_false {Ω : State} {r : RegionVar}
    {aa : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hm : τ.hasMutBorrows = Bool.false)
    (h : ProjInputDag Ω r aa v τ dir nest projs pipe) :
    (dir ++ nest).flatMap activeBorrowMutTys = [] := by
  induction h with
  | ignore _ | shared _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ => rfl
  | sharedOpaque _ _ _ _ _ => split <;> rfl
  | «mut» _ | mutNested _ _ _ _ => simp [Ty.hasMutBorrows] at hm
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    have r₀ := ih₀ hm.1; have r₁ := ih₁ hm.2
    simp only [List.flatMap_append, List.append_eq_nil_iff] at r₀ r₁ ⊢
    exact ⟨⟨r₀.1, r₁.1⟩, ⟨r₀.2, r₁.2⟩⟩
  | sumLeft _ _ _ ih₀ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm; exact ih₀ hm.1
  | sumRight _ _ _ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm; exact ih₁ hm.2
  | sharedNested _ hunf _ _ _ ih₀ =>
    have r0 := ih₀ (Ty.canUnfoldShared_hasMutBorrows_false hunf)
    rw [List.flatMap_append, List.append_eq_nil_iff] at r0
    rw [List.flatMap_append, List.append_eq_nil_iff, List.flatMap_append, List.append_eq_nil_iff]
    refine ⟨⟨?_, r0.1⟩, r0.2⟩
    split <;> rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem giveBackDataTy?_singleton_eq_none_of_hasNonStaticMutBorrows_false {r : RegionVar}
    (hr_ns : r ≠ staticRegion) :
    ∀ {τ : Ty}, τ.staticShapeOk = Bool.true → τ.hasNonStaticMutBorrows = Bool.false →
      giveBackDataTy? [r] τ = none
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .unsafeCell _, _, _ | .ref _ _, _, _ => rfl
  | .adt s, hsh, hnm =>
    giveBackDataTy?_singleton_eq_none_of_hasMutBorrows_false r
      ((Ty.hasNonStaticMutBorrows_eq_hasMutBorrows_of_not_containsStatic (τ := .adt s) hsh).symm.trans hnm)
  | .pair _ _, hsh, hnm => by
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnm
    simp [giveBackDataTy?, combinePairBackTy,
      giveBackDataTy?_singleton_eq_none_of_hasNonStaticMutBorrows_false hr_ns hsh.1 hnm.1,
      giveBackDataTy?_singleton_eq_none_of_hasNonStaticMutBorrows_false hr_ns hsh.2 hnm.2]
  | .sum _ _, hsh, hnm => by
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnm
    simp [giveBackDataTy?,
      giveBackDataTy?_singleton_eq_none_of_hasNonStaticMutBorrows_false hr_ns hsh.1.2 hnm.1,
      giveBackDataTy?_singleton_eq_none_of_hasNonStaticMutBorrows_false hr_ns hsh.2 hnm.2]
  | .refMut ρ' τ₀, hsh, hnm => by
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnm
    have heq : (ρ' == staticRegion) = Bool.true := by
      cases hne : (ρ' != staticRegion)
      · simpa [bne] using hne
      · rw [hne] at hnm; cases hnm.1
    dsimp only [Ty.staticShapeOk] at hsh
    simp only [heq, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hsh
    have hnc : ([r].contains ρ') = Bool.false :=
      Bool.eq_false_iff.mpr fun hm =>
        hr_ns ((List.mem_singleton.mp (List.contains_iff_mem.mp hm)).symm.trans (beq_iff_eq.mp heq))
    dsimp only [giveBackDataTy?]
    rw [hnc]
    simp [giveBackDataTy?_eq_none_of_hasBorrows_false [r] hsh.1]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputDag_projBorrows_eq_nil_of_hasNonStaticMutBorrows_false {Ω : State} {r : RegionVar}
    (hr_ns : r ≠ staticRegion)
    {aa : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hsh : τ.staticShapeOk = Bool.true)
    (hm : τ.hasNonStaticMutBorrows = Bool.false)
    (h : ProjInputDag Ω r aa v τ dir nest projs pipe) :
    projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hm
    simp [List.filterMap_append, ih₀ hsh.1 hm.1, ih₁ hsh.2 hm.2]
  | sumLeft _ _ _ ih₀ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hm
    exact ih₀ hsh.1.2 hm.1
  | sumRight _ _ _ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hm
    exact ih₁ hsh.2 hm.2
  | sharedNested _ hunf _ _ h_in =>
    exact projInputDag_projBorrows_eq_nil_of_hasMutBorrows_false
      (Ty.canUnfoldShared_hasMutBorrows_false hunf) h_in
  | @mutNested _ _ _ ρ' _ _ _ _ _ hbor _ _ _ =>
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hm
    have heq : (ρ' == staticRegion) = Bool.true := by
      cases hne : (ρ' != staticRegion)
      · simpa [bne] using hne
      · rw [hne] at hm; cases hm.1
    dsimp only [Ty.staticShapeOk] at hsh
    simp only [heq, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', hbor] at hsh
    exact False.elim (Bool.noConfusion hsh.1)
  | symProj _ _ _ _ _ | symProjInner _ _ _ _ =>
    simp [List.filterMap, AbsProj.projBorrowsSlotData?,
      giveBackDataTy?_singleton_eq_none_of_hasNonStaticMutBorrows_false hr_ns hsh hm]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputsDag_projBorrows_eq_nil_of_hasNonStaticMutBorrows_false {Ω : State} {r : RegionVar}
    (hr_ns : r ≠ staticRegion)
    {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hsh : ∀ τ ∈ τs, τ.staticShapeOk = Bool.true)
    (hm : ∀ τ ∈ τs, τ.hasNonStaticMutBorrows = Bool.false)
    (h : ProjInputsDag Ω r vs τs dir nest projs pipe) :
    projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | nil => rfl
  | cons h₀ _ ih =>
    simp [List.filterMap_append,
      projInputDag_projBorrows_eq_nil_of_hasNonStaticMutBorrows_false hr_ns
        (hsh _ (.head _)) (hm _ (.head _)) h₀,
      ih (fun τ hτ => hsh τ (.tail _ hτ)) (fun τ hτ => hm τ (.tail _ hτ))]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputDag_dir_hasNoBorrows_mut_eq_nil_of_hasNonStaticMutBorrows_false {Ω : State}
    {r : RegionVar} (hr_ns : r ≠ staticRegion)
    {aa : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hsh : τ.staticShapeOk = Bool.true)
    (hm : τ.hasNonStaticMutBorrows = Bool.false)
    (h : ProjInputDag Ω r aa v τ dir nest projs pipe) :
    (dir ++ nest).flatMap activeBorrowMutTys = [] := by
  induction h with
  | ignore _ | shared _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ => rfl
  | sharedOpaque _ _ _ _ _ => split <;> rfl
  | «mut» _ =>
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff, bne_iff_ne.mpr hr_ns] at hm
    cases hm.1
  | @mutNested _ _ _ ρ' _ _ _ _ _ hbor _ _ _ =>
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hm
    have heq : (ρ' == staticRegion) = Bool.true := by
      cases hne : (ρ' != staticRegion)
      · simpa [bne] using hne
      · rw [hne] at hm; cases hm.1
    dsimp only [Ty.staticShapeOk] at hsh
    simp only [heq, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', hbor] at hsh
    exact False.elim (Bool.noConfusion hsh.1)
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hm
    have r₀ := ih₀ hsh.1 hm.1; have r₁ := ih₁ hsh.2 hm.2
    simp only [List.flatMap_append, List.append_eq_nil_iff] at r₀ r₁ ⊢
    exact ⟨⟨r₀.1, r₁.1⟩, ⟨r₀.2, r₁.2⟩⟩
  | sumLeft _ _ _ ih₀ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hm
    exact ih₀ hsh.1.2 hm.1
  | sumRight _ _ _ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hm
    exact ih₁ hsh.2 hm.2
  | sharedNested _ hunf _ _ h_in =>
    have r0 := projInputDag_dir_hasNoBorrows_mut_eq_nil_of_hasMutBorrows_false
      (Ty.canUnfoldShared_hasMutBorrows_false hunf) h_in
    rw [List.flatMap_append, List.append_eq_nil_iff] at r0
    rw [List.flatMap_append, List.append_eq_nil_iff, List.flatMap_append, List.append_eq_nil_iff]
    refine ⟨⟨?_, r0.1⟩, r0.2⟩
    split <;> rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputsDag_bms_eq_nil_of_hasNonStaticMutBorrows_false {Ω : State} {r : RegionVar}
    (hr_ns : r ≠ staticRegion)
    {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hsh : ∀ τ ∈ τs, τ.staticShapeOk = Bool.true)
    (hm : ∀ τ ∈ τs, τ.hasNonStaticMutBorrows = Bool.false)
    (h : ProjInputsDag Ω r vs τs dir nest projs pipe) :
    dir.flatMap activeBorrowMutTys = [] ∧ nest.flatMap activeBorrowMutTys = [] := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons h₀ _ ih =>
    have r0 := projInputDag_dir_hasNoBorrows_mut_eq_nil_of_hasNonStaticMutBorrows_false hr_ns
      (hsh _ (.head _)) (hm _ (.head _)) h₀
    have rtl := ih (fun τ hτ => hsh τ (.tail _ hτ)) (fun τ hτ => hm τ (.tail _ hτ))
    rw [List.flatMap_append, List.append_eq_nil_iff] at r0
    exact ⟨by simp [r0.1, rtl.1], by simp [r0.2, rtl.2]⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputDag_projs_projBorrows {Ω : State} {r : RegionVar}
    {aa : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω r aa v τ dir nest projs pipe) :
    ∀ p ∈ projs, ∃ σ τ', p = .projBorrows σ τ' [r] := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ => intro _ hp; cases hp
  | pair _ _ ih₀ ih₁ =>
    intro p hp; rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ih₀ p hp₀
    · exact ih₁ p hp₁
  | sumLeft _ _ _ ih₀ => exact ih₀
  | sumRight _ _ _ ih₁ => exact ih₁
  | sharedNested _ _ _ _ _ ih₀ => exact ih₀
  | mutNested _ _ _ _ ih =>
    intro p hp; split at hp
    · cases hp
    · exact ih p hp
  | @symProj _ σ _ τ_p _ _ _ _ _ | @symProjInner σ _ τ_p _ _ _ _ =>
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨σ, τ_p, rfl⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projInputsDag_projs_projBorrows {Ω : State} {r : RegionVar}
    {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsDag Ω r vs τs dir nest projs pipe) :
    ∀ p ∈ projs, ∃ σ τ', p = .projBorrows σ τ' [r] := by
  induction h with
  | nil => intro _ hp; cases hp
  | cons h₀ _ ih =>
    intro p hp; rcases List.mem_append.mp hp with hp₀ | hptl
    · exact projInputDag_projs_projBorrows h₀ p hp₀
    · exact ih p hptl

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem tyMatchesLLBCDag_llbcBorrowsOutAtNested_map_eraseTyData {r : RegionVar}
    {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} (htm : TyMatchesLLBCDag τ v_llbc hv) :
    (llbcBorrowsOutAtNested r τ v_llbc).map (fun kp => eraseTyData kp.2) = τ.directMutDataTysAt r := by
  induction htm with
  | @plain τ₀ v₀ _ hnb _ =>
    have hnil : llbcBorrowsOutAtNested r τ₀ v₀ = [] := by
      clear ‹OwnPlainValTy _ _ _›
      induction τ₀ generalizing v₀ with
      | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | sum _ _ => cases v₀ <;> rfl
      | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at hnb
      | pair _ _ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        cases v₀ with
        | pair a b => simp [llbcBorrowsOutAtNested, ih₀ hnb.1, ih₁ hnb.2]
        | _ => rfl
    have hdir : τ₀.directMutDataTysAt r = [] := by
      clear hnil ‹OwnPlainValTy _ _ _›
      induction τ₀ with
      | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | sum _ _ => rfl
      | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at hnb
      | pair _ _ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp [Ty.directMutDataTysAt, ih₀ hnb.1, ih₁ hnb.2]
    rw [hnil, hdir, List.map_nil]
  | pair _ _ ih₀ ih₁ =>
    simp [llbcBorrowsOutAtNested, Ty.directMutDataTysAt, List.map_append, ih₀, ih₁]
  | @«mut» ρ₀ τ₀ _ _ _ _ _ | @mutProj ρ₀ τ₀ _ _ _ _ _ _ =>
    by_cases hr : ρ₀ == r <;> simp [llbcBorrowsOutAtNested, Ty.directMutDataTysAt, hr]
  | shr _ | shrProj _ _ _ | left _ _ | right _ _ | adt _ _ _ _ => rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem tyMatchesLLBCDag_llbcMutProjSlotsAt_map_giveBackDataTy {r : RegionVar}
    {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} (htm : TyMatchesLLBCDag τ v_llbc hv) :
    (llbcMutProjSlotsAt r τ v_llbc).map (fun q => giveBackDataTy [r] q.1) = τ.projMutDataTysAt r := by
  induction htm with
  | @plain τ₀ v₀ _ hnb _ =>
    rw [llbcMutProjSlotsAt_eq_nil_of_hasBorrows_false_dag hnb]
    have hpm : ∀ {τ' : Ty}, τ'.hasBorrows = Bool.false → τ'.projMutDataTysAt r = [] := fun {τ'} hnb' => by
      induction τ' with
      | bool | int | unit | rawPtr _ | unsafeCell _ => rfl
      | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at hnb'
      | pair _ _ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb'
        simp [Ty.projMutDataTysAt, ih₀ hnb'.1, ih₁ hnb'.2]
      | sum _ _ | adt _ =>
        simp [Ty.projMutDataTysAt, giveBackDataTy?_eq_none_of_hasBorrows_false [r] hnb']
    exact (hpm hnb).symm
  | pair _ _ ih₀ ih₁ =>
    simp [llbcMutProjSlotsAt, Ty.projMutDataTysAt, List.map_append, ih₀, ih₁]
  | «mut» _ _ | mutProj _ _ _ | shr _ | shrProj _ _ _ => rfl
  | @left τ₀ τ₁ _ _ _ _ _ _ =>
    dsimp only [llbcMutProjSlotsAt, Ty.projMutDataTysAt]
    cases hb : (Ty.sum τ₀ τ₁).hasBorrows <;> cases hg : giveBackDataTy? [r] (.sum τ₀ τ₁)
    · rfl
    · rw [giveBackDataTy?_eq_none_of_hasBorrows_false [r] hb] at hg; cases hg
    · rfl
    · simp [hg, giveBackDataTy]
  | @right τ₀ τ₁ _ _ _ _ _ _ =>
    dsimp only [llbcMutProjSlotsAt, Ty.projMutDataTysAt]
    cases hb : (Ty.sum τ₀ τ₁).hasBorrows <;> cases hg : giveBackDataTy? [r] (.sum τ₀ τ₁)
    · rfl
    · rw [giveBackDataTy?_eq_none_of_hasBorrows_false [r] hb] at hg; cases hg
    · rfl
    · simp [hg, giveBackDataTy]
  | @adt s _ _ _ =>
    have hbor : s.hasBorrows = Bool.true := by assumption
    dsimp only [llbcMutProjSlotsAt, Ty.projMutDataTysAt]
    rw [hbor, Bool.true_and]
    cases hg : giveBackDataTy? [r] (.adt s) <;> simp [hg, giveBackDataTy]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem dag_mainOutDataTysDagAt_eq_srcSlotTys {r : RegionVar}
    {fd : FunDecl} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {projMutOut : List (Ty × LLBC.Val)}
    (hlen_llbcs : fd.params.length = arg_llbcs.length)
    (hlen_hvs : arg_hvs.length = fd.params.length)
    (htm_args : List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) (fd.params.map Prod.snd)
      (arg_llbcs.zip arg_hvs))
    (_hr : r ∈ fd.regions)
    (hpm_eq : projMutOut =
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
      (if fd.nestedInnerRegionsDag.contains r then
        (fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2
       else [])) :
    fd.backOutDataTysAt r ++
      (if fd.nestedInnerRegionsDag.contains r then
        (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)
       else []) =
    (llbcBorrowsOutListAtNested r fd.params arg_llbcs).map (fun kp => eraseTyData kp.2) ++
      projMutOut.map (fun q => giveBackDataTy [r] q.1) := by
  have hbor_eq :
      (llbcBorrowsOutListAtNested r fd.params arg_llbcs).map (fun kp => eraseTyData kp.2) =
      (fd.params.map Prod.snd).flatMap (fun τ => τ.directMutDataTysAt r) := by
    have hgo : ∀ (ps : List (Var × Ty)) (vs : List LLBC.Val) (hvs : List DataVal),
        ps.length = vs.length → hvs.length = ps.length →
        List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) (ps.map Prod.snd) (vs.zip hvs) →
        (llbcBorrowsOutListAtNested r ps vs).map (fun kp => eraseTyData kp.2) =
          (ps.map Prod.snd).flatMap (fun τ => τ.directMutDataTysAt r) := by
      intro ps; induction ps with
      | nil => intro vs hvs h1 h2 _; cases vs <;> cases hvs <;> simp_all [llbcBorrowsOutListAtNested]
      | cons p ps ih =>
        intro vs hvs h1 h2 hfa
        rcases vs with _ | ⟨v, vs⟩ <;> rcases hvs with _ | ⟨hv, hvs⟩ <;> try simp at h1 h2
        cases hfa with
        | cons h0 htl =>
          simp only [llbcBorrowsOutListAtNested, List.map_append, List.map_cons, List.flatMap_cons]
          rw [tyMatchesLLBCDag_llbcBorrowsOutAtNested_map_eraseTyData h0, ih vs hvs (by omega) (by omega) htl]
    exact hgo fd.params arg_llbcs arg_hvs hlen_llbcs hlen_hvs htm_args
  have hpm_dir_eq :
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).map
        (fun q => giveBackDataTy [r] q.1) =
      (fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r) := by
    have hgo : ∀ (ps : List (Var × Ty)) (vs : List LLBC.Val) (hvs : List DataVal),
        ps.length = vs.length → hvs.length = ps.length →
        List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) (ps.map Prod.snd) (vs.zip hvs) →
        ((ps.zip vs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).map
          (fun q => giveBackDataTy [r] q.1) =
        (ps.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r) := by
      intro ps; induction ps with
      | nil => intro vs hvs h1 h2 _; cases vs <;> cases hvs <;> simp_all
      | cons p ps ih =>
        intro vs hvs h1 h2 hfa
        rcases vs with _ | ⟨v, vs⟩ <;> rcases hvs with _ | ⟨hv, hvs⟩ <;> try simp at h1 h2
        cases hfa with
        | cons h0 htl =>
          simp only [List.zip_cons_cons, List.flatMap_cons, List.map_append, List.map_cons]
          rw [tyMatchesLLBCDag_llbcMutProjSlotsAt_map_giveBackDataTy h0, ih vs hvs (by omega) (by omega) htl]
    exact hgo fd.params arg_llbcs arg_hvs hlen_llbcs hlen_hvs htm_args
  have hpm_nest_eq :
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2).map
        (fun q => giveBackDataTy [r] q.1) =
      (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r) := by
    have hgo : ∀ (ps : List (Var × Ty)) (vs : List LLBC.Val) (hvs : List DataVal),
        ps.length = vs.length → hvs.length = ps.length →
        List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) (ps.map Prod.snd) (vs.zip hvs) →
        ((ps.zip vs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2).map
          (fun q => giveBackDataTy [r] q.1) =
        (ps.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r) := by
      intro ps; induction ps with
      | nil => intro vs hvs h1 h2 _; cases vs <;> cases hvs <;> simp_all
      | cons p ps ih =>
        intro vs hvs h1 h2 hfa
        rcases vs with _ | ⟨v, vs⟩ <;> rcases hvs with _ | ⟨hv, hvs⟩ <;> try simp at h1 h2
        cases hfa with
        | cons h0 htl =>
          dsimp only at h0
          simp only [List.zip_cons_cons, List.flatMap_cons, List.map_append, List.map_cons]
          have hslot :
              (llbcDagParamMutSlotsAt r p.snd v).map (fun q => giveBackDataTy [r] q.fst) =
              Ty.nestedMutInnerDataTysAtDag r p.snd :=
            h0.llbcDagParamMutSlotsAt_map_giveBackDataTy (r := r)
          rw [hslot, ih vs hvs (by omega) (by omega) htl]
    exact hgo fd.params arg_llbcs arg_hvs hlen_llbcs hlen_hvs htm_args
  rw [hpm_eq, List.map_append, hbor_eq, ← List.append_assoc, FunDecl.backOutDataTysAt, hpm_dir_eq]
  split
  · simp [hpm_nest_eq, List.append_assoc]
  · simp [List.map_nil, List.append_nil]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem find?_zip_fst_eq_of_mem_dag :
    ∀ {xs : List AbsId} {ys : List RegionVar}, xs.Nodup → ys.Nodup → xs.length = ys.length →
      ∀ {y : RegionVar}, y ∈ ys →
        (xs.zip ys).find? (fun p => p.1 == (lookupDagAbsId? (xs.zip ys) y).getD 0) =
          some ((lookupDagAbsId? (xs.zip ys) y).getD 0, y) := by
  intro xs ys hndX hndY hlen y hy
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y₀ ys =>
      simp only [List.nodup_cons] at hndX hndY
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons]
      by_cases heq : y₀ = y
      · subst heq
        have hlk : lookupDagAbsId? ((x, y₀) :: xs.zip ys) y₀ = some x := by
          dsimp only [lookupDagAbsId?, List.findSome?]; simp
        rw [hlk, Option.getD_some, List.find?_cons]; simp
      · have hy' : y ∈ ys := by rcases List.mem_cons.mp hy with rfl | htl; exact absurd rfl heq; exact htl
        have hlk : lookupDagAbsId? ((x, y₀) :: xs.zip ys) y = lookupDagAbsId? (xs.zip ys) y := by
          dsimp only [lookupDagAbsId?, List.findSome?]
          simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
        have hmem_xs : (lookupDagAbsId? (xs.zip ys) y).getD 0 ∈ xs :=
          lookupDagAbsId?_getD_mem hlen hndY.2 hy'
        have hne_x : (x == (lookupDagAbsId? (xs.zip ys) y).getD 0) = false :=
          beq_false_of_ne (fun h => hndX.1 (h ▸ hmem_xs))
        rw [hlk, List.find?_cons, hne_x]
        exact ih hndX.2 hndY.2 hlen hy'

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem lookupDagAbsId?_some_of_mem_dag :
    ∀ {xs : List AbsId} {ys : List RegionVar}, xs.length = ys.length →
      ∀ {y : RegionVar}, y ∈ ys →
        ∃ id, lookupDagAbsId? (xs.zip ys) y = some id ∧ id = (lookupDagAbsId? (xs.zip ys) y).getD 0 := by
  intro xs ys hlen y hy
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hlen; cases hy
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y₀ ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons]
      by_cases heq : y₀ = y
      · subst heq
        have hlk : lookupDagAbsId? ((x, y₀) :: xs.zip ys) y₀ = some x := by
          dsimp only [lookupDagAbsId?, List.findSome?]; simp
        exact ⟨x, hlk, by simp [hlk]⟩
      · have hy' : y ∈ ys := by rcases List.mem_cons.mp hy with rfl | htl; exact absurd rfl heq; exact htl
        have hlk : lookupDagAbsId? ((x, y₀) :: xs.zip ys) y = lookupDagAbsId? (xs.zip ys) y := by
          dsimp only [lookupDagAbsId?, List.findSome?]
          simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨id, h1, h2⟩ := ih hlen hy'
        exact ⟨id, hlk ▸ h1, hlk ▸ h2⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem mem_of_mem_eraseDups_dag {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {a : α} {xs : List α}, a ∈ xs.eraseDups → a ∈ xs := by
  intro a xs ha
  have hmem : ∀ (l acc : List α), a ∈ List.eraseDupsBy.loop (· == ·) l acc → a ∈ l ∨ a ∈ acc := by
    intro l
    induction l with
    | nil => intro acc h; exact .inr (by simpa [List.eraseDupsBy.loop] using h)
    | cons x xs ih =>
      intro acc h
      dsimp only [List.eraseDupsBy.loop] at h
      split at h
      · rcases ih acc h with hm | hm
        · exact .inl (.tail _ hm)
        · exact .inr hm
      · rcases ih (x :: acc) h with hm | hm
        · exact .inl (.tail _ hm)
        · rcases List.mem_cons.mp hm with rfl | htl
          · exact .inl List.mem_cons_self
          · exact .inr htl
  rcases hmem xs [] ha with h | h
  · exact h
  · cases h

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem outlivesChildrenFor_mem_regions {regions nestedInner : List RegionVar}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {rl rs : RegionVar} (hrs : rs ∈ outlivesChildrenFor regions nestedInner outerOf outlives rl) :
    rs ∈ regions := by
  dsimp only [outlivesChildrenFor] at hrs
  have h1 := mem_of_mem_eraseDups_dag hrs
  obtain ⟨⟨rl', rs'⟩, _, hfm⟩ := List.mem_filterMap.mp h1
  dsimp only at hfm
  split at hfm
  · cases hfm; rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    exact hc.1.1.2
  · cases hfm

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem dag_mainPairs_find?_helpers
    {absIds pipeIds : List AbsId} {regions nestedInner : List RegionVar}
    (hndR : regions.Nodup) (_hsub : ∀ r ∈ nestedInner, r ∈ regions) (hndNI : nestedInner.Nodup)
    (hlenA : absIds.length = regions.length) (hlenP : pipeIds.length = nestedInner.length)
    (hnd_ids : (absIds ++ pipeIds).Nodup) :
    (∀ r ∈ regions,
      let aid_m := (lookupDagAbsId? (absIds.zip regions) r).getD 0
      (pipeIds.zip nestedInner).find? (fun p => p.1 == aid_m) = none ∧
      (absIds.zip regions).find? (fun p => p.1 == aid_m) = some (aid_m, r)) ∧
    (∀ r ∈ nestedInner,
      let aid_p := (lookupDagAbsId? (pipeIds.zip nestedInner) r).getD 0
      (pipeIds.zip nestedInner).find? (fun p => p.1 == aid_p) = some (aid_p, r) ∧
      (absIds.zip regions).find? (fun p => p.1 == aid_p) = none) := by
  have hndA := (List.nodup_append.mp hnd_ids).1
  have hndP := (List.nodup_append.mp hnd_ids).2.1
  have hdisj := (List.nodup_append.mp hnd_ids).2.2
  have hfind_none : ∀ {α β : Type _} [BEq α] [LawfulBEq α] {xs : List α} {ys : List β} {a : α},
      a ∉ xs → (xs.zip ys).find? (fun p => p.1 == a) = none := by
    intro α β _ _ xs ys a ha
    induction xs generalizing ys with
    | nil => rfl
    | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        have hne : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
        simp only [List.zip_cons_cons, List.find?_cons, beq_false_of_ne hne]
        exact ih fun hm => ha (List.mem_cons_of_mem _ hm)
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have hmem : (lookupDagAbsId? (absIds.zip regions) r).getD 0 ∈ absIds :=
      lookupDagAbsId?_getD_mem hlenA hndR hr
    have hnp : (lookupDagAbsId? (absIds.zip regions) r).getD 0 ∉ pipeIds := fun hm =>
      hdisj _ hmem _ hm rfl
    exact ⟨hfind_none hnp, find?_zip_fst_eq_of_mem_dag hndA hndR hlenA hr⟩
  · have hmem : (lookupDagAbsId? (pipeIds.zip nestedInner) r).getD 0 ∈ pipeIds :=
      lookupDagAbsId?_getD_mem hlenP hndNI hr
    have hna : (lookupDagAbsId? (pipeIds.zip nestedInner) r).getD 0 ∉ absIds := fun hm =>
      hdisj _ hm _ hmem rfl
    exact ⟨find?_zip_fst_eq_of_mem_dag hndP hndNI hlenP hr, hfind_none hna⟩
omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem shrFoldNested_filter_le_dag (shrs : List RetShrLeafDag) (p : RetShrLeafDag → Bool)
    (ℓ : Loan) :
    optQpLe (shrFoldNested ((shrs.filter p).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ)
      (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ) := by
  induction shrs with
  | nil => exact optQpLe_refl _
  | cons e xs ih =>
    by_cases hp : p e = Bool.true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons]
      have hbc := (optQpLe_iff_nfrac _ _).mp ih
      rw [optQpLe_iff_nfrac]
      intro q
      change ((optToNFrac (FracMap.add (FracMap.single e.ℓ_out e.q.toShrFrac)
        (shrFoldNested ((xs.filter p).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))) ℓ)).fn q).val ≤
        ((optToNFrac (FracMap.add (FracMap.single e.ℓ_out e.q.toShrFrac)
        (shrFoldNested (xs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))) ℓ)).fn q).val
      simp only [FracMap.add_apply, optToNFrac_add, NFrac.add_fn, Qnn.add_val]
      exact Rat.add_le_add_left.mpr (hbc q)
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        shrFoldNested, List.foldr, FracMap.add_apply]
      exact optQpLe_trans ih (optQpLe_add_right _ _)

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem foldAbsFrac_buildDagAbsList_eq {fd : FunDecl} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool} {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {fracsOut' : AbsId → FracMap}
    (hndR : fd.regions.Nodup)
    (_hlenA : absIds.length = fd.regions.length)
    (_hlenP : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (_hndNI : fd.nestedInnerRegionsDag.Nodup)
    (_hnd_ids : (absIds ++ pipeIds).Nodup)
    (hin_regs : ∀ x ∈ inShrs, x.1 ∈ fd.regions)
    (hp_empty : ∀ r ∈ fd.nestedInnerRegionsDag,
      fracsOut' ((lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0) = FracMap.empty)
    (hm_eq : ∀ r ∈ fd.regions,
      fracsOut' ((lookupDagAbsId? (absIds.zip fd.regions) r).getD 0) =
        shrFoldNested (inShrs.filter fun x => x.1 == r)) :
    foldAbsFrac (buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr) fracsOut' =
      shrFoldNested inShrs := by
  let nestedInner := fd.nestedInnerRegionsDag
  have hfold_rs : ∀ (rs : List RegionVar), (∀ r ∈ rs, r ∈ fd.regions) →
      foldAbsFrac (rs.flatMap fun ρ =>
        let id_main := (lookupDagAbsId? (absIds.zip fd.regions) ρ).getD 0
        let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap
          fun r_in => (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r_in).map
            fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
        let outlEdgesOut := (fd.regions.filter (fun r_long =>
          (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf outlives r_long).contains ρ)).filterMap
            fun r_long => (lookupDagAbsId? (absIds.zip fd.regions) r_long).map
              fun id_long => (id_long, outlEdgeTys ρ r_long)
        let mainWaitsOutl := (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf outlives ρ).filterMap
          (lookupDagAbsId? (absIds.zip fd.regions))
        if fd.nestedInnerRegionsDag.contains ρ then
          let id_pipe := (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) ρ).getD 0
          let pipeWaits := ((outerOf ρ).filter (fun ρ' => fd.regions.contains ρ')).filterMap
            (lookupDagAbsId? (absIds.zip fd.regions))
          [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
              waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
            { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
              waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
              noPureShr := noPureShr } ]
        else
          [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
              waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
              noPureShr := noPureShr } ]) fracsOut' =
      rs.foldr (fun r acc => FracMap.add (shrFoldNested (inShrs.filter fun x => x.1 == r)) acc) FracMap.empty := by
    intro rs hsub_rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have ihr := ih (fun q hq => hsub_rs q (List.mem_cons_of_mem _ hq))
      have hr_fd : r ∈ fd.regions := hsub_rs r List.mem_cons_self
      simp only [List.flatMap_cons, foldAbsFrac_append_nl, List.foldr_cons]
      rw [ihr]
      by_cases hn : fd.nestedInnerRegionsDag.contains r = Bool.true
      · have hr_ni : r ∈ fd.nestedInnerRegionsDag := List.contains_iff_mem.mp hn
        simp only [hn, ↓reduceIte, foldAbsFrac_cons, foldAbsFrac_nil, FracMap.add_empty]
        rw [hp_empty r hr_ni, FracMap.empty_add, hm_eq r hr_fd]
      · have hnf : fd.nestedInnerRegionsDag.contains r = Bool.false := Bool.eq_false_iff.mpr hn
        simp only [hnf, Bool.false_eq_true, ↓reduceIte, foldAbsFrac_cons, foldAbsFrac_nil,
          FracMap.add_empty, hm_eq r hr_fd]
  have hadd_empty_right : ∀ f : FracMap, FracMap.add f FracMap.empty = f := fun f => by
    funext ℓ; cases hf : f ℓ <;> simp [FracMap.add, FracMap.empty, optQpAdd, hf]
  have hpart : ∀ (rs : List RegionVar) (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)),
      rs.Nodup →
      rs.foldr (fun r acc => FracMap.add (shrFoldNested (xs.filter fun x => x.1 == r)) acc) FracMap.empty =
        shrFoldNested (xs.filter fun x => rs.contains x.1) := by
    intro rs xs hnd_rs
    induction rs generalizing xs with
    | nil =>
      simp only [List.foldr_nil, List.contains_nil]
      induction xs with
      | nil => rfl
      | cons _ xs ihx => exact ihx
    | cons r rs ih =>
      rw [List.nodup_cons] at hnd_rs
      have ihr := ih xs hnd_rs.2
      simp only [List.foldr_cons]
      rw [ihr]
      clear ihr ih
      induction xs with
      | nil => exact hadd_empty_right FracMap.empty
      | cons x xs ihx =>
        have hcons_eq : ∀ (l : List (RegionVar × Loan × PosFrac × LLBC.Val)),
            shrFoldNested (x :: l) = FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac) (shrFoldNested l) :=
          fun _ => rfl
        have hcons_c : (r :: rs).contains x.1 = (x.1 == r || rs.contains x.1) := by
          rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_cons, Bool.or_eq_true, beq_iff_eq,
            List.contains_iff_mem]
        by_cases hxr : (x.1 == r) = Bool.true
        · have hx_nin : rs.contains x.1 = Bool.false := by
            have := beq_iff_eq.mp hxr; subst this
            exact Bool.eq_false_iff.mpr fun hm => hnd_rs.1 (List.contains_iff_mem.mp hm)
          have hrc : (r :: rs).contains x.1 = Bool.true := by rw [hcons_c, hxr, Bool.true_or]
          simp only [List.filter_cons, hxr, ↓reduceIte, hx_nin, hrc, Bool.false_eq_true]
          rw [hcons_eq, hcons_eq, FracMap.add_assoc, ihx]
        · have hxf : (x.1 == r) = Bool.false := Bool.eq_false_iff.mpr hxr
          by_cases hx_rs : rs.contains x.1 = Bool.true
          · have hrc : (r :: rs).contains x.1 = Bool.true := by rw [hcons_c, hxf, hx_rs, Bool.false_or]
            simp only [List.filter_cons, hxf, Bool.false_eq_true, ↓reduceIte, hx_rs, hrc]
            rw [hcons_eq, hcons_eq, ← FracMap.add_assoc, FracMap.add_comm (shrFoldNested _), FracMap.add_assoc, ihx]
          · have hxf_rs : rs.contains x.1 = Bool.false := Bool.eq_false_iff.mpr hx_rs
            have hrc : (r :: rs).contains x.1 = Bool.false := by rw [hcons_c, hxf, hxf_rs, Bool.false_or]
            simp only [List.filter_cons, hxf, Bool.false_eq_true, ↓reduceIte, hxf_rs, hrc]
            exact ihx
  have h1 := hfold_rs fd.regions (fun _ h => h)
  change foldAbsFrac (buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds outerOf outlives
    pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr) fracsOut' = _ at h1
  exact h1.trans ((hpart fd.regions inShrs hndR).trans (by
    rw [List.filter_eq_self.mpr fun x hx => List.contains_iff_mem.mpr (hin_regs x hx)]))

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem nestedMutInnerDataTysAtDag_eq_nil_of_hasNonStaticMutBorrows_false {r : RegionVar} :
    ∀ {τ : Ty}, τ.staticShapeOk = Bool.true → τ.hasNonStaticMutBorrows = Bool.false →
      τ.nestedMutInnerDataTysAtDag r = []
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _
  | .adt _, _, _ | .ref _ _, _, _ | .sum _ _, _, _ => rfl
  | .refMut ρ' τ₀, hsh, h => by
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at h
    have heq : (ρ' == staticRegion) = Bool.true := by
      cases hne : (ρ' != staticRegion)
      · simpa [bne] using hne
      · rw [hne] at h; cases h.1
    dsimp only [Ty.staticShapeOk] at hsh
    simp only [heq, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hsh
    simp [Ty.nestedMutInnerDataTysAtDag, hsh.1]
  | .pair τ₀ τ₁, hsh, h => by
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.nestedMutInnerDataTysAtDag,
      nestedMutInnerDataTysAtDag_eq_nil_of_hasNonStaticMutBorrows_false hsh.1 h.1,
      nestedMutInnerDataTysAtDag_eq_nil_of_hasNonStaticMutBorrows_false hsh.2 h.2]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem directMutDataTysAt_eq_nil_of_hasNonStaticMutBorrows_false_dag {r : RegionVar}
    (hr_ns : r ≠ staticRegion) :
    ∀ {τ : Ty}, τ.hasNonStaticMutBorrows = Bool.false → τ.directMutDataTysAt r = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _
  | .adt _, _ | .ref _ _, _ | .sum _ _, _ => rfl
  | .refMut ρ' _, h => by
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at h
    have heq : ρ' = staticRegion := by
      cases hne : (ρ' != staticRegion)
      · exact beq_iff_eq.mp (by simpa [bne] using hne)
      · rw [hne] at h; cases h.1
    simp [Ty.directMutDataTysAt, beq_false_of_ne (fun h' => hr_ns (h'.symm.trans heq))]
  | .pair _ _, h => by
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.directMutDataTysAt,
      directMutDataTysAt_eq_nil_of_hasNonStaticMutBorrows_false_dag hr_ns h.1,
      directMutDataTysAt_eq_nil_of_hasNonStaticMutBorrows_false_dag hr_ns h.2]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem projMutDataTysAt_eq_nil_of_hasNonStaticMutBorrows_false_dag {r : RegionVar}
    (hr_ns : r ≠ staticRegion) :
    ∀ {τ : Ty}, τ.staticShapeOk = Bool.true → τ.hasNonStaticMutBorrows = Bool.false →
      τ.projMutDataTysAt r = []
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _
  | .ref _ _, _, _ | .refMut _ _, _, _ => rfl
  | .adt _, hsh, h | .sum _ _, hsh, h => by
    simp [Ty.projMutDataTysAt,
      giveBackDataTy?_singleton_eq_none_of_hasNonStaticMutBorrows_false hr_ns hsh h]
  | .pair _ _, hsh, h => by
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.projMutDataTysAt,
      projMutDataTysAt_eq_nil_of_hasNonStaticMutBorrows_false_dag hr_ns hsh.1 h.1,
      projMutDataTysAt_eq_nil_of_hasNonStaticMutBorrows_false_dag hr_ns hsh.2 h.2]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem llbcMutProjSlotsAt_eq_nil_of_hasNonStaticMutBorrows_false_dag {r : RegionVar}
    (hr_ns : r ≠ staticRegion)
    {τ : Ty} {v_llbc : LLBC.Val} (hsh : τ.staticShapeOk = Bool.true)
    (h : τ.hasNonStaticMutBorrows = Bool.false) :
    llbcMutProjSlotsAt r τ v_llbc = [] := by
  induction τ generalizing v_llbc with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ | refMut _ _ => cases v_llbc <;> rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at h
    cases v_llbc with
    | pair v₀ v₁ => simp [llbcMutProjSlotsAt, ih₀ hsh.1 h.1, ih₁ hsh.2 h.2]
    | _ => rfl
  | sum _ _ =>
    have hg := giveBackDataTy?_singleton_eq_none_of_hasNonStaticMutBorrows_false hr_ns hsh h
    cases v_llbc <;> simp [llbcMutProjSlotsAt, hg]
  | adt _ =>
    have hg := giveBackDataTy?_singleton_eq_none_of_hasNonStaticMutBorrows_false hr_ns hsh h
    cases v_llbc <;> simp [llbcMutProjSlotsAt, hg]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem llbcDagParamMutSlotsSym_eq_nil_of_hasNonStaticMutBorrows_false_dag {r : RegionVar} :
    ∀ {τ : Ty} {v : Val} {v_llbc : LLBC.Val},
      τ.staticShapeOk = Bool.true → τ.hasNonStaticMutBorrows = Bool.false →
        llbcDagParamMutSlotsSym r τ v v_llbc = []
  | .bool, _, _, _, _ | .int, _, _, _, _ | .unit, _, _, _, _ | .rawPtr _, _, _, _, _
  | .unsafeCell _, _, _, _, _ | .adt _, _, _, _, _ | .ref _ _, _, _, _, _ | .sum _ _, _, _, _, _ => rfl
  | .refMut ρ' τ_in, v, v_llbc, hsh, h => by
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at h
    have heq : (ρ' == staticRegion) = Bool.true := by
      cases hne : (ρ' != staticRegion)
      · simpa [bne] using hne
      · rw [hne] at h; cases h.1
    dsimp only [Ty.staticShapeOk] at hsh
    simp only [heq, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hsh
    cases v <;> cases v_llbc <;> simp [llbcDagParamMutSlotsSym, hsh.1]
  | .pair _ _, v, v_llbc, hsh, h => by
    cases v with
    | pair v₀ v₁ =>
      cases v_llbc with
      | pair l₀ l₁ =>
        simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
        simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at h
        simp [llbcDagParamMutSlotsSym,
          llbcDagParamMutSlotsSym_eq_nil_of_hasNonStaticMutBorrows_false_dag hsh.1 h.1,
          llbcDagParamMutSlotsSym_eq_nil_of_hasNonStaticMutBorrows_false_dag hsh.2 h.2]
      | _ => rfl
    | _ => rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem hasNonStaticMutSignature_false_src_eq_tgt_dag
    {fd : FunDecl} {r : RegionVar}
    {argVals : List Val} {arg_llbcs : List LLBC.Val} {projs_in : List AbsProj}
    {A_main : RegionAbs} {ps_dir ps_nest : List Val}
    (hr_ns : r ≠ staticRegion)
    (hparamShape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    (hmf : fd.hasNonStaticMutSignature = Bool.false)
    (hmatch : TyFlattenTargetMatchDagList r
      ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map Prod.fst)
      ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hallOut : A_main.allOutSlotData.map Prod.snd =
      (ps_dir.flatMap activeBorrowMutTys).map (fun kp => eraseTyData kp.2) ++
      ((ps_nest.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
       (projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hbms_nil : (ps_dir ++ ps_nest).flatMap activeBorrowMutTys = []) :
    let srcTys := fd.mainOutDataTysDagAt r
    let tgtTys := A_main.allOutSlotData.map Prod.snd ++ fd.outerChildDataTysDagAt r
    srcTys = tgtTys := by
  obtain ⟨_, hp_no, _⟩ := (FunDecl.hasNonStaticMutSignature_eq_false_iff fd).mp hmf
  have hp_sh : ∀ p ∈ fd.params, p.2.staticShapeOk = Bool.true := fun p hp =>
    List.all_eq_true.mp hparamShape p.2 (List.mem_map_of_mem hp)
  have hp_all : ∀ p ∈ fd.params, p.2.hasNonStaticMutBorrows = Bool.false := fun p hp => by
    have ha := List.any_eq_false.mp hp_no p hp
    exact Bool.eq_false_iff.mpr ha
  have h1 : ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] :=
    List.flatMap_eq_nil_iff.mpr fun q hq =>
      llbcMutProjSlotsAt_eq_nil_of_hasNonStaticMutBorrows_false_dag hr_ns
        (hp_sh q.1 (List.of_mem_zip hq).1) (hp_all q.1 (List.of_mem_zip hq).1)
  have h2 : ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
      llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = [] :=
    List.flatMap_eq_nil_iff.mpr fun q hq =>
      llbcDagParamMutSlotsSym_eq_nil_of_hasNonStaticMutBorrows_false_dag
        (hp_sh q.1 (List.of_mem_zip hq).1) (hp_all q.1 (List.of_mem_zip hq).1)
  rw [h1, h2, List.append_nil, List.map_nil] at hmatch
  have hprojs_nil : (projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd = [] := by
    have haux : ∀ (src : List Ty) (ts : List DataTy),
        src = [] → TyFlattenTargetMatchDagList r src ts → ts = [] := fun _ _ h0 hm => by
      cases hm
      · rfl
      · cases h0
    exact haux [] _ rfl hmatch
  rw [List.flatMap_append, List.append_eq_nil_iff] at hbms_nil
  have hall_nil : A_main.allOutSlotData.map Prod.snd = [] := by
    rw [hallOut, hbms_nil.1, hbms_nil.2, hprojs_nil]; rfl
  have hback_nil : fd.backOutDataTysAt r = [] := by
    simp only [FunDecl.backOutDataTysAt, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
      List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun p hp => directMutDataTysAt_eq_nil_of_hasNonStaticMutBorrows_false_dag hr_ns (hp_all p hp),
      fun p hp => projMutDataTysAt_eq_nil_of_hasNonStaticMutBorrows_false_dag hr_ns (hp_sh p hp) (hp_all p hp)⟩
  have hnest_nil : (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r) = [] :=
    List.flatMap_eq_nil_iff.mpr fun τ hτ => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
      exact nestedMutInnerDataTysAtDag_eq_nil_of_hasNonStaticMutBorrows_false (hp_sh p hp) (hp_all p hp)
  dsimp only [FunDecl.mainOutDataTysDagAt]
  rw [hback_nil, hnest_nil, hall_nil]
  simp

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem activeLoanMutTys_eq_nil_of_containsLoanMut_false
    (v : Val) (hcm : ∀ ℓ, v.containsLoanMut ℓ = Bool.false) : activeLoanMutTys v = [] := by
  induction v with
  | loanMut ℓ _ => have := hcm ℓ; simp [Val.containsLoanMut] at this
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [activeLoanMutTys, List.append_eq_nil_iff]
    exact ⟨ih₀ (fun ℓ => by have := hcm ℓ; simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at this; exact this.1),
      ih₁ (fun ℓ => by have := hcm ℓ; simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at this; exact this.2)⟩
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    exact ih fun ℓ => by simpa [Val.containsLoanMut] using hcm ℓ
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem retUnfoldedValMatchDag_clean {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatchDag syms shrs τ v u_pl hv →
      (∀ ℓ, v.findSharedLoan? ℓ = none) ∧
      (∀ σ, v.containsSym σ = Bool.true → ∃ s ∈ syms, s.σ = σ)
  | _, _, _, _, .sym _ _ hmem _ _ => ⟨fun _ => rfl, fun σ hcs => by
      simp only [Val.containsSym, beq_iff_eq] at hcs; subst hcs
      obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at hseq
      exact ⟨s, hs, hseq.1⟩⟩
  | _, _, _, _, .pair h0 h1 => by
    have r0 := retUnfoldedValMatchDag_clean h0
    have r1 := retUnfoldedValMatchDag_clean h1
    refine ⟨fun ℓ => by simp [Val.findSharedLoan?, r0.1 ℓ, r1.1 ℓ], fun σ hcs => ?_⟩
    simp only [Val.containsSym, Bool.or_eq_true] at hcs
    rcases hcs with h | h
    · exact r0.2 σ h
    · exact r1.2 σ h
  | _, _, _, _, .borrowShr _ => ⟨fun _ => rfl, fun σ hcs => by simp [Val.containsSym] at hcs⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem activeBorrowMutTys_eq_nil_of_clean_dag :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal}
      {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag},
      RetUnfoldedValMatchDag syms shrs τ v u_pl hv → activeBorrowMutTys v = []
  | _, _, _, _, _, _, .sym _ _ _ _ _ => rfl
  | _, _, _, _, _, _, .pair h0 h1 => by
    simp [activeBorrowMutTys, activeBorrowMutTys_eq_nil_of_clean_dag h0,
      activeBorrowMutTys_eq_nil_of_clean_dag h1]
  | _, _, _, _, _, _, .borrowShr _ => rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem retShrLeafDag_v_in_clean {Ω_n : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafDag} {shrs : List RetShrLeafDag}
    {syms : List RetSymLeafDag} {symBs : List RetSymBLeafDag}
    (hb : RetOutBundleDag τ v_out A_out P_out v_llbc hv shrRets muts shrs syms symBs)
    (hsy_info : ∀ s ∈ syms, Ω_n.FreshSym s.σ)
    (hsymBs_fresh : ∀ b ∈ symBs, Ω_n.FreshSym b.σ) :
    ∀ e ∈ shrs,
      (∀ ℓ, e.v_in.findSharedLoan? ℓ = none) ∧
      activeBorrowMutTys e.v_in = [] ∧
      (∀ σ, e.v_in.containsSym σ = Bool.true → Ω_n.FreshSym σ) := by
  intro e he
  cases hfl : e.isFlatShr with
  | true =>
    have heq := e.h_flat_eq hfl
    have href := hb.flat_shr_refs e he hfl
    refine ⟨fun ℓ => by rw [heq]; dsimp only [Val.mkSym]; split <;> rfl,
      by rw [heq]; dsimp only [Val.mkSym]; split <;> rfl,
      fun σ hcs => ?_⟩
    rw [heq] at hcs
    dsimp only [Val.mkSym] at hcs
    cases hbor : e.τ.hasBorrows
    · simp only [hbor, Bool.false_eq_true, ↓reduceIte, Val.containsSym, beq_iff_eq] at hcs
      obtain ⟨_, s, hs, hseq, _⟩ := href.1 hbor
      exact hcs ▸ hseq ▸ hsy_info s hs
    · simp only [hbor, ↓reduceIte, Val.containsSym, beq_iff_eq] at hcs
      obtain ⟨_, b, hb_m, hbeq, _⟩ := href.2 hbor
      exact hcs ▸ hbeq ▸ hsymBs_fresh b hb_m
  | false =>
    have hunf := (hb.unf_shr_refs e he hfl).2
    have hcl := retUnfoldedValMatchDag_clean hunf
    exact ⟨hcl.1, activeBorrowMutTys_eq_nil_of_clean_dag hunf, fun σ hcs =>
      let ⟨s, hs, hseq⟩ := hcl.2 σ hcs; hseq ▸ hsy_info s hs⟩

private theorem filterMap_pair_snd_flatMap {α β : Type _} (L : List α)
    (lookup : α → Option β) (f : α → List DataTy) (g : α → List DataTy)
    (hlk : ∀ a ∈ L, (lookup a).isSome = Bool.true)
    (hfg : ∀ a ∈ L, f a = g a) :
    ((L.filterMap fun a => (lookup a).map fun b => (b, f a)).flatMap Prod.snd) =
      L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hlk a List.mem_cons_self)
    simp only [List.filterMap_cons, hb, Option.map_some, List.flatMap_cons, hfg a List.mem_cons_self]
    congr 1
    exact ih (fun x hx => hlk x (List.mem_cons_of_mem _ hx)) (fun x hx => hfg x (List.mem_cons_of_mem _ hx))

private theorem dag_main_edge_spec
    {GF : BundledGFunctors} {fd : FunDecl} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlChildren : RegionVar → List RegionVar}
    {_pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {noPureShr : Bool}
    {ctx : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {L' : Loan → LLBC.Loan} {dirBorLoans nestEmpLoans : List Loan} {muts : List RetMutLeafDag}
    (houter_eq : outerOf = outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy)
    (houtl_eq : outlChildren = outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf fd.outlives)
    (hndR : fd.regions.Nodup)
    (_hsub_ni : ∀ r ∈ fd.nestedInnerRegionsDag, r ∈ fd.regions)
    (hndNI : fd.nestedInnerRegionsDag.Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hlenP : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hfinds :
      (∀ r ∈ fd.regions,
        let aid_m := (lookupDagAbsId? (absIds.zip fd.regions) r).getD 0
        (pipeIds.zip fd.nestedInnerRegionsDag).find? (fun p => p.1 == aid_m) = none ∧
        (absIds.zip fd.regions).find? (fun p => p.1 == aid_m) = some (aid_m, r)) ∧
      (∀ r ∈ fd.nestedInnerRegionsDag,
        let aid_p := (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0
        (pipeIds.zip fd.nestedInnerRegionsDag).find? (fun p => p.1 == aid_p) = some (aid_p, r) ∧
        (absIds.zip fd.regions).find? (fun p => p.1 == aid_p) = none))
    (hedge_outer : ∀ ρ ∈ fd.regions, ∀ r_in ∈ fd.nestedInnerRegionsDag, ρ ∈ outerOf r_in →
      outerEdgeTys ρ r_in = fd.dagOuterEdgeDataTysAt ρ r_in)
    (hedge_outl : ∀ ρ ∈ fd.regions, ∀ r_long ∈ fd.regions, ρ ∈ outlChildren r_long →
      outlEdgeTys ρ r_long = fd.remEdgeSlotTysFor ρ r_long)
    {r : RegionVar} (hr : r ∈ fd.regions) :
    let nestedInner := fd.nestedInnerRegionsDag
    let mainPairs := absIds.zip fd.regions
    let pipePairs := pipeIds.zip nestedInner
    let isInner := nestedInner.contains r
    let id_main := (lookupDagAbsId? mainPairs r).getD 0
    let id_pipe := (lookupDagAbsId? pipePairs r).getD 0
    let outlInEdges := (outlChildren r).map (fun rs => (rs, (fd.remEdgeSlotTysFor rs r).length))
    let outlInIds := (outlChildren r).filterMap (lookupDagAbsId? mainPairs)
    let nestOutTargets := (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)).map
      (fun ρ_in => (ρ_in, (fd.dagOuterEdgeDataTysAt r ρ_in).length))
    let outlOutTargets := (fd.regions.filter (fun rl => (outlChildren rl).contains r)).map
      (fun rl => (rl, (fd.remEdgeSlotTysFor r rl).length))
    let nestOutIds := (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)).filterMap
      (lookupDagAbsId? pipePairs)
    let outlOutIds := (fd.regions.filter (fun rl => (outlChildren rl).contains r)).filterMap
      (lookupDagAbsId? mainPairs)
    let mainWaitsOutl := (outlChildren r).filterMap (lookupDagAbsId? mainPairs)
    let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap
      fun r_in => (lookupDagAbsId? pipePairs r_in).map fun id_p => (id_p, outerEdgeTys r r_in)
    let outlEdgesOut := (fd.regions.filter (fun r_long => (outlChildren r_long).contains r)).filterMap
      fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys r r_long)
    let A_main : RegionAbs :=
      { absId := id_main, regions := [r], vals := mainVals r, projs := mainProjs r,
        waitsOn := if isInner then id_pipe :: mainWaitsOutl else mainWaitsOutl,
        edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr }
    let ctx' := callDagCtxExt ctx resBor resLoan remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr L' fd absIds pipeIds dirBorLoans nestEmpLoans muts
    (A_main.waitsOn = (if isInner then [id_pipe] else []) ++ outlInIds) ∧
    (isInner = Bool.true →
      (ctx'.edgeChildTys id_pipe A_main.absId).length = (fd.remSlotTysFor r).length ∧
      (∀ xs, remAbs r xs ⊣⊢ ctx'.remAbs id_pipe A_main.absId xs) ∧
      (remAbsShr r ⊣⊢ ctx'.remAbsShr id_pipe A_main.absId)) ∧
    List.Forall₂ (fun p pid =>
      (ctx'.edgeChildTys pid A_main.absId).length = p.2 ∧
      ∀ xs, outlEdge p.1 r xs ⊣⊢ ctx'.remAbs pid A_main.absId xs) outlInEdges outlInIds ∧
    List.Forall₂ (fun p pid =>
      outlEdgeShr p.1 r ⊣⊢ ctx'.remAbsShr pid A_main.absId) outlInEdges outlInIds ∧
    (ctx'.consumers A_main.absId = nestOutIds ++ outlOutIds) ∧
    List.Forall₂ (fun t cid =>
      (ctx'.edgeChildTys A_main.absId cid).length = t.2 ∧
      ∀ xs, outerChildEdge r t.1 xs ⊣⊢ ctx'.remAbs A_main.absId cid xs) nestOutTargets nestOutIds ∧
    List.Forall₂ (fun t cid =>
      (ctx'.edgeChildTys A_main.absId cid).length = t.2 ∧
      ∀ xs, outlEdge r t.1 xs ⊣⊢ ctx'.remAbs A_main.absId cid xs) outlOutTargets outlOutIds ∧
    List.Forall₂ (fun t cid =>
      outerChildEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A_main.absId cid) nestOutTargets nestOutIds ∧
    List.Forall₂ (fun t cid =>
      outlEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A_main.absId cid) outlOutTargets outlOutIds ∧
    (A_main.childOutTys.length =
      (nestOutTargets.map Prod.snd).sum + (outlOutTargets.map Prod.snd).sum) ∧
    ((ctx'.childTys A_main.absId).length = A_main.childOutTys.length) := by
  intro nestedInner mainPairs pipePairs isInner id_main id_pipe outlInEdges outlInIds
    nestOutTargets outlOutTargets nestOutIds outlOutIds mainWaitsOutl nestEdgesOut outlEdgesOut
    A_main ctx'
  subst houter_eq houtl_eq
  obtain ⟨hf_m, hf_p⟩ := hfinds
  have hfm_r := hf_m r hr
  have hwaits : A_main.waitsOn = (if isInner then [id_pipe] else []) ++ outlInIds := by
    cases his : isInner <;> simp [A_main, his, mainWaitsOutl, outlInIds]
  have hpipe_edge : isInner = Bool.true →
      (ctx'.edgeChildTys id_pipe A_main.absId).length = (fd.remSlotTysFor r).length ∧
      (∀ xs, remAbs r xs ⊣⊢ ctx'.remAbs id_pipe A_main.absId xs) ∧
      (remAbsShr r ⊣⊢ ctx'.remAbsShr id_pipe A_main.absId) := by
    intro his
    have hr_ni : r ∈ nestedInner := List.contains_iff_mem.mp his
    have hfp := hf_p r hr_ni
    have hcid : ((A_main.absId == (lookupDagAbsId? mainPairs r).getD 0)) = Bool.true := by
      simp [A_main, id_main]
    refine ⟨?_, fun xs => ?_, ?_⟩
    · dsimp only [ctx', callDagCtxExt]
      change (match pipePairs.find? (fun (p : AbsId × RegionVar) => p.1 == id_pipe) with
        | some (_, r') => if A_main.absId == (lookupDagAbsId? mainPairs r').getD 0 then fd.remSlotTysFor r' else []
        | none => _).length = _
      rw [hfp.1]; simp [hcid]
    · dsimp only [ctx', callDagCtxExt]
      change remAbs r xs ⊣⊢ match pipePairs.find? (fun (p : AbsId × RegionVar) => p.1 == id_pipe) with
        | some (_, r') => if A_main.absId == (lookupDagAbsId? mainPairs r').getD 0 then remAbs r' xs else iprop(emp)
        | none => _
      rw [hfp.1]; simp [hcid]
    · dsimp only [ctx', callDagCtxExt]
      change remAbsShr r ⊣⊢ match pipePairs.find? (fun (p : AbsId × RegionVar) => p.1 == id_pipe) with
        | some (_, r') => if A_main.absId == (lookupDagAbsId? mainPairs r').getD 0 then remAbsShr r' else iprop(emp)
        | none => _
      rw [hfp.1]; simp [hcid]
  have houtl_in_aux : ∀ (L : List RegionVar),
      (∀ rs ∈ L, rs ∈ outlivesChildrenFor fd.regions nestedInner (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives r) →
      List.Forall₂ (fun p pid =>
        (ctx'.edgeChildTys pid A_main.absId).length = p.2 ∧
        ∀ xs, outlEdge p.1 r xs ⊣⊢ ctx'.remAbs pid A_main.absId xs)
        (L.map fun rs => (rs, (fd.remEdgeSlotTysFor rs r).length))
        (L.filterMap (lookupDagAbsId? mainPairs)) ∧
      List.Forall₂ (fun p pid =>
        outlEdgeShr p.1 r ⊣⊢ ctx'.remAbsShr pid A_main.absId)
        (L.map fun rs => (rs, (fd.remEdgeSlotTysFor rs r).length))
        (L.filterMap (lookupDagAbsId? mainPairs)) := by
    intro L hL
    induction L with
    | nil => exact ⟨.nil, .nil⟩
    | cons rs L ih =>
      have hrs_outl := hL rs List.mem_cons_self
      have hrs_reg : rs ∈ fd.regions := outlivesChildrenFor_mem_regions hrs_outl
      obtain ⟨id_rs, _, hlk_rs⟩ := lookupDagAbsId?_mem hlenA hndR hrs_reg
      have hget : (lookupDagAbsId? mainPairs rs).getD 0 = id_rs := by
        dsimp only [mainPairs]; rw [hlk_rs]; rfl
      have hfm_rs := hf_m rs hrs_reg
      rw [hget] at hfm_rs
      have hc_rs : (outlivesChildrenFor fd.regions nestedInner (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives r).contains rs = Bool.true :=
        List.contains_iff_mem.mpr hrs_outl
      have iht := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hlk_mp : lookupDagAbsId? mainPairs rs = some id_rs := hlk_rs
      simp only [List.map_cons, List.filterMap_cons, hlk_mp]
      refine ⟨.cons ⟨?_, fun xs => ?_⟩ iht.1, .cons ?_ iht.2⟩
      · dsimp only [ctx', callDagCtxExt, A_main, id_main, mainPairs, pipePairs]
        rw [hfm_rs.1, hfm_rs.2, hfm_r.1, hfm_r.2]
        dsimp only [nestedInner] at hrs_outl
        simp [hrs_outl]
      · dsimp only [ctx', callDagCtxExt, A_main, id_main, mainPairs, pipePairs]
        rw [hfm_rs.1, hfm_rs.2, hfm_r.1, hfm_r.2]; exact .rfl
      · dsimp only [ctx', callDagCtxExt, A_main, id_main, mainPairs, pipePairs]
        rw [hfm_rs.1, hfm_rs.2, hfm_r.1, hfm_r.2]; exact .rfl
  have houtl_in := houtl_in_aux _ fun _ h => h
  have hcons_eq : ctx'.consumers A_main.absId = nestOutIds ++ outlOutIds := by
    dsimp only [ctx', callDagCtxExt, A_main, id_main, nestOutIds, outlOutIds, mainPairs, pipePairs]
    rw [hfm_r.1, hfm_r.2]
  have hnest_out_aux : ∀ (L : List RegionVar),
      (∀ ρ_in ∈ L, ρ_in ∈ nestedInner.filter (fun ρ_in => (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy ρ_in).contains r)) →
      List.Forall₂ (fun t cid =>
        (ctx'.edgeChildTys A_main.absId cid).length = t.2 ∧
        ∀ xs, outerChildEdge r t.1 xs ⊣⊢ ctx'.remAbs A_main.absId cid xs)
        (L.map fun ρ_in => (ρ_in, (fd.dagOuterEdgeDataTysAt r ρ_in).length))
        (L.filterMap (lookupDagAbsId? pipePairs)) ∧
      List.Forall₂ (fun t cid =>
        outerChildEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A_main.absId cid)
        (L.map fun ρ_in => (ρ_in, (fd.dagOuterEdgeDataTysAt r ρ_in).length))
        (L.filterMap (lookupDagAbsId? pipePairs)) := by
    intro L hL
    induction L with
    | nil => exact ⟨.nil, .nil⟩
    | cons ρ_in L ih =>
      have hm := List.mem_filter.mp (hL ρ_in List.mem_cons_self)
      obtain ⟨id_in, _, hlk_in⟩ := lookupDagAbsId?_mem hlenP hndNI hm.1
      have hget : (lookupDagAbsId? pipePairs ρ_in).getD 0 = id_in := by
        dsimp only [pipePairs]; rw [hlk_in]; rfl
      have hfp_in := hf_p ρ_in hm.1
      rw [hget] at hfp_in
      have iht := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hlk_pp : lookupDagAbsId? pipePairs ρ_in = some id_in := hlk_in
      simp only [List.map_cons, List.filterMap_cons, hlk_pp]
      refine ⟨.cons ⟨?_, fun xs => ?_⟩ iht.1, .cons ?_ iht.2⟩
      · dsimp only [ctx', callDagCtxExt, A_main, id_main, mainPairs, pipePairs]
        rw [hfm_r.1, hfm_r.2, hfp_in.1]; simp [List.contains_iff_mem.mp hm.2]
      · dsimp only [ctx', callDagCtxExt, A_main, id_main, mainPairs, pipePairs]
        rw [hfm_r.1, hfm_r.2, hfp_in.1]; exact .rfl
      · dsimp only [ctx', callDagCtxExt, A_main, id_main, mainPairs, pipePairs]
        rw [hfm_r.1, hfm_r.2, hfp_in.1]; exact .rfl
  have hnest_out := hnest_out_aux _ fun _ h => h
  have houtl_out_aux : ∀ (L : List RegionVar),
      (∀ rl ∈ L, rl ∈ fd.regions.filter (fun rl => (outlivesChildrenFor fd.regions nestedInner (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives rl).contains r)) →
      List.Forall₂ (fun t cid =>
        (ctx'.edgeChildTys A_main.absId cid).length = t.2 ∧
        ∀ xs, outlEdge r t.1 xs ⊣⊢ ctx'.remAbs A_main.absId cid xs)
        (L.map fun rl => (rl, (fd.remEdgeSlotTysFor r rl).length))
        (L.filterMap (lookupDagAbsId? mainPairs)) ∧
      List.Forall₂ (fun t cid =>
        outlEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A_main.absId cid)
        (L.map fun rl => (rl, (fd.remEdgeSlotTysFor r rl).length))
        (L.filterMap (lookupDagAbsId? mainPairs)) := by
    intro L hL
    induction L with
    | nil => exact ⟨.nil, .nil⟩
    | cons rl L ih =>
      have hm := List.mem_filter.mp (hL rl List.mem_cons_self)
      obtain ⟨id_rl, _, hlk_rl⟩ := lookupDagAbsId?_mem hlenA hndR hm.1
      have hget : (lookupDagAbsId? mainPairs rl).getD 0 = id_rl := by
        dsimp only [mainPairs]; rw [hlk_rl]; rfl
      have hfm_rl := hf_m rl hm.1
      rw [hget] at hfm_rl
      have iht := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hlk_mp : lookupDagAbsId? mainPairs rl = some id_rl := hlk_rl
      simp only [List.map_cons, List.filterMap_cons, hlk_mp]
      refine ⟨.cons ⟨?_, fun xs => ?_⟩ iht.1, .cons ?_ iht.2⟩
      · have hmem_outl : r ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives rl :=
          List.contains_iff_mem.mp hm.2
        dsimp only [ctx', callDagCtxExt, A_main, id_main, mainPairs, pipePairs]
        rw [hfm_r.1, hfm_r.2, hfm_rl.1, hfm_rl.2]; simp [hmem_outl]
      · dsimp only [ctx', callDagCtxExt, A_main, id_main, mainPairs, pipePairs]
        rw [hfm_r.1, hfm_r.2, hfm_rl.1, hfm_rl.2]; exact .rfl
      · dsimp only [ctx', callDagCtxExt, A_main, id_main, mainPairs, pipePairs]
        rw [hfm_r.1, hfm_r.2, hfm_rl.1, hfm_rl.2]; exact .rfl
  have houtl_out := houtl_out_aux _ fun _ h => h
  have hnest_len : (nestEdgesOut.flatMap Prod.snd).length = (nestOutTargets.map Prod.snd).sum := by
    have hflat : nestEdgesOut.flatMap Prod.snd =
        (nestedInner.filter fun r_in => (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy r_in).contains r).flatMap (fd.dagOuterEdgeDataTysAt r) :=
      filterMap_pair_snd_flatMap _ (lookupDagAbsId? pipePairs) (outerEdgeTys r) (fd.dagOuterEdgeDataTysAt r)
        (fun a ha => Option.isSome_iff_exists.mpr (let ⟨id, _, h⟩ := lookupDagAbsId?_mem hlenP hndNI (List.mem_filter.mp ha).1; ⟨id, h⟩))
        (fun a ha => hedge_outer r hr a (List.mem_filter.mp ha).1 (List.contains_iff_mem.mp (List.mem_filter.mp ha).2))
    rw [hflat, List.length_flatMap, List.map_map]
    rfl
  have houtl_len : (outlEdgesOut.flatMap Prod.snd).length = (outlOutTargets.map Prod.snd).sum := by
    have hflat : outlEdgesOut.flatMap Prod.snd =
        (fd.regions.filter fun rl => (outlivesChildrenFor fd.regions nestedInner (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives rl).contains r).flatMap (fd.remEdgeSlotTysFor r) :=
      filterMap_pair_snd_flatMap _ (lookupDagAbsId? mainPairs) (outlEdgeTys r) (fd.remEdgeSlotTysFor r)
        (fun a ha => Option.isSome_iff_exists.mpr (let ⟨id, _, h⟩ := lookupDagAbsId?_mem hlenA hndR (List.mem_filter.mp ha).1; ⟨id, h⟩))
        (fun a ha => hedge_outl r hr a (List.mem_filter.mp ha).1 (List.contains_iff_mem.mp (List.mem_filter.mp ha).2))
    rw [hflat, List.length_flatMap, List.map_map]
    rfl
  have hchild_len : A_main.childOutTys.length =
      (nestOutTargets.map Prod.snd).sum + (outlOutTargets.map Prod.snd).sum := by
    dsimp only [RegionAbs.childOutTys, A_main]
    rw [List.flatMap_append, List.length_append, hnest_len, houtl_len]
  have hchildTys_ctx : (ctx'.childTys A_main.absId).length = A_main.childOutTys.length := by
    have hsum_fa : ∀ {α : Type _} {P : α × Nat → AbsId → Prop}
        {ts : List (α × Nat)} {ids : List AbsId},
        List.Forall₂ (fun t cid => (ctx'.edgeChildTys A_main.absId cid).length = t.2 ∧ P t cid) ts ids →
        (ids.flatMap (ctx'.edgeChildTys A_main.absId)).length = (ts.map Prod.snd).sum := by
      intro α P ts ids hfa
      induction hfa with
      | nil => rfl
      | cons h0 _ ih =>
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
        rw [h0.1, ih]
    have h1 := hsum_fa hnest_out.1
    have h2 := hsum_fa houtl_out.1
    change ((ctx'.consumers A_main.absId).flatMap (ctx'.edgeChildTys A_main.absId)).length = A_main.childOutTys.length
    rw [hcons_eq, List.flatMap_append, List.length_append, h1, h2, ← hchild_len]
  exact ⟨hwaits, hpipe_edge, houtl_in.1, houtl_in.2, hcons_eq, hnest_out.1, houtl_out.1,
    hnest_out.2, houtl_out.2, hchild_len, hchildTys_ctx⟩

private theorem absProjMutInputs_split_in_out_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym' : SymCtx}
    {ps_in ps_out : List AbsProj} {hvs : List DataVal}
    (hno_pl : ∀ p ∈ ps_in, p.isProjLoans = Bool.false) :
    absProjMutInputs (GF := GF) γt S_sym' (ps_in ++ ps_out) hvs ⊢
      absProjMutInputs (GF := GF) γt S_sym' ps_out hvs := by
  have hnil : ps_in.filterMap AbsProj.projLoansSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by
      have h1 := hno_pl p hp
      cases p with
      | projLoans _ _ _ => simp [AbsProj.isProjLoans] at h1
      | _ => rfl
  have hlen0 : ([] : List DataVal).length = (ps_in.filterMap AbsProj.projLoansSlotData?).length := by
    rw [hnil]; rfl
  refine (absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') hlen0).mp.trans ?_
  exact (BI.sep_mono BI.Affine.affine .rfl).trans BI.emp_sep.mp

private theorem absProjMutOutputs_append_noProjBorrows_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ (ps₀ ps₁ : List AbsProj) (hvs : List DataVal),
      (∀ p ∈ ps₁, p.isProjBorrows = Bool.false) →
      absProjMutOutputs (GF := GF) γt S_sym ps₀ hvs ⊢
        absProjMutOutputs γt S_sym (ps₀ ++ ps₁) hvs
  | [], ps₁, [], h => by
    induction ps₁ with
    | nil => exact .rfl
    | cons q ps₁ ih =>
      have hq := h q List.mem_cons_self
      cases q with
      | projBorrows _ _ _ => simp [AbsProj.isProjBorrows] at hq
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  | [], _, _ :: _, _ => by
    dsimp only [absProjMutOutputs]
    iintro H; iexfalso; iexact H
  | .projBorrows σ τ R :: ps₀, ps₁, hvs, h => by
    have ih := absProjMutOutputs_append_noProjBorrows_dag (GF := GF) (γt := γt) (S_sym := S_sym) ps₀ ps₁
    rw [List.cons_append]
    dsimp only [absProjMutOutputs]
    cases _ : giveBackDataTy? R τ with
    | none => exact ih hvs h
    | some _ =>
      cases hvs with
      | nil => exact .rfl
      | cons v vs' =>
        iintro ⟨Ha, Htl⟩
        isplitl [Ha]; · iexact Ha
        · iapply (ih vs' h); iexact Htl
  | .projLoans _ _ _ :: ps₀, ps₁, hvs, h
  | .pendingProjLoans _ _ _ :: ps₀, ps₁, hvs, h
  | .pendingProjBorrows _ _ _ :: ps₀, ps₁, hvs, h => by
    rw [List.cons_append]
    exact absProjMutOutputs_append_noProjBorrows_dag ps₀ ps₁ hvs h

private theorem absProjMutOutputs_congr_symCtx_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx} :
    ∀ {ps : List AbsProj} {vs : List DataVal},
      (∀ p ∈ ps, p.isProjBorrows = Bool.true → S₁ p.symId = S₀ p.symId) →
      absProjMutOutputs (GF := GF) γt S₀ ps vs ⊢ absProjMutOutputs (GF := GF) γt S₁ ps vs
  | [], [], _ => .rfl
  | [], _ :: _, _ => .rfl
  | p :: ps, vs, h => by
    have htl : ∀ q ∈ ps, q.isProjBorrows = Bool.true → S₁ q.symId = S₀ q.symId :=
      fun q hq hb => h q (List.mem_cons_of_mem _ hq) hb
    cases p with
    | projBorrows σ τ R =>
      have hs : S₁ σ = S₀ σ := h _ List.mem_cons_self rfl
      dsimp only [absProjMutOutputs]
      cases hgb : giveBackDataTy? R τ with
      | none => exact absProjMutOutputs_congr_symCtx_dag htl
      | some _ =>
        cases vs with
        | nil => exact .rfl
        | cons v vs' =>
          iintro ⟨Ha, Htl⟩
          isplitl [Ha]
          · rw [projMutAtom_congr_symCtx (GF := GF) (γt := γt) hs]; iexact Ha
          · iapply (absProjMutOutputs_congr_symCtx_dag htl); iexact Htl
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [absProjMutOutputs]
      exact absProjMutOutputs_congr_symCtx_dag htl

private theorem absProjShrOutputs_congr_symCtx_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, p.isProjBorrows = Bool.true → S₁ p.symId = S₀ p.symId) →
      absProjShrOutputs (GF := GF) γt S₀ ps ⊢ absProjShrOutputs (GF := GF) γt S₁ ps
  | [], _ => .rfl
  | p :: ps, h => by
    have htl : ∀ q ∈ ps, q.isProjBorrows = Bool.true → S₁ q.symId = S₀ q.symId :=
      fun q hq hb => h q (List.mem_cons_of_mem _ hq) hb
    cases p with
    | projBorrows σ τ R =>
      have hs : S₁ σ = S₀ σ := h _ List.mem_cons_self rfl
      dsimp only [absProjShrOutputs]
      iintro ⟨Ha, Htl⟩
      isplitl [Ha]
      · rw [projShrAtom_congr_symCtx (GF := GF) (γt := γt) hs]; iexact Ha
      · iapply (absProjShrOutputs_congr_symCtx_dag htl); iexact Htl
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [absProjShrOutputs]
      exact absProjShrOutputs_congr_symCtx_dag htl

private theorem dag_main_slot_spec
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L L' : Loan → LLBC.Loan} {ctx' : NestedResCtx GF}
    {Ω_n : State} {fd : FunDecl}
    {argVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafDag} {shrs : List RetShrLeafDag}
    {syms : List RetSymLeafDag} {symBs : List RetSymBLeafDag}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    (hlen_llbcs : fd.params.length = arg_llbcs.length)
    (hlen_hvs : arg_hvs.length = fd.params.length)
    (htm_args : List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) (fd.params.map Prod.snd)
      (arg_llbcs.zip arg_hvs))
    (h_reg_all : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      (List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs) (ps_dir.flatMap activeBorrowMutTys) ∧
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagPendingLoansAt r q.1.2 q.2) =
        pipe_in.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
      (∀ p ∈ pipe_in, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) =
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2) ∧
      TyFlattenTargetMatchDagList r
        (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map Prod.fst)
        ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
      TyFlattenTargetMatchDagList r
        ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
          ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map Prod.fst)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)))
    (hin_dag : ∀ r ∈ fd.regions, ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hA_in_vals : ∀ r ∈ fd.regions, (A_in r).1 = A_in_dir r ++ A_in_nest r)
    (hb : RetOutBundleDag fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (he_vin_clean : ∀ e ∈ shrs, activeBorrowMutTys e.v_in = [])
    (hL_dir : ∀ r ∈ fd.regions, ∀ sl ∈ (A_in_dir r).flatMap activeBorrowMutTys, L' sl.1 = L sl.1)
    (hL_muts : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (hctx_resBor_dir : ∀ r ∈ fd.regions, ∀ sl ∈ (A_in_dir r).flatMap activeBorrowMutTys,
      isNestedMutSlot sl.2 = Bool.true → ctx'.resBor sl.1 = resBor (L' sl.1))
    (hctx_resLoan : ∀ m ∈ muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl)
    {r : RegionVar} (hr : r ∈ fd.regions)
    {A_main : RegionAbs}
    (hA_vals : A_main.vals = (A_in r).1 ++ (A_out r).1)
    (hA_projs : A_main.projs = (A_in r).2 ++ (A_out r).2)
    (houtlInEdges : List (RegionVar × Nat)) (outlInIds : List AbsId)
    (hfa_outlIn : List.Forall₂ (fun p pid => (ctx'.edgeChildTys pid A_main.absId).length = p.2)
      houtlInEdges outlInIds)
    (hwaits_outl : A_main.waitsOn =
      (if fd.nestedInnerRegionsDag.contains r then [A_main.waitsOn.headD 0] else []) ++ outlInIds)
    (hpipe_len : fd.nestedInnerRegionsDag.contains r = Bool.true →
      (ctx'.edgeChildTys (A_main.waitsOn.headD 0) A_main.absId).length = (fd.remSlotTysFor r).length) :
    let isInner := fd.nestedInnerRegionsDag.contains r
    let loansIn := llbcLoansAt r fd.retTy v_ret_llbc
    let projMutIn := if isInner then
      llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++ llbcDagRetMutProjSlotsAt r fd.retTy v_ret_llbc
      else llbcMutProjSlotsAt r fd.retTy v_ret_llbc
    let borrowsOut := llbcBorrowsOutListAtNested r fd.params arg_llbcs
    let projMutOut_dir := (fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2
    let projMutOut := if isInner then
      projMutOut_dir ++ ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2)
      else projMutOut_dir
    let srcSlotTys := fd.backOutDataTysAt r ++
      (if isInner then (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r) else [])
    (srcSlotTys = borrowsOut.map (fun kp => eraseTyData kp.2) ++
      projMutOut.map (fun q => giveBackDataTy [r] q.1)) ∧
    (∀ p ∈ A_main.projs, p.isPending = Bool.false) ∧
    List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2) (regionAbsLoanMutTys A_main) loansIn ∧
    (∀ a ∈ regionAbsLoanMutTys A_main,
      isNestedMutSlot a.2 = Bool.true → ctx'.resLoan a.1 = resLoan (L' a.1)) ∧
    (regionAbsBorrowMutTys A_main =
      (A_in_dir r).flatMap activeBorrowMutTys ++ (A_in_nest r).flatMap activeBorrowMutTys) ∧
    (A_main.numLoansMutI = loansIn.length) ∧
    (A_main.projLoansData.length = projMutIn.length) ∧
    (A_main.numInSlots = loansIn.length + projMutIn.length) ∧
    ((A_main.allInSlotData ctx'.edgeChildTys).length =
      (loansIn.length + projMutIn.length) +
      ((if isInner then (fd.remSlotTysFor r).length else 0) + (houtlInEdges.map Prod.snd).sum)) ∧
    (borrowsOut.length = ((A_in_dir r).flatMap activeBorrowMutTys).length) ∧
    (A_main.numBorrowsMutI = borrowsOut.length + ((A_in_nest r).flatMap activeBorrowMutTys).length) ∧
    (A_main.allOutSlotData.map Prod.snd =
      borrowsOut.map (fun kp => eraseTyData kp.2) ++
      (((A_in_nest r).flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)) ∧
    (A_main.allOutSlotData.length =
      borrowsOut.length + ((A_in_nest r).flatMap activeBorrowMutTys).length +
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).length) ∧
    (A_main.numOutSlots =
      borrowsOut.length + ((A_in_nest r).flatMap activeBorrowMutTys).length +
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).length) ∧
    List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
      borrowsOut ((A_in_dir r).flatMap activeBorrowMutTys) ∧
    (∀ sl ∈ (A_in_dir r).flatMap activeBorrowMutTys,
      isNestedMutSlot sl.2 = Bool.true → ctx'.resBor sl.1 = resBor (L' sl.1)) := by
  intro isInner loansIn projMutIn borrowsOut projMutOut_dir projMutOut srcSlotTys
  have hpin_r := hin_dag r hr
  have hreg_r := h_reg_all r hr _ _ _ _ hpin_r
  have hno_pend_all : ∀ p ∈ A_main.projs, p.isPending = Bool.false := by
    intro p hp
    rw [hA_projs] at hp
    rcases List.mem_append.mp hp with hp_in | hp_out
    · obtain ⟨σ, τ, rfl⟩ := projInputsDag_projs_projBorrows hpin_r p hp_in
      rfl
    · obtain ⟨b, _, _, _, rfl⟩ := (hb.symB_projs_mem r p).mp hp_out
      rfl
  have hno_pl_in : ∀ p ∈ (A_in r).2, p.isProjLoans = Bool.false := fun p hp => by
    obtain ⟨σ, τ, rfl⟩ := projInputsDag_projs_projBorrows hpin_r p hp
    rfl
  have hsrcSlotTys : srcSlotTys = borrowsOut.map (fun kp => eraseTyData kp.2) ++
      projMutOut.map (fun q => giveBackDataTy [r] q.1) := by
    have hpm_eq : projMutOut = projMutOut_dir ++
        (if isInner then (fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2 else []) := by
      cases his : isInner <;> simp [his, projMutOut, projMutOut_dir]
    exact dag_mainOutDataTysDagAt_eq_srcSlotTys hlen_llbcs hlen_hvs htm_args hr hpm_eq
  have hclean_in := projInputsDag_vals_clean hpin_r
  have hA_in_loanMut_nil : (A_in r).1.flatMap activeLoanMutTys = [] := by
    rw [hA_in_vals r hr]
    exact List.flatMap_eq_nil_iff.mpr fun w hw =>
      activeLoanMutTys_eq_nil_of_containsLoanMut_false w (hclean_in w hw).2.1
  have hloans_eq : regionAbsLoanMutTys A_main = (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ) := by
    dsimp only [regionAbsLoanMutTys]
    rw [hA_vals, List.flatMap_append, hA_in_loanMut_nil, List.nil_append]
    exact hb.mut_A r
  have hfa_loans : List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2)
      (regionAbsLoanMutTys A_main) loansIn := by
    rw [hloans_eq]
    dsimp only [loansIn]
    rw [hb.mut_llbc r]
    have hgo : ∀ ms : List RetMutLeafDag, (∀ m ∈ ms, m ∈ muts) →
        List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2)
          (ms.map fun m => (m.ℓ_out, m.τ)) (ms.map fun m => (m.ℓ_pl, m.τ)) := by
      intro ms hms
      induction ms with
      | nil => exact .nil
      | cons m ms ih =>
        exact .cons ⟨hL_muts m (hms m List.mem_cons_self), rfl⟩
          (ih fun q hq => hms q (List.mem_cons_of_mem _ hq))
    exact hgo _ fun m hm => (List.mem_filter.mp hm).1
  have hresLoan_loans : ∀ a ∈ regionAbsLoanMutTys A_main,
      isNestedMutSlot a.2 = Bool.true → ctx'.resLoan a.1 = resLoan (L' a.1) := by
    intro a ha _
    rw [hloans_eq] at ha
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    have hm' := (List.mem_filter.mp hm).1
    rw [hL_muts m hm']
    exact hctx_resLoan m hm'
  have hA_out_bm_nil : (A_out r).1.flatMap activeBorrowMutTys = [] :=
    List.flatMap_eq_nil_iff.mpr fun w hw => by
      rcases (hb.mut_in r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
      · exact he_vin_clean e he
      · rfl
  have hbms_eq : regionAbsBorrowMutTys A_main =
      (A_in_dir r).flatMap activeBorrowMutTys ++ (A_in_nest r).flatMap activeBorrowMutTys := by
    dsimp only [regionAbsBorrowMutTys]
    rw [hA_vals, List.flatMap_append, hA_in_vals r hr, List.flatMap_append, hA_out_bm_nil,
      List.append_nil]
  have hlen_loans : A_main.numLoansMutI = loansIn.length := by
    have hval_len : ∀ v : Val, v.activeLoansMutI.length = (activeLoanMutTys v).length := fun v => by
      induction v <;> simp [activeLoanMutTys, Val.activeLoansMutI, *]
    have hlen_lmi : A_main.numLoansMutI = (regionAbsLoanMutTys A_main).length := by
      simp only [RegionAbs.numLoansMutI, RegionAbs.loansMutI, regionAbsLoanMutTys, List.length_flatMap]
      congr 1
      exact List.map_congr_left fun v _ => hval_len v
    rw [hlen_lmi]
    exact hfa_loans.length_eq
  have hprojLoans_in_nil : (A_in r).2.filterMap AbsProj.projLoansSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by
      have h1 := hno_pl_in p hp
      cases p with
      | projLoans _ _ _ => simp [AbsProj.isProjLoans] at h1
      | _ => rfl
  have hlen_projLoans : A_main.projLoansData.length = projMutIn.length := by
    dsimp only [RegionAbs.projLoansData]
    rw [hA_projs, List.filterMap_append, hprojLoans_in_nil, List.nil_append]
    have hbl := hb.projLoans_len r
    change ((A_out r).2.filterMap AbsProj.projLoansSlotData?).length = _ at hbl
    rw [hbl]
    by_cases his : isInner = Bool.true
    · simp [projMutIn, his]
    · have hni : r ∉ fd.nestedInnerRegionsDag := fun hm => his (List.contains_iff_mem.mpr hm)
      have hnil := (not_inner_vanish_ret (v_llbc := v_ret_llbc) (collectNestedOuterRegionsDag_empty_of_not_inner hr hni).2).1
      simp [projMutIn, his, hnil]
  have hlen_inSlots : A_main.numInSlots = loansIn.length + projMutIn.length := by
    rw [RegionAbs.numInSlots_eq]
    have hnum : A_main.numLoansMut = A_main.numLoansMutI := by
      simp only [RegionAbs.numLoansMut, RegionAbs.numLoansMutI]
    change A_main.numLoansMut + A_main.projLoansData.length = loansIn.length + projMutIn.length
    rw [hnum, hlen_loans, hlen_projLoans]
  have hpend_in_nil : A_main.pendingProjLoansData = [] := by
    dsimp only [RegionAbs.pendingProjLoansData]
    exact List.filterMap_eq_nil_iff.mpr fun p hp => by
      have hnp := hno_pend_all p hp
      cases p with
      | pendingProjLoans _ _ _ =>
        simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hnp
      | _ => rfl
  have hpend_out_nil : A_main.pendingProjBorrowsData = [] := by
    dsimp only [RegionAbs.pendingProjBorrowsData]
    exact List.filterMap_eq_nil_iff.mpr fun p hp => by
      have hnp := hno_pend_all p hp
      cases p with
      | pendingProjBorrows _ _ _ =>
        simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hnp
      | _ => rfl
  have hlen_allIn : (A_main.allInSlotData ctx'.edgeChildTys).length =
      (loansIn.length + projMutIn.length) +
      ((if isInner then (fd.remSlotTysFor r).length else 0) + (houtlInEdges.map Prod.snd).sum) := by
    rw [RegionAbs.allInSlotData, List.length_append, List.length_append,
      RegionAbs.inSlotData_length, hlen_loans, hlen_projLoans, hpend_in_nil, List.length_nil, Nat.add_zero]
    congr 1
    dsimp only [RegionAbs.childOutSlotData]
    rw [List.length_flatMap, hwaits_outl]
    have hsum_outl : (outlInIds.map fun pid => (ctx'.edgeChildTys pid A_main.absId).length).sum =
        (houtlInEdges.map Prod.snd).sum := by
      clear hwaits_outl
      induction hfa_outlIn with
      | nil => rfl
      | cons h0 _ ih => simp only [List.map_cons, List.sum_cons, h0, ih]
    by_cases his : isInner = Bool.true
    · have his' : fd.nestedInnerRegionsDag.contains r = Bool.true := his
      have hpl := hpipe_len his
      simp only [his, his', ↓reduceIte, List.singleton_append, List.map_cons, List.sum_cons,
        List.length_mapIdx, hpl]
      exact congrArg _ hsum_outl
    · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr his
      have hnf' : fd.nestedInnerRegionsDag.contains r = Bool.false := hnf
      simp only [hnf, hnf', Bool.false_eq_true, ↓reduceIte, List.nil_append, Nat.zero_add,
        List.length_mapIdx]
      exact hsum_outl
  have hlen_bms_dir : borrowsOut.length = ((A_in_dir r).flatMap activeBorrowMutTys).length :=
    hreg_r.1.length_eq
  have hlen_bms : A_main.numBorrowsMutI = borrowsOut.length + ((A_in_nest r).flatMap activeBorrowMutTys).length := by
    have hval_len : ∀ v : Val, v.activeBorrowsMutI.length = (activeBorrowMutTys v).length := fun v => by
      induction v <;> simp [activeBorrowMutTys, Val.activeBorrowsMutI, *]
    have hlen_bmi : A_main.numBorrowsMutI = (regionAbsBorrowMutTys A_main).length := by
      simp only [RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI, regionAbsBorrowMutTys, List.length_flatMap]
      congr 1
      exact List.map_congr_left fun v _ => hval_len v
    rw [hlen_bmi, hbms_eq, List.length_append, hlen_bms_dir]
  have hallOut_tys : A_main.allOutSlotData.map Prod.snd =
      borrowsOut.map (fun kp => eraseTyData kp.2) ++
      (((A_in_nest r).flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) := by
    rw [RegionAbs.allOutSlotData_of_no_pending hpend_out_nil]
    dsimp only [RegionAbs.outSlotData]
    have hval_map : ∀ v : Val, v.activeBorrowsMutData.map Prod.snd =
        (activeBorrowMutTys v).map (fun p => eraseTyData p.2) := fun v => by
      induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, *]
    have hbm_map : A_main.borrowsMutData.map Prod.snd =
        (regionAbsBorrowMutTys A_main).map (fun p => eraseTyData p.2) := by
      simp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys, List.map_flatMap]
      congr 1
      funext v; exact hval_map v
    have hbm_map' : (A_main.borrowsMutData.map fun x => (SlotKey.loan x.1, x.2)).map Prod.snd =
        (regionAbsBorrowMutTys A_main).map (fun p => eraseTyData p.2) := by
      rw [List.map_map]; exact hbm_map
    rw [List.map_append, hbm_map', hbms_eq, List.map_append]
    have hdir_map : ((A_in_dir r).flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) =
        borrowsOut.map (fun kp => eraseTyData kp.2) := by
      have hgo : ∀ {bs : List (LLBC.Loan × Ty)} {sls : List (Loan × Ty)},
          List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2) bs sls →
          sls.map (fun p => eraseTyData p.2) = bs.map (fun kp => eraseTyData kp.2) := by
        intro bs sls hfa; induction hfa with
        | nil => rfl
        | cons h0 _ ih => simp only [List.map_cons, h0.2, ih]
      exact hgo hreg_r.1
    rw [hdir_map, List.append_assoc]
    rfl
  have hlen_allOut : A_main.allOutSlotData.length =
      borrowsOut.length + ((A_in_nest r).flatMap activeBorrowMutTys).length +
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).length := by
    rw [← List.length_map (f := Prod.snd), hallOut_tys]
    simp only [List.length_append, List.length_map]
    omega
  have hlen_outSlots : A_main.numOutSlots =
      borrowsOut.length + ((A_in_nest r).flatMap activeBorrowMutTys).length +
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).length := by
    dsimp only [RegionAbs.numOutSlots, RegionAbs.projBorrowsData]
    rw [RegionAbs.outSlotData_length, hlen_bms]
    rfl
  have hbor_fa : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
      borrowsOut ((A_in_dir r).flatMap activeBorrowMutTys) := by
    have hgo : ∀ {bs : List (LLBC.Loan × Ty)} {sls : List (Loan × Ty)},
        List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2) bs sls →
        (∀ sl ∈ sls, L' sl.1 = L sl.1) →
        List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2) bs sls := by
      intro bs sls hfa hL'
      induction hfa with
      | nil => exact .nil
      | cons h0 _ ih =>
        exact .cons ⟨h0.1.trans (hL' _ List.mem_cons_self).symm, h0.2⟩
          (ih fun sl hsl => hL' sl (List.mem_cons_of_mem _ hsl))
    exact hgo hreg_r.1 (hL_dir r hr)
  exact ⟨hsrcSlotTys, hno_pend_all, hfa_loans, hresLoan_loans, hbms_eq, hlen_loans, hlen_projLoans,
    hlen_inSlots, hlen_allIn, hlen_bms_dir, hlen_bms, hallOut_tys, hlen_allOut, hlen_outSlots,
    hbor_fa, hctx_resBor_dir r hr⟩

private theorem dag_main_projMut_flat_helpers
    {L : Loan → LLBC.Loan}
    {Ω_n : State} {fd : FunDecl}
    {argVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafDag} {shrs : List RetShrLeafDag}
    {syms : List RetSymLeafDag} {symBs : List RetSymBLeafDag}
    (htm_args : List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) (fd.params.map Prod.snd)
      (arg_llbcs.zip arg_hvs))
    (h_reg_all : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      (List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs) (ps_dir.flatMap activeBorrowMutTys) ∧
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagPendingLoansAt r q.1.2 q.2) =
        pipe_in.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
      (∀ p ∈ pipe_in, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) =
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2) ∧
      TyFlattenTargetMatchDagList r
        (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map Prod.fst)
        ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
      TyFlattenTargetMatchDagList r
        ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
          ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map Prod.fst)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)))
    (hin_dag : ∀ r ∈ fd.regions, ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true)
    (hdag : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hb : RetOutBundleDag fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    {r : RegionVar} (hr : r ∈ fd.regions)
    {A_main : RegionAbs}
    (hA_projs : A_main.projs = (A_in r).2 ++ (A_out r).2) :
    let isInner := fd.nestedInnerRegionsDag.contains r
    let projMutOut_dir := (fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2
    let projMutOut_nestConc := if isInner then
      (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2 else []
    let projMutOut_nestSym := if isInner then
      (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2 else []
    let projMutOut := if isInner then
      projMutOut_dir ++ ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2)
      else projMutOut_dir
    (isInner = Bool.false → A_in_nest r = [] ∧ projMutOut_nestConc = [] ∧ projMutOut_nestSym = []) ∧
    (projMutOut = projMutOut_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym)) ∧
    (projMutOut_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = []) ∧
    ((A_main.projs.filterMap AbsProj.projBorrowsSlotData?) = ((A_in r).2.filterMap AbsProj.projBorrowsSlotData?)) ∧
    TyFlattenTargetMatchDagList r (projMutOut_nestConc.map Prod.fst)
      (((A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
    TyFlattenTargetMatchDagList r ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst)
      ((A_main.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) := by
  intro isInner projMutOut_dir projMutOut_nestConc projMutOut_nestSym projMutOut
  have hws := wellShapedDagSig_unfold_ne hdag hwsDag
  have hpin_r := hin_dag r hr
  have hreg_r := h_reg_all r hr _ _ _ _ hpin_r
  have hni_false_nest : isInner = Bool.false →
      A_in_nest r = [] ∧ projMutOut_nestConc = [] ∧ projMutOut_nestSym = [] := by
    intro hnf
    have hni_nm : r ∉ fd.nestedInnerRegionsDag := fun hm => by
      have hc : isInner = Bool.true := List.contains_iff_mem.mpr hm
      rw [hc] at hnf; cases hnf
    have hnp := (projInputsDag_nest_pipe_empty_of_not_inner hr hni_nm hpin_r).1
    have hct := (collectNestedOuterRegionsDag_empty_of_not_inner hr hni_nm).1
    have hnest_at : ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) = [] :=
      List.flatMap_eq_nil_iff.mpr fun q hq =>
        (not_inner_vanish_ty (hct q.1 (List.of_mem_zip hq).1)).1 q.2
    rw [hreg_r.2.2.2.1, List.append_eq_nil_iff] at hnest_at
    exact ⟨hnp, by dsimp only [projMutOut_nestConc]; simp [hnf],
      by dsimp only [projMutOut_nestSym]; simp [hnf]⟩
  have hpm_out_eq : projMutOut = projMutOut_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym) := by
    by_cases his : isInner = Bool.true
    · simp only [projMutOut, projMutOut_nestConc, projMutOut_nestSym, projMutOut_dir, his, ↓reduceIte,
        hreg_r.2.2.2.1]
    · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr his
      simp only [projMutOut, projMutOut_nestConc, projMutOut_nestSym, projMutOut_dir, hnf,
        Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have hno_mix_in : projMutOut_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = [] := by
    by_cases his : isInner = Bool.true
    · have hr_ni : r ∈ fd.nestedInnerRegionsDag := List.contains_iff_mem.mp his
      have hws_r := hws.2.2.2.2.2.1 r hr_ni
      have hfa_len := htm_args.length_eq
      simp only [List.length_map, List.length_zip] at hfa_len
      rcases hws_r.2.2.2.1 with hnest_nil | hmay_f
      · right
        rw [List.isEmpty_iff, List.flatMap_eq_nil_iff] at hnest_nil
        have hnat : ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro q hq
          obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hq
          simp only [List.length_zip] at hlt
          have htm_raw := forall₂_getElem_dag htm_args idx (by simp; omega) (by simp [List.length_zip]; omega)
          simp only [List.getElem_map, List.getElem_zip] at htm_raw
          have hm := hnest_nil (fd.params[idx]'(by omega)).2 (List.mem_map_of_mem (List.getElem_mem (by omega)))
          have hslot := htm_raw.llbcDagParamMutSlotsAt_map_giveBackDataTy (r := r)
          rw [hm] at hslot
          simp only [List.getElem_zip]
          exact List.map_eq_nil_iff.mp hslot
        rw [hreg_r.2.2.2.1, List.append_eq_nil_iff] at hnat
        have hnc : projMutOut_nestConc = [] := by
          dsimp only [projMutOut_nestConc]; simp [his, hnat.1]
        have hns : projMutOut_nestSym = [] := by
          dsimp only [projMutOut_nestSym]; simp [his, hnat.2]
        rw [hnc, hns, List.append_nil]
      · left
        dsimp only [projMutOut_dir]
        rw [List.flatMap_eq_nil_iff]
        intro q hq
        obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hq
        simp only [List.length_zip] at hlt
        have htm_raw := forall₂_getElem_dag htm_args idx (by simp; omega) (by simp [List.length_zip]; omega)
        simp only [List.getElem_map, List.getElem_zip] at htm_raw
        rw [List.getElem_zip]
        exact llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProjDag_false htm_raw
          (hmay_f _ (List.mem_map_of_mem (List.getElem_mem (by omega))))
    · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr his
      obtain ⟨_, hc, hs⟩ := hni_false_nest hnf
      right; rw [hc, hs, List.append_nil]
  have hprojs_filter_eq : (A_main.projs.filterMap AbsProj.projBorrowsSlotData?) =
      ((A_in r).2.filterMap AbsProj.projBorrowsSlotData?) := by
    rw [hA_projs, List.filterMap_append]
    have hnil_out : (A_out r).2.filterMap AbsProj.projBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨b, _, _, _, rfl⟩ := (hb.symB_projs_mem r p).mp hp; rfl
    rw [hnil_out, List.append_nil]
  have hm_conc_dag : TyFlattenTargetMatchDagList r (projMutOut_nestConc.map Prod.fst)
      (((A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) := by
    by_cases his : isInner = Bool.true
    · have hnc : projMutOut_nestConc = (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2 := by
        dsimp only [projMutOut_nestConc]; simp [his]
      rw [hnc]; exact hreg_r.2.2.2.2.1
    · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr his
      obtain ⟨hnp, hc, _⟩ := hni_false_nest hnf
      rw [hnp, hc]
      exact .nil
  have hm_sym_dag : TyFlattenTargetMatchDagList r ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst)
      ((A_main.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) := by
    rw [hprojs_filter_eq]
    by_cases his : isInner = Bool.true
    · have hns : projMutOut_nestSym = (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2 := by
        dsimp only [projMutOut_nestSym]; simp [his]
      rw [hns]; exact hreg_r.2.2.2.2.2
    · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr his
      have hni_nm : r ∉ fd.nestedInnerRegionsDag := fun hm => by
        have hc : isInner = Bool.true := List.contains_iff_mem.mpr hm
        rw [hc] at hnf; cases hnf
      have hct := (collectNestedOuterRegionsDag_empty_of_not_inner hr hni_nm).1
      have hnest_at : ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) = [] :=
        List.flatMap_eq_nil_iff.mpr fun q hq =>
          (not_inner_vanish_ty (hct q.1 (List.of_mem_zip hq).1)).1 q.2
      rw [hreg_r.2.2.2.1, List.append_eq_nil_iff] at hnest_at
      have hsym_orig := hreg_r.2.2.2.2.2
      rw [hnest_at.2, List.append_nil] at hsym_orig
      have hns : projMutOut_nestSym = [] := by dsimp only [projMutOut_nestSym]; simp [hnf]
      rw [hns, List.append_nil]
      exact hsym_orig
  exact ⟨hni_false_nest, hpm_out_eq, hno_mix_in, hprojs_filter_eq, hm_conc_dag, hm_sym_dag⟩

private theorem dag_main_projMut_entails_helpers
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L L' : Loan → LLBC.Loan} {S_sym S_sym' : SymCtx}
    {ctx' : NestedResCtx GF}
    {Ω_n : State} {fd : FunDecl}
    {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafDag} {shrs : List RetShrLeafDag}
    {syms : List RetSymLeafDag} {symBs : List RetSymBLeafDag}
    (htm_ret : TyMatchesLLBCDag fd.retTy v_ret_llbc hv_ret)
    (h_reg_all : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      (List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs) (ps_dir.flatMap activeBorrowMutTys) ∧
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagPendingLoansAt r q.1.2 q.2) =
        pipe_in.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
      (∀ p ∈ pipe_in, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) =
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2) ∧
      TyFlattenTargetMatchDagList r
        (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map Prod.fst)
        ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
      TyFlattenTargetMatchDagList r
        ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
          ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map Prod.fst)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)))
    (h_concMut : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      ∀ (ctx_cur : NestedResCtx GF),
        (∀ p ∈ ps_nest.flatMap activeBorrowMutTys,
          isNestedMutSlot p.2 = Bool.true → ∀ v shr, (emp : IProp GF) ⊢ ctx_cur.resBor p.1 v shr) →
        ∀ hvs : List DataVal,
          hvs.length = ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length →
          concreteProjMut (GF := GF) γt r
            ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) hvs ⊢
            absMutBorrowOutputsNested (GF := GF) γt L ctx_cur (ps_nest.flatMap activeBorrowMutTys)
              (flattenDataValsToTys
                (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map fun q => giveBackDataTy [r] q.1)
                ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs))
    (h_projMut : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      ∀ hvs : List DataVal,
        hvs.length =
          (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
           ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
        concreteProjMut (GF := GF) γt r
          (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
           ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs_in
            (flattenDataValsToTys
              ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map fun q => giveBackDataTy [r] q.1)
              ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))
    (hin_dag : ∀ r ∈ fd.regions, ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true)
    (hdag : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hb : RetOutBundleDag fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hProjMut : ∀ r S_sym', (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
      (llbcMutProjSlotsAt r fd.retTy v_ret_llbc = [] ∨ llbcDagRetMutProjSlotsAt r fd.retTy v_ret_llbc = []) →
      ∀ hvs : List DataVal,
        hvs.length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++ llbcDagRetMutProjSlotsAt r fd.retTy v_ret_llbc).length →
        absProjMutInputs (GF := GF) γt S_sym' (A_out r).2 hvs ⊢
          concreteProjMut γt r (llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++ llbcDagRetMutProjSlotsAt r fd.retTy v_ret_llbc) hvs)
    (hL_nest : ∀ r ∈ fd.regions, ∀ sl ∈ (A_in_nest r).flatMap activeBorrowMutTys, L' sl.1 = L sl.1)
    (hS_sym_mem : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hS_sym_old : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId)
    (hctx_resBor_nest : ∀ r ∈ fd.regions, ∀ sl ∈ (A_in_nest r).flatMap activeBorrowMutTys,
      isNestedMutSlot sl.2 = Bool.true → ∀ v shr, (emp : IProp GF) ⊢ ctx'.resBor sl.1 v shr)
    {r : RegionVar} (hr : r ∈ fd.regions)
    {A_main : RegionAbs}
    (hA_projs : A_main.projs = (A_in r).2 ++ (A_out r).2)
    (hni_false_nest : fd.nestedInnerRegionsDag.contains r = Bool.false →
      A_in_nest r = [] ∧
      (if fd.nestedInnerRegionsDag.contains r then
        (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2 else []) = [] ∧
      (if fd.nestedInnerRegionsDag.contains r then
        (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2 else []) = [])
    (hprojs_filter_eq : (A_main.projs.filterMap AbsProj.projBorrowsSlotData?) =
      ((A_in r).2.filterMap AbsProj.projBorrowsSlotData?)) :
    let isInner := fd.nestedInnerRegionsDag.contains r
    let projMutIn := if isInner then
      llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++ llbcDagRetMutProjSlotsAt r fd.retTy v_ret_llbc
      else llbcMutProjSlotsAt r fd.retTy v_ret_llbc
    let projMutOut_dir := (fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2
    let projMutOut_nestConc := if isInner then
      (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2 else []
    let projMutOut_nestSym := if isInner then
      (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2 else []
    (∀ hvs, hvs.length = projMutOut_nestConc.length →
      concreteProjMut (GF := GF) γt r projMutOut_nestConc hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt L' ctx'
          ((A_in_nest r).flatMap activeBorrowMutTys)
          (flattenDataValsToTys (projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1)
            (((A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)) ∧
    (∀ hvs, hvs.length = projMutIn.length →
      absProjMutInputs (GF := GF) γt S_sym' A_main.projs hvs ⊢ concreteProjMut γt r projMutIn hvs) ∧
    (∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
      concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
        absProjMutOutputs γt S_sym' A_main.projs
          (flattenDataValsToTys ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
            ((A_main.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)) := by
  intro isInner projMutIn projMutOut_dir projMutOut_nestConc projMutOut_nestSym
  have hws := wellShapedDagSig_unfold_ne hdag hwsDag
  have hpin_r := hin_dag r hr
  have hreg_r := h_reg_all r hr _ _ _ _ hpin_r
  have hno_pl_in : ∀ p ∈ (A_in r).2, p.isProjLoans = Bool.false := fun p hp => by
    obtain ⟨σ, τ, rfl⟩ := projInputsDag_projs_projBorrows hpin_r p hp
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hvs hlen
    by_cases his : isInner = Bool.true
    · have hnc : projMutOut_nestConc = (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2 := by
        dsimp only [projMutOut_nestConc]; simp [his]
      rw [hnc] at hlen ⊢
      have hcm := h_concMut r hr _ _ _ _ hpin_r ctx' (hctx_resBor_nest r hr) hvs hlen
      have hL_eq : ∀ sls : List (Loan × Ty), (∀ sl ∈ sls, L' sl.1 = L sl.1) →
          ∀ vs, absMutBorrowOutputsNested (GF := GF) γt L ctx' sls vs =
            absMutBorrowOutputsNested γt L' ctx' sls vs := by
        intro sls hL_s vs
        induction sls generalizing vs with
        | nil => cases vs <;> rfl
        | cons sl sls ih =>
          cases vs with
          | nil => rfl
          | cons v vs =>
            dsimp only [absMutBorrowOutputsNested]
            rw [hL_s sl List.mem_cons_self, ih (fun q hq => hL_s q (List.mem_cons_of_mem _ hq)) vs]
      rw [← hL_eq _ (hL_nest r hr)]
      exact hcm
    · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr his
      obtain ⟨hnp, hc, _⟩ := hni_false_nest hnf
      dsimp only [projMutOut_nestConc] at hlen ⊢
      rw [hc] at hlen ⊢
      cases hvs with
      | nil =>
        rw [hnp]
        simp only [List.flatMap_nil, List.map_nil, flattenDataValsToTys, absMutBorrowOutputsNested, concreteProjMut]
        exact BI.Affine.affine
      | cons _ _ => cases hlen
  · intro hvs hlen
    rw [hA_projs]
    refine (absProjMutInputs_split_in_out_dag hno_pl_in).trans ?_
    have hret_disj : llbcMutProjSlotsAt r fd.retTy v_ret_llbc = [] ∨ llbcDagRetMutProjSlotsAt r fd.retTy v_ret_llbc = [] := by
      by_cases his : isInner = Bool.true
      · have hr_ni : r ∈ fd.nestedInnerRegionsDag := List.contains_iff_mem.mp his
        rcases (hws.2.2.2.2.2.1 r hr_ni).2.2.2.2 with hrem_nil | hmay_f
        · right
          rw [List.isEmpty_iff] at hrem_nil
          have hslot := htm_ret.llbcDagParamMutSlotsAt_map_giveBackDataTy (r := r)
          rw [hrem_nil] at hslot
          exact List.map_eq_nil_iff.mp hslot
        · left; exact llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProjDag_false htm_ret hmay_f
      · have hni_nm : r ∉ fd.nestedInnerRegionsDag := fun hm => his (List.contains_iff_mem.mpr hm)
        right
        exact (not_inner_vanish_ret (collectNestedOuterRegionsDag_empty_of_not_inner hr hni_nm).2).1
    by_cases his : isInner = Bool.true
    · have hpi : projMutIn = llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++
          llbcDagRetMutProjSlotsAt r fd.retTy v_ret_llbc := by
        dsimp only [projMutIn]; simp [his]
      rw [hpi] at hlen ⊢
      exact hProjMut r S_sym' hS_sym_mem hret_disj hvs hlen
    · have hni_nm : r ∉ fd.nestedInnerRegionsDag := fun hm => his (List.contains_iff_mem.mpr hm)
      have hnil := (not_inner_vanish_ret (v_llbc := v_ret_llbc) (collectNestedOuterRegionsDag_empty_of_not_inner hr hni_nm).2).1
      have hpi : projMutIn = llbcMutProjSlotsAt r fd.retTy v_ret_llbc := by
        dsimp only [projMutIn]; simp [his]
      have hpi' : projMutIn = llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++
          llbcDagRetMutProjSlotsAt r fd.retTy v_ret_llbc := by rw [hpi, hnil, List.append_nil]
      rw [hpi'] at hlen ⊢
      exact hProjMut r S_sym' hS_sym_mem hret_disj hvs hlen
  · intro hvs hlen
    have hpm0 : concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
        absProjMutOutputs γt S_sym (A_in r).2
          (flattenDataValsToTys ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
            (((A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs) := by
      by_cases his : isInner = Bool.true
      · have hns : projMutOut_nestSym = (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
            llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2 := by
          dsimp only [projMutOut_nestSym]; simp [his]
        rw [hns] at hlen ⊢
        exact h_projMut r hr _ _ _ _ hpin_r hvs hlen
      · have hni_nm : r ∉ fd.nestedInnerRegionsDag := fun hm => his (List.contains_iff_mem.mpr hm)
        have hct := (collectNestedOuterRegionsDag_empty_of_not_inner hr hni_nm).1
        have hnest_at : ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) = [] :=
          List.flatMap_eq_nil_iff.mpr fun q hq =>
            (not_inner_vanish_ty (hct q.1 (List.of_mem_zip hq).1)).1 q.2
        rw [hreg_r.2.2.2.1, List.append_eq_nil_iff] at hnest_at
        have hns : projMutOut_nestSym = [] := by
          dsimp only [projMutOut_nestSym]; simp [his]
        have hns' : projMutOut_nestSym = (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
            llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2 := by rw [hns, hnest_at.2]
        rw [hns'] at hlen ⊢
        exact h_projMut r hr _ _ _ _ hpin_r hvs hlen
    refine hpm0.trans ?_
    rw [hprojs_filter_eq]
    refine (absProjMutOutputs_congr_symCtx_dag fun p hp _ => hS_sym_old r hr p hp).trans ?_
    rw [hA_projs]
    exact absProjMutOutputs_append_noProjBorrows_dag (A_in r).2 (A_out r).2 _ fun p hp => by
      obtain ⟨b, _, _, _, rfl⟩ := (hb.symB_projs_mem r p).mp hp; rfl

private theorem dag_main_shr_entails_helpers
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {Ω_n : State} {fd : FunDecl}
    {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in P_out : RegionVar → List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafDag} {shrs : List RetShrLeafDag}
    {syms : List RetSymLeafDag} {symBs : List RetSymBLeafDag}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hperm : (allShrs.filter (·.1 != staticRegion)).Perm
      (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_ok : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S' x.2.1 = some (x.2.2.2, hv_s))
    (h_inShr_dom : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      ∀ ℓ, ((ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (h_projShr : ∀ r ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) ⊢
        absProjShrOutputs (GF := GF) γt S_sym projs_in)
    (hin_dag : ∀ r ∈ fd.regions, ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hA_in_vals : ∀ r ∈ fd.regions, (A_in r).1 = A_in_dir r ++ A_in_nest r)
    (hb : RetOutBundleDag fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hProjShr : ∀ r S_sym', (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
      absProjShrInputs (GF := GF) γt S_sym' (A_out r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap RetSymBLeafDag.shrRets)) ∗
        concreteProjShr γt r (adtShrSlotsAt r fd.retTy v_ret_llbc ++ llbcDagAdtShrSlotsAt r fd.retTy v_ret_llbc))
    (hL_shrs : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hL_inShrs : ∀ x ∈ inShrs, L' x.2.1 = L x.2.1)
    (hS_shrs : ∀ e ∈ shrs, ∃ hv, S' e.ℓ_out = some (e.u_pl, hv))
    (hS_sym_mem : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hS_sym_old : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId)
    {r : RegionVar} (hr : r ∈ fd.regions) (hr_ns : r ≠ staticRegion)
    {A_main : RegionAbs}
    (hA_vals : A_main.vals = (A_in r).1 ++ (A_out r).1)
    (hA_projs : A_main.projs = (A_in r).2 ++ (A_out r).2) :
    let isInner := fd.nestedInnerRegionsDag.contains r
    let projShrIn := if isInner then
      adtShrSlotsAt r fd.retTy v_ret_llbc ++ llbcDagAdtShrSlotsAt r fd.retTy v_ret_llbc
      else adtShrSlotsAt r fd.retTy v_ret_llbc
    let projShrOut := if isInner then
      (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2
      else (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2
    let shrs_r := (shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)
    let inShrs_r := inShrs.filter fun x => x.1 == r
    let tok_rets := shrTokAt r shrRets
    let tok_shrs := (shrs.filter fun e => e.ρ == r).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)
    let tok_symIn := shrTokAt r (symBs.flatMap RetSymBLeafDag.shrRets)
    let tok_args := shrTokAt r allShrs
    let tok_inShrs := (inShrs.filter fun x => x.1 == r).map fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)
    let tok_symOut := shrTokAt r symShrs
    (absProjShrInputs (GF := GF) γt S_sym' A_main.projs ⊢
      rawShrTokBag γt tok_symIn ∗ concreteProjShr γt r projShrIn) ∧
    (rawShrTokBag (GF := GF) γt tok_symOut ∗ concreteProjShr γt r projShrOut ⊢
      absProjShrOutputs γt S_sym' A_main.projs) ∧
    (∀ ℓ, ((shrFoldNested shrs_r) ℓ).isSome = Bool.true → A_main.containsLoanShr ℓ = Bool.true) ∧
    (∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = A_main.containsTopBorrowShrRes ℓ) ∧
    tok_rets.Perm (tok_shrs ++ tok_symIn) ∧
    tok_args.Perm (tok_inShrs ++ tok_symOut) ∧
    (shrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_shrs) ∧
    (inShrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_inShrs) ∧
    (∀ x ∈ shrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv)) ∧
    (∀ x ∈ inShrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv)) := by
  intro isInner projShrIn projShrOut shrs_r inShrs_r tok_rets tok_shrs tok_symIn tok_args
    tok_inShrs tok_symOut
  have hpin_r := hin_dag r hr
  have hclean_in := projInputsDag_vals_clean hpin_r
  have hno_pl_in : ∀ p ∈ (A_in r).2, p.isProjLoans = Bool.false := fun p hp => by
    obtain ⟨σ, τ, rfl⟩ := projInputsDag_projs_projBorrows hpin_r p hp
    rfl
  have hno_pb_out : ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ (A_out r).2 → False := fun σ τ R hp => by
    obtain ⟨b, _, _, _, hpeq⟩ := (hb.symB_projs_mem r (.projBorrows σ τ R)).mp hp
    cases hpeq
  have hps_in' : absProjShrInputs (GF := GF) γt S_sym' A_main.projs ⊢
      rawShrTokBag γt tok_symIn ∗ concreteProjShr γt r projShrIn := by
    rw [hA_projs]
    refine (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') (A_in r).2 (A_out r).2).mp.trans ?_
    rw [absProjShrInputs_of_noProjLoans hno_pl_in]
    refine BI.emp_sep.mp.trans ?_
    have hps := hProjShr r S_sym' hS_sym_mem
    by_cases his : isInner = Bool.true
    · have hpsi : projShrIn = adtShrSlotsAt r fd.retTy v_ret_llbc ++ llbcDagAdtShrSlotsAt r fd.retTy v_ret_llbc := by
        dsimp only [projShrIn]; simp [his]
      rw [hpsi]; exact hps
    · have hni_nm : r ∉ fd.nestedInnerRegionsDag := fun hm => his (List.contains_iff_mem.mpr hm)
      have hnil := (not_inner_vanish_ret (v_llbc := v_ret_llbc) (collectNestedOuterRegionsDag_empty_of_not_inner hr hni_nm).2).2.1
      have hpsi : projShrIn = adtShrSlotsAt r fd.retTy v_ret_llbc ++ llbcDagAdtShrSlotsAt r fd.retTy v_ret_llbc := by
        have h0 : projShrIn = adtShrSlotsAt r fd.retTy v_ret_llbc := by dsimp only [projShrIn]; simp [his]
        rw [h0, hnil, List.append_nil]
      rw [hpsi]; exact hps
  have hps_out' : rawShrTokBag (GF := GF) γt tok_symOut ∗ concreteProjShr γt r projShrOut ⊢
      absProjShrOutputs γt S_sym' A_main.projs := by
    have hps0 : rawShrTokBag (GF := GF) γt tok_symOut ∗ concreteProjShr γt r projShrOut ⊢
        absProjShrOutputs γt S_sym (A_in r).2 := by
      by_cases his : isInner = Bool.true
      · have hpso : projShrOut = (fd.params.zip arg_llbcs).flatMap fun q =>
            adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2 := by
          dsimp only [projShrOut]; simp [his]
        rw [hpso]; exact h_projShr r _ _ _ _ hpin_r
      · have hni_nm : r ∉ fd.nestedInnerRegionsDag := fun hm => his (List.contains_iff_mem.mpr hm)
        have hct := (collectNestedOuterRegionsDag_empty_of_not_inner hr hni_nm).1
        have hflat_eq' : (fd.params.zip arg_llbcs).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) =
            (fd.params.zip arg_llbcs).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2) := by
          simp only [List.flatMap_def]
          congr 1
          exact List.map_congr_left fun q hq => by
            rw [(not_inner_vanish_ty (hct q.1 (List.of_mem_zip hq).1)).2.1 q.2, List.append_nil]
        have hpso : projShrOut = (fd.params.zip arg_llbcs).flatMap fun q =>
            adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2 := by
          have h0 : projShrOut = (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 := by
            dsimp only [projShrOut]; simp [his]
          rw [h0, hflat_eq']
        rw [hpso]; exact h_projShr r _ _ _ _ hpin_r
    refine hps0.trans ?_
    refine (absProjShrOutputs_congr_symCtx_dag fun p hp _ => hS_sym_old r hr p hp).trans ?_
    rw [hA_projs]
    refine BI.sep_emp.mpr.trans ?_
    have hno_pb_out' : ∀ p ∈ (A_out r).2, p.isProjBorrows = Bool.false := fun p hp => by
      obtain ⟨b, _, _, _, rfl⟩ := (hb.symB_projs_mem r p).mp hp; rfl
    rw [← absProjShrOutputs_of_noProjBorrows hno_pb_out' (γt := γt) (S_sym := S_sym')]
    exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym') (A_in r).2 (A_out r).2).mpr
  have hqreq_dom : ∀ ℓ, ((shrFoldNested shrs_r) ℓ).isSome = Bool.true → A_main.containsLoanShr ℓ = Bool.true := by
    intro ℓ hls
    obtain ⟨x, hx, rfl⟩ := (shrFoldNested_isSome_iff shrs_r ℓ).mp hls
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have he_f := List.mem_filter.mp he
    dsimp only [RegionAbs.containsLoanShr]
    rw [List.any_eq_true]
    refine ⟨Val.loanShr e.ℓ_out e.v_in, ?_, by simp [Val.containsLoanShr]⟩
    rw [hA_vals]
    exact List.mem_append_right _ ((hb.mut_in r _).mpr (.inl ⟨e, he_f.1, beq_iff_eq.mp he_f.2, rfl⟩))
  have hfout_dom : ∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = A_main.containsTopBorrowShrRes ℓ := by
    intro ℓ
    have hdom := (h_inShr_dom r hr _ _ _ _ hpin_r ℓ)
    have h_in : (A_in r).1.any (Val.containsTopBorrowShrRes ℓ) =
        ((A_in_dir r ++ A_in_nest r).any (Val.containsBorrowShrRes ℓ)) := by
      rw [hA_in_vals r hr]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨w, hw, hwt⟩
        refine ⟨w, hw, Val.containsBorrowShrRes_of_containsTopBorrowShrRes hwt⟩
      · rintro ⟨w, hw, hwb⟩
        refine ⟨w, hw, ?_⟩
        have hno_ls : ∀ ℓ', Val.containsLoanShr ℓ' w = Bool.false := fun ℓ' =>
          Bool.eq_false_iff.mpr fun hc => by
            have h1 := (hclean_in w hw).1 ℓ'
            have h2 := Val.containsLoanShr_iff_countLoanShr_pos.mp hc
            have h3 := Val.findSharedLoan?_eq_none_iff.mp h1
            omega
        rw [Val.containsTopBorrowShrRes_eq_containsBorrowShrRes_of_no_loanShr hno_ls]
        exact hwb
    have h_out : (A_out r).1.any (Val.containsTopBorrowShrRes ℓ) = Bool.false := by
      rw [List.any_eq_false]
      intro w hw
      rcases (hb.mut_in r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        simp [Val.containsTopBorrowShrRes]
    have htop : A_main.containsTopBorrowShrRes ℓ = ((A_in_dir r ++ A_in_nest r).any (Val.containsBorrowShrRes ℓ)) := by
      dsimp only [RegionAbs.containsTopBorrowShrRes]
      rw [hA_vals, List.any_append, h_in, h_out, Bool.or_false]
    rw [htop]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hls
      obtain ⟨x, hx, rfl⟩ := (shrFoldNested_isSome_iff inShrs_r ℓ).mp hls
      have hxf := List.mem_filter.mp hx
      exact hdom.mpr ⟨x, hxf.1, beq_iff_eq.mp hxf.2, rfl⟩
    · intro hb_t
      obtain ⟨x, hx, hxr, rfl⟩ := hdom.mp hb_t
      exact (shrFoldNested_isSome_iff inShrs_r x.2.1).mpr
        ⟨x, List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hxr⟩, rfl⟩
  have hshrs_perm : tok_rets.Perm (tok_shrs ++ tok_symIn) := by
    have hp := (hb.shr_perm.filter fun x => x.1 == r).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)
    dsimp only [tok_rets, tok_shrs, tok_symIn, shrTokAt]
    refine hp.trans ?_
    rw [List.filter_append, List.map_append, List.filter_map, List.map_map]
    simp only [Function.comp_def]
    exact .rfl
  have hall_shrs_perm : tok_args.Perm (tok_inShrs ++ tok_symOut) := by
    have hp := (hperm.filter fun x => x.1 == r).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)
    dsimp only [tok_args, tok_inShrs, tok_symOut]
    rw [← shrTokAt_filter_nonStatic_eq hr_ns allShrs]
    dsimp only [shrTokAt]
    refine hp.trans ?_
    rw [List.filter_append, List.map_append, List.filter_map, List.map_map]
    simp only [Function.comp_def]
    exact .rfl
  have hmap_shrs' : shrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_shrs := by
    dsimp only [shrs_r, tok_shrs]
    rw [List.map_map]
    exact List.map_congr_left fun e he => by simp [hL_shrs e (List.mem_filter.mp he).1]
  have hmap_inShrs : inShrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_inShrs := by
    dsimp only [inShrs_r, tok_inShrs]
    exact List.map_congr_left fun x hx => by simp [hL_inShrs x (List.mem_filter.mp hx).1]
  have hS_shrs_f : ∀ x ∈ shrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv) := fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hS_shrs e (List.mem_filter.mp he).1
  have hS_in_f : ∀ x ∈ inShrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv) := fun x hx =>
    (hin_ok x (List.mem_filter.mp hx).1).2.2
  exact ⟨hps_in', hps_out', hqreq_dom, hfout_dom, hshrs_perm, hall_shrs_perm,
    hmap_shrs', hmap_inShrs, hS_shrs_f, hS_in_f⟩

private theorem bigSepL_mem_conseq {α : Type _} {P Q : α → IProp GF} :
    ∀ {xs : List α}, (∀ x ∈ xs, P x ⊢ Q x) → ([∗list] x ∈ xs, P x) ⊢ ([∗list] x ∈ xs, Q x)
  | [], _ => .rfl
  | x :: xs, h => by
    iintro ⟨Hx, Hxs⟩
    isplitl [Hx]; · iapply (h x (.head _)); iexact Hx
    · iapply (bigSepL_mem_conseq (fun y hy => h y (.tail _ hy))); iexact Hxs

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem wellTypedArgDag_projInputs_containsLoan {Ω : State} {regions : List RegionVar} :
    ∀ {aa : Bool} {v : Val} {τ : Ty},
      WellTypedArgDag Ω regions aa v τ →
      ∀ {ℓ : Loan}, v.containsLoan ℓ = Bool.true →
        Ω.containsLoan ℓ ∨
        ∃ r ∈ regions, τ.containsRegion r = Bool.true ∧
          ∀ aa' dir nest projs pipe,
            ProjInputDag Ω r aa' v τ dir nest projs pipe →
            ∃ w ∈ dir ++ nest, w.containsLoan ℓ = Bool.true := by
  intro aa v τ hw
  induction hw with
  | symbolic _ hpl _ _ =>
    intro ℓ hc; rw [val_containsLoan_false_of_isPlainVal_nl hpl] at hc; cases hc
  | pair _ _ ih₀ ih₁ =>
    intro ℓ hc
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · rcases ih₀ hc₀ with hΩ | ⟨r, hr, hreg, hfn⟩
      · exact .inl hΩ
      · refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg], fun aa' dir nest projs pipe hpi => ?_⟩
        cases hpi with
        | ignore hno => simp [Ty.containsRegion, hreg] at hno
        | pair hpi₀ _ =>
          obtain ⟨w, hw, hwc⟩ := hfn _ _ _ _ _ hpi₀
          refine ⟨w, ?_, hwc⟩
          simp only [List.mem_append] at hw ⊢
          exact hw.elim (fun h => .inl (.inl h)) (fun h => .inr (.inl h))
    · rcases ih₁ hc₁ with hΩ | ⟨r, hr, hreg, hfn⟩
      · exact .inl hΩ
      · refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg], fun aa' dir nest projs pipe hpi => ?_⟩
        cases hpi with
        | ignore hno => simp [Ty.containsRegion, hreg] at hno
        | pair _ hpi₁ =>
          obtain ⟨w, hw, hwc⟩ := hfn _ _ _ _ _ hpi₁
          refine ⟨w, ?_, hwc⟩
          simp only [List.mem_append] at hw ⊢
          exact hw.elim (fun h => .inl (.inr h)) (fun h => .inr (.inr h))
  | sumLeft _ _ ih₀ =>
    intro ℓ hc
    rcases ih₀ hc with hΩ | ⟨r, hr, hreg, hfn⟩
    · exact .inl hΩ
    · refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg], fun aa' dir nest projs pipe hpi => ?_⟩
      cases hpi with
      | ignore hno => simp [Ty.containsRegion, hreg] at hno
      | sumLeft hpi₀ _ => exact hfn _ _ _ _ _ hpi₀
  | sumRight _ _ ih₁ =>
    intro ℓ hc
    rcases ih₁ hc with hΩ | ⟨r, hr, hreg, hfn⟩
    · exact .inl hΩ
    · refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg], fun aa' dir nest projs pipe hpi => ?_⟩
      cases hpi with
      | ignore hno => simp [Ty.containsRegion, hreg] at hno
      | sumRight hpi₁ _ => exact hfn _ _ _ _ _ hpi₁
  | @shared _ _ ρ _ _ _ hmem hnoBor _ _ _ _ =>
    intro ℓ hc
    simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc
    refine .inr ⟨ρ, hmem, by simp [Ty.containsRegion], fun aa' dir nest projs pipe hpi => ?_⟩
    cases hpi with
    | ignore hno => simp [Ty.containsRegion] at hno
    | shared _ => exact ⟨_, List.mem_cons_self, by simp [Val.containsLoan]⟩
    | sharedOpaque _ _ hb _ => simp [hb] at hnoBor
    | sharedNested hb _ _ _ _ => simp [hb] at hnoBor
  | @sharedOpaque _ _ ρ_b _ _ _ _ _ hmem _ _ _ _ _ _ _ =>
    intro ℓ hc
    simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc
    refine .inr ⟨ρ_b, hmem, by simp [Ty.containsRegion], fun aa' dir nest projs pipe hpi => ?_⟩
    cases hpi with
    | ignore hno => simp [Ty.containsRegion] at hno
    | shared _ => exact ⟨_, List.mem_cons_self, by simp [Val.containsLoan]⟩
    | sharedOpaque _ _ _ _ =>
      exact ⟨_, by simp only [beq_self_eq_true, ↓reduceIte, List.append_nil, List.mem_singleton]; rfl,
        by simp [Val.containsLoan]⟩
    | sharedNested _ _ _ _ _ =>
      exact ⟨_, by simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append]; exact List.mem_cons_self,
        by simp [Val.containsLoan]⟩
  | @sharedNested _ _ ρ_b _ _ _ _ hmem _ _ _ _ _ _ =>
    intro ℓ hc
    simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc
    refine .inr ⟨ρ_b, hmem, by simp [Ty.containsRegion], fun aa' dir nest projs pipe hpi => ?_⟩
    cases hpi with
    | ignore hno => simp [Ty.containsRegion] at hno
    | shared _ => exact ⟨_, List.mem_cons_self, by simp [Val.containsLoan]⟩
    | sharedOpaque _ _ _ _ =>
      exact ⟨_, by simp only [beq_self_eq_true, ↓reduceIte, List.append_nil, List.mem_singleton]; rfl,
        by simp [Val.containsLoan]⟩
    | sharedNested _ _ _ _ _ =>
      exact ⟨_, by simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append]; exact List.mem_cons_self,
        by simp [Val.containsLoan]⟩
  | @«mut» _ _ _ ρ _ hmem hnoBor hpl _ _ =>
    intro ℓ hc
    simp only [Val.containsLoan, beq_iff_eq,
      val_containsLoan_false_of_isPlainVal_nl hpl, Bool.or_false] at hc
    subst hc
    refine .inr ⟨ρ, hmem, by simp [Ty.containsRegion], fun aa' dir nest projs pipe hpi => ?_⟩
    cases hpi with
    | ignore hno => simp [Ty.containsRegion] at hno
    | «mut» _ =>
      cases aa' <;> exact ⟨_, List.mem_cons_self, by simp [Val.containsLoan]⟩
    | mutNested hb _ _ _ => simp [hb] at hnoBor
  | @mutNested _ _ _ ρ' _ hmem _ _ hnoSelf _ ih_in =>
    intro ℓ hc
    simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hc_in
    · refine .inr ⟨ρ', hmem, by simp [Ty.containsRegion], fun aa' dir nest projs pipe hpi => ?_⟩
      cases hpi with
      | ignore hno => simp [Ty.containsRegion] at hno
      | «mut» _ =>
        cases aa' <;> exact ⟨_, List.mem_cons_self, by simp [Val.containsLoan]⟩
      | mutNested _ _ _ _ =>
        cases aa' <;>
          exact ⟨_, by simp only [beq_self_eq_true, Bool.not_true, Bool.not_false, Bool.and_true,
            Bool.and_false, ↓reduceIte]; exact List.mem_cons_self,
            by simp [Val.containsLoan]⟩
    · rcases ih_in hc_in with hΩ | ⟨r, hr, hreg, hfn⟩
      · exact .inl hΩ
      · have hne : r ≠ ρ' := fun heq => by rw [heq, hnoSelf] at hreg; cases hreg
        refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg], fun aa' dir nest projs pipe hpi => ?_⟩
        cases hpi with
        | ignore hno => simp [Ty.containsRegion, hreg] at hno
        | «mut» _ => exact absurd rfl hne
        | mutNested _ _ _ hpi_in =>
          obtain ⟨w, hw, hwc⟩ := hfn _ _ _ _ _ hpi_in
          refine ⟨w, ?_, hwc⟩
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          exact hw
  | symProj _ _ _ _ _ _ _ => intro _ hc; simp [Val.containsLoan] at hc
  | symProjInner _ _ _ _ _ _ => intro _ hc; simp [Val.containsLoan] at hc
  | staticShared _ _ hloan _ _ _ _ =>
    intro ℓ hc
    simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc
    exact .inl (State.containsLoan_of_containsLoanShr
      ((State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))))
  | staticMut _ hA _ hloan hpl _ _ _ =>
    intro ℓ hc
    simp only [Val.containsLoan, beq_iff_eq,
      val_containsLoan_false_of_isPlainVal_nl hpl, Bool.or_false] at hc
    subst hc
    refine .inl (.inr ⟨_, hA, ?_⟩)
    simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
    exact .inl ⟨_, hloan, by simp [Val.containsLoan]⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem wellTypedArgsDag_projInputs_containsLoan {Ω : State} {regions : List RegionVar} :
    ∀ {vs : List Val} {τs : List Ty},
      WellTypedArgsDag Ω regions vs τs →
      ∀ {v : Val}, v ∈ vs → ∀ {ℓ : Loan}, v.containsLoan ℓ = Bool.true →
        Ω.containsLoan ℓ ∨
        ∃ r ∈ regions, ∀ dir nest projs pipe,
          ProjInputsDag Ω r vs τs dir nest projs pipe →
          ∃ w ∈ dir ++ nest, w.containsLoan ℓ = Bool.true := by
  intro vs τs hws
  induction hws with
  | nil => intro _ hv; cases hv
  | cons hd _ ih =>
    intro v hv ℓ hc
    rcases List.mem_cons.mp hv with rfl | hv'
    · rcases wellTypedArgDag_projInputs_containsLoan hd hc with hΩ | ⟨r, hr, _, hfn⟩
      · exact .inl hΩ
      · refine .inr ⟨r, hr, fun dir nest projs pipe hps => ?_⟩
        cases hps with
        | cons hp₀ _ =>
          obtain ⟨w, hw, hwc⟩ := hfn _ _ _ _ _ hp₀
          refine ⟨w, ?_, hwc⟩
          simp only [List.mem_append] at hw ⊢
          exact hw.elim (fun h => .inl (.inl h)) (fun h => .inr (.inl h))
    · rcases ih hv' hc with hΩ | ⟨r, hr, hfn⟩
      · exact .inl hΩ
      · refine .inr ⟨r, hr, fun dir nest projs pipe hps => ?_⟩
        cases hps with
        | cons _ hp_tl =>
          obtain ⟨w, hw, hwc⟩ := hfn _ _ _ _ hp_tl
          refine ⟨w, ?_, hwc⟩
          simp only [List.mem_append] at hw ⊢
          exact hw.elim (fun h => .inl (.inr h)) (fun h => .inr (.inr h))

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem valShrNodes_false_of_no_findSharedLoan? :
    ∀ {w : Val}, (∀ ℓ, w.findSharedLoan? ℓ = none) → ∀ ℓ p, ¬ valShrNodes w ℓ p := by
  intro w
  induction w with
  | loanShr ℓ₀ w₀ _ =>
    intro h _ _; have h0 := h ℓ₀; simp [Val.findSharedLoan?] at h0
  | pair a b iha ihb =>
    intro h ℓ p hn
    have ha : ∀ ℓ', a.findSharedLoan? ℓ' = none := fun ℓ' => by
      have h0 := h ℓ'; simp only [Val.findSharedLoan?] at h0
      cases hfa : a.findSharedLoan? ℓ' <;> simp_all
    have hb : ∀ ℓ', b.findSharedLoan? ℓ' = none := fun ℓ' => by
      have h0 := h ℓ'; simp only [Val.findSharedLoan?] at h0
      cases hfa : a.findSharedLoan? ℓ' <;> simp_all
    rcases hn with ⟨q, _, hna⟩ | ⟨q, _, hnb⟩
    · exact iha ha ℓ q hna
    · exact ihb hb ℓ q hnb
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    intro h ℓ p ⟨q, _, hn⟩
    exact ih (fun ℓ' => by simpa [Val.findSharedLoan?] using h ℓ') ℓ q hn
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro _ _ _ hn; cases hn

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem valShrTriples_false_of_no_findSharedLoan? :
    ∀ {w : Val}, (∀ ℓ, w.findSharedLoan? ℓ = none) → ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ := by
  intro w
  induction w with
  | loanShr ℓ₀ w₀ _ =>
    intro h _ _ _; have h0 := h ℓ₀; simp [Val.findSharedLoan?] at h0
  | pair a b iha ihb =>
    intro h ℓs p ℓ ht
    have ha : ∀ ℓ', a.findSharedLoan? ℓ' = none := fun ℓ' => by
      have h0 := h ℓ'; simp only [Val.findSharedLoan?] at h0
      cases hfa : a.findSharedLoan? ℓ' <;> simp_all
    have hb : ∀ ℓ', b.findSharedLoan? ℓ' = none := fun ℓ' => by
      have h0 := h ℓ'; simp only [Val.findSharedLoan?] at h0
      cases hfa : a.findSharedLoan? ℓ' <;> simp_all
    rcases ht with hta | htb
    · exact iha ha ℓs p ℓ hta
    · exact ihb hb ℓs p ℓ htb
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    intro h ℓs p ℓ ht
    exact ih (fun ℓ' => by simpa [Val.findSharedLoan?] using h ℓ') ℓs p ℓ ht
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro _ _ _ _ ht; cases ht

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem perm_buildDagAbsList_main_vals_symBs
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeProjs mainProjs : RegionVar → List AbsProj}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hin_clean : ∀ r ∈ regions, ∀ w ∈ (A_in r).1, valAllSymBs w = []) :
    (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      (fun _ => []) pipeProjs (fun r => (A_in r).1 ++ (A_out r).1) mainProjs
      pipeChildTys outerEdgeTys outlEdgeTys noPureShr).flatMap
      (fun A => A.vals.flatMap valAllSymBs) =
      regions.flatMap fun r => (A_out r).1.flatMap valAllSymBs := by
  dsimp only [buildDagAbsList]
  have hgen : ∀ (rs : List RegionVar),
      (∀ r ∈ rs, ∀ w ∈ (A_in r).1, valAllSymBs w = []) →
      (rs.flatMap fun ρ =>
        let id_main := (lookupDagAbsId? (absIds.zip regions) ρ).getD 0
        let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
          (lookupDagAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
        let outlEdgesOut := (regions.filter (fun r_long => (outlivesChildrenFor regions nestedInner outerOf outlives r_long).contains ρ)).filterMap
          fun r_long => (lookupDagAbsId? (absIds.zip regions) r_long).map fun id_long => (id_long, outlEdgeTys ρ r_long)
        let mainWaitsOutl := (outlivesChildrenFor regions nestedInner outerOf outlives ρ).filterMap
          (lookupDagAbsId? (absIds.zip regions))
        if nestedInner.contains ρ then
          let id_pipe := (lookupDagAbsId? (pipeIds.zip nestedInner) ρ).getD 0
          let pipeWaits := ((outerOf ρ).filter (fun ρ' => regions.contains ρ')).filterMap
            (lookupDagAbsId? (absIds.zip regions))
          [{ absId := id_pipe, regions := [ρ], vals := [], projs := pipeProjs ρ,
             waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
           { absId := id_main, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1, projs := mainProjs ρ,
             waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr }]
        else
          [{ absId := id_main, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1, projs := mainProjs ρ,
             waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr }] :
        List RegionAbs).flatMap (fun A => A.vals.flatMap valAllSymBs) =
      rs.flatMap fun r => (A_out r).1.flatMap valAllSymBs := by
    intro rs hrs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have hin_nil : (A_in r).1.flatMap valAllSymBs = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => hrs r (.head _) w hw
      rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons, ih (fun q hq => hrs q (.tail _ hq))]
      congr 1
      split <;> simp [List.flatMap_append, hin_nil]
  exact hgen regions hin_clean

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem dag_A_main_childOutTys_eq
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlChildren : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (houter_eq : outerOf = outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy)
    (houtl_eq : outlChildren = outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf fd.outlives)
    (_hndR : fd.regions.Nodup) (_hndNI : fd.nestedInnerRegionsDag.Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hlenP : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hedge_outer : ∀ ρ ∈ fd.regions, ∀ r_in ∈ fd.nestedInnerRegionsDag, ρ ∈ outerOf r_in →
      outerEdgeTys ρ r_in = fd.dagOuterEdgeDataTysAt ρ r_in)
    (hedge_outl : ∀ ρ ∈ fd.regions, ∀ r_long ∈ fd.regions, ρ ∈ outlChildren r_long →
      outlEdgeTys ρ r_long = fd.remEdgeSlotTysFor ρ r_long)
    {r : RegionVar} (hr : r ∈ fd.regions) :
    let nestedInner := fd.nestedInnerRegionsDag
    let mainPairs := absIds.zip fd.regions
    let pipePairs := pipeIds.zip nestedInner
    let id_main := (lookupDagAbsId? mainPairs r).getD 0
    let id_pipe := (lookupDagAbsId? pipePairs r).getD 0
    let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap
      fun r_in => (lookupDagAbsId? pipePairs r_in).map fun id_p => (id_p, outerEdgeTys r r_in)
    let outlEdgesOut := (fd.regions.filter (fun r_long => (outlChildren r_long).contains r)).filterMap
      fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys r r_long)
    let A_main : RegionAbs :=
      { absId := id_main, regions := [r], vals := mainVals r, projs := mainProjs r,
        waitsOn := if nestedInner.contains r then id_pipe :: (outlChildren r).filterMap (lookupDagAbsId? mainPairs)
          else (outlChildren r).filterMap (lookupDagAbsId? mainPairs),
        edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr }
    let _ := (buildDagAbsList fd.regions nestedInner absIds pipeIds outerOf fd.outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr)
    A_main.childOutTys = fd.outerChildDataTysDagAt r := by
  intro nestedInner mainPairs pipePairs id_main id_pipe nestEdgesOut outlEdgesOut A_main _
  subst houter_eq houtl_eq
  have h1 : nestEdgesOut.flatMap Prod.snd =
      (nestedInner.filter fun ρ_in =>
        (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy ρ_in).contains r).flatMap
        (fun ρ_in => Ty.nestedMutInnerDataTysForOuterDag r ρ_in fd.retTy) :=
    filterMap_pair_snd_flatMap _ (lookupDagAbsId? pipePairs) (outerEdgeTys r)
      (fun ρ_in => Ty.nestedMutInnerDataTysForOuterDag r ρ_in fd.retTy)
      (fun ρ_in hρ_in => by
        have hm := List.mem_filter.mp hρ_in
        obtain ⟨id, hlk, _⟩ := lookupDagAbsId?_some_of_mem_dag hlenP hm.1
        rw [hlk]; rfl)
      (fun ρ_in hρ_in => by
        have hm := List.mem_filter.mp hρ_in
        exact hedge_outer r hr ρ_in hm.1 (List.contains_iff_mem.mp hm.2))
  have h2 : outlEdgesOut.flatMap Prod.snd =
      (fd.regions.filter fun r_long =>
        (outlivesChildrenFor fd.regions nestedInner
          (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives r_long).contains r).flatMap
        (fun r_long => fd.remEdgeSlotTysFor r r_long) :=
    filterMap_pair_snd_flatMap _ (lookupDagAbsId? mainPairs) (outlEdgeTys r)
      (fun r_long => fd.remEdgeSlotTysFor r r_long)
      (fun r_long hrl => by
        obtain ⟨id, hlk, _⟩ := lookupDagAbsId?_some_of_mem_dag hlenA (List.mem_filter.mp hrl).1
        rw [hlk]; rfl)
      (fun r_long hrl => by
        have hm := List.mem_filter.mp hrl
        exact hedge_outl r hr r_long hm.1 (List.contains_iff_mem.mp hm.2))
  dsimp only [RegionAbs.childOutTys, A_main, FunDecl.outerChildDataTysDagAt, nestedInner,
    FunDecl.nestedInnerRegionsDag] at h1 h2 ⊢
  rw [List.flatMap_append, h1, h2]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem mem_pairRegionsWithDagBacks_fst {E : LeanDev.ITree.Effect} :
    ∀ (rs nestedInner : List RegionVar) (bs : List (BackClosure E)) {entry},
      entry ∈ pairRegionsWithDagBacks rs nestedInner bs → entry.1 ∈ rs
  | [], _, _, _, h => by simp [pairRegionsWithDagBacks] at h
  | r :: rs, nestedInner, bs, entry, h => by
    dsimp only [pairRegionsWithDagBacks] at h
    split at h
    · rcases bs with _ | ⟨bp, _ | ⟨bm, rest⟩⟩
      · cases h
      · cases h
      · rcases List.mem_cons.mp h with rfl | htl
        · exact .head _
        · exact .tail _ (mem_pairRegionsWithDagBacks_fst rs nestedInner rest htl)
    · rcases bs with _ | ⟨bm, rest⟩
      · cases h
      · rcases List.mem_cons.mp h with rfl | htl
        · exact .head _
        · exact .tail _ (mem_pairRegionsWithDagBacks_fst rs nestedInner rest htl)

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem find?_muts_eq_some_of_nodup
    {muts : List RetMutLeafDag} (hnd : (muts.map RetMutLeafDag.ℓ_out).Nodup)
    {m : RetMutLeafDag} (hm : m ∈ muts) :
    muts.find? (fun m' => m'.ℓ_out == m.ℓ_out) = some m := by
  induction muts with
  | nil => cases hm
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · simp
    · have hne : hd.ℓ_out ≠ m.ℓ_out := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
      simp [beq_false_of_ne hne, ih hnd.2 htl]

end DagFinalHelpers

/-! ## Section 2: `dag_call_post_hook` -/

section DagCallPostHookProof

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem outerRegionsOfInnerDagTys_eq_fd (fd : FunDecl) (r : RegionVar) :
    outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy r = fd.outerRegionsOfInnerDag r := by
  simp [FunDecl.outerRegionsOfInnerDag, outerRegionsOfInnerDagTys, outerRegionsOfInnerDag, List.flatMap_map]

@[reducible] private def dagPipeAbs (fd : FunDecl) (absIds pipeIds : List AbsId)
    (P_in P_out : RegionVar → List AbsProj) (pipeChildTys : RegionVar → List DataTy)
    (noPureShr : Bool) (r : RegionVar) : RegionAbs :=
  let nestedInner := fd.nestedInnerRegionsDag
  let mainPairs := absIds.zip fd.regions
  let pipePairs := pipeIds.zip nestedInner
  let id_pipe := (lookupDagAbsId? pipePairs r).getD 0
  let id_main := (lookupDagAbsId? mainPairs r).getD 0
  let pipeWaits := ((outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy r).filter
    (fun ρ' => fd.regions.contains ρ')).filterMap (lookupDagAbsId? mainPairs)
  { absId := id_pipe, regions := [r], vals := [], projs := P_in r ++ P_out r,
    waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys r)], noPureShr := noPureShr }

@[reducible] private def dagMainAbs (fd : FunDecl) (absIds pipeIds : List AbsId)
    (A_in A_out : RegionVar → List Val × List AbsProj)
    (outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool) (r : RegionVar) : RegionAbs :=
  let nestedInner := fd.nestedInnerRegionsDag
  let outerOf := outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy
  let outlChildren := outlivesChildrenFor fd.regions nestedInner outerOf fd.outlives
  let mainPairs := absIds.zip fd.regions
  let pipePairs := pipeIds.zip nestedInner
  let id_main := (lookupDagAbsId? mainPairs r).getD 0
  let id_pipe := (lookupDagAbsId? pipePairs r).getD 0
  let mainWaitsOutl := (outlChildren r).filterMap (lookupDagAbsId? mainPairs)
  let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap
    fun r_in => (lookupDagAbsId? pipePairs r_in).map fun id_p => (id_p, outerEdgeTys r r_in)
  let outlEdgesOut := (fd.regions.filter (fun r_long => (outlChildren r_long).contains r)).filterMap
    fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys r r_long)
  { absId := id_main, regions := [r], vals := (A_in r).1 ++ (A_out r).1,
    projs := (A_in r).2 ++ (A_out r).2,
    waitsOn := if nestedInner.contains r then id_pipe :: mainWaitsOutl else mainWaitsOutl,
    edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr }

private theorem dag_pipe_entry_entails
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {Ω_n : State} {fd : FunDecl} {absIds pipeIds : List AbsId}
    {argVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {A_in_dir A_in_nest : RegionVar → List Val} {A_in_projs : RegionVar → List AbsProj}
    {P_in P_out : RegionVar → List AbsProj}
    {A_out : RegionVar → List Val × List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafDag} {shrs : List RetShrLeafDag}
    {syms : List RetSymLeafDag} {symBs : List RetSymBLeafDag}
    {pipeChildTys : RegionVar → List DataTy} {noPureShr : Bool}
    {dirBorLoans nestEmpLoans : List Loan}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    (hCtxWF' : UniversalNestedCtxWF ctx')
    (hctx'_eq : ctx' = callDagCtxExt ctx resBor resLoan remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr L' fd absIds pipeIds dirBorLoans nestEmpLoans muts)
    (hndR : fd.regions.Nodup) (hlenA : absIds.length = fd.regions.length)
    (hfinds :
      (∀ r ∈ fd.regions,
        let aid_m := (lookupDagAbsId? (absIds.zip fd.regions) r).getD 0
        (pipeIds.zip fd.nestedInnerRegionsDag).find? (fun p => p.1 == aid_m) = none ∧
        (absIds.zip fd.regions).find? (fun p => p.1 == aid_m) = some (aid_m, r)) ∧
      (∀ r ∈ fd.nestedInnerRegionsDag,
        let aid_p := (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0
        (pipeIds.zip fd.nestedInnerRegionsDag).find? (fun p => p.1 == aid_p) = some (aid_p, r) ∧
        (absIds.zip fd.regions).find? (fun p => p.1 == aid_p) = none))
    (_hlen_llbcs : fd.params.length = arg_llbcs.length)
    (h_pend : ∀ r ∈ fd.regions,
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagPendingLoansAt r q.1.2 q.2) =
        (P_in r).filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
      (∀ p ∈ P_in r, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]))
    (hb : RetOutBundleDag fd.retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hL_pipe : ∀ r ∈ fd.regions, ∀ p ∈ P_in r, ∀ ℓ τ R, p = .pendingProjLoans ℓ τ R →
      L' ℓ = L ℓ ∧ ctx'.resBor ℓ = resBor (L' ℓ))
    (hnoPure_eq : ∀ r ∈ fd.regions, noPureShr = (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))
    (hpure_call : ∀ r ∈ fd.regions, ITree.Iris.pureShrM GF Eff = Bool.true →
      noPureShr = Bool.false → (!fd.emitBack && !fd.hasNonStaticMutSignature) = Bool.true)
    (hpipe_child : ∀ ρ ∈ fd.nestedInnerRegionsDag, pipeChildTys ρ = fd.remSlotTysFor ρ)
    (hq_empty : ∀ r ∈ fd.nestedInnerRegionsDag,
      let A_p := dagPipeAbs fd absIds pipeIds P_in P_out pipeChildTys noPureShr r
      fracsReq' A_p.absId = FracMap.empty ∧ fracsOut' A_p.absId = FracMap.empty)
    {r : RegionVar} (hr : r ∈ fd.regions) (hr_ns : r ≠ staticRegion)
    (hni : fd.nestedInnerRegionsDag.contains r = Bool.true)
    {bp : BackClosure Eff} (hback_p : ρ_abs.getBack (dagPipeAbs fd absIds pipeIds P_in P_out pipeChildTys noPureShr r).absId = some bp) :
    let _ := (argVals, arg_hvs, Ω_n, A_in_dir, A_in_nest, A_in_projs)
    let A_pipe := dagPipeAbs fd absIds pipeIds P_in P_out pipeChildTys noPureShr r
    let outerParents := ((outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy r).filter
      (fun ρ' => fd.regions.contains ρ')).map (fun ρ' => (ρ', (fd.dagOuterEdgeDataTysAt ρ' r).length))
    ConcreteAbsInterpDagPipeG (GF := GF) γt E resBor resLoan remAbs outerChildEdge
      remAbsShr outerChildEdgeShr r
      (llbcDagPendingLoansListAt r fd.params arg_llbcs)
      outerParents
      (llbcDagPendingBorrowsAt r fd.retTy v_ret_llbc)
      (fd.remSlotTysFor r).length
      bp (!fd.emitBack && !fd.hasNonStaticMutSignature) ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' A_pipe.absId) (fracsOut' A_pipe.absId)
        A_pipe [] [] [] [] := by
  intro _ A_pipe outerParents
  subst hctx'_eq
  have hr_ni : r ∈ fd.nestedInnerRegionsDag := List.contains_iff_mem.mp hni
  have hfp := hfinds.2 r hr_ni
  have ⟨hq_eq, hf_eq⟩ := hq_empty r hr_ni
  have hpend_r := h_pend r hr
  have hpend_eq : llbcDagPendingLoansListAt r fd.params arg_llbcs =
      (P_in r).filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) := by
    rw [llbcDagPendingLoansListAt_eq_flatMap r fd.params arg_llbcs]
    exact hpend_r.1
  have hP_len : (P_in r).length = (llbcDagPendingLoansListAt r fd.params arg_llbcs).length := by
    rw [hpend_eq]
    have hfm_len : ∀ (ps : List AbsProj),
        (∀ q ∈ ps, ∃ ℓ τ_in, q = .pendingProjLoans ℓ τ_in [r]) →
        (ps.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none)).length = ps.length := by
      intro ps hps; induction ps with
      | nil => rfl
      | cons q qs ih =>
        obtain ⟨ℓ, τ_in, rfl⟩ := hps q (.head _)
        simp only [List.filterMap_cons, List.length_cons]
        exact congrArg Nat.succ (ih fun x hx => hps x (.tail _ hx))
    exact (hfm_len (P_in r) hpend_r.2).symm
  have hP_spec : ∀ (p : AbsProj) (kp : LLBC.Loan × Ty),
      (p, kp) ∈ (P_in r).zip (llbcDagPendingLoansListAt r fd.params arg_llbcs) →
      ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] ∧ kp = (L' ℓ, τ) ∧
        (callDagCtxExt ctx resBor resLoan remAbs outerChildEdge outlEdge
          remAbsShr outerChildEdgeShr outlEdgeShr L' fd absIds pipeIds dirBorLoans nestEmpLoans muts).resBor ℓ =
          resBor (L' ℓ) := by
    intro p kp hpk
    have haux : ∀ (ps : List AbsProj),
        (∀ q ∈ ps, ∃ ℓ τ_in, q = .pendingProjLoans ℓ τ_in [r]) →
        ∀ q kp', (q, kp') ∈ ps.zip (ps.filterMap fun q =>
          match q with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) →
          ∃ ℓ τ, q = .pendingProjLoans ℓ τ [r] ∧ kp' = (L ℓ, τ) := by
      intro ps hps; induction ps with
      | nil => intro _ _ hm; cases hm
      | cons q qs ih =>
        intro q' kp' hm
        obtain ⟨ℓ₀, τ₀, rfl⟩ := hps q (.head _)
        simp only [List.filterMap_cons, List.zip_cons_cons, List.mem_cons] at hm
        rcases hm with h_eq | h_tl
        · cases h_eq; exact ⟨ℓ₀, τ₀, rfl, rfl⟩
        · exact ih (fun x hx => hps x (.tail _ hx)) q' kp' h_tl
    rw [hpend_eq] at hpk
    obtain ⟨ℓ, τ, rfl, rfl⟩ := haux (P_in r) hpend_r.2 p kp hpk
    have hmem_p : AbsProj.pendingProjLoans ℓ τ [r] ∈ P_in r := (List.of_mem_zip hpk).1
    obtain ⟨hL_eq, hrb_eq⟩ := hL_pipe r hr _ hmem_p ℓ τ [r] rfl
    exact ⟨ℓ, τ, rfl, by rw [hL_eq], hrb_eq⟩
  have hctx_resLoan : ∀ m ∈ muts,
      (callDagCtxExt ctx resBor resLoan remAbs outerChildEdge outlEdge
        remAbsShr outerChildEdgeShr outlEdgeShr L' fd absIds pipeIds dirBorLoans nestEmpLoans muts).resLoan m.ℓ_out =
        resLoan m.ℓ_pl := fun m hm => by
    dsimp only [callDagCtxExt]; rw [find?_muts_eq_some_of_nodup hb.muts_nodup hm]
  iintro Hpipe
  iapply (concreteAbsInterpDagPipeG_to_ownAbsEntry (hCtxWF' := hCtxWF') (hndR := hndR) (hlenA := hlenA)
    (hr_ns := hr_ns)
    (pipeIds := pipeIds) (A_pipe := A_pipe) (P_in_r := P_in r) (muts := muts) (r := r)
    (remAbs := remAbs) (remAbsShr := remAbsShr)
    (hA_eq := by
      dsimp only [A_pipe, dagPipeAbs]
      rw [hb.pipe_projs_eq r, hpipe_child r hr_ni, hnoPure_eq r hr, outerRegionsOfInnerDagTys_eq_fd])
    (hpure := fun hp hnp => hpure_call r hr hp (by
      have hnp' : noPureShr = Bool.false := hnp
      exact (hnoPure_eq r hr).symm ▸ hnp'))
    (hback_p := hback_p) (hqreq_pipe := hq_eq) (hfout_pipe := hf_eq)
    (hP_in_len := hP_len) (hP_in_spec := hP_spec) (hctx_resLoan := hctx_resLoan)
    (hctx_cons_p := by dsimp only [callDagCtxExt, A_pipe, dagPipeAbs]; rw [hfp.1])
    (hctx_child_p := by dsimp only [callDagCtxExt, A_pipe, dagPipeAbs]; rw [hfp.1]; simp)
    (hctx_rem_p := fun v => by dsimp only [callDagCtxExt, A_pipe, dagPipeAbs]; rw [hfp.1]; simp)
    (hctx_remShr_p := by dsimp only [callDagCtxExt, A_pipe, dagPipeAbs]; rw [hfp.1]; simp)
    (hctx_outer := fun ρ' hρ' => by
      have hρ'_reg : ρ' ∈ fd.regions := List.contains_iff_mem.mp (List.mem_filter.mp hρ').2
      have hρ'_outer : ρ' ∈ outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy r := by
        rw [outerRegionsOfInnerDagTys_eq_fd]
        exact (List.mem_filter.mp hρ').1
      have hfm_ρ' := hfinds.1 ρ' hρ'_reg
      dsimp only [callDagCtxExt, A_pipe, dagPipeAbs]
      rw [hfm_ρ'.1, hfm_ρ'.2, hfp.1]
      exact ⟨by simp [hρ'_outer], fun _ => .rfl, .rfl⟩))
  rw [hb.pipe_llbc_eq r]
  dsimp only [outerParents]
  rw [outerRegionsOfInnerDagTys_eq_fd]
  iexact Hpipe

private theorem dag_main_of_specs
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {r : RegionVar} {isInner : Bool} {id_pipe : AbsId}
    {A : RegionAbs} {ps_dir ps_nest : List Val}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {remPipeLen : Nat} {outlInEdges : List (RegionVar × Nat)} {outlInIds : List AbsId}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projMutOut_dir projMutOut_nestConc projMutOut_nestSym projShrOut : List (Ty × LLBC.Val)}
    {nestOutTargets outlOutTargets : List (RegionVar × Nat)}
    {nestOutIds outlOutIds : List AbsId}
    {shrs_r inShrs_r : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {tok_rets tok_shrs tok_symIn tok_args tok_inShrs tok_symOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {srcSlotTys : List DataTy} {b_main : BackClosure Eff} {pureShr : Bool}
    (hns : A.isStatic = Bool.false)
    (hpure : ITree.Iris.pureShrM GF Eff = Bool.true → A.noPureShr = Bool.false → pureShr = Bool.true)
    (hback_f : ρ_abs.getBack A.absId = some
      (let srcTys := srcSlotTys ++ A.childOutTys
       let tgtTys := A.allOutSlotData.map Prod.snd ++ A.childOutTys
       if srcTys == tgtTys then b_main else wrapNestedMainBack srcTys tgtTys b_main))
    (hno_triples : ∀ w ∈ A.vals, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ)
    (hqreq_eq : fracsReq' A.absId = shrFoldNested shrs_r)
    (hfout_eq : fracsOut' A.absId = shrFoldNested inShrs_r)
    (hEdges :
      (A.waitsOn = (if isInner then [id_pipe] else []) ++ outlInIds) ∧
      (isInner = Bool.true →
        (ctx'.edgeChildTys id_pipe A.absId).length = remPipeLen ∧
        (∀ xs, remAbs r xs ⊣⊢ ctx'.remAbs id_pipe A.absId xs) ∧
        (remAbsShr r ⊣⊢ ctx'.remAbsShr id_pipe A.absId)) ∧
      List.Forall₂ (fun p pid =>
        (ctx'.edgeChildTys pid A.absId).length = p.2 ∧
        ∀ xs, outlEdge p.1 r xs ⊣⊢ ctx'.remAbs pid A.absId xs) outlInEdges outlInIds ∧
      List.Forall₂ (fun p pid =>
        outlEdgeShr p.1 r ⊣⊢ ctx'.remAbsShr pid A.absId) outlInEdges outlInIds ∧
      (ctx'.consumers A.absId = nestOutIds ++ outlOutIds) ∧
      List.Forall₂ (fun t cid =>
        (ctx'.edgeChildTys A.absId cid).length = t.2 ∧
        ∀ xs, outerChildEdge r t.1 xs ⊣⊢ ctx'.remAbs A.absId cid xs) nestOutTargets nestOutIds ∧
      List.Forall₂ (fun t cid =>
        (ctx'.edgeChildTys A.absId cid).length = t.2 ∧
        ∀ xs, outlEdge r t.1 xs ⊣⊢ ctx'.remAbs A.absId cid xs) outlOutTargets outlOutIds ∧
      List.Forall₂ (fun t cid =>
        outerChildEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A.absId cid) nestOutTargets nestOutIds ∧
      List.Forall₂ (fun t cid =>
        outlEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A.absId cid) outlOutTargets outlOutIds ∧
      (A.childOutTys.length =
        (nestOutTargets.map Prod.snd).sum + (outlOutTargets.map Prod.snd).sum) ∧
      ((ctx'.childTys A.absId).length = A.childOutTys.length))
    (hSlots :
      (srcSlotTys = borrowsOut.map (fun kp => eraseTyData kp.2) ++
        projMutOut.map (fun q => giveBackDataTy [r] q.1)) ∧
      (∀ p ∈ A.projs, p.isPending = Bool.false) ∧
      List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2) (regionAbsLoanMutTys A) loansIn ∧
      (∀ a ∈ regionAbsLoanMutTys A,
        isNestedMutSlot a.2 = Bool.true → ctx'.resLoan a.1 = resLoan (L' a.1)) ∧
      (regionAbsBorrowMutTys A =
        ps_dir.flatMap activeBorrowMutTys ++ ps_nest.flatMap activeBorrowMutTys) ∧
      (A.numLoansMutI = loansIn.length) ∧
      (A.projLoansData.length = projMutIn.length) ∧
      (A.numInSlots = loansIn.length + projMutIn.length) ∧
      ((A.allInSlotData ctx'.edgeChildTys).length =
        (loansIn.length + projMutIn.length) +
        ((if isInner then remPipeLen else 0) + (outlInEdges.map Prod.snd).sum)) ∧
      (borrowsOut.length = (ps_dir.flatMap activeBorrowMutTys).length) ∧
      (A.numBorrowsMutI = borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length) ∧
      (A.allOutSlotData.map Prod.snd =
        borrowsOut.map (fun kp => eraseTyData kp.2) ++
        ((ps_nest.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
          (A.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)) ∧
      (A.allOutSlotData.length =
        borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
          (A.projs.filterMap AbsProj.projBorrowsSlotData?).length) ∧
      (A.numOutSlots =
        borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
          (A.projs.filterMap AbsProj.projBorrowsSlotData?).length) ∧
      List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
          borrowsOut (ps_dir.flatMap activeBorrowMutTys) ∧
      (∀ sl ∈ ps_dir.flatMap activeBorrowMutTys,
          isNestedMutSlot sl.2 = Bool.true → ctx'.resBor sl.1 = resBor (L' sl.1)))
    (hpm_out_eq : projMutOut = projMutOut_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym))
    (hno_mix_in : projMutOut_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = [])
    (hm_conc_dag : TyFlattenTargetMatchDagList r (projMutOut_nestConc.map Prod.fst)
        ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2))
    (hm_sym_dag : TyFlattenTargetMatchDagList r ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst)
        ((A.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hMutH :
      (∀ hvs, hvs.length = projMutOut_nestConc.length →
        concreteProjMut (GF := GF) γt r projMutOut_nestConc hvs ⊢
          absMutBorrowOutputsNested (GF := GF) γt L' ctx'
            (ps_nest.flatMap activeBorrowMutTys)
            (flattenDataValsToTys (projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1)
              ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)) ∧
      (∀ hvs, hvs.length = projMutIn.length →
        absProjMutInputs (GF := GF) γt S_sym' A.projs hvs ⊢ concreteProjMut γt r projMutIn hvs) ∧
      (∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
        concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
          absProjMutOutputs γt S_sym' A.projs
            (flattenDataValsToTys ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
              ((A.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)))
    (hShrH :
      (absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢
        rawShrTokBag γt tok_symIn ∗ concreteProjShr γt r projShrIn) ∧
      (rawShrTokBag (GF := GF) γt tok_symOut ∗ concreteProjShr γt r projShrOut ⊢
        absProjShrOutputs γt S_sym' A.projs) ∧
      (∀ ℓ, ((shrFoldNested shrs_r) ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
      (∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = A.containsTopBorrowShrRes ℓ) ∧
      tok_rets.Perm (tok_shrs ++ tok_symIn) ∧
      tok_args.Perm (tok_inShrs ++ tok_symOut) ∧
      (shrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_shrs) ∧
      (inShrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_inShrs) ∧
      (∀ x ∈ shrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv)) ∧
      (∀ x ∈ inShrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))) :
    let _ := (Eff)
    ConcreteAbsInterpDagMainG (GF := GF) γt E resBor resLoan remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr r isInner loansIn projMutIn projShrIn
      remPipeLen outlInEdges borrowsOut projMutOut projShrOut
      nestOutTargets outlOutTargets tok_rets tok_args b_main pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' A.absId) (fracsOut' A.absId)
        A [] [] [] [] := by
  obtain ⟨hwaits, hpipe_edge, hfa_outlIn, hfa_outlIn_shr, hcons_eq, hfa_nestOut, hfa_outlOut,
    hfa_nestOut_shr, hfa_outlOut_shr, hchild_len, hchildTys_ctx⟩ := hEdges
  obtain ⟨hsrcSlotTys, hno_pend_all, hfa_loans, hresLoan_loans, hbms_eq, hlen_loans, hlen_projLoans,
    hlen_inSlots, hlen_allIn, hlen_bms_dir, hlen_bms, hallOut_tys, hlen_allOut, hlen_outSlots,
    hbor_fa, hresBor_dir⟩ := hSlots
  obtain ⟨hpm_nest, hpm_in', hpm_out'⟩ := hMutH
  obtain ⟨hps_in', hps_out', hqreq_dom, hfout_dom, hshrs_perm, hall_shrs_perm,
    hmap_shrs, hmap_inShrs, hS_shrs_f, hS_in_f⟩ := hShrH
  have htri : (emp : IProp GF) ⊢ TriplesAddrAgree L' S' (NestedShrTriple A.vals) :=
    triplesAddrAgree_empty_of_no_triples hno_triples
  have hcent := concreteAbsInterpDagMainG_to_ownAbsEntry (GF := GF) (E := E) (L' := L')
    (S' := S') (S_sym' := S_sym') (ρ_abs := ρ_abs) (ctx' := ctx')
    (fracsReq' := fracsReq') (fracsOut' := fracsOut')
    (r := r) (isInner := isInner) (A := A)
    (loansIn := loansIn) (projMutIn := projMutIn) (projShrIn := projShrIn)
    (remPipeLen := remPipeLen) (outlInEdges := outlInEdges) (borrowsOut := borrowsOut)
    (projMutOut := projMutOut) (projShrOut := projShrOut)
    (nestOutTargets := nestOutTargets) (outlOutTargets := outlOutTargets)
    (shrs_r := shrs_r) (inShrs_r := inShrs_r) (tok_rets := tok_rets) (tok_args := tok_args)
    (resBor := resBor) (resLoan := resLoan) (remAbs := remAbs)
    (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
    (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
    (srcSlotTys := srcSlotTys) (b_main := b_main) (pureShr := pureShr)
    hback_f hqreq_eq hfout_eq hqreq_dom hfout_dom hns
    (concreteAbsInterpDagMainG_pureShr (E := E) hwaits hpure hpipe_edge hfa_outlIn hfa_outlIn_shr
      hcons_eq hfa_nestOut_shr hfa_outlOut_shr hno_pend_all hps_in' hps_out' hshrs_perm
      hall_shrs_perm hmap_shrs hmap_inShrs hS_shrs_f hS_in_f)
    (fun mainIns nestedIns Φ_panic Ψ ls_in hlen hnd hcov => by
      iintro ⟨Hfun_conc, Hwp, Hmut, Hpmut, Hch, Hch_shr, Hshr, Hpsi⟩
      icases (concreteAbsInterpDagMainG_mutRun_prep (ctx' := ctx') (srcSlotTys := srcSlotTys) (b_main := b_main)
        hwaits hpipe_edge hfa_outlIn hfa_outlIn_shr hno_pend_all hfa_loans hlen_loans hlen_projLoans
        hlen_inSlots hlen_allIn hpm_in' hps_in' hshrs_perm hmap_shrs hS_shrs_f hlen hnd hcov)
        $$ [Hwp Hmut Hpmut Hch Hch_shr Hshr Hpsi] with
        ⟨%hlen_ins', Hwp', Hmut, Hpmut_c, Hrem_c, HremShr_c, HoutlIn_c, HoutlShr_c, Htok_in, Hcp_in⟩
      · iframe Hwp Hmut Hpmut Hch Hch_shr Hshr Hpsi
      let srcTys := srcSlotTys ++ A.childOutTys
      let tgtTys := A.allOutSlotData.map Prod.snd ++ A.childOutTys
      let postWrap : List DataVal → IProp GF := fun outVals =>
        if srcTys == tgtTys then Ψ outVals
        else LeanDev.ITree.Iris.wpMWith E Φ_panic
          (_root_.LeanDev.ITree.ITree.ret (E := _root_.LeanDev.ITree.BaseE ⊕ₑ Eff)
            (flattenDataValsToTys srcTys tgtTys outVals)) Ψ
      ihave Hfun1 := Hfun_conc $$ %mainIns %nestedIns %Φ_panic %postWrap %hlen_ins' Hwp'
      ihave Hfun2 := Hfun1 $$ Hmut Hpmut_c Hrem_c HremShr_c
      imod Hfun2 $$ HoutlIn_c HoutlShr_c Htok_in Hcp_in with
        ⟨%outVals, %hlen_out, HΨ_w, Hbm_c, Hpm_c, Hres_c, Hnest_out, HnestShr_out, Houtl_out, HoutlShr_out,
          Hshr_out, Hcp_out⟩
      have hlen_out' : outVals.length = (borrowsOut.length + projMutOut.length) + A.childOutTys.length := by
        rw [hlen_out, hchild_len]; omega
      have hwrap := wrap_dag_mut_outputs (γt := γt) (L' := L') (S_sym' := S_sym') (ctx' := ctx')
        (childTys := A.childOutTys) (outVals := outVals)
        hbms_eq hsrcSlotTys hallOut_tys hlen_allOut hlen_bms_dir hlen_bms hbor_fa hresBor_dir
        hpm_out_eq hno_mix_in hm_conc_dag.toData
        (fun hvs => concreteProjMut_tyMatchesFlatten_dag projMutOut_nestConc (hm := hm_conc_dag) hvs)
        hm_sym_dag.toData
        (fun hvs => concreteProjMut_tyMatchesFlatten_dag (projMutOut_dir ++ projMutOut_nestSym) (hm := hm_sym_dag) hvs)
        hpm_nest hpm_out' hlen_out'
      ihave Hwrap_res := hwrap $$ [Hbm_c Hpm_c]
      · iframe Hbm_c Hpm_c
      icases Hwrap_res with ⟨⟨%hmo_tk, %hmo_dp, %hlen_mo⟩, Hbm_out, Hpm_out⟩
      iapply (concreteAbsInterpDagMainG_mutRun_post (GF := GF) (E := E) (L' := L') (S' := S') (S_sym' := S_sym')
        (ctx' := ctx') (r := r) (A := A) (loansIn := loansIn) (borrowsOut := borrowsOut)
        (projMutOut := projMutOut) (projShrOut := projShrOut)
        (nestOutTargets := nestOutTargets) (outlOutTargets := outlOutTargets)
        (nestOutIds := nestOutIds) (outlOutIds := outlOutIds) (inShrs_r := inShrs_r)
        (tok_args := tok_args) (tok_inShrs := tok_inShrs) (tok_symOut := tok_symOut)
        (resBor := resBor) (resLoan := resLoan) (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
        (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr) (srcSlotTys := srcSlotTys)
        hcons_eq hfa_nestOut hfa_outlOut hfa_nestOut_shr hfa_outlOut_shr hchild_len hchildTys_ctx
        hsrcSlotTys hno_pend_all hfa_loans hresLoan_loans hlen_loans
        (by rw [hlen_outSlots, hlen_allOut]) hps_out' hall_shrs_perm hmap_inShrs hS_in_f hlen_out)
      iframe HΨ_w Hbm_out Hpm_out Hres_c Hnest_out Houtl_out HnestShr_out HoutlShr_out Hshr_out Hcp_out
      ipureintro; exact ⟨hmo_tk, hmo_dp, hlen_mo⟩)
  iintro Hmain
  iapply hcent
  isplitl []
  · iapply htri; ipureintro; trivial
  · iexact Hmain

private theorem list_sum_pos_mem_dag {α : Type _} (f : α → Nat) (xs : List α)
    (h : 1 ≤ (xs.map f).sum) : ∃ x ∈ xs, 1 ≤ f x := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hx : 1 ≤ f x
    · exact ⟨x, .head _, hx⟩
    · obtain ⟨y, hy, hfy⟩ := ih (by omega)
      exact ⟨y, .tail _ hy, hfy⟩

private theorem list_nodup_count_le_one_dag {α : Type _} [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup → ∀ a, xs.count a ≤ 1
  | [], _, _ => by simp
  | x :: xs, hnd, a => by
    rw [List.nodup_cons] at hnd
    rw [List.count_cons]
    have ih := list_nodup_count_le_one_dag hnd.2 a
    by_cases hax : x = a
    · subst hax
      simp [List.count_eq_zero.mpr hnd.1]
    · simp [beq_false_of_ne hax, ih]

private theorem list_filter_contains_length_eq_dag {rs ni : List RegionVar}
    (hndR : rs.Nodup) (hsub : ∀ r ∈ ni, r ∈ rs) (hndNI : ni.Nodup) :
    (rs.filter (fun r => ni.contains r)).length = ni.length := by
  refine List.Perm.length_eq (List.perm_iff_count.mpr fun r => ?_)
  have hndF := list_nodup_filter (fun r => ni.contains r) hndR
  have hc1 := list_nodup_count_le_one_dag hndF r
  have hc2 := list_nodup_count_le_one_dag hndNI r
  by_cases hr : r ∈ ni
  · have hmF : r ∈ rs.filter (fun r => ni.contains r) :=
      List.mem_filter.mpr ⟨hsub r hr, List.contains_iff_mem.mpr hr⟩
    have hp1 := List.count_pos_iff.mpr hmF
    have hp2 := List.count_pos_iff.mpr hr
    omega
  · have hnmF : r ∉ rs.filter (fun r => ni.contains r) := fun hm =>
      hr (List.contains_iff_mem.mp (List.mem_filter.mp hm).2)
    rw [List.count_eq_zero.mpr hnmF, List.count_eq_zero.mpr hr]

private theorem mem_pairRegionsWithDagBacks_flag {E : LeanDev.ITree.Effect} :
    ∀ (rs ni : List RegionVar) (bs : List (BackClosure E)) {entry},
      entry ∈ pairRegionsWithDagBacks rs ni bs → entry.2.1 = ni.contains entry.1
  | [], _, _, _, h => by cases h
  | r :: rs, ni, bs, entry, h => by
    dsimp only [pairRegionsWithDagBacks] at h
    split at h
    · rename_i hc
      cases bs with
      | nil => cases h
      | cons b1 bs1 =>
        cases bs1 with
        | nil => cases h
        | cons b2 bs2 =>
          rcases List.mem_cons.mp h with rfl | htl
          · exact hc.symm
          · exact mem_pairRegionsWithDagBacks_flag rs ni bs2 htl
    · rename_i hnc
      cases bs with
      | nil => cases h
      | cons b1 bs1 =>
        rcases List.mem_cons.mp h with rfl | htl
        · exact (Bool.eq_false_iff.mpr hnc).symm
        · exact mem_pairRegionsWithDagBacks_flag rs ni bs1 htl

private theorem mem_pairRegionsWithDagBacks_default {E : LeanDev.ITree.Effect} :
    ∀ (rs : List RegionVar) {entry : RegionVar × Bool × List (BackClosure E)},
      entry ∈ pairRegionsWithDagBacks rs []
        (rs.flatMap fun r => if ([] : List RegionVar).contains r then [unitBackITreeNested, unitBackITreeNested] else [unitBackITreeNested]) →
      entry.1 ∈ rs ∧ entry.2 = (Bool.false, [unitBackITreeNested])
  | [], _, h => by cases h
  | r :: rs, entry, h => by
    simp only [pairRegionsWithDagBacks, List.flatMap_cons, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
      List.singleton_append, List.mem_cons] at h
    rcases h with rfl | htl
    · exact ⟨.head _, rfl⟩
    · obtain ⟨h1, h2⟩ := mem_pairRegionsWithDagBacks_default rs htl
      exact ⟨.tail _ h1, h2⟩

private theorem containsLoanShr_false_of_findSharedLoan?_none_dag {ℓ : Loan} :
    ∀ (z : Val), z.findSharedLoan? ℓ = none → z.containsLoanShr ℓ = Bool.false := by
  intro z
  induction z with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _
  | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro _; rfl
  | loanShr ℓ' w ih =>
    intro h
    simp only [Val.findSharedLoan?] at h
    split at h
    · cases h
    · rename_i hne
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨Ne.symm (by simpa [beq_iff_eq] using hne), ih h⟩
  | pair a b iha ihb =>
    intro h
    simp only [Val.findSharedLoan?] at h
    cases ha : a.findSharedLoan? ℓ with
    | some _ => simp [ha] at h
    | none =>
      simp only [ha] at h
      simp [Val.containsLoanShr, iha ha, ihb h]
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    intro h
    simp only [Val.findSharedLoan?] at h
    exact ih h

private theorem val_containsLoan_update_or_top_dag {ℓ : Loan} {P : Prop} :
    ∀ {vh : ValHole} {v u w v' : Val},
      v.lookup vh = some u → v.update vh w = some v' →
      (u.containsLoan ℓ = Bool.true → w.containsLoan ℓ = Bool.true ∨ P) →
      v.containsLoan ℓ = Bool.true → v'.containsLoan ℓ = Bool.true ∨ P
  | .here, _, _, _, _, hl, hu, hw, hc => by cases hl; cases hu; exact hw hc
  | .step vh δ, v, u, w, v', hl, hu, hw, hc => by
    cases δ <;> simp only [Val.lookup] at hl <;> simp only [Val.update] at hu
    all_goals
      rcases hm : v.lookup vh with _ | p
      · rw [hm] at hl; cases hl
      rw [hm] at hl hu
    · cases p <;> try cases hl
      refine val_containsLoan_update_or_top_dag hm hu ?_ hc
      simp only [Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => (hw h).imp_left Or.inl) (fun h => Or.inl (Or.inr h))
    · cases p <;> try cases hl
      refine val_containsLoan_update_or_top_dag hm hu ?_ hc
      simp only [Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => Or.inl (Or.inl h)) (fun h => (hw h).imp_left Or.inr)
    · cases p <;> try cases hl
      exact val_containsLoan_update_or_top_dag hm hu hw hc
    · cases p <;> try cases hl
      exact val_containsLoan_update_or_top_dag hm hu hw hc
    · cases p <;> try cases hl
      refine val_containsLoan_update_or_top_dag hm hu ?_ hc
      simp only [Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => Or.inl (Or.inl h)) (fun h => (hw h).imp_left Or.inr)
    · cases p <;> try cases hl
      refine val_containsLoan_update_or_top_dag hm hu ?_ hc
      simp only [Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => Or.inl (Or.inl h)) (fun h => (hw h).imp_left Or.inr)

private theorem retUnfoldedValMatchDag_noLoanMut_dag
    {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag} {ℓ : Loan} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatchDag syms shrs τ v u_pl hv →
      v.containsLoanMut ℓ = Bool.false
  | _, _, _, _, .sym _ _ _ _ _ => rfl
  | _, _, _, _, .borrowShr _ => rfl
  | _, _, _, _, .pair h0 h1 => by
    simp [Val.containsLoanMut, retUnfoldedValMatchDag_noLoanMut_dag h0,
      retUnfoldedValMatchDag_noLoanMut_dag h1]

private theorem activeBorrowsMutData_eq_nil_of_activeBorrowMutTys_eq_nil :
    ∀ v : Val, activeBorrowMutTys v = [] → Val.activeBorrowsMutData v = []
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .symB _ _ | .ignored _ => fun _ => rfl
  | .left v _ | .right v _ | .loanShr _ v => fun h =>
    activeBorrowsMutData_eq_nil_of_activeBorrowMutTys_eq_nil v h
  | .pair v₀ v₁ => fun h => by
    simp only [activeBorrowMutTys, List.append_eq_nil_iff] at h
    simp [Val.activeBorrowsMutData,
      activeBorrowsMutData_eq_nil_of_activeBorrowMutTys_eq_nil v₀ h.1,
      activeBorrowsMutData_eq_nil_of_activeBorrowMutTys_eq_nil v₁ h.2]
  | .borrowMut _ _ => fun h => by simp [activeBorrowMutTys] at h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem evalOp_containsLoan_sub_dag {m : SymMode} {Ω₀ Ω₁ : State}
    {op : Operand} {v : Val} (hev : EvalOp m Ω₀ op v Ω₁)
    {ℓ : Loan} (hc : Ω₀.containsLoan ℓ) :
    Ω₁.containsLoan ℓ ∨ v.containsLoan ℓ = Bool.true := by
  induction hev with
  | const _ | copy _ _ => exact .inl hc
  | @move Ω _ p h u hr hl _ hu _ =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    obtain ⟨id_r, v_root, v_root', _, hid, hv_lk, hv_upd, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hna hl hu
    rcases hc with ⟨id', w, hw, hwc⟩ | habs
    · by_cases heq : id' = id_r
      · subst heq; rw [hid] at hw; cases hw
        rcases val_containsLoan_update_or_top_dag hv_lk hv_upd Or.inr hwc with hc' | hu_c
        · exact .inl (.inl ⟨id', v_root', State.set_self .., hc'⟩)
        · exact .inr hu_c
      · exact .inl (.inl ⟨id', w, by rwa [State.set_ne _ _ heq], hwc⟩)
    · exact .inl (.inr (by simpa [State.set_abs] using habs))
  | sumLeft _ ih | sumRight _ ih => exact ih hc
  | pair _ _ _ ih₀ ih₁ =>
    rcases ih₀ hc with h1 | h2
    · exact (ih₁ h1).imp id fun hc1 => by simp [Val.containsLoan, hc1]
    · exact .inr (by simp [Val.containsLoan, h2])

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem instSigDag_unpack {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out) :
    ∃ (A_in A_out : RegionVar → List Val × List AbsProj)
      (A_in_dir A_in_nest : RegionVar → List Val)
      (P_in P_out : RegionVar → List AbsProj)
      (absIds pipeIds : List AbsId)
      (pipeChildTys : RegionVar → List DataTy)
      (outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy)
      (noPureShr : Bool) (staticId : AbsId),
      ¬ (nestedInnerRegionsDagOf regions paramTys retTy = [] ∧ outlives = []) ∧
      hasSelfNestedMutTys paramTys retTy = Bool.false ∧
      regions.Nodup ∧
      absIds.length = regions.length ∧
      pipeIds.length = (nestedInnerRegionsDagOf regions paramTys retTy).length ∧
      (absIds ++ pipeIds).Nodup ∧
      (∀ id ∈ absIds ++ pipeIds, Ω.FreshAbsId id) ∧
      WellTypedArgsDag Ω regions argVals paramTys ∧
      (∀ ρ ∈ regions, ProjInputsDag Ω ρ argVals paramTys
        (A_in_dir ρ) (A_in_nest ρ) (A_in ρ).2 (P_in ρ)) ∧
      (∀ ρ ∈ regions, (A_in ρ).1 = A_in_dir ρ ++ A_in_nest ρ) ∧
      ProjOutputDag Ω retTy v_out A_out P_out ∧
      (∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr)) ∧
      (∀ v ∈ argVals, ∀ ℓ,
        (v_out.containsLoan ℓ = Bool.true ∨ AbsMapDag.containsLoan A_out ℓ ∨
          PipeProjMapDag.containsLoan P_out ℓ) →
        v.containsLoan ℓ = Bool.false) ∧
      InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true ∧
      opaqueSharedRetOk argVals paramTys retTy = Bool.true ∧
      wellShapedDagSig regions paramTys retTy outlives = Bool.true ∧
      nestedArgMutOrderOkDag regions argVals paramTys = Bool.true ∧
      staticId ∉ absIds ++ pipeIds ∧
      Ω.FreshAbsId staticId ∧
      regions.contains staticRegion = Bool.false ∧
      paramTys.all Ty.staticShapeOk = Bool.true ∧
      retTy.staticShapeOk = Bool.true ∧
      As = buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy)
        absIds pipeIds (outerRegionsOfInnerDagTys paramTys retTy) outlives
        (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
        (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        pipeChildTys outerEdgeTys outlEdgeTys noPureShr ++
        mkStaticOutAbs staticId (A_out staticRegion).1 := by
  cases hinst with
  | @mk A_in A_out A_in_dir A_in_nest P_in P_out absIds pipeIds _
      hdag hself hndReg hlenA hlenP hnd_ids hfresh_ids htyped hin_dag hA_in_vals
      hout_dag hshrValid hdisjOut hpart_ok hopaqueRet hwsDag hord
      pipeChildTys outerEdgeTys outlEdgeTys noPureShr
      staticId hstaticDisj hstaticFresh hnoStaticReg hparamShape hretShape =>
    exact ⟨A_in, A_out, A_in_dir, A_in_nest, P_in, P_out, absIds, pipeIds,
      pipeChildTys, outerEdgeTys, outlEdgeTys, noPureShr, staticId,
      hdag, hself, hndReg, hlenA, hlenP, hnd_ids, hfresh_ids, htyped, hin_dag, hA_in_vals,
      hout_dag, hshrValid, hdisjOut, hpart_ok, hopaqueRet, hwsDag, hord,
      hstaticDisj, hstaticFresh, hnoStaticReg, hparamShape, hretShape, rfl⟩

theorem dag_call_post_hook (prog : Prog) :
    DagCallPostHook GF Eff UniversalNestedCtxWF prog := by
  intro R γt st E env bMap qTargets L_ext S_ext S_sym_ext L S S_sym uMap ctx
    fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut f_pool'' ls_pool
    Ω₀ Ω_n Ω_abs Ω' ρ₀ ρ_anon dest fnName args fd argVals As v_out v_p h u k
    arg_pls arg_llbcs arg_hvs vs_ret dv_p envInShrs poolInShrs symShrs allShrs Φ_panic Ψ
    hfn hlen_pls _paramTys _inShrs _idx _hsub hnd_prog hctx₀ hwf₀ henv hstep_n hL_ext_dom0 hpin₀ habs_n hndR
    hparams_regs hret_regs hparams_noRef hpure hargs hinst habs hres hlook hoverwrite hupd hfresh
    hsize_p hsize_v henvTys heq_out heq_p heq_bor hchild_call hedge_call hnoPureShr
    hρ_anon_peek hρ_anon_prog hρ_anon_sym hρ_anon_anon hρ_anon_back
    hlen_llbcs hlen_hvs htm_args hperm hin_ok hsym_ok hin_projs_spine h_inShr_dom h_inBor_wf
    h_dir_nest_disj h_reg_all h_concMut h_projMut h_projShr
  let paramTys := fd.params.map Prod.snd
  let inShrs := envInShrs ++ poolInShrs
  let nestedInner := fd.nestedInnerRegionsDag
  let outerOf := outerRegionsOfInnerDagTys paramTys fd.retTy
  let outlChildren := outlivesChildrenFor fd.regions nestedInner outerOf fd.outlives
  have hfl_f : fd.isStage1aFlatSig = Bool.false := isStage1aFlatSig_false_of_instSigDag hinst
  have hsub_ni : ∀ r ∈ nestedInner, r ∈ fd.regions := fun r hr => (List.mem_filter.mp hr).1
  have hndNI : nestedInner.Nodup := list_nodup_filter _ hndR
  have hnd_bms : ∀ ℓ, (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1 := fun ℓ => by
    rcases (EvalArgs.borrowMut_inv_cw_nl hwf₀.wf hargs ℓ).1 with ⟨_, hle⟩ | ⟨_, hz⟩ <;> omega
  have hΩ_n := EvalArgs.preserves_partialWF_nl hwf₀.wf hargs
  obtain ⟨hall_n, hu_n, hclean_n, _⟩ := hargs.preserves_loanShr hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr hwf₀.loanShrClean
  obtain ⟨hebor_n, hsbor_n, _, _⟩ := hargs.preserves_borrowsHaveLoan hwf₀.uniqueLoanShr
    hwf₀.envBorrowsHaveLoan hwf₀.sharedLoansBorrowsHaveLoan
  have hwaits_n := EvalArgs.preserves_waitsOnWF_nl hargs hwf₀.waitsOnWF
  have hpend_n := EvalArgs.preserves_pendingProjWF_nl hargs hwf₀.pendingProjWF
  obtain ⟨A_in, A_out, A_in_dir, A_in_nest, P_in, P_out, absIds, pipeIds,
      pipeChildTys, outerEdgeTys, outlEdgeTys, noPureShr, staticId,
      hdag, hself, hndReg, hlenA, hlenP, hnd_ids, hfresh_ids, htyped, hin_dag, hA_in_vals,
      hout_dag, hshrValid, hdisjOut, hpart_ok, hopaqueRet, hwsDag, hord,
      hstaticDisj, hstaticFresh, hnoStaticReg, hparamShape, hretShape, hAs_eq⟩ :=
    instSigDag_unpack hinst
  let As_mk := buildDagAbsList fd.regions nestedInner absIds pipeIds outerOf fd.outlives
    (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
    (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
    pipeChildTys outerEdgeTys outlEdgeTys noPureShr
  have hAs_eq_mk : As = As_mk ++ mkStaticOutAbs staticId (A_out staticRegion).1 := hAs_eq
  have hAs_filt : As.filter (!·.isStatic) = As_mk := by
    rw [hAs_eq_mk, List.filter_append, buildDagAbsList_filter_not_isStatic hnoStaticReg,
      mkStaticOutAbs_filter_not_isStatic, List.append_nil]
  have ⟨hAs_mk_nd, hAs_mk_mem_ids⟩ := buildDagAbsList_nodup_absId fd.regions nestedInner absIds pipeIds
    outerOf fd.outlives (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
    (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
    pipeChildTys outerEdgeTys outlEdgeTys noPureShr
    hndR hsub_ni hndNI hlenA hlenP hnd_ids
  have hAs_nd : (As.map RegionAbs.absId).Nodup := InstSigDag.abs_nodup hinst
  have hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId := fun A hA hm => by
    obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
    exact InstSigDag.freshAbs hinst A hA ⟨B, hB, hBid⟩
  have hAs_mk_fresh : ∀ A ∈ As_mk, A.absId ∉ Ω_n.abs.map RegionAbs.absId := fun A hA =>
    hAs_fresh A (hAs_eq_mk ▸ List.mem_append_left _ hA)
  have hwaits_mem_ids : ∀ C ∈ As_mk, ∀ w ∈ C.waitsOn, w ∈ absIds ++ pipeIds := by
    intro C hC w hmem_c
    rcases buildDagAbsList_mem_cases hC with ⟨r_c, _, _, rfl⟩ | ⟨ρ_c, _, rfl⟩
    · obtain ⟨ρ', _, hfm⟩ := List.mem_filterMap.mp hmem_c
      cases hlk0 : lookupDagAbsId? (absIds.zip fd.regions) ρ' with
      | none => simp [hlk0] at hfm
      | some id' =>
        simp only [hlk0, Option.some.injEq] at hfm
        rw [← hfm]
        obtain ⟨k, hk1, _, hk2⟩ := (lookupDagAbsId?_some_iff hlenA hndR).mp hlk0
        exact List.mem_append_left _ (hk2 ▸ List.getElem_mem (by omega))
    · dsimp only at hmem_c
      split at hmem_c
      · rcases List.mem_cons.mp hmem_c with h_eq | htl
        · rw [h_eq]
          exact List.mem_append_right _ (lookupDagAbsId?_getD_mem hlenP hndNI (List.contains_iff_mem.mp (by assumption)))
        · obtain ⟨rs, _, hfm⟩ := List.mem_filterMap.mp htl
          cases hlk0 : lookupDagAbsId? (absIds.zip fd.regions) rs with
          | none => simp [hlk0] at hfm
          | some id' =>
            simp only [hlk0, Option.some.injEq] at hfm
            rw [← hfm]
            obtain ⟨k, _, _, hk2⟩ := (lookupDagAbsId?_some_iff hlenA hndR).mp hlk0
            exact List.mem_append_left _ (hk2 ▸ List.getElem_mem (by omega))
      · obtain ⟨rs, _, hfm⟩ := List.mem_filterMap.mp hmem_c
        cases hlk0 : lookupDagAbsId? (absIds.zip fd.regions) rs with
        | none => simp [hlk0] at hfm
        | some id' =>
          simp only [hlk0, Option.some.injEq] at hfm
          rw [← hfm]
          obtain ⟨k, _, _, hk2⟩ := (lookupDagAbsId?_some_iff hlenA hndR).mp hlk0
          exact List.mem_append_left _ (hk2 ▸ List.getElem_mem (by omega))
  have hAs_no_wait_old : ∀ A ∈ Ω_n.abs, ∀ C ∈ As, C.waitsOn.contains A.absId = Bool.false := by
    intro A hA C hC
    rw [hAs_eq_mk] at hC
    rcases List.mem_append.mp hC with hC_mk | hC_st
    · cases hc : C.waitsOn.contains A.absId with
      | false => rfl
      | true =>
        exact False.elim (hfresh_ids A.absId (hwaits_mem_ids C hC_mk A.absId (List.contains_iff_mem.mp hc)) ⟨A, hA, rfl⟩)
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hC_st; rfl
  have hno_wait_static : ∀ C ∈ As_mk, staticId ∉ C.waitsOn := fun C hC hmem =>
    hstaticDisj (hwaits_mem_ids C hC staticId hmem)
  have hstatic_not_in_As_mk : staticId ∉ As_mk.map RegionAbs.absId := fun hm => by
    obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
    exact hstaticDisj (hBid ▸ hAs_mk_mem_ids B hB)
  have hfinds := dag_mainPairs_find?_helpers hndR hsub_ni hndNI hlenA hlenP hnd_ids
  have hnoPure_eq : ∀ r ∈ fd.regions, noPureShr = (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) := fun r hr => by
    have hm : dagMainAbs fd absIds pipeIds A_in A_out outerEdgeTys outlEdgeTys noPureShr r ∈ As_mk :=
      buildDagAbsList_mem_main (regions := fd.regions) (nestedInner := nestedInner)
        (absIds := absIds) (pipeIds := pipeIds) (outerOf := outerOf) (outlives := fd.outlives)
        (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_in ρ ++ P_out ρ)
        (mainVals := fun ρ => (A_in ρ).1 ++ (A_out ρ).1)
        (mainProjs := fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys)
        (outlivesEdgeTys := outlEdgeTys) (noPureShr := noPureShr) hr
    have hns := not_isStatic_of_mem_buildDagAbsList hnoStaticReg hm
    have hnp := hnoPureShr _ (hAs_eq_mk ▸ List.mem_append_left _ hm)
    rw [hns] at hnp
    simpa [dagMainAbs] using hnp
  have hedge_call_mk : As_mk.map (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDag :=
    hAs_filt ▸ hedge_call
  have hedge_call_canon :
      List.map (fun A => List.map Prod.snd A.edgeOutTys)
          (buildDagAbsList fd.regions nestedInner absIds pipeIds outerOf fd.outlives
            (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
            (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
            pipeChildTys outerEdgeTys outlEdgeTys (fd.hasMutSignature || !fd.isPureShrCallee)) =
        fd.callExpectedEdgeTysDag := by
    rw [← hedge_call_mk]; dsimp only [As_mk, buildDagAbsList]; rw [List.map_flatMap, List.map_flatMap]
    congr 1; funext ρ; split <;> rfl
  have hedge_outs := buildDagAbsList_edgeOutTys_eq_of_hedge_call hlenA hlenP hedge_call_canon
  have hchild_pipe_eq : ∀ r ∈ nestedInner, pipeChildTys r = fd.remSlotTysFor r := hedge_outs.1
  iintro Hinterm Hpost
  have hpost_branch :
      funSpecPostNested (hlc := hlc) (GF := GF) γt E _idx (.val vs_ret) ⊢
        iprop(∃ (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
            (backHVs : List (BackClosure Eff))
            (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
            (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
            (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
            (remAbs : RegionVar → List DataVal → IProp GF)
            (outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF)
            (remAbsShr : RegionVar → IProp GF)
            (outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF),
          ⌜vs_ret.length = fd.retTy.sizeof ∧ v_ret_llbc.isLLBC = Bool.true ∧
            v_ret_llbc.hasOuterLoan = Bool.false ∧
            v_ret_llbc.sizeof = fd.retTy.sizeof ∧ TyMatchesLLBCDag fd.retTy v_ret_llbc hv_ret ∧
            backHVs.length = (if fd.hasNonStaticMutSignature then fd.regions.length + nestedInner.length else 0) ∧
            ShrTokMatch shrRets (llbcShrLeavesDag fd.retTy v_ret_llbc hv_ret) ∧
            (∀ ℓ v shr hv₁ hv₂, resLoan ℓ v shr hv₁ ⊢ resLoan ℓ v shr hv₂) ∧
            (∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr) ∧
            (∀ ℓ v shr hv, resLoan ℓ v shr hv ⊢ resLoan ℓ v shr hv ∗ resLoan ℓ v shr hv)⌝ ∗
          LLBC.Iris.ownVal γt v_ret_llbc vs_ret ∗
          rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          (|={E}=> _idx.Ψ_itree (hv_ret, if fd.hasNonStaticMutSignature then backHVs else [])) ∗
          ([∗list] entry ∈ pairRegionsWithDagBacks fd.regions nestedInner
              (if fd.hasNonStaticMutSignature then backHVs else
                fd.regions.flatMap fun r =>
                  if nestedInner.contains r then [unitBackITreeNested, unitBackITreeNested]
                  else [unitBackITreeNested]),
            let r := entry.1
            let outlInEdges := (outlChildren r).map
              (fun rs => (rs, (fd.remEdgeSlotTysFor rs r).length))
            let nestOutTargets := (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)).map
              (fun ρ_in => (ρ_in, (fd.dagOuterEdgeDataTysAt r ρ_in).length))
            let outlOutTargets := (fd.regions.filter (fun rl => (outlChildren rl).contains r)).map
              (fun rl => (rl, (fd.remEdgeSlotTysFor r rl).length))
            if entry.2.1 then
              match entry.2.2 with
              | [b_pipe, b_main] =>
                  let outerParents := ((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
                    (fun ρ' => (ρ', (fd.dagOuterEdgeDataTysAt ρ' r).length))
                  iprop(ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge
                    remAbsShr outerChildEdgeShr r
                    (llbcDagPendingLoansListAt r fd.params arg_llbcs)
                    outerParents
                    (llbcDagPendingBorrowsAt r fd.retTy v_ret_llbc)
                    (fd.remSlotTysFor r).length
                    b_pipe (!fd.emitBack && !fd.hasNonStaticMutSignature) ∗
                  ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
                    remAbsShr outerChildEdgeShr outlEdgeShr r Bool.true
                    (llbcLoansAt r fd.retTy v_ret_llbc)
                    (llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++
                      llbcDagRetMutProjSlotsAt r fd.retTy v_ret_llbc)
                    (adtShrSlotsAt r fd.retTy v_ret_llbc ++
                      llbcDagAdtShrSlotsAt r fd.retTy v_ret_llbc)
                    (fd.remSlotTysFor r).length
                    outlInEdges
                    (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
                    (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                      ((fd.params.zip arg_llbcs).flatMap fun q =>
                        llbcDagParamMutSlotsAt r q.1.2 q.2))
                    ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
                      llbcDagAdtShrSlotsAt r q.1.2 q.2)
                    nestOutTargets outlOutTargets
                    (shrTokAt r shrRets) (shrTokAt r allShrs)
                    b_main (!fd.emitBack && !fd.hasNonStaticMutSignature))
              | _ => iprop(False)
            else
              match entry.2.2 with
              | [b_main] =>
                  ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
                    remAbsShr outerChildEdgeShr outlEdgeShr r Bool.false
                    (llbcLoansAt r fd.retTy v_ret_llbc)
                    (llbcMutProjSlotsAt r fd.retTy v_ret_llbc)
                    (adtShrSlotsAt r fd.retTy v_ret_llbc)
                    0
                    outlInEdges
                    (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
                    ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                    ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                    nestOutTargets outlOutTargets
                    (shrTokAt r shrRets) (shrTokAt r allShrs)
                    b_main (!fd.emitBack && !fd.hasNonStaticMutSignature)
              | _ => iprop(False))) := by
    by_cases hns2 : fd.isStage1bNested2Sig = Bool.true
    · exact funSpecPostNested_to_dag_branch hns2 hret_regs hlen_llbcs.symm hlen_hvs htm_args
    · have hns2_f : fd.isStage1bNested2Sig = Bool.false := Bool.eq_false_iff.mpr hns2
      dsimp only [funSpecPostNested]
      rw [hfl_f, hns2_f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .rfl
  icases hpost_branch $$ Hpost with
    ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets, %resBor, %resLoan, %remAbs,
      %outerChildEdge, %outlEdge, %remAbsShr, %outerChildEdgeShr, %outlEdgeShr,
      ⟨%hvs_len, %hv_ret_llbc, %hv_ret_out, %hv_ret_sz, %htm_ret, %hback_len, %hshr_m,
        %hresLoan_indep, %hresBor_dup, %hresLoan_dup⟩,
      Hown_ret, Hraw_rets, Hwp_it, Hbacks_list⟩
  obtain ⟨muts, shrs, syms, symBs, hb, hm_info, he_info, hsy_info, hProjMut, hProjShr, hOwn_ret⟩ :=
    RetOutBundleDag.exists_of_projOutputDag (GF := GF) (γt := γt) hout_dag htm_ret hshr_m
  have hsymBs_fresh : ∀ b ∈ symBs, Ω_n.FreshSym b.σ := fun b hb_m => by
    rcases hb.symB_occurs b hb_m with hvc | habs_c
    · exact hout_dag.freshSym_of_containsSym_val b.σ hvc
    · exact hout_dag.freshSym_of_containsSym_abs b.σ (.inl habs_c)
  have he_vin_props := retShrLeafDag_v_in_clean hb hsy_info hsymBs_fresh
  have hAs_shape : ∀ A ∈ As, A.vals = [] ∨ (∃ r, A.vals = (A_out r).1) ∨
      ∃ r ∈ fd.regions, A.vals = (A_in r).1 ++ (A_out r).1 := by
    intro A hA
    rw [hAs_eq_mk] at hA
    rcases List.mem_append.mp hA with hA_mk | hA_st
    · rcases buildDagAbsList_mem_cases hA_mk with ⟨_, _, _, rfl⟩ | ⟨r, hr, rfl⟩
      · exact .inl rfl
      · exact .inr (.inr ⟨r, hr, rfl⟩)
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA_st
      exact .inr (.inl ⟨staticRegion, rfl⟩)
  have hAs_cov : ∀ v ∈ argVals, ∀ ℓ, v.containsLoan ℓ = Bool.true →
      Ω_n.containsLoan ℓ ∨ ∃ A ∈ As, ∃ w ∈ A.vals, w.containsLoan ℓ = Bool.true := by
    intro v hv ℓ hvc
    rcases wellTypedArgsDag_projInputs_containsLoan htyped hv hvc with hΩ | ⟨r, hr, hfn⟩
    · exact .inl hΩ
    · obtain ⟨w, hw, hwc⟩ := hfn _ _ _ _ (hin_dag r hr)
      have hA_main_mem := buildDagAbsList_mem_main (regions := fd.regions) (nestedInner := nestedInner)
        (absIds := absIds) (pipeIds := pipeIds) (outerOf := outerOf) (outlives := fd.outlives)
        (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_in ρ ++ P_out ρ)
        (mainVals := fun ρ => (A_in ρ).1 ++ (A_out ρ).1)
        (mainProjs := fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys)
        (outlivesEdgeTys := outlEdgeTys) (noPureShr := noPureShr) hr
      exact .inr ⟨_, hAs_eq_mk ▸ List.mem_append_left _ hA_main_mem, w,
        List.mem_append_left _ (hA_in_vals r hr ▸ hw), hwc⟩
  have hL_ext_dom_fin := callSymbolic_L_ext_dom_final_nl hargs hAs_cov habs hres hlook hupd hfresh hL_ext_dom0
  have hΩ₀_or_arg : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      Ω_n.containsLoan ℓ ∨ ∃ v ∈ argVals, v.containsLoan ℓ = Bool.true := fun ℓ ℓ_pl hLe => by
    have hor : ∀ {Ω_a Ω_b : State} {ops : List Operand} {vs : List Val},
        EvalArgs .llbcSharp Ω_a ops vs Ω_b → Ω_a.containsLoan ℓ →
          Ω_b.containsLoan ℓ ∨ ∃ v ∈ vs, v.containsLoan ℓ = Bool.true := by
      intro _ _ _ _ ha hc₀; induction ha with
      | nil _ => exact .inl hc₀
      | cons hop _ ih =>
        exact (evalOp_containsLoan_sub_dag hop hc₀).elim
          (fun h₁ => (ih h₁).imp id fun ⟨v', hm', hc⟩ => ⟨v', .tail _ hm', hc⟩)
          (fun hv => .inr ⟨_, .head _, hv⟩)
    exact hor hargs (hL_ext_dom0 ℓ ℓ_pl hLe)
  have hL_ext_not_shrs : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ℓ ∉ shrs.map RetShrLeafDag.ℓ_out := by
    intro ℓ ℓ_pl hLe hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    rcases hΩ₀_or_arg e.ℓ_out ℓ_pl hLe with hΩc | ⟨v, hv, hvc⟩
    · exact (he_info e he).2 hΩc
    · have hc_out : AbsMapDag.containsLoan A_out e.ℓ_out :=
        ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in, (hb.mut_in e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
          by simp [Val.containsLoan]⟩⟩
      rw [hdisjOut v hv e.ℓ_out (.inr (.inl hc_out))] at hvc; cases hvc
  have hL_ext_not_muts : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ℓ ∉ muts.map RetMutLeafDag.ℓ_out := by
    intro ℓ ℓ_pl hLe hm
    obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp hm
    rcases hΩ₀_or_arg m.ℓ_out ℓ_pl hLe with hΩc | ⟨v, hv, hvc⟩
    · exact (hm_info m hm_m).2 hΩc
    · have hc_out : AbsMapDag.containsLoan A_out m.ℓ_out :=
        ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb.mut_in m.ρ _).mpr (.inr ⟨m, hm_m, rfl, rfl⟩),
          by simp [Val.containsLoan]⟩⟩
      rw [hdisjOut v hv m.ℓ_out (.inr (.inl hc_out))] at hvc; cases hvc
  have ⟨hΩ_fin, hu_fin, hclean_fin, hebor_fin, hsbor_fin, hproj_fin, hwaits_fin, hpend_fin, hslot_fin, habs_nr_fin⟩ :=
    callSymbolicDag_wf hwf₀.wf hwf₀.uniqueLoanShr hwf₀.loanShrClean hwf₀.envBorrowsHaveLoan
      hwf₀.sharedLoansBorrowsHaveLoan hwf₀.projWF hwf₀.waitsOnWF hwf₀.pendingProjWF
      hwf₀.pendingProjSlotWF hwf₀.absNoNestedRef hargs hinst hparams_regs hret_regs
      hparams_noRef habs hres hlook hupd hfresh
  have hstatic_fin : (Ω'.set (.unnamed u) v_p).StaticRegionsWF := by
    have hwf_abs := habs ▸ hinst.preserves_staticRegionsWF (hargs.preserves_staticRegionsWF hwf₀.staticRegionsWF)
    exact (hwf_abs.of_update_not_insideAbs (ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)) hupd).set _ _
  let L' : Loan → LLBC.Loan := overrideLoanMapN L
    (shrs.map (fun e => (e.ℓ_out, e.ℓ_pl)) ++ muts.map (fun m => (m.ℓ_out, m.ℓ_pl)))
  let S' : ShrCtx := overrideShrCtxN S (shrs.map RetShrLeafDag.toN)
  let S_sym' : SymCtx := overrideSymCtxDag S_sym symBs
  let dirBorLoans : List Loan :=
    (fd.regions.flatMap fun r => ((A_in_dir r).flatMap activeBorrowMutTys).map Prod.fst) ++
    (fd.regions.flatMap fun r => (P_in r).filterMap fun p =>
      match p with | .pendingProjLoans ℓ _ _ => some ℓ | _ => none)
  let nestEmpLoans : List Loan :=
    fd.regions.flatMap fun r => ((A_in_nest r).flatMap activeBorrowMutTys).map Prod.fst
  let ctx₀ : NestedResCtx GF := callDagCtxExt ctx resBor resLoan remAbs outerChildEdge outlEdge
    remAbsShr outerChildEdgeShr outlEdgeShr L' fd absIds pipeIds dirBorLoans nestEmpLoans muts
  let ctx' : NestedResCtx GF := clearStaticIdCtx staticId ctx₀
  let fracsReq' : AbsId → FracMap := fun aid =>
    if aid ∈ staticId :: As_mk.map RegionAbs.absId then
      match (pipeIds.zip nestedInner).find? (fun p => p.1 == aid) with
      | some _ => FracMap.empty
      | none =>
        match (absIds.zip fd.regions).find? (fun p => p.1 == aid) with
        | some (_, r) => shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))
        | none => FracMap.empty
    else fracsAbsReq aid
  let fracsOut' : AbsId → FracMap := fun aid =>
    if aid ∈ staticId :: As_mk.map RegionAbs.absId then
      match (pipeIds.zip nestedInner).find? (fun p => p.1 == aid) with
      | some _ => FracMap.empty
      | none =>
        match (absIds.zip fd.regions).find? (fun p => p.1 == aid) with
        | some (_, r) => shrFoldNested (inShrs.filter fun x => x.1 == r)
        | none => FracMap.empty
    else fracsAbsOut aid
  have hL_pairs_nd : ((shrs.map (fun e => (e.ℓ_out, e.ℓ_pl)) ++ muts.map (fun m => (m.ℓ_out, m.ℓ_pl))).map Prod.fst).Nodup := by
    rw [List.map_append, List.map_map, List.map_map]
    refine List.nodup_append.mpr ⟨hb.shrs_nodup, hb.muts_nodup, fun ℓ₁ h1 ℓ₂ h2 heq => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
    obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp h2
    exact hb.disj_mut_shr m hm_m e he heq.symm
  have hL_old : ∀ ℓ, Ω_n.containsLoan ℓ → L' ℓ = L ℓ := fun ℓ hΩc => by
    refine overrideLoanMapN_not_mem fun hm => ?_
    rw [List.map_append, List.map_map, List.map_map, List.mem_append] at hm
    rcases hm with h1 | h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1; exact (he_info e he).2 hΩc
    · obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp h2; exact (hm_info m hm_m).2 hΩc
  have hL_shrs : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl := fun e he =>
    overrideLoanMapN_mem hL_pairs_nd (List.mem_append_left _ (List.mem_map_of_mem he))
  have hL_muts : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl := fun m hm_m =>
    overrideLoanMapN_mem hL_pairs_nd (List.mem_append_right _ (List.mem_map_of_mem hm_m))
  have hL_ext_not : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → L' ℓ = L ℓ := fun ℓ ℓ_pl hLe => by
    refine overrideLoanMapN_not_mem fun hm => ?_
    rw [List.map_append, List.map_map, List.map_map, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact hL_ext_not_shrs ℓ ℓ_pl hLe h1
    · exact hL_ext_not_muts ℓ ℓ_pl hLe h2
  have hS_shrs_nd : ((shrs.map RetShrLeafDag.toN).map RetShrLeafN.ℓ_out).Nodup := by
    rw [List.map_map]; exact hb.shrs_nodup
  have hS_old : ∀ ℓ, Ω_n.containsLoan ℓ → S' ℓ = S ℓ := fun ℓ hΩc => by
    refine overrideShrCtxN_not_mem fun hm => ?_
    rw [List.map_map] at hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    exact (he_info e he).2 hΩc
  have hS_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafDag.ℓ_out → S' ℓ = S ℓ := fun ℓ hnot =>
    overrideShrCtxN_not_mem (by rw [List.map_map]; exact hnot)
  have hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv) := fun e he =>
    overrideShrCtxN_mem hS_shrs_nd (List.mem_map_of_mem he)
  have hS_sym_not : ∀ σ, σ ∉ symBs.map RetSymBLeafDag.σ → S_sym' σ = S_sym σ := fun _ hm =>
    overrideSymCtxDag_not_mem hm
  have hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real := fun _ hm =>
    overrideSymCtxDag_mem hb.symBs_nodup hm
  have hS_sym_old : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId :=
    fun r hr p hp => hS_sym_not p.symId fun hm => by
      obtain ⟨b, hb_m, hbeq⟩ := List.mem_map.mp hm
      obtain ⟨σ_p, τ_p, rfl⟩ := projInputsDag_projs_projBorrows (hin_dag r hr) p hp
      dsimp only [AbsProj.symId] at hbeq
      exact (projPartitionOk_not_fresh_dag hpart_ok (List.mem_flatMap.mpr ⟨r, hr, hp⟩))
        (hbeq ▸ hsymBs_fresh b hb_m)
  have hL_inShrs : ∀ x ∈ inShrs, L' x.2.1 = L x.2.1 := fun x hx =>
    hL_old x.2.1 (State.containsLoan_of_containsLoanShr (hin_ok x hx).2.1)
  have hin_ok' : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S' x.2.1 = some (x.2.2.2, hv_s) := fun x hx => by
    obtain ⟨hr, hls, hv_s, hS_x⟩ := hin_ok x hx
    exact ⟨hr, hls, hv_s, (hS_old x.2.1 (State.containsLoan_of_containsLoanShr hls)).trans hS_x⟩
  have hL_arg_pos : ∀ ℓ, 1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum → L' ℓ = L ℓ := fun ℓ hpos => by
    obtain ⟨v, hv, hvc⟩ := list_sum_pos_mem_dag (Val.countBorrowMut ℓ) argVals hpos
    have hv_loan : v.containsLoan ℓ = Bool.true :=
      Val.containsLoan_of_containsBorrowMut (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr hvc)
    refine overrideLoanMapN_not_mem fun hm => ?_
    rw [List.map_append, List.map_map, List.map_map, List.mem_append] at hm
    rcases hm with h1 | h2
    · obtain ⟨e, he, hℓ_eq⟩ := List.mem_map.mp h1
      dsimp only [Function.comp_def] at hℓ_eq
      subst hℓ_eq
      have hc_out : AbsMapDag.containsLoan A_out e.ℓ_out :=
        ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in, (hb.mut_in e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
          by simp [Val.containsLoan]⟩⟩
      rw [hdisjOut v hv e.ℓ_out (.inr (.inl hc_out))] at hv_loan; cases hv_loan
    · obtain ⟨m, hm_m, hℓ_eq⟩ := List.mem_map.mp h2
      dsimp only [Function.comp_def] at hℓ_eq
      subst hℓ_eq
      have hc_out : AbsMapDag.containsLoan A_out m.ℓ_out :=
        ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb.mut_in m.ρ _).mpr (.inr ⟨m, hm_m, rfl, rfl⟩),
          by simp [Val.containsLoan]⟩⟩
      rw [hdisjOut v hv m.ℓ_out (.inr (.inl hc_out))] at hv_loan; cases hv_loan
  have hinBor_pos : ∀ ℓ, ℓ ∈ dirBorLoans ++ nestEmpLoans →
      1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum := fun ℓ hℓ => by
    rcases List.mem_append.mp hℓ with hdir | hnest
    · rcases List.mem_append.mp hdir with hdir_m | hpipe_m
      · obtain ⟨r, hr, hp⟩ := List.mem_flatMap.mp hdir_m
        obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hp
        obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hsl
        exact (h_inBor_wf _ _ _ _ _ (hin_dag r hr) sl.1
          (.inl ⟨sl, List.mem_flatMap.mpr ⟨w, List.mem_append_left _ hw, hwm⟩, rfl⟩)).1
      · obtain ⟨r, hr, hp⟩ := List.mem_flatMap.mp hpipe_m
        obtain ⟨p, hp_m, hfm⟩ := List.mem_filterMap.mp hp
        cases p with
        | pendingProjLoans ℓ' τ R =>
          simp only [Option.some.injEq] at hfm; cases hfm
          exact (h_inBor_wf _ _ _ _ _ (hin_dag r hr) ℓ (.inr ⟨.pendingProjLoans ℓ τ R, hp_m, τ, R, rfl⟩)).1
        | _ => cases hfm
    · obtain ⟨r, hr, hp⟩ := List.mem_flatMap.mp hnest
      obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hp
      obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hsl
      exact (h_inBor_wf _ _ _ _ _ (hin_dag r hr) sl.1
        (.inl ⟨sl, List.mem_flatMap.mpr ⟨w, List.mem_append_right _ hw, hwm⟩, rfl⟩)).1
  have hL_dir : ∀ r ∈ fd.regions, ∀ sl ∈ (A_in_dir r).flatMap activeBorrowMutTys, L' sl.1 = L sl.1 :=
    fun r hr sl hsl => hL_arg_pos sl.1 (hinBor_pos sl.1 (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨r, hr, List.mem_map_of_mem hsl⟩))))
  have hL_nest : ∀ r ∈ fd.regions, ∀ sl ∈ (A_in_nest r).flatMap activeBorrowMutTys, L' sl.1 = L sl.1 :=
    fun r hr sl hsl => hL_arg_pos sl.1 (hinBor_pos sl.1 (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨r, hr, List.mem_map_of_mem hsl⟩)))
  have hctx_resBor_dir : ∀ r ∈ fd.regions, ∀ sl ∈ (A_in_dir r).flatMap activeBorrowMutTys,
      isNestedMutSlot sl.2 = Bool.true → ctx₀.resBor sl.1 = resBor (L' sl.1) := fun r hr sl hsl _ => by
    have hm_dir : sl.1 ∈ dirBorLoans := List.mem_append_left _
      (List.mem_flatMap.mpr ⟨r, hr, List.mem_map_of_mem hsl⟩)
    dsimp only [ctx₀, callDagCtxExt]
    simp only [List.contains_iff_mem.mpr hm_dir, ↓reduceIte]
  have hL_ctx_pipe : ∀ r ∈ fd.regions, ∀ p ∈ P_in r, ∀ ℓ τ R,
      p = .pendingProjLoans ℓ τ R → L' ℓ = L ℓ ∧ ctx₀.resBor ℓ = resBor (L' ℓ) :=
    fun r hr p hp ℓ τ R hpeq => by
      have hm_dir : ℓ ∈ dirBorLoans := List.mem_append_right _
        (List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr ⟨p, hp, by simp [hpeq]⟩⟩)
      refine ⟨hL_arg_pos ℓ (hinBor_pos ℓ (List.mem_append_left _ hm_dir)), ?_⟩
      dsimp only [ctx₀, callDagCtxExt]
      simp only [List.contains_iff_mem.mpr hm_dir, ↓reduceIte]
  have hctx_resBor_nest : ∀ r ∈ fd.regions, ∀ sl ∈ (A_in_nest r).flatMap activeBorrowMutTys,
      isNestedMutSlot sl.2 = Bool.true → ∀ v shr, (emp : IProp GF) ⊢ ctx₀.resBor sl.1 v shr :=
    fun r hr sl hsl _ v shr => by
      have hnot_dir : sl.1 ∉ dirBorLoans := by
        intro hmem
        rcases List.mem_append.mp hmem with hdir_m | hpipe_m
        · obtain ⟨r', hr', hp'⟩ := List.mem_flatMap.mp hdir_m
          obtain ⟨sl', hsl', heq⟩ := List.mem_map.mp hp'
          exact h_dir_nest_disj r' r (A_in_dir r') (A_in_nest r') (A_in r').2 (P_in r')
            (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r)
            (hin_dag r' hr') (hin_dag r hr) sl.1 ⟨sl', hsl', heq⟩ ⟨sl, hsl, rfl⟩
        · obtain ⟨r', hr', hp'⟩ := List.mem_flatMap.mp hpipe_m
          obtain ⟨p, hp_m, hfm⟩ := List.mem_filterMap.mp hp'
          cases p with
          | pendingProjLoans ℓ' τ' R' =>
            simp only [Option.some.injEq] at hfm
            exact projInputsDag_pipe_nest_disjoint (hin_dag r' hr') (hin_dag r hr) hnd_bms sl.1
              ⟨.pendingProjLoans ℓ' τ' R', hp_m, τ', R', hfm ▸ rfl⟩ ⟨sl, hsl, rfl⟩
          | _ => cases hfm
      have hm_nest : sl.1 ∈ nestEmpLoans :=
        List.mem_flatMap.mpr ⟨r, hr, List.mem_map_of_mem hsl⟩
      dsimp only [ctx₀, callDagCtxExt]
      have hc_dir : dirBorLoans.contains sl.1 = Bool.false := Bool.eq_false_iff.mpr fun h =>
        hnot_dir (List.contains_iff_mem.mp h)
      rw [hc_dir, List.contains_iff_mem.mpr hm_nest]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .rfl
  have hctx_resLoan : ∀ m ∈ muts, ctx₀.resLoan m.ℓ_out = resLoan m.ℓ_pl := fun m hm_m => by
    dsimp only [ctx₀, callDagCtxExt]
    rw [find?_muts_eq_some_of_nodup hb.muts_nodup hm_m]
  have hCtxWF₀ : UniversalNestedCtxWF ctx₀ :=
    universalNestedCtxWF_callDagCtxExt hctx₀ remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr L' fd absIds pipeIds
      dirBorLoans nestEmpLoans muts hresLoan_indep hresLoan_dup hresBor_dup
  have hCtxWF' : UniversalNestedCtxWF ctx' :=
    universalNestedCtxWF_clearStaticIdCtx staticId hCtxWF₀
  have hpin' : ExtSymCtxPin S_sym_ext S_sym' (Ω'.set (.unnamed u) v_p) :=
    extSymCtxPin_of_callSymbolicDag hwf₀.wf hargs hinst habs hres hlook hupd
      hΩ_fin.allUniqueAbs hpin₀ fun σ hnf => hS_sym_not σ fun hm => by
        obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hm
        exact hnf (hsymBs_fresh b hb_m)
  have hctx_old₀ := dag_ctx_old (ctx := ctx) (resBor := resBor) (resLoan := resLoan)
    (remAbs := remAbs) (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
    (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
    (L' := L') (fd := fd) (dirBorLoans := dirBorLoans) (nestEmpLoans := nestEmpLoans)
    hwf₀.wf hwf₀.waitsOnWF hwf₀.pendingProjWF hargs hfresh_ids hinBor_pos
    (fun m hm_m => (hm_info m hm_m).2)
  have hctx_old := hctx_old_clearStaticIdCtx hwaits_n hstaticFresh hctx_old₀
  have hdag_As_mk := dag_hdag_As (ctx := ctx) (resBor := resBor) (resLoan := resLoan)
    (remAbs := remAbs) (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
    (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
    (L' := L') (dirBorLoans := dirBorLoans) (nestEmpLoans := nestEmpLoans) (muts := muts)
    hndR hsub_ni hndNI hlenA hlenP hnd_ids hedge_call_mk
  have hdag_As : ∀ B ∈ As,
      (ctx'.consumers B.absId).Nodup ∧
      (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
      ctx'.consumers B.absId = B.consumers := by
    rw [hAs_eq_mk]
    exact hdag_As_append_mkStaticOutAbs_clearStaticIdCtx hstatic_not_in_As_mk hno_wait_static hdag_As_mk
  have hreq_old : ∀ B ∈ Ω_n.abs, fracsReq' B.absId = fracsAbsReq B.absId := fun B hB => by
    have hnot : B.absId ∉ staticId :: As_mk.map RegionAbs.absId := fun hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · exact hstaticFresh ⟨B, hB, heq⟩
      · obtain ⟨C, hC, hCid⟩ := List.mem_map.mp hm'
        exact hAs_mk_fresh C hC (hCid ▸ List.mem_map_of_mem hB)
    dsimp only [fracsReq']
    split
    · rename_i h; exact absurd h hnot
    · rfl
  have hout_old : ∀ B ∈ Ω_n.abs, fracsOut' B.absId = fracsAbsOut B.absId := fun B hB => by
    have hnot : B.absId ∉ staticId :: As_mk.map RegionAbs.absId := fun hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · exact hstaticFresh ⟨B, hB, heq⟩
      · obtain ⟨C, hC, hCid⟩ := List.mem_map.mp hm'
        exact hAs_mk_fresh C hC (hCid ▸ List.mem_map_of_mem hB)
    dsimp only [fracsOut']
    split
    · rename_i h; exact absurd h hnot
    · rfl
  have hfind_static_pipe : (pipeIds.zip nestedInner).find? (fun p => p.1 == staticId) = none := by
    rw [List.find?_eq_none]
    intro p hp hbeq
    exact hstaticDisj (List.mem_append_right _ (beq_iff_eq.mp hbeq ▸ (List.of_mem_zip hp).1))
  have hfind_static_main : (absIds.zip fd.regions).find? (fun p => p.1 == staticId) = none := by
    rw [List.find?_eq_none]
    intro p hp hbeq
    exact hstaticDisj (List.mem_append_left _ (beq_iff_eq.mp hbeq ▸ (List.of_mem_zip hp).1))
  have hreq_static : fracsReq' staticId = FracMap.empty := by
    dsimp only [fracsReq']
    simp only [List.mem_cons_self, ↓reduceIte, hfind_static_pipe, hfind_static_main]
  have hout_static : fracsOut' staticId = FracMap.empty := by
    dsimp only [fracsOut']
    simp only [List.mem_cons_self, ↓reduceIte, hfind_static_pipe, hfind_static_main]
  have hq_pipe : ∀ r ∈ nestedInner,
      let A_p := dagPipeAbs fd absIds pipeIds P_in P_out pipeChildTys noPureShr r
      fracsReq' A_p.absId = FracMap.empty ∧ fracsOut' A_p.absId = FracMap.empty := fun r hr => by
    have hr_reg := hsub_ni r hr
    have hmem_p : dagPipeAbs fd absIds pipeIds P_in P_out pipeChildTys noPureShr r ∈ As_mk :=
      buildDagAbsList_mem_pipe (regions := fd.regions) (nestedInner := nestedInner)
        (absIds := absIds) (pipeIds := pipeIds) (outerOf := outerOf) (outlives := fd.outlives)
        (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_in ρ ++ P_out ρ)
        (mainVals := fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (mainProjs := fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys)
        (outlivesEdgeTys := outlEdgeTys) (noPureShr := noPureShr) hr_reg hr
    have hfp := (hfinds.2 r hr).1
    dsimp only [fracsReq', fracsOut', dagPipeAbs]
    simp only [List.mem_cons_of_mem _ (List.mem_map_of_mem hmem_p), ↓reduceIte]
    rw [hfp]; exact ⟨rfl, rfl⟩
  have hq_main : ∀ r ∈ fd.regions,
      let A_m := dagMainAbs fd absIds pipeIds A_in A_out outerEdgeTys outlEdgeTys noPureShr r
      fracsReq' A_m.absId = shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ∧
      fracsOut' A_m.absId = shrFoldNested (inShrs.filter fun x => x.1 == r) := fun r hr => by
    have hmem_m : dagMainAbs fd absIds pipeIds A_in A_out outerEdgeTys outlEdgeTys noPureShr r ∈ As_mk :=
      buildDagAbsList_mem_main (regions := fd.regions) (nestedInner := nestedInner)
        (absIds := absIds) (pipeIds := pipeIds) (outerOf := outerOf) (outlives := fd.outlives)
        (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_in ρ ++ P_out ρ)
        (mainVals := fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (mainProjs := fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys)
        (outlivesEdgeTys := outlEdgeTys) (noPureShr := noPureShr) hr
    have hfm := hfinds.1 r hr
    dsimp only [fracsReq', fracsOut', dagMainAbs]
    simp only [List.mem_cons_of_mem _ (List.mem_map_of_mem hmem_m), ↓reduceIte]
    dsimp only [dagMainAbs] at hfm
    rw [hfm.1, hfm.2]; exact ⟨rfl, rfl⟩
  have hreq_new : ∀ A ∈ As, ∀ ℓ, optQpLe (fracsReq' A.absId ℓ)
      (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ) := fun A hA ℓ => by
    rw [hAs_eq_mk] at hA
    rcases List.mem_append.mp hA with hA_mk | hA_st
    · rcases buildDagAbsList_mem_cases hA_mk with ⟨r, _, hr_ni, rfl⟩ | ⟨r, hr, rfl⟩
      · rw [(hq_pipe r hr_ni).1]; dsimp only [FracMap.empty]; trivial
      · rw [(hq_main r hr).1]
        exact shrFoldNested_filter_le_dag shrs (fun e => e.ρ == r) ℓ
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA_st
      rw [hreq_static]; exact optQpLe_none _
  have hfold_As : foldAbsFrac As fracsOut' = shrFoldNested inShrs := by
    rw [hAs_eq_mk, foldAbsFrac_append_mkStaticOutAbs_call As_mk staticId (A_out staticRegion).1 fracsOut' hout_static]
    exact foldAbsFrac_buildDagAbsList_eq hndR hlenA hlenP hndNI hnd_ids
      (fun x hx => (hin_ok x hx).1)
      (fun r hr => (hq_pipe r hr).2)
      (fun r hr => (hq_main r hr).2)
  have hin_clean : ∀ r ∈ fd.regions, ∀ w ∈ (A_in r).1, ∀ ℓ, Val.findSharedLoan? ℓ w = none :=
    fun r hr w hw ℓ => (projInputsDag_vals_clean (hin_dag r hr) w (hA_in_vals r hr ▸ hw)).1 ℓ
  have hexists_shr_As : ∀ e ∈ shrs, ∃ A ∈ As, Val.loanShr e.ℓ_out e.v_in ∈ A.vals := fun e he => by
    have hmem_app := mem_append_staticRegion_of_nonStaticRegions hret_regs e.ρ (he_info e he).1
    rcases List.mem_append.mp hmem_app with hr_reg | hr_st
    · have hmem_m := buildDagAbsList_mem_main (regions := fd.regions) (nestedInner := nestedInner)
        (absIds := absIds) (pipeIds := pipeIds) (outerOf := outerOf) (outlives := fd.outlives)
        (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_in ρ ++ P_out ρ)
        (mainVals := fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (mainProjs := fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys)
        (outlivesEdgeTys := outlEdgeTys) (noPureShr := noPureShr) hr_reg
      exact ⟨_, hAs_eq_mk ▸ List.mem_append_left _ hmem_m,
        List.mem_append_right _ ((hb.mut_in e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩))⟩
    · have hρ_eq : e.ρ = staticRegion := List.mem_singleton.mp hr_st
      have hw : Val.loanShr e.ℓ_out e.v_in ∈ (A_out staticRegion).1 :=
        (hb.mut_in staticRegion _).mpr (.inl ⟨e, he, hρ_eq, rfl⟩)
      cases hlst : (A_out staticRegion).1 with
      | nil => rw [hlst] at hw; cases hw
      | cons v₀ vs =>
        refine ⟨{ absId := staticId, regions := [staticRegion], vals := v₀ :: vs, projs := [] }, ?_, hlst ▸ hw⟩
        rw [hAs_eq_mk, hlst, mkStaticOutAbs_cons]
        exact List.mem_append_right _ List.mem_cons_self
  have hfsl_all := findSharedLoanVal?_pushAbsList_general Ω_n As shrs
    RetShrLeafDag.ℓ_out RetShrLeafDag.v_in
    (fun e he => (he_info e he).2)
    hb.shrs_nodup
    (fun e he => (he_vin_props e he).1)
    hexists_shr_As
    (fun A hA w hw => by
      rcases hAs_shape A hA with hnil | ⟨r, hvals⟩ | ⟨r, hr, hvals⟩
      · rw [hnil] at hw; cases hw
      · rw [hvals] at hw
        rcases (hb.mut_in r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact .inr ⟨e, he, rfl⟩
        · exact .inl fun _ => rfl
      · rw [hvals] at hw
        rcases List.mem_append.mp hw with hw_in | hw_out
        · exact .inl (hin_clean r hr w hw_in)
        · rcases (hb.mut_in r w).mp hw_out with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · exact .inr ⟨e, he, rfl⟩
          · exact .inl fun _ => rfl)
  have h_exp_bind := hfsl_all.1
  have hfsl_mem := hfsl_all.2.1
  have hfsl_not := hfsl_all.2.2.1
  have h_exp_fresh : ∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω_n.FreshSym σ :=
    fun σ hcs => expandShrLoansAux_freshSym_dag
      (fun ℓ w hw σ' hσ' => by
        obtain ⟨e, he, _, rfl⟩ := hfsl_all.2.2.2 ℓ w hw
        exact (he_vin_props e he).2.2 σ' hσ')
      (absListLoanShrCount As + 1) v_out σ (fun σ' hσ' => hout_dag.freshSym_of_containsSym_val σ' hσ') hcs
  have hval_exp_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeafDag.σ) :=
    hb.valAllSymBs_perm_expand As h_exp_bind
  have hval_split_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm
      (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs)) := by
    have hp1 := ProjOutputDag.valAllSymBs_expandShrLoans_perm
      (nodup_append_staticRegion hndR hnoStaticReg) hout_dag
      (mem_append_staticRegion_of_nonStaticRegions hret_regs)
      (fun r _ ℓ w hw => by
        obtain ⟨e, he, _, heq⟩ | ⟨_, _, _, hm_eq⟩ := (hb.mut_in r _).mp hw
        · cases heq; exact h_exp_bind e he
        · cases hm_eq)
    have hpeq := perm_buildDagAbsList_main_vals_symBs
      (regions := fd.regions) (nestedInner := nestedInner) (absIds := absIds) (pipeIds := pipeIds)
      (outerOf := outerOf) (outlives := fd.outlives) (pipeProjs := fun ρ => P_in ρ ++ P_out ρ)
      (mainProjs := fun ρ => (A_in ρ).2 ++ (A_out ρ).2) (A_in := A_in) (A_out := A_out)
      (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys)
      (outlEdgeTys := outlEdgeTys) (noPureShr := noPureShr)
      (fun r hr w hw => (projInputsDag_vals_clean (hin_dag r hr) w (hA_in_vals r hr ▸ hw)).2.2.1)
    have hrhs : ((fd.regions ++ [staticRegion]).flatMap fun r => (A_out r).1.flatMap valAllSymBs) =
        As.flatMap (fun A => A.vals.flatMap valAllSymBs) := by
      rw [List.flatMap_append, List.flatMap_singleton, hAs_eq_mk, List.flatMap_append,
        flatMap_vals_symBs_mkStaticOutAbs, ← hpeq]
    rwa [hrhs] at hp1
  have hAs_projs_some : ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro A hA p hp hnp
    rw [hAs_eq_mk] at hA
    rcases List.mem_append.mp hA with hA_mk | hA_st
    · rcases buildDagAbsList_mem_cases hA_mk with ⟨r, hr, _, rfl⟩ | ⟨r, hr, rfl⟩
      · exfalso
        rcases List.mem_append.mp hp with hp_in | hp_out
        · obtain ⟨ℓ, τ_in, hpeq⟩ := (h_reg_all r hr _ _ _ _ (hin_dag r hr)).2.2.1 p hp_in
          subst hpeq; cases hnp
        · rw [hb.pipe_projs_eq r] at hp_out
          obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp_out
          cases hnp
      · rcases List.mem_append.mp hp with hp_in | hp_out
        · obtain ⟨sr, hsr, hsp⟩ := hin_projs_spine r _ _ _ _ (hin_dag r hr) p hp_in hnp
          exact ⟨sr, (hS_sym_old r hr p hp_in).trans hsr, hsp⟩
        · obtain ⟨b, hb_m, hbo, _, rfl⟩ := (hb.symB_projs_mem r p).mp hp_out
          refine ⟨b.real, hS_sym_sb b hb_m, fun hno => ?_⟩
          have hwf := b.real_wf
          cases hr_b : b.real with
          | owned lv shrOrig =>
            rw [hr_b] at hwf
            exact ShrSpineOK_of_SymTyMatchesOwn hwf.1 hno
          | shared u_pl shrOrig =>
            rw [hr_b] at hwf
            exact False.elim (by rw [hwf.2.2.2.2.2.2] at hbo; cases hbo)
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA_st; cases hp
  have hAs_ls_iff : ∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) ↔ ℓ ∈ shrs.map RetShrLeafDag.ℓ_out := by
    intro ℓ; constructor
    · rintro ⟨A, hA, hc⟩
      have hout_ls : ∀ {r : RegionVar} {w : Val}, w ∈ (A_out r).1 → w.containsLoanShr ℓ = Bool.true →
          ℓ ∈ shrs.map RetShrLeafDag.ℓ_out := by
        intro r w hw hc'
        rcases (hb.mut_in r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc'
          rcases hc' with rfl | hsub
          · exact List.mem_map_of_mem he
          · rw [containsLoanShr_false_of_findSharedLoan?_none_dag e.v_in ((he_vin_props e he).1 ℓ)] at hsub
            cases hsub
        · cases hc'
      rcases hAs_shape A hA with hnil | ⟨r, hvals⟩ | ⟨r, hr, hvals⟩
      · simp [RegionAbs.containsLoanShr, hnil] at hc
      · simp only [RegionAbs.containsLoanShr, hvals, List.any_eq_true] at hc
        obtain ⟨w, hw, hc'⟩ := hc
        exact hout_ls hw hc'
      · simp only [RegionAbs.containsLoanShr, hvals, List.any_append, Bool.or_eq_true, List.any_eq_true] at hc
        rcases hc with ⟨w, hw, hc'⟩ | ⟨w, hw, hc'⟩
        · rw [containsLoanShr_false_of_findSharedLoan?_none_dag w (hin_clean r hr w hw ℓ)] at hc'
          cases hc'
        · exact hout_ls hw hc'
    · intro hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      obtain ⟨A, hA, hw⟩ := hexists_shr_As e he
      exact ⟨A, hA, List.any_eq_true.mpr ⟨_, hw, by simp [Val.containsLoanShr]⟩⟩
  have hL_ext_not_As : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ∀ A ∈ As, A.containsLoanMut ℓ = Bool.false := by
    intro ℓ ℓ_pl hLe A hA
    have hout_no_lm : ∀ {r : RegionVar} {w : Val}, w ∈ (A_out r).1 → w.containsLoanMut ℓ = Bool.false := by
      intro r w hw
      rcases (hb.mut_in r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, hm_m, _, rfl⟩
      · have he_vin_noMut : ∀ ℓ', e.v_in.containsLoanMut ℓ' = Bool.false := by
          cases hfl : e.isFlatShr with
          | true => intro ℓ'; rw [e.h_flat_eq hfl]; dsimp only [Val.mkSym]; split <;> rfl
          | false => intro ℓ'; exact retUnfoldedValMatchDag_noLoanMut_dag (hb.unf_shr_refs e he hfl).2
        simp [Val.containsLoanMut, he_vin_noMut ℓ]
      · have hne : ℓ ≠ m.ℓ_out := fun heq =>
          hL_ext_not_muts ℓ ℓ_pl hLe (heq ▸ List.mem_map_of_mem hm_m)
        simp [Val.containsLoanMut, hne]
    rcases hAs_shape A hA with hnil | ⟨r, hvals⟩ | ⟨r, hr, hvals⟩
    · simp [RegionAbs.containsLoanMut, hnil]
    · simp only [RegionAbs.containsLoanMut, hvals, List.any_eq_false]
      intro w hw; simp [hout_no_lm hw]
    · simp only [RegionAbs.containsLoanMut, hvals, List.any_append, Bool.or_eq_false_iff, List.any_eq_false]
      exact ⟨fun w hw => by simp [(projInputsDag_vals_clean (hin_dag r hr) w (hA_in_vals r hr ▸ hw)).2.1 ℓ],
        fun w hw => by simp [hout_no_lm hw]⟩
  have hA_in_clean : ∀ r ∈ fd.regions, ∀ w ∈ (A_in r).1, ∀ σ τ, valContainsSymWithTy w σ τ = Bool.false :=
    fun r hr w hw σ τ => (projInputsDag_vals_clean (hin_dag r hr) w (hA_in_vals r hr ▸ hw)).2.2.2 σ τ
  have habs_n_wf : ∀ σ τ, (∃ A ∈ Ω_n.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ_anon.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := by
    rintro σ τ ⟨A, hA, w, hw, hc⟩
    obtain ⟨hv, hgv, hdt⟩ := hwf₀.symWT σ τ (.inr ⟨A, habs_n ▸ hA, w, hw, hc⟩)
    exact ⟨hv, (hρ_anon_sym σ).trans hgv, hdt⟩
  ihave Hshr_rets_perm := (rawShrTokBag_perm (by
    simpa [List.map_append, List.map_map, Function.comp_def] using
      (hb.shr_perm.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)))).mp $$ Hraw_rets
  ihave Hshr_rets_app := (rawShrTokBag_append (γt := γt)
    (shrs.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl))
    ((symBs.flatMap RetSymBLeafDag.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))).mp $$ Hshr_rets_perm
  icases Hshr_rets_app with ⟨Hshrs_full, Hsb_ret⟩
  icases rawShrTokBag_split_ret_pool_dag shrs $$ Hshrs_full with ⟨Hhalf₁, Hhalf₂⟩
  let pipePred : RegionVar → BackClosure Eff → IProp GF := fun r bp =>
    let outerParents := ((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
      (fun ρ' => (ρ', (fd.dagOuterEdgeDataTysAt ρ' r).length))
    ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge
      remAbsShr outerChildEdgeShr r
      (llbcDagPendingLoansListAt r fd.params arg_llbcs)
      outerParents
      (llbcDagPendingBorrowsAt r fd.retTy v_ret_llbc)
      (fd.remSlotTysFor r).length
      bp (!fd.emitBack && !fd.hasNonStaticMutSignature)
  let mainPred : RegionVar → Bool → BackClosure Eff → IProp GF := fun r isInner bm =>
    let outlInEdges := (outlChildren r).map
      (fun rs => (rs, (fd.remEdgeSlotTysFor rs r).length))
    let nestOutTargets := (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)).map
      (fun ρ_in => (ρ_in, (fd.dagOuterEdgeDataTysAt r ρ_in).length))
    let outlOutTargets := (fd.regions.filter (fun rl => (outlChildren rl).contains r)).map
      (fun rl => (rl, (fd.remEdgeSlotTysFor r rl).length))
    ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr r isInner
      (llbcLoansAt r fd.retTy v_ret_llbc)
      (if isInner then llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++ llbcDagRetMutProjSlotsAt r fd.retTy v_ret_llbc
       else llbcMutProjSlotsAt r fd.retTy v_ret_llbc)
      (if isInner then adtShrSlotsAt r fd.retTy v_ret_llbc ++ llbcDagAdtShrSlotsAt r fd.retTy v_ret_llbc
       else adtShrSlotsAt r fd.retTy v_ret_llbc)
      (if isInner then (fd.remSlotTysFor r).length else 0)
      outlInEdges
      (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
      (if isInner then
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
          ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2)
       else (fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
      (if isInner then
        (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2
       else (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
      nestOutTargets outlOutTargets
      (shrTokAt r shrRets) (shrTokAt r allShrs)
      bm (!fd.emitBack && !fd.hasNonStaticMutSignature)
  let pipeAbs := dagPipeAbs fd absIds pipeIds P_in P_out pipeChildTys noPureShr
  let mainAbs := dagMainAbs fd absIds pipeIds A_in A_out outerEdgeTys outlEdgeTys noPureShr
  have hpipe_ent : ∀ (ρ_abs : SemEnv Eff) (r : RegionVar), r ∈ fd.regions →
      nestedInner.contains r = Bool.true → ∀ (bp : BackClosure Eff),
      ρ_abs.getBack (pipeAbs r).absId = some bp →
      pipePred r bp ⊢ OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx₀
        (fracsReq' (pipeAbs r).absId) (fracsOut' (pipeAbs r).absId) (pipeAbs r) := by
    intro ρ_abs r hr hni bp hback_p
    have hmem_m : ∀ {ρ}, ρ ∈ fd.regions → mainAbs ρ ∈ As_mk := fun hρ =>
      buildDagAbsList_mem_main (regions := fd.regions)
        (nestedInner := nestedInner) (absIds := absIds) (pipeIds := pipeIds) (outerOf := outerOf)
        (outlives := fd.outlives) (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_in ρ ++ P_out ρ)
        (mainVals := fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (mainProjs := fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (outlivesEdgeTys := outlEdgeTys)
        (noPureShr := noPureShr) hρ
    have hres := dag_pipe_entry_entails (GF := GF) (Eff := Eff) (γt := γt) (E := E)
      (L := L) (L' := L') (S' := S') (S_sym' := S_sym') (ρ_abs := ρ_abs) (ctx := ctx) (ctx' := ctx₀)
      (fracsReq' := fracsReq') (fracsOut' := fracsOut') (Ω_n := Ω_n) (fd := fd)
      (absIds := absIds) (pipeIds := pipeIds) (argVals := argVals) (arg_llbcs := arg_llbcs) (arg_hvs := arg_hvs)
      (A_in_dir := A_in_dir) (A_in_nest := A_in_nest) (A_in_projs := fun ρ => (A_in ρ).2)
      (P_in := P_in) (P_out := P_out) (A_out := A_out) (v_out := v_out)
      (v_ret_llbc := v_ret_llbc) (hv_ret := hv_ret) (shrRets := shrRets)
      (muts := muts) (shrs := shrs) (syms := syms) (symBs := symBs)
      (pipeChildTys := pipeChildTys) (noPureShr := noPureShr)
      (dirBorLoans := dirBorLoans) (nestEmpLoans := nestEmpLoans)
      (resBor := resBor) (resLoan := resLoan) (remAbs := remAbs)
      (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
      (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
      hCtxWF₀ rfl hndR hlenA hfinds hlen_llbcs
      (fun ρ hρ => ⟨(h_reg_all ρ hρ _ _ _ _ (hin_dag ρ hρ)).2.1,
        (h_reg_all ρ hρ _ _ _ _ (hin_dag ρ hρ)).2.2.1⟩)
      hb
      (fun ρ hρ p hp ℓ τ R hpeq => hL_ctx_pipe ρ hρ p hp ℓ τ R hpeq)
      hnoPure_eq
      (fun ρ hρ hpure_m hnp => hpure _ (hAs_eq_mk ▸ List.mem_append_left _ (hmem_m hρ))
        (not_isStatic_of_mem_buildDagAbsList hnoStaticReg (hmem_m hρ)) hpure_m hnp)
      hchild_pipe_eq hq_pipe hr (ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr) hni hback_p
    simpa [pipePred, outerOf, paramTys, outerRegionsOfInnerDagTys_eq_fd] using hres
  have hmain_ent : ∀ (ρ_abs : SemEnv Eff) (r : RegionVar), r ∈ fd.regions → ∀ (bm : BackClosure Eff),
      ρ_abs.getBack (mainAbs r).absId = some
        (let srcTys := fd.mainOutDataTysDagAt r
         let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
         if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm) →
      mainPred r (nestedInner.contains r) bm ⊢ OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx₀
        (fracsReq' (mainAbs r).absId) (fracsOut' (mainAbs r).absId) (mainAbs r) := by
    intro ρ_abs r hr bm hback_m
    have hr_ns : r ≠ staticRegion := ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr
    have hmem_m : mainAbs r ∈ As_mk := buildDagAbsList_mem_main (regions := fd.regions)
      (nestedInner := nestedInner) (absIds := absIds) (pipeIds := pipeIds) (outerOf := outerOf)
      (outlives := fd.outlives) (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_in ρ ++ P_out ρ)
      (mainVals := fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (mainProjs := fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
      (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (outlivesEdgeTys := outlEdgeTys)
      (noPureShr := noPureShr) hr
    have hns_m : (mainAbs r).isStatic = Bool.false :=
      not_isStatic_of_mem_buildDagAbsList hnoStaticReg hmem_m
    have hEdges := dag_main_edge_spec (GF := GF) (fd := fd) (absIds := absIds) (pipeIds := pipeIds)
      (outerOf := outerOf) (outlChildren := outlChildren) (_pipeChildTys := pipeChildTys)
      (outerEdgeTys := outerEdgeTys) (outlEdgeTys := outlEdgeTys)
      (mainVals := fun ρ => (A_in ρ).1 ++ (A_out ρ).1)
      (mainProjs := fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
      (noPureShr := noPureShr) (ctx := ctx) (resBor := resBor) (resLoan := resLoan)
      (remAbs := remAbs) (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
      (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
      (L' := L') (dirBorLoans := dirBorLoans) (nestEmpLoans := nestEmpLoans) (muts := muts)
      rfl rfl hndR hsub_ni hndNI hlenA hlenP hfinds hedge_outs.2.1 hedge_outs.2.2 hr
    have hSlots := dag_main_slot_spec (hlc := hlc) (GF := GF) (L := L) (L' := L') (ctx' := ctx₀)
      (Ω_n := Ω_n) (fd := fd) (argVals := argVals) (arg_llbcs := arg_llbcs) (arg_hvs := arg_hvs)
      (A_in := A_in) (A_out := A_out) (A_in_dir := A_in_dir) (A_in_nest := A_in_nest)
      (P_in := P_in) (P_out := P_out) (v_out := v_out) (v_ret_llbc := v_ret_llbc) (hv_ret := hv_ret)
      (shrRets := shrRets) (muts := muts) (shrs := shrs) (syms := syms) (symBs := symBs)
      (resBor := resBor) (resLoan := resLoan)
      hlen_llbcs hlen_hvs htm_args h_reg_all hin_dag hA_in_vals hb (fun e he => (he_vin_props e he).2.1)
      hL_dir hL_muts hctx_resBor_dir hctx_resLoan hr (A_main := mainAbs r) rfl rfl
      (outlChildren r |>.map fun rs => (rs, (fd.remEdgeSlotTysFor rs r).length))
      (outlChildren r |>.filterMap (lookupDagAbsId? (absIds.zip fd.regions)))
      (hEdges.2.2.1.imp fun h => h.1)
      (by
        have hw : (mainAbs r).waitsOn = (if fd.nestedInnerRegionsDag.contains r then
            [(lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0] else []) ++
            (outlChildren r).filterMap (lookupDagAbsId? (absIds.zip fd.regions)) := hEdges.1
        cases hi : fd.nestedInnerRegionsDag.contains r
        · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hw ⊢; exact hw
        · have hhead : (mainAbs r).waitsOn.headD 0 =
              (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0 := by
            simp only [hi, ↓reduceIte] at hw; rw [hw]; rfl
          simp only [hi, ↓reduceIte] at hw ⊢
          rw [hhead]; exact hw)
      (fun hi => by
        have hw : (mainAbs r).waitsOn = (if fd.nestedInnerRegionsDag.contains r then
            [(lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0] else []) ++
            (outlChildren r).filterMap (lookupDagAbsId? (absIds.zip fd.regions)) := hEdges.1
        simp only [hi, ↓reduceIte] at hw
        have hhead : (mainAbs r).waitsOn.headD 0 =
            (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0 := by
          rw [hw]; rfl
        rw [hhead]
        exact (hEdges.2.1 hi).1)
    have hflat := dag_main_projMut_flat_helpers htm_args h_reg_all hin_dag hwsDag hdag hb hr
      (A_main := mainAbs r) rfl
    have hMutH := dag_main_projMut_entails_helpers (L := L) (L' := L') (S_sym := S_sym) (S_sym' := S_sym')
      (ctx' := ctx₀) htm_ret h_reg_all h_concMut h_projMut hin_dag hwsDag hdag hb hProjMut
      hL_nest hS_sym_sb hS_sym_old hctx_resBor_nest hr (A_main := mainAbs r) rfl
      hflat.1 hflat.2.2.2.1
    have hShrH := dag_main_shr_entails_helpers (hlc := hlc) (GF := GF) (γt := γt) (L := L) (L' := L')
      (S' := S') (S_sym := S_sym) (S_sym' := S_sym')
      hperm hin_ok' h_inShr_dom h_projShr hin_dag hA_in_vals hb hProjShr
      hL_shrs hL_inShrs (fun e he => ⟨e.hv, hS_shrs e he⟩) hS_sym_sb hS_sym_old
      hr hr_ns (A_main := mainAbs r) rfl rfl
    have hno_triples : ∀ w ∈ (mainAbs r).vals, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ := by
      intro w hw ℓs p ℓ
      rcases List.mem_append.mp hw with hw_in | hw_out
      · exact valShrTriples_false_of_no_findSharedLoan? (hin_clean r hr w hw_in) ℓs p ℓ
      · rcases (hb.mut_in r w).mp hw_out with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
        · intro ht
          dsimp only [valShrTriples] at ht
          rcases ht with ⟨_, hn⟩ | ht'
          · exact valShrNodes_false_of_no_findSharedLoan? (he_vin_props e he).1 ℓ p hn
          · exact valShrTriples_false_of_no_findSharedLoan? (he_vin_props e he).1 ℓs p ℓ ht'
        · simp [valShrTriples]
    have hpure_m : ITree.Iris.pureShrM GF Eff = Bool.true →
        (mainAbs r).noPureShr = Bool.false → (!fd.emitBack && !fd.hasNonStaticMutSignature) = Bool.true := fun hp1 hp2 =>
      hpure (mainAbs r) (hAs_eq_mk ▸ List.mem_append_left _ hmem_m) hns_m hp1 hp2
    have hchild_m : (mainAbs r).childOutTys = fd.outerChildDataTysDagAt r :=
      dag_A_main_childOutTys_eq
        (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_in ρ ++ P_out ρ)
        (mainVals := fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (mainProjs := fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        (pipeChildTys := pipeChildTys) (noPureShr := noPureShr)
        rfl rfl hndR hndNI hlenA hlenP hedge_outs.2.1 hedge_outs.2.2 hr
    have hback_m' : ρ_abs.getBack (mainAbs r).absId = some
        (let srcTys := (fd.backOutDataTysAt r ++
          (if nestedInner.contains r then
            (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r) else [])) ++ (mainAbs r).childOutTys
         let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
         if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm) := by
      simpa [FunDecl.mainOutDataTysDagAt, nestedInner, hchild_m] using hback_m
    have hres := dag_main_of_specs (Eff := Eff) (E := E) hns_m hpure_m hback_m' hno_triples
      (hq_main r hr).1 (hq_main r hr).2 hEdges hSlots
      hflat.2.1 hflat.2.2.1 hflat.2.2.2.2.1 hflat.2.2.2.2.2 hMutH hShrH
    dsimp only [mainPred]
    cases hni : nestedInner.contains r
    · have hni' : fd.nestedInnerRegionsDag.contains r = Bool.false := hni
      rw [hni'] at hres
      dsimp only [ConcreteAbsInterpDagMainG] at hres ⊢
      exact hres
    · have hni' : fd.nestedInnerRegionsDag.contains r = Bool.true := hni
      rw [hni'] at hres
      exact hres
  have hlift_As_mk_to_As : ∀ (ρ_abs : SemEnv Eff),
      (∀ A_st ∈ mkStaticOutAbs staticId (A_out staticRegion).1, (ρ_abs.getBack A_st.absId).isSome = Bool.true) →
      OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx₀ fracsReq' fracsOut' As_mk
        (edgesExtraOuts []) (edgesExtraIns []) (edgesExtraShrOuts []) (edgesExtraShrIns []) ⊢
      OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' As
        (edgesExtraOuts []) (edgesExtraIns []) (edgesExtraShrOuts []) (edgesExtraShrIns []) := by
    intro ρ_abs hback_st_all
    have hctx_lift :
        OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx₀ fracsReq' fracsOut' As_mk
          (edgesExtraOuts []) (edgesExtraIns []) (edgesExtraShrOuts []) (edgesExtraShrIns []) ⊢
        OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' As_mk
          (edgesExtraOuts []) (edgesExtraIns []) (edgesExtraShrOuts []) (edgesExtraShrIns []) :=
      OwnAbsListNested.congr_ctx_on_stmt
        (fun _ _ _ _ _ _ => rfl)
        (fun _ _ _ _ _ _ => rfl)
        (fun _ _ _ _ _ _ => rfl)
        (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩)
        (fun A hA => clearStaticIdCtx_consumers_ne
          (fun heq => hstatic_not_in_As_mk (List.mem_map.mpr ⟨A, hA, heq⟩)) ctx₀)
        (fun A hA cid _ => clearStaticIdCtx_edgeChildTys_ne
          (fun heq => hstatic_not_in_As_mk (List.mem_map.mpr ⟨A, hA, heq⟩)) ctx₀ cid)
        (fun A hA pid hpid => clearStaticIdCtx_edgeChildTys_ne
          (fun heq => hno_wait_static A hA (by rw [← heq]; exact hpid)) ctx₀ A.absId)
        (fun _ _ _ _ _ => rfl)
        (fun _ _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl)
    rw [hAs_eq_mk]
    refine hctx_lift.trans ?_
    cases hlst : (A_out staticRegion).1 with
    | nil =>
      rw [mkStaticOutAbs_nil, List.append_nil]
    | cons v₀ vs =>
      have hA_st_mem : { absId := staticId, regions := [staticRegion], vals := v₀ :: vs, projs := [] } ∈
          mkStaticOutAbs staticId (A_out staticRegion).1 := by
        rw [hlst, mkStaticOutAbs_cons]; exact List.mem_cons_self
      have hback_st : (ρ_abs.getBack staticId).isSome = Bool.true := hback_st_all _ hA_st_mem
      have hvals_wf : ∀ w ∈ v₀ :: vs, w.isStaticAbsVal = Bool.true :=
        hlst ▸ (hout_dag.staticRegion_spec hretShape).2.2
      have hvals_no_shr : ∀ w ∈ v₀ :: vs,
          (∃ ℓ τ, w = .loanMut ℓ τ) ∨ (∃ ℓ u, w = .loanShr ℓ u ∧ ∀ ℓ', u.containsLoanShr ℓ' = Bool.false) := by
        intro w hw
        have hw' : w ∈ (A_out staticRegion).1 := hlst ▸ hw
        rcases (hb.mut_in staticRegion w).mp hw' with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
        · exact .inr ⟨e.ℓ_out, e.v_in, rfl, fun ℓ' =>
            containsLoanShr_false_of_findSharedLoan?_none_dag e.v_in ((he_vin_props e he).1 ℓ')⟩
        · exact .inl ⟨m.ℓ_out, m.τ, rfl⟩
      exact ownAbsListNested_append_mkStaticOutAbs_call hback_st hreq_static hout_static hvals_wf hvals_no_shr
        (edgesExtraOuts_nil staticId) (edgesExtraIns_nil staticId)
        (edgesExtraShrOuts_nil staticId) (edgesExtraShrIns_nil staticId)
  let srcEntryPred : RegionVar × Bool × List (BackClosure Eff) → IProp GF := fun entry =>
    let r := entry.1
    if entry.2.1 then
      match entry.2.2 with
      | [b_pipe, b_main] => iprop(pipePred r b_pipe ∗ mainPred r true b_main)
      | _ => iprop(False)
    else
      match entry.2.2 with
      | [b_main] => mainPred r false b_main
      | _ => iprop(False)
  have hAs_flat_eq : As_mk = fd.regions.flatMap (fun r =>
      if nestedInner.contains r = Bool.true then [pipeAbs r, mainAbs r] else [mainAbs r]) := by
    dsimp only [As_mk, buildDagAbsList, pipeAbs, mainAbs, dagPipeAbs, dagMainAbs, nestedInner, outerOf, paramTys]
    refine congrArg (fun f => List.flatMap f fd.regions) (funext fun r => ?_)
    cases fd.nestedInnerRegionsDag.contains r
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
  have heds : (edgesExtraOuts (GF := GF) [] = fun _ => []) ∧
      (edgesExtraIns (GF := GF) [] = fun _ => []) ∧
      (edgesExtraShrOuts (GF := GF) [] = fun _ => []) ∧
      (edgesExtraShrIns (GF := GF) [] = fun _ => []) :=
    ⟨funext edgesExtraOuts_nil, funext edgesExtraIns_nil,
      funext edgesExtraShrOuts_nil, funext edgesExtraShrIns_nil⟩
  imod Hwp_it
  by_cases hms : fd.hasNonStaticMutSignature = Bool.true
  · have hback_len' : backHVs.length = fd.regions.length +
        (fd.regions.filter fun r => nestedInner.contains r).length :=
      Eq.trans (by simpa [hms] using hback_len)
        (congrArg (fd.regions.length + ·) (list_filter_contains_length_eq_dag hndR hsub_ni hndNI).symm)
    obtain ⟨ρ_backs, hbind_aux⟩ := bindCallBacksDagAux_exists_of_buildDagAbsList As_mk rfl backHVs
      (bindStaticCallBacks As ρ_anon) hback_len'
    have hbind_for : bindCallBacksDagFor fd As backHVs ρ_anon = some ρ_backs := by
      dsimp only [bindCallBacksDagFor]
      rw [hAs_filt]
      exact hbind_aux
    have hbacks_spec := bindCallBacksDagAux_buildDagAbsList_hback hndR hsub_ni hndNI hlenA hlenP hnd_ids
      backHVs (bindStaticCallBacks As ρ_anon) ρ_backs hback_len' hbind_aux
    let ρ_abs : SemEnv Eff := SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs
    have hρ_backs_prog : ∀ x, ρ_backs.getVar (.prog x) = ρ_anon.getVar (.prog x) :=
      fun x => getVar_bindCallBacksDagFor hbind_for (.prog x)
    have hρ_backs_sym : ∀ σ, ρ_backs.getVar (.sym σ) = ρ_anon.getVar (.sym σ) :=
      fun σ => getVar_bindCallBacksDagFor hbind_for (.sym σ)
    have hρ_backs_anon : ∀ u', ρ_backs.getVar (.anon u') = ρ_anon.getVar (.anon u') :=
      fun u' => getVar_bindCallBacksDagFor hbind_for (.anon u')
    have hρ_backs_back_old : ∀ A ∈ Ω_n.abs, ρ_backs.getBack A.absId = ρ_anon.getBack A.absId :=
      fun A hA => getBack_bindCallBacksDagFor_of_not_mem hbind_for fun hm => by
        obtain ⟨C, hC, hCid⟩ := List.mem_map.mp hm
        exact hAs_fresh C hC (hCid ▸ List.mem_map_of_mem hA)
    have hback_pipe_true : ∀ (ρ_abs : SemEnv Eff) (r : RegionVar), r ∈ fd.regions →
        nestedInner.contains r = Bool.true → ∀ bp,
        iprop(⌜ρ_abs.getBack (pipeAbs r).absId = some bp⌝ ∗ pipePred r bp) ⊢
          OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx₀
            (fracsReq' (pipeAbs r).absId) (fracsOut' (pipeAbs r).absId) (pipeAbs r) := by
      intro ρ_abs r hr hni bp
      iintro ⟨%hback_p, Hp⟩
      iapply (hpipe_ent ρ_abs r hr hni bp hback_p)
      iexact Hp
    have hback_main_true : ∀ (ρ_abs : SemEnv Eff) (r : RegionVar), r ∈ fd.regions → ∀ bm,
        iprop(⌜ρ_abs.getBack (mainAbs r).absId = some
          (let srcTys := fd.mainOutDataTysDagAt r
           let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
           if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)⌝ ∗
          mainPred r (nestedInner.contains r) bm) ⊢
          OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx₀
            (fracsReq' (mainAbs r).absId) (fracsOut' (mainAbs r).absId) (mainAbs r) := by
      intro ρ_abs r hr bm
      iintro ⟨%hback_m, Hm⟩
      iapply (hmain_ent ρ_abs r hr bm hback_m)
      iexact Hm
    ihave Hwp_it' : LeanDev.ITree.Iris.wpMWith E Φ_panic
        (bindValSymsValITree (v_out.expandShrLoans As) hv_ret
          (fun ρ_sym => LeanDev.ITree.ITree.bind
            (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
            fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
          ρ_backs) Ψ $$ [Hwp_it]
    · dsimp only [_idx]
      simp only [hms, hbind_for, ↓reduceIte]
      iexact Hwp_it
    let pipePredG : RegionVar → BackClosure Eff → IProp GF := fun r bp =>
      iprop(⌜ρ_abs.getBack (pipeAbs r).absId = some bp⌝ ∗ pipePred r bp)
    let mainPredG : RegionVar → Bool → BackClosure Eff → IProp GF := fun r isInner bm =>
      iprop(⌜ρ_abs.getBack (mainAbs r).absId = some
        (let srcTys := fd.mainOutDataTysDagAt r
         let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
         if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)⌝ ∗
        mainPred r isInner bm)
    ihave Hbacks_src : ([∗list] entry ∈ pairRegionsWithDagBacks fd.regions nestedInner backHVs,
        srcEntryPred entry) $$ [Hbacks_list]
    · simp only [hms, ↓reduceIte]
      dsimp only [srcEntryPred, pipePred, mainPred, outerOf, outlChildren, nestedInner]
      simp only [Bool.false_eq_true, ↓reduceIte]
      irevert Hbacks_list; simp only [hms]; iintro H; iexact H
    ihave Hbacks_norm : ([∗list] entry ∈ pairRegionsWithDagBacks fd.regions nestedInner backHVs,
        let r := entry.1
        if entry.2.1 then
          match entry.2.2 with
          | [b_pipe, b_main] => iprop(pipePredG r b_pipe ∗ mainPredG r true b_main)
          | _ => iprop(False)
        else
          match entry.2.2 with
          | [b_main] => mainPredG r false b_main
          | _ => iprop(False)) $$ [Hbacks_src]
    · iapply (bigSepL_mem_conseq (GF := GF) (P := srcEntryPred) _)
      · intro entry hentry
        have hsp := hbacks_spec entry hentry
        have hflag := mem_pairRegionsWithDagBacks_flag fd.regions nestedInner backHVs hentry
        dsimp only [srcEntryPred]
        cases hfl_e : entry.2.1
        · simp only [hfl_e, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
          rcases h_bs : entry.2.2 with _ | ⟨bm, tl⟩
          · rw [h_bs] at hsp
          · cases tl with
            | nil =>
              rw [h_bs] at hsp
              have hbm_abs := (getBack_bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs
                (mainAbs entry.1).absId).trans hsp
              iintro Hm
              isplitl []
              · ipureintro; exact hbm_abs
              · dsimp only [mainPred, hflag, hfl_e]; iexact Hm
            | cons _ _ => rw [h_bs] at hsp
        · simp only [hfl_e, ↓reduceIte] at hsp ⊢
          rcases h_bs : entry.2.2 with _ | ⟨bp, tl⟩
          · rw [h_bs] at hsp
          · cases tl with
            | nil => rw [h_bs] at hsp
            | cons bm tl2 =>
              cases tl2 with
              | nil =>
                rw [h_bs] at hsp
                have hbp_abs : ρ_abs.getBack (pipeAbs entry.1).absId = some bp := by
                  rw [getBack_bindValSyms]; exact hsp.1
                have hbm_abs := (getBack_bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs
                  (mainAbs entry.1).absId).trans hsp.2
                iintro ⟨Hp, Hm⟩
                isplitl [Hp]
                · isplitl []
                  · ipureintro; exact hbp_abs
                  · dsimp only [pipePred]; iexact Hp
                · isplitl []
                  · ipureintro; exact hbm_abs
                  · dsimp only [mainPred]; iexact Hm
              | cons _ _ => rw [h_bs] at hsp
      · iexact Hbacks_src
    ihave Habs_As_mk : OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx₀ fracsReq' fracsOut' As_mk
        (edgesExtraOuts []) (edgesExtraIns []) (edgesExtraShrOuts []) (edgesExtraShrIns []) $$ [Hbacks_norm]
    · rw [heds.1, heds.2.1, heds.2.2.1, heds.2.2.2, hAs_flat_eq]
      iapply (funSpecPostNested_dag_to_ownAbsList (GF := GF) (Eff := Eff) (γt := γt) (E := E)
        (L' := L') (S' := S') (S_sym' := S_sym') (ρ_abs := ρ_abs) (ctx' := ctx₀)
        (fracsReq' := fracsReq') (fracsOut' := fracsOut')
        nestedInner pipeAbs mainAbs pipePredG mainPredG fd.regions backHVs hback_len'
        (fun r hr hni bp => hback_pipe_true ρ_abs r hr hni bp)
        (fun r hr bm => hback_main_true ρ_abs r hr bm))
      iexact Hbacks_norm
    ihave Habs_As := hlift_As_mk_to_As ρ_abs (fun A_st hA_st => by
      dsimp only [ρ_abs]
      rw [getBack_bindValSyms]
      have hwf_st := mkStaticOutAbs_staticWF (id := staticId) (hout_dag.staticRegion_spec hretShape).2.2 A_st hA_st
      exact getBack_bindCallBacksDagFor_static_isSome hbind_for hAs_nd
        (hAs_eq_mk ▸ List.mem_append_right _ hA_st) hwf_st.1) $$ Habs_As_mk
    have hvf_inst := hOwn_ret L' S' S_sym' ρ_abs.vars hL_muts
      (fun e he => ⟨hL_shrs e he, hS_shrs e he⟩)
      ((hb.bind_syms As ρ_backs.vars h_exp_bind).1)
      (fun b hb_m => ⟨hS_sym_sb b hb_m, fun _ => (hb.bind_syms As ρ_backs.vars h_exp_bind).2.1 b hb_m⟩)
    ihave Hvf_ret := hvf_inst $$ Hhalf₁
    iapply (call_post_assign_core_dag (L := L) (L' := L') (S := S) (S' := S')
      (S_sym := S_sym) (S_sym' := S_sym') (uMap := uMap) (st := st) (ctx := ctx) (ctx' := ctx')
      (fracsEnv' := fracsEnv') (loanFracsEnv := loanFracsEnv)
      (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut)
      (fracsReq' := fracsReq') (fracsOut' := fracsOut')
      (f_pool' := f_pool'') (ls_pool := ls_pool) (inSymBs := argVals.flatMap valAllSymBs)
      (ρ_n := ρ_anon) (ρ_abs := ρ_abs) (ρ_backs := ρ_backs)
      (regions := fd.regions) (As := As) (A_in := A_in) (A_out := A_out) (P_out := P_out)
      (vs_ret := vs_ret) (hv_ret := hv_ret) (dv_p := dv_p) (newEdges := [])
      (k := k) (Φ_panic := Φ_panic) (Ψ := Ψ)
      UniversalNestedCtxWF hCtxWF' henv hstep_n
      hρ_backs_prog hρ_backs_sym hρ_backs_anon hρ_backs_back_old
      hρ_anon_peek habs_n_wf habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
      ⟨hv_ret_llbc, hv_ret_out, hv_ret_sz, hvs_len⟩ htm_ret
      hpin' hΩ_fin hu_fin hclean_fin hebor_fin hsbor_fin hproj_fin hwaits_fin hpend_fin hslot_fin habs_nr_fin
      hstatic_fin
      hL_ext_dom_fin hout_dag hb hA_in_clean hAs_shape
      hL_old hS_old hS_not hL_shrs hS_shrs hS_sym_not hS_sym_sb
      hctx_old hdag_As hwaits_n hAs_no_wait_old (fun _ h => by cases h) (fun _ h => by cases h)
      hAs_nd hAs_fresh hb.symBs_nodup hsymBs_fresh hval_exp_perm hval_split_perm hAs_projs_some
      hreq_old hout_old hreq_new hfold_As
      (fun e he => (he_info e he).2) (fun x hx => (hin_ok x hx).2.1)
      hAs_ls_iff hL_ext_not_As hfsl_mem hfsl_not hb.shrs_nodup
      hL_ext_not hL_ext_not_shrs h_exp_fresh h_exp_bind rfl) $$
      Hinterm Habs_As Hhalf₂ Hsb_ret Hown_ret Hvf_ret Hwp_it'
  · have hmf : fd.hasNonStaticMutSignature = Bool.false := Bool.eq_false_iff.mpr hms
    have hni_nil : nestedInner = [] := by
      cases hni_c : nestedInnerRegionsDagOf fd.regions paramTys fd.retTy with
      | nil => exact hni_c
      | cons r₀ rs₀ =>
        have ht := hasNonStaticMutSignature_true_of_nestedInnerDag_ne_nil
          (regions := fd.regions) rfl rfl hparamShape hretShape (by rw [hni_c]; exact List.cons_ne_nil r₀ rs₀)
        rw [hmf] at ht; cases ht
    obtain ⟨_, hparams_hm_any, _⟩ := (FunDecl.hasNonStaticMutSignature_eq_false_iff fd).mp hmf
    have hparams_sh : ∀ τ ∈ paramTys, τ.staticShapeOk = Bool.true := fun τ hτ =>
      List.all_eq_true.mp hparamShape τ hτ
    have hparams_hm_f : ∀ τ ∈ paramTys, τ.hasNonStaticMutBorrows = Bool.false := fun τ hτ => by
      obtain ⟨⟨name, τ'⟩, hp, rfl⟩ := List.mem_map.mp hτ
      exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hparams_hm_any (name, τ') hp)
    let backs_def : List (BackClosure Eff) := fd.regions.flatMap fun r =>
      if nestedInner.contains r then [unitBackITreeNested, unitBackITreeNested] else [unitBackITreeNested]
    have hback_len_def : backs_def.length = fd.regions.length +
        (fd.regions.filter fun r => nestedInner.contains r).length := by
      dsimp only [backs_def]
      rw [hni_nil]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
      have hflt : (fd.regions.filter (fun _ => false)) = [] := List.filter_eq_nil_iff.mpr (by simp)
      rw [hflt, List.length_nil, Nat.add_zero]
      induction fd.regions with
      | nil => rfl
      | cons _ _ ih => simp [List.flatMap_cons, ih]
    let ρ_backs : SemEnv Eff := bindDefaultCallBacks As ρ_anon
    let ρ_abs : SemEnv Eff := SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs
    have hρ_backs_prog : ∀ x, ρ_backs.getVar (.prog x) = ρ_anon.getVar (.prog x) :=
      fun x => getVar_bindDefaultCallBacks As ρ_anon (.prog x)
    have hρ_backs_sym : ∀ σ, ρ_backs.getVar (.sym σ) = ρ_anon.getVar (.sym σ) :=
      fun σ => getVar_bindDefaultCallBacks As ρ_anon (.sym σ)
    have hρ_backs_anon : ∀ u', ρ_backs.getVar (.anon u') = ρ_anon.getVar (.anon u') :=
      fun u' => getVar_bindDefaultCallBacks As ρ_anon (.anon u')
    have hρ_backs_back_old : ∀ A ∈ Ω_n.abs, ρ_backs.getBack A.absId = ρ_anon.getBack A.absId :=
      fun A hA => getBack_bindDefaultCallBacks_of_not_mem As ρ_anon fun hm => by
        obtain ⟨C, hC, hCid⟩ := List.mem_map.mp hm
        exact hAs_fresh C hC (hCid ▸ List.mem_map_of_mem hA)
    have hback_def_r : ∀ r ∈ fd.regions, ρ_abs.getBack (mainAbs r).absId = some
        (let srcTys := fd.mainOutDataTysDagAt r
         let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
         if srcTys == tgtTys then unitBackITreeNested else wrapNestedMainBack srcTys tgtTys unitBackITreeNested) := by
      intro r hr
      have hr_ns : r ≠ staticRegion := ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr
      have hmem_m_mk : mainAbs r ∈ As_mk := buildDagAbsList_mem_main (regions := fd.regions)
        (nestedInner := nestedInner) (absIds := absIds) (pipeIds := pipeIds) (outerOf := outerOf)
        (outlives := fd.outlives) (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_in ρ ++ P_out ρ)
        (mainVals := fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (mainProjs := fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (outlivesEdgeTys := outlEdgeTys)
        (noPureShr := noPureShr) hr
      have hmem_m : mainAbs r ∈ As := hAs_eq_mk ▸ List.mem_append_left _ hmem_m_mk
      obtain ⟨k_i, hk_bnd, hk_eq⟩ := List.mem_iff_getElem.mp hmem_m
      have hgb := getBack_bindDefaultCallBacks_of_nodup As ρ_anon hAs_nd
        (List.getElem?_eq_some_iff.mpr ⟨hk_bnd, hk_eq⟩)
      have hbms_nil := projInputsDag_bms_eq_nil_of_hasNonStaticMutBorrows_false hr_ns hparams_sh hparams_hm_f (hin_dag r hr)
      have hprojs_nil := projInputsDag_projBorrows_eq_nil_of_hasNonStaticMutBorrows_false hr_ns hparams_sh hparams_hm_f (hin_dag r hr)
      have hflat := dag_main_projMut_flat_helpers htm_args h_reg_all hin_dag hwsDag hdag hb hr
        (A_main := mainAbs r) rfl
      have h_bm_out : (mainAbs r).borrowsMutData = [] := by
        have h1 : (A_in r).1.flatMap activeBorrowMutTys = [] := by
          rw [hA_in_vals r hr, List.flatMap_append, hbms_nil.1, hbms_nil.2, List.append_nil]
        have h2 : (A_out r).1.flatMap activeBorrowMutTys = [] :=
          List.flatMap_eq_nil_iff.mpr fun w hw => by
            rcases (hb.mut_in r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
            · exact (he_vin_props e he).2.1
            · rfl
        have hflat_bm : (mainAbs r).vals.flatMap activeBorrowMutTys = [] := by
          change ((A_in r).1 ++ (A_out r).1).flatMap activeBorrowMutTys = []
          rw [List.flatMap_append, h1, h2, List.append_nil]
        dsimp only [RegionAbs.borrowsMutData]
        exact List.flatMap_eq_nil_iff.mpr fun w hw =>
          activeBorrowsMutData_eq_nil_of_activeBorrowMutTys_eq_nil w
            (List.flatMap_eq_nil_iff.mp hflat_bm w hw)
      have h_pb_nil : (mainAbs r).projBorrowsData = [] := by
        simp only [RegionAbs.projBorrowsData]
        rw [hflat.2.2.2.1, hprojs_nil]
      have h_ppb_nil : (mainAbs r).pendingProjBorrowsData = [] := by
        simp only [RegionAbs.pendingProjBorrowsData]
        refine List.filterMap_eq_nil_iff.mpr fun p hp => ?_
        rcases List.mem_append.mp hp with hp_in | hp_out
        · obtain ⟨σ_p, τ_p, rfl⟩ := projInputsDag_projs_projBorrows (hin_dag r hr) p hp_in
          rfl
        · obtain ⟨b, _, _, _, rfl⟩ := (hb.symB_projs_mem r p).mp hp_out
          rfl
      have hallOut : (mainAbs r).allOutSlotData.map Prod.snd =
          ((A_in_dir r).flatMap activeBorrowMutTys).map (fun kp => eraseTyData kp.2) ++
          (((A_in_nest r).flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
            ((A_in r).2.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) := by
        simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, h_bm_out, h_pb_nil, h_ppb_nil,
          hbms_nil.1, hbms_nil.2, hprojs_nil]
      have hsrc_tgt := hasNonStaticMutSignature_false_src_eq_tgt_dag hr_ns hparamShape hmf
        ((h_reg_all r hr _ _ _ _ (hin_dag r hr)).2.2.2.2.2) hallOut
        (by rw [List.flatMap_append, hbms_nil.1, hbms_nil.2]; rfl)
      have hchild_m : (mainAbs r).childOutTys = fd.outerChildDataTysDagAt r :=
        dag_A_main_childOutTys_eq
          (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_in ρ ++ P_out ρ)
          (mainVals := fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (mainProjs := fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
          (pipeChildTys := pipeChildTys) (noPureShr := noPureShr)
          rfl rfl hndR hndNI hlenA hlenP hedge_outs.2.1 hedge_outs.2.2 hr
      have hbm_nil : (mainAbs r).borrowMutDataTys = [] := by
        simp [RegionAbs.borrowMutDataTys, RegionAbs.outSlotData, h_bm_out, h_pb_nil]
      rw [getBack_bindValSyms, hgb, hbm_nil]
      simp only [hchild_m, hsrc_tgt, beq_self_eq_true, ↓reduceIte]
      rfl
    ihave Hwp_it' : LeanDev.ITree.Iris.wpMWith E Φ_panic
        (bindValSymsValITree (v_out.expandShrLoans As) hv_ret
          (fun ρ_sym => LeanDev.ITree.ITree.bind
            (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
            fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
          ρ_backs) Ψ $$ [Hwp_it]
    · dsimp only [_idx]
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      iexact Hwp_it
    let pipePredD : RegionVar → BackClosure Eff → IProp GF := fun r bp =>
      iprop(⌜ρ_abs.getBack (pipeAbs r).absId = some bp⌝ ∗ pipePred r bp)
    let mainPredD : RegionVar → Bool → BackClosure Eff → IProp GF := fun r isInner bm =>
      iprop(⌜ρ_abs.getBack (mainAbs r).absId = some
        (let srcTys := fd.mainOutDataTysDagAt r
         let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
         if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)⌝ ∗
        mainPred r isInner bm)
    ihave Hbacks_src : ([∗list] entry ∈ pairRegionsWithDagBacks fd.regions nestedInner backs_def,
        srcEntryPred entry) $$ [Hbacks_list]
    · simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      dsimp only [srcEntryPred, pipePred, mainPred, outerOf, outlChildren, nestedInner, backs_def]
      simp only [Bool.false_eq_true, ↓reduceIte]
      irevert Hbacks_list; simp only [hmf]; iintro H; iexact H
    ihave Hbacks_norm : ([∗list] entry ∈ pairRegionsWithDagBacks fd.regions nestedInner backs_def,
        let r := entry.1
        if entry.2.1 then
          match entry.2.2 with
          | [b_pipe, b_main] => iprop(pipePredD r b_pipe ∗ mainPredD r true b_main)
          | _ => iprop(False)
        else
          match entry.2.2 with
          | [b_main] => mainPredD r false b_main
          | _ => iprop(False)) $$ [Hbacks_src]
    · iapply (bigSepL_mem_conseq (GF := GF) (P := srcEntryPred) _)
      · intro entry hentry
        have hdef_e : entry.1 ∈ fd.regions ∧ entry.2 = (Bool.false, [unitBackITreeNested]) := by
          have hentry' : entry ∈ pairRegionsWithDagBacks fd.regions []
              (fd.regions.flatMap fun r =>
                if ([] : List RegionVar).contains r then [unitBackITreeNested, unitBackITreeNested]
                else [unitBackITreeNested]) := by
            simpa [backs_def, hni_nil] using hentry
          exact mem_pairRegionsWithDagBacks_default fd.regions hentry'
        have hfl_f : entry.2.1 = Bool.false := congrArg Prod.fst hdef_e.2
        have hbs_eq : entry.2.2 = [unitBackITreeNested] := congrArg Prod.snd hdef_e.2
        dsimp only [srcEntryPred]
        simp only [hfl_f, Bool.false_eq_true, ↓reduceIte]
        rw [hbs_eq]
        iintro Hm
        isplitl []
        · ipureintro; exact hback_def_r entry.1 hdef_e.1
        · dsimp only [mainPred]; iexact Hm
      · iexact Hbacks_src
    ihave Habs_As_mk : OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx₀ fracsReq' fracsOut' As_mk
        (edgesExtraOuts []) (edgesExtraIns []) (edgesExtraShrOuts []) (edgesExtraShrIns []) $$ [Hbacks_norm]
    · rw [heds.1, heds.2.1, heds.2.2.1, heds.2.2.2, hAs_flat_eq]
      iapply (funSpecPostNested_dag_to_ownAbsList (GF := GF) (Eff := Eff) (γt := γt) (E := E)
        (L' := L') (S' := S') (S_sym' := S_sym') (ρ_abs := ρ_abs) (ctx' := ctx₀)
        (fracsReq' := fracsReq') (fracsOut' := fracsOut')
        nestedInner pipeAbs mainAbs pipePredD mainPredD fd.regions backs_def hback_len_def
        (fun r _ hni => False.elim (by rw [hni_nil] at hni; cases hni))
        (fun r hr bm => by
          have hni_f : nestedInner.contains r = Bool.false := by simp [hni_nil]
          iintro ⟨%hbm, Hm⟩
          iapply (hmain_ent ρ_abs r hr bm hbm)
          rw [hni_f]
          iexact Hm))
      iexact Hbacks_norm
    ihave Habs_As := hlift_As_mk_to_As ρ_abs (fun A_st hA_st => by
      dsimp only [ρ_abs]
      rw [getBack_bindValSyms]
      exact getBack_bindDefaultCallBacks_isSome As ρ_anon hAs_nd
        (hAs_eq_mk ▸ List.mem_append_right _ hA_st)) $$ Habs_As_mk
    have hvf_inst := hOwn_ret L' S' S_sym' ρ_abs.vars hL_muts
      (fun e he => ⟨hL_shrs e he, hS_shrs e he⟩)
      ((hb.bind_syms As ρ_backs.vars h_exp_bind).1)
      (fun b hb_m => ⟨hS_sym_sb b hb_m, fun _ => (hb.bind_syms As ρ_backs.vars h_exp_bind).2.1 b hb_m⟩)
    ihave Hvf_ret := hvf_inst $$ Hhalf₁
    iapply (call_post_assign_core_dag (L := L) (L' := L') (S := S) (S' := S')
      (S_sym := S_sym) (S_sym' := S_sym') (uMap := uMap) (st := st) (ctx := ctx) (ctx' := ctx')
      (fracsEnv' := fracsEnv') (loanFracsEnv := loanFracsEnv)
      (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut)
      (fracsReq' := fracsReq') (fracsOut' := fracsOut')
      (f_pool' := f_pool'') (ls_pool := ls_pool) (inSymBs := argVals.flatMap valAllSymBs)
      (ρ_n := ρ_anon) (ρ_abs := ρ_abs) (ρ_backs := ρ_backs)
      (regions := fd.regions) (As := As) (A_in := A_in) (A_out := A_out) (P_out := P_out)
      (vs_ret := vs_ret) (hv_ret := hv_ret) (dv_p := dv_p) (newEdges := [])
      (k := k) (Φ_panic := Φ_panic) (Ψ := Ψ)
      UniversalNestedCtxWF hCtxWF' henv hstep_n
      hρ_backs_prog hρ_backs_sym hρ_backs_anon hρ_backs_back_old
      hρ_anon_peek habs_n_wf habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
      ⟨hv_ret_llbc, hv_ret_out, hv_ret_sz, hvs_len⟩ htm_ret
      hpin' hΩ_fin hu_fin hclean_fin hebor_fin hsbor_fin hproj_fin hwaits_fin hpend_fin hslot_fin habs_nr_fin
      hstatic_fin
      hL_ext_dom_fin hout_dag hb hA_in_clean hAs_shape
      hL_old hS_old hS_not hL_shrs hS_shrs hS_sym_not hS_sym_sb
      hctx_old hdag_As hwaits_n hAs_no_wait_old (fun _ h => by cases h) (fun _ h => by cases h)
      hAs_nd hAs_fresh hb.symBs_nodup hsymBs_fresh hval_exp_perm hval_split_perm hAs_projs_some
      hreq_old hout_old hreq_new hfold_As
      (fun e he => (he_info e he).2) (fun x hx => (hin_ok x hx).2.1)
      hAs_ls_iff hL_ext_not_As hfsl_mem hfsl_not hb.shrs_nodup
      hL_ext_not hL_ext_not_shrs h_exp_fresh h_exp_bind rfl) $$
      Hinterm Habs_As Hhalf₂ Hsb_ret Hown_ret Hvf_ret Hwp_it'

theorem stmt_callSymbolic_dag_sound {hlc : HasLC} (GF : BundledGFunctors)
    [LLBC.Iris.LLBCGS hlc GF] (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (prog : Prog)
    (hprog_wf : ∀ (fn : FunName) (fd : FunDecl), prog.findFun? fn = some fd →
      (∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) ∧
      (fd.nestedInnerRegionsDag ≠ [] → ∀ τ ∈ fd.params.map Prod.snd, τ.noRefInRef = Bool.true)) :
    CallDagSoundProp GF Eff UniversalNestedCtxWF prog :=
  stmt_callSymbolicDag_of_postHook hprog_wf (dag_call_post_hook Eff prog)

end DagCallPostHookProof

end LeanDev.LLBCSharp.IrisWP
