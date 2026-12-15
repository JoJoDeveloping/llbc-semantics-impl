import LeanDev.LLBCSharp.StateWF.PanicWF
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallFinal
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallMkNested
import LeanDev.LLBCSharp.IrisWP.StmtSoundDagCallPanic

/-!
# Stage 1a/1b Unwind-Edge Symbolic Function-Call Soundness (`StmtSoundNestedCallPanic`)

Companion module to `StmtSoundNestedCallFinal`, `StmtSoundNestedCallMkNested`, and
`StmtSoundDagCallPanic` proving `CallNestedWithPanicSoundProp`
(`stmt_callSymbolicNestedWithPanic_sound`) for 2-branch unwind-edge Stage 1a/1b calls
(`SymEvalStmtITree.callSymbolicWithPanic` / `applyCallSymbolicWithPanicITree`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Stage 1b `mkNested` Panic Post-Call Helpers -/

section Nested2PanicPostInstall

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem tyFlattenTargetMatch_to_dag_np {r : RegionVar} :
    ∀ {τ : Ty} {ts : List DataTy}, TyFlattenTargetMatch r τ ts → TyFlattenTargetMatchDag r τ ts
  | _, _, .exact τ => .exact τ
  | _, _, .pair g0 g1 h0 h1 => .pair g0 g1 (tyFlattenTargetMatch_to_dag_np h0) (tyFlattenTargetMatch_to_dag_np h1)
  | _, _, .pairLeft g0 g1 h0 => .pairLeft g0 g1 (tyFlattenTargetMatch_to_dag_np h0)
  | _, _, .pairRight g0 g1 h1 => .pairRight g0 g1 (tyFlattenTargetMatch_to_dag_np h1)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem tyFlattenTargetMatchList_to_dag_np {r : RegionVar} :
    ∀ {τs : List Ty} {ts : List DataTy}, TyFlattenTargetMatchList r τs ts → TyFlattenTargetMatchDagList r τs ts
  | _, _, .nil => .nil
  | _, _, .cons h0 h1 => .cons (tyFlattenTargetMatch_to_dag_np h0) (tyFlattenTargetMatchList_to_dag_np h1)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_projs_projBorrows_np {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs → ∀ p ∈ projs, ∃ σ τ', p = .projBorrows σ τ' [r]
  | _, _, _, _, .ignore _ | _, _, _, _, .shared _ | _, _, _, _, .sharedOpaque _ _ _ _ _ | _, _, _, _, .mut _ =>
    fun _ hp => nomatch hp
  | _, _, _, _, .pair h0 h1 => fun p hp =>
    (List.mem_append.mp hp).elim (projInput_projs_projBorrows_np h0 p) (projInput_projs_projBorrows_np h1 p)
  | _, _, _, _, .sumLeft h _ _ | _, _, _, _, .sumRight h _ _ | _, _, _, _, .sharedNested _ _ _ _ h =>
    projInput_projs_projBorrows_np h
  | _, _, _, _, .symProj _ _ _ _ _ => fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ⟨_, _, rfl⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputNested_projs_projBorrows_np {Ω : State} {r : RegionVar} :
    ∀ {aa : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r aa v τ dir nest projs pipe → ∀ p ∈ projs, ∃ σ τ', p = .projBorrows σ τ' [r]
  | _, _, _, _, _, _, _, .base h => projInput_projs_projBorrows_np h
  | _, _, _, _, _, _, _, .pair h0 h1 => fun p hp =>
    (List.mem_append.mp hp).elim (projInputNested_projs_projBorrows_np h0 p) (projInputNested_projs_projBorrows_np h1 p)
  | _, _, _, _, _, _, _, .sumLeft h _ _ | _, _, _, _, _, _, _, .sumRight h _ _ =>
    projInputNested_projs_projBorrows_np h
  | _, _, _, _, _, _, _, .mutNested _ _ _ h => fun p hp => by
    split at hp; (nomatch hp); exact projInputNested_projs_projBorrows_np h p hp
  | _, _, _, _, _, _, _, .symProjInner _ _ _ _ => fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp; exact ⟨_, _, rfl⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputsNested_projs_projBorrows_np {Ω : State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested Ω r vs τs dir nest projs pipe → ∀ p ∈ projs, ∃ σ τ', p = .projBorrows σ τ' [r]
  | _, _, _, _, _, _, .nil => fun _ hp => nomatch hp
  | _, _, _, _, _, _, .cons h0 h1 => fun p hp =>
    (List.mem_append.mp hp).elim (projInputNested_projs_projBorrows_np h0 p) (projInputsNested_projs_projBorrows_np h1 p)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_vals_nil_of_containsRegion_false_np {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      τ.containsRegion r = Bool.false → ProjInput Ω r v τ vals projs → vals = []
  | _, _, _, _, _, .ignore _ | _, _, _, _, _, .symProj _ _ _ _ _ => rfl
  | _, _, _, _, hno, .pair h0 h1 => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    simp [projInput_vals_nil_of_containsRegion_false_np hno.1 h0,
      projInput_vals_nil_of_containsRegion_false_np hno.2 h1]
  | _, _, _, _, hno, .sumLeft h0 _ _ => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    exact projInput_vals_nil_of_containsRegion_false_np hno.1 h0
  | _, _, _, _, hno, .sumRight h1 _ _ => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    exact projInput_vals_nil_of_containsRegion_false_np hno.2 h1
  | _, _, _, _, hno, .shared _ | _, _, _, _, hno, .mut _ => by simp [Ty.containsRegion] at hno
  | _, _, _, _, hno, .sharedOpaque hmem _ _ _ _ => by
    rcases hmem with rfl | hc <;> simp [Ty.containsRegion, *] at hno
  | _, .ref ρ_b _, _, _, hno, .sharedNested _ _ _ _ hinner => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    have hne : (r == ρ_b) = Bool.false := beq_false_of_ne fun he => by subst he; simp at hno
    simp [hne, projInput_vals_nil_of_containsRegion_false_np hno.2 hinner]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputNested_vals_nil_of_containsRegion_false_np {Ω : State} {r : RegionVar} :
    ∀ {aa : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      τ.containsRegion r = Bool.false → ProjInputNested Ω r aa v τ dir nest projs pipe →
      dir = [] ∧ nest = []
  | _, _, _, _, _, _, _, hno, .base h =>
    ⟨projInput_vals_nil_of_containsRegion_false_np hno h, rfl⟩
  | _, _, _, _, _, _, _, hno, .pair h0 h1 => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    obtain ⟨d0, n0⟩ := projInputNested_vals_nil_of_containsRegion_false_np hno.1 h0
    obtain ⟨d1, n1⟩ := projInputNested_vals_nil_of_containsRegion_false_np hno.2 h1
    simp [d0, d1, n0, n1]
  | _, _, _, _, _, _, _, hno, .sumLeft h0 _ _ => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    exact projInputNested_vals_nil_of_containsRegion_false_np hno.1 h0
  | _, _, _, _, _, _, _, hno, .sumRight h1 _ _ => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    exact projInputNested_vals_nil_of_containsRegion_false_np hno.2 h1
  | _, _, .refMut ρ' _, _, _, _, _, hno, .mutNested _ _ _ hinner => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    have hne : (r == ρ') = Bool.false := beq_false_of_ne fun he => by subst he; simp at hno
    obtain ⟨d0, n0⟩ := projInputNested_vals_nil_of_containsRegion_false_np hno.2 hinner
    simp [hne, d0, n0]
  | _, _, _, _, _, _, _, _, .symProjInner _ _ _ _ => ⟨rfl, rfl⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem eraseDups_append_eq_nil_np {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (h : (xs ++ ys).eraseDups = []) : xs = [] ∧ ys = [] :=
  List.append_eq_nil_iff.mp (List.eq_nil_iff_forall_not_mem.mpr fun _ hx =>
    nomatch h ▸ List.mem_eraseDups.mpr hx)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputNested_nest_nil_of_collectOuter_nil_np {Ω : State} {r : RegionVar} :
    ∀ {aa : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      τ.collectNestedOuterRegions r = [] → ProjInputNested Ω r aa v τ dir nest projs pipe →
      nest = []
  | _, _, _, _, _, _, _, _, .base _ | _, _, _, _, _, _, _, _, .symProjInner _ _ _ _ => rfl
  | _, _, .pair _ _, _, _, _, _, hc, .pair h0 h1 => by
    dsimp only [Ty.collectNestedOuterRegions] at hc
    obtain ⟨hc0, hc1⟩ := eraseDups_append_eq_nil_np hc
    simp [projInputNested_nest_nil_of_collectOuter_nil_np hc0 h0,
      projInputNested_nest_nil_of_collectOuter_nil_np hc1 h1]
  | _, _, .sum _ _, _, _, _, _, hc, .sumLeft h0 _ _ => by
    dsimp only [Ty.collectNestedOuterRegions] at hc
    exact projInputNested_nest_nil_of_collectOuter_nil_np (eraseDups_append_eq_nil_np hc).1 h0
  | _, _, .sum _ _, _, _, _, _, hc, .sumRight h1 _ _ => by
    dsimp only [Ty.collectNestedOuterRegions] at hc
    exact projInputNested_nest_nil_of_collectOuter_nil_np (eraseDups_append_eq_nil_np hc).2 h1
  | _, _, .refMut ρ' τ_in, _, _, _, _, hc, .mutNested hbor hflat _ hinner => by
    by_cases hrr : (r == ρ') = Bool.true
    · simp [hrr]
    · have hne : (ρ' != r) = Bool.true := bne_iff_ne.mpr fun he => hrr (beq_iff_eq.mpr he.symm)
      have hcr : τ_in.containsRegion r = Bool.false := by
        cases h0 : τ_in.containsRegion r with
        | false => rfl
        | true =>
          dsimp only [Ty.collectNestedOuterRegions] at hc
          simp only [hne, hbor, hflat, h0, Bool.and_self, ↓reduceIte] at hc
          have hm : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegions r).eraseDups :=
            List.mem_eraseDups.mpr List.mem_cons_self
          rw [hc] at hm; nomatch hm
      obtain ⟨d0, n0⟩ := projInputNested_vals_nil_of_containsRegion_false_np hcr hinner
      simp [Bool.eq_false_iff.mpr hrr, d0, n0]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputsNested_nest_nil_of_not_inner_np {Ω : State} {r : RegionVar}
    {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty}
    (hr : r ∈ regions) (hnot : (nestedInnerRegionsOf regions paramTys retTy).contains r = Bool.false)
    {vs : List Val} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsNested Ω r vs paramTys dir nest projs pipe) :
    nest = [] := by
  have hcol := (collectNestedOuterRegions_empty_of_not_inner hr hnot).1
  have hgo : ∀ {vs' τs' d n pj pi}, (∀ τ ∈ τs', τ.collectNestedOuterRegions r = []) →
      ProjInputsNested Ω r vs' τs' d n pj pi → n = [] := by
    intro _ _ _ _ _ _ hc hp; induction hp with
    | nil => rfl
    | cons h0 _ ih =>
      simp [projInputNested_nest_nil_of_collectOuter_nil_np (hc _ (.head _)) h0,
        ih fun τ hτ => hc τ (.tail _ hτ)]
  exact hgo hcol h

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem buildNestedAbsList_panic_eq_dag_np {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_in : RegionVar → List Val × List AbsProj} {P_in : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy} {noPureShr : Bool}
    (hne_ni : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [])
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true) (hout_fd : fd.outlives = []) :
    buildNestedAbsList fd.regions (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy) absIds pipeIds
        (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy) (fun _ => []) P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
        pipeChildTys (fun _ _ => []) noPureShr =
      buildDagAbsList fd.regions (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy) absIds pipeIds
        (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives
        (fun _ => []) P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2) pipeChildTys (fun _ _ => []) (fun _ _ => []) noPureShr := by
  let paramTys := fd.params.map Prod.snd
  have hni_eq := nestedInnerRegionsDagOf_eq_of_wellShapedNested2Sig hne_ni hws2
  have houter_eq : outerRegionsOfInnerDagTys paramTys fd.retTy = outerRegionsOfInnerTys paramTys fd.retTy :=
    funext (outerRegionsOfInnerDagTys_eq_of_wellShapedNested2Sig hne_ni hws2)
  have hlk_eq : @lookupRegionAbsId? = @lookupDagAbsId? := rfl
  rw [hni_eq, houter_eq, hout_fd]
  dsimp only [buildNestedAbsList, buildDagAbsList, paramTys]; simp only [hlk_eq, List.flatMap_def]
  apply congrArg List.flatten; apply List.map_congr_left; intro ρ _
  have houtl_nil : ∀ r, outlivesChildrenFor fd.regions (nestedInnerRegionsOf fd.regions paramTys fd.retTy)
      (outerRegionsOfInnerTys paramTys fd.retTy) [] r = [] := fun _ => rfl
  have houtl_e : (fd.regions.filter fun r_long =>
      (outlivesChildrenFor fd.regions (nestedInnerRegionsOf fd.regions paramTys fd.retTy)
        (outerRegionsOfInnerTys paramTys fd.retTy) [] r_long).contains ρ) = [] :=
    List.filter_eq_nil_iff.mpr fun _ _ h => nomatch h
  by_cases hc : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains ρ = Bool.true
  · have hρ_ni := List.contains_iff_mem.mp hc
    have hfilt_o : (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy ρ).filter
        (fun ρ' => fd.regions.contains ρ') = outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy ρ :=
      List.filter_eq_self.mpr fun ρ' hρ' => (wellShapedNested2Sig_outer_closed hne_ni hws2 hρ_ni ρ' hρ').1
    have hnest_nil : ((nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).filter
        fun r_in => (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r_in).contains ρ) = [] :=
      List.filter_eq_nil_iff.mpr fun r_in hr_in hcon => by
        have := (wellShapedNested2Sig_outer_closed hne_ni hws2 hr_in ρ (List.contains_iff_mem.mp hcon)).2
        rw [hc] at this; nomatch this
    dsimp only [paramTys] at houtl_nil houtl_e
    simp only [hc, ↓reduceIte, hfilt_o, hnest_nil, houtl_nil ρ, houtl_e, List.filterMap_nil, List.append_nil]
  · dsimp only [paramTys] at houtl_nil houtl_e
    simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, houtl_nil ρ, houtl_e, List.filterMap_nil, List.append_nil]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem hedge_panic_of_hchild_panic_np {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_in : RegionVar → List Val × List AbsProj} {P_in : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy} {noPureShr : Bool} {As_panic : List RegionAbs}
    (hndR : fd.regions.Nodup) (hne_ni : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [])
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true) (hout_fd : fd.outlives = [])
    (hlenP : pipeIds.length = (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).length)
    (hAs_eq : As_panic = buildNestedAbsList fd.regions (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
        absIds pipeIds (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
        (fun _ => []) P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2) pipeChildTys (fun _ _ => []) noPureShr)
    (hchild_panic : As_panic.map RegionAbs.childOutTys = fd.callExpectedChildTysPanic) :
    (buildDagAbsList fd.regions (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy) absIds pipeIds
        (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives
        (fun _ => []) P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
        pipeChildTys (fun _ _ => []) (fun _ _ => []) noPureShr).map
      (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDagPanic := by
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
  have hni_fd : fd.nestedInnerRegions = nestedInner := funDecl_nestedInnerRegions_eq fd
  have hni_dag : nestedInnerRegionsDagOf fd.regions paramTys fd.retTy = nestedInner :=
    nestedInnerRegionsDagOf_eq_of_wellShapedNested2Sig hne_ni hws2
  have houter_eq : outerRegionsOfInnerDagTys paramTys fd.retTy = outerRegionsOfInnerTys paramTys fd.retTy :=
    funext (outerRegionsOfInnerDagTys_eq_of_wellShapedNested2Sig hne_ni hws2)
  have hndNI : nestedInner.Nodup := list_nodup_filter _ hndR
  have hnil_fm : ∀ (xs : List RegionVar),
      ((xs.filterMap fun r_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, ([] : List DataTy))).flatMap Prod.snd) = [] := by
    intro xs; rw [List.flatMap_eq_nil_iff]; intro q hq
    obtain ⟨r_in, _, hm⟩ := List.mem_filterMap.mp hq; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm; rfl
  have hch_eq : fd.regions.flatMap (fun ρ => if nestedInner.contains ρ then [pipeChildTys ρ, []] else [[]]) =
      fd.regions.flatMap (fun ρ => if nestedInner.contains ρ then [fd.remSlotTysPanicFor ρ, []] else [[]]) := by
    have h1 := hchild_panic; rw [hAs_eq] at h1
    dsimp only [buildNestedAbsList, FunDecl.callExpectedChildTysPanic] at h1
    rw [List.map_flatMap, hni_fd] at h1; rw [← h1]; simp only [List.flatMap_def]
    apply congrArg List.flatten; apply List.map_congr_left; intro ρ _
    dsimp only [nestedInner, paramTys] at hnil_fm ⊢
    by_cases hc : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains ρ = Bool.true
    · simp only [hc, ↓reduceIte, List.map_cons, List.map_nil, RegionAbs.childOutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, RegionAbs.childOutTys, hnil_fm]
  have hpipe_eq : ∀ ρ ∈ fd.regions, nestedInner.contains ρ = Bool.true → pipeChildTys ρ = fd.remSlotTysPanicFor ρ := by
    have hgo : ∀ (rs : List RegionVar),
        rs.flatMap (fun ρ => if nestedInner.contains ρ then [pipeChildTys ρ, []] else [[]]) =
        rs.flatMap (fun ρ => if nestedInner.contains ρ then [fd.remSlotTysPanicFor ρ, []] else [[]]) →
        ∀ ρ ∈ rs, nestedInner.contains ρ = Bool.true → pipeChildTys ρ = fd.remSlotTysPanicFor ρ := by
      intro rs; induction rs with
      | nil => intro _ _ hm; nomatch hm
      | cons r rs ih =>
        intro heq ρ hmem hni
        by_cases hc : nestedInner.contains r = Bool.true
        · simp only [List.flatMap_cons, hc, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at heq
          exact (List.mem_cons.mp hmem).elim (fun h => h ▸ heq.1) (fun htl => ih heq.2.2 ρ htl hni)
        · simp only [List.flatMap_cons, Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at heq
          exact (List.mem_cons.mp hmem).elim (fun h => absurd (h ▸ hni) hc) (fun htl => ih heq.2 ρ htl hni)
    exact hgo fd.regions hch_eq
  rw [← buildNestedAbsList_panic_eq_dag_np hne_ni hws2 hout_fd]
  dsimp only [buildNestedAbsList, FunDecl.callExpectedEdgeTysDagPanic, paramTys]
  rw [List.map_flatMap, hni_dag, houter_eq, hout_fd]
  have houtl_e : ∀ ρ, (fd.regions.filter fun r_long =>
      (outlivesChildrenFor fd.regions nestedInner (outerRegionsOfInnerTys paramTys fd.retTy) [] r_long).contains ρ) = [] :=
    fun _ => List.filter_eq_nil_iff.mpr fun _ _ h => nomatch h
  have hmap_nest : ∀ (xs : List RegionVar), (∀ r_in ∈ xs, r_in ∈ nestedInner) →
      ((xs.filterMap fun r_in =>
        (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_p => (id_p, ([] : List DataTy))).map
        Prod.snd) = xs.map (fun _ => []) := by
    intro xs hsub; induction xs with
    | nil => rfl
    | cons r_in xs ih =>
      obtain ⟨aid, _, hlk⟩ := lookupDagAbsId?_mem hlenP hndNI (hsub r_in (.head _))
      have hlk' : lookupRegionAbsId? (pipeIds.zip nestedInner) r_in = some aid := hlk
      simp [hlk', ih fun x hx => hsub x (.tail _ hx)]
  simp only [List.flatMap_def]
  apply congrArg List.flatten; apply List.map_congr_left; intro ρ hρ
  dsimp only [nestedInner, paramTys] at hpipe_eq houtl_e hmap_nest ⊢
  by_cases hc : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains ρ = Bool.true
  · have hnest_nil : ((nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).filter fun r_in =>
        (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r_in).contains ρ) = [] :=
      List.filter_eq_nil_iff.mpr fun r_in hr_in hcon => by
        have := (wellShapedNested2Sig_outer_closed hne_ni hws2 hr_in ρ
          (List.contains_iff_mem.mp hcon)).2
        rw [hc] at this; nomatch this
    simp only [hc, ↓reduceIte, hnest_nil, houtl_e ρ, hpipe_eq ρ hρ hc,
      List.map_cons, List.map_nil, List.append_nil]
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, houtl_e ρ,
      List.map_cons, List.map_nil, List.append_nil,
      hmap_nest _ fun r_in hr => (List.mem_filter.mp hr).1]

omit hlc [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem bindCallPanicBacksFor_eq_dag_np {fd : FunDecl}
    {absIds pipeIds : List AbsId} {A_in : RegionVar → List Val × List AbsProj}
    {P_in : RegionVar → List AbsProj} {pipeChildTys : RegionVar → List DataTy}
    {noPureShr : Bool} {As_panic : List RegionAbs}
    (hne_ni : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [])
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hout_fd : fd.outlives = [])
    (hAs_eq : As_panic = buildNestedAbsList fd.regions
        (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy) absIds pipeIds
        (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
        (fun _ => []) P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
        pipeChildTys (fun _ _ => []) noPureShr)
    (backs : List (BackClosure Eff)) (ρ₀ : SemEnv Eff) :
    bindCallPanicBacksFor fd As_panic backs ρ₀ =
      bindCallPanicBacksDagFor fd As_panic backs ρ₀ := by
  let paramTys := fd.params.map Prod.snd
  have hni_fd : fd.nestedInnerRegions = nestedInnerRegionsOf fd.regions paramTys fd.retTy :=
    funDecl_nestedInnerRegions_eq fd
  have hni_ne : fd.nestedInnerRegions ≠ [] := hni_fd.symm ▸ hne_ni
  have hni_dag : fd.nestedInnerRegionsDag = fd.nestedInnerRegions :=
    FunDecl.nestedInnerRegionsDag_eq_of_wellShapedNested2Sig hni_ne hws2
  have his_emp : fd.nestedInnerRegions.isEmpty = Bool.false := by
    cases h : fd.nestedInnerRegions with
    | nil => exact absurd h hni_ne
    | cons _ _ => rfl
  have hp_ns := wellShapedNested2Sig_params_noNestedMutInSum hne_ni hws2
  have houtl_c : ∀ r, fd.outerChildDataTysDagPanicAt r = [] := fun r => by
    dsimp only [FunDecl.outerChildDataTysDagPanicAt]
    rw [List.flatMap_eq_nil_iff]; intro rl hrl
    have hc := (List.mem_filter.mp hrl).2
    simp [hout_fd, outlivesChildrenFor] at hc
  have hmain_out_in : ∀ r, fd.nestedInnerRegions.contains r = Bool.true →
      fd.mainOutDataTysDagPanicAt r = fd.mainOutDataTysAt r := fun r hc => by
    dsimp only [FunDecl.mainOutDataTysDagPanicAt, FunDecl.mainOutDataTysAt]
    rw [hni_dag, hc, houtl_c r, List.append_nil]
    simp only [↓reduceIte]
    congr 1
    have hgo : ∀ (τs : List Ty), (∀ τ ∈ τs, τ.noNestedMutInSum = Bool.true) →
        τs.flatMap (Ty.nestedMutInnerDataTysAtDag r) = τs.flatMap (Ty.nestedMutInnerDataTysAt r) := by
      intro τs hns; induction τs with
      | nil => rfl
      | cons τ τs ih =>
        simp [Ty.nestedMutInnerDataTysAtDag_eq_of_noNestedMutInSum r (hns _ (.head _)),
          ih fun τ' hτ' => hns τ' (.tail _ hτ')]
    exact hgo paramTys hp_ns
  have hmain_out_out : ∀ r, fd.nestedInnerRegions.contains r = Bool.false →
      fd.mainOutDataTysDagPanicAt r = fd.outerBackOutDataTysPanicAt r := fun r hcf => by
    dsimp only [FunDecl.mainOutDataTysDagPanicAt, FunDecl.outerBackOutDataTysPanicAt]
    rw [hni_dag, hcf, houtl_c r]; simp
  dsimp only [bindCallPanicBacksFor, bindCallPanicBacksDagFor]
  rw [his_emp]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hAs_eq]
  dsimp only [buildNestedAbsList]
  rw [← hni_fd]
  have hnil_ch : ∀ (xs : List RegionVar),
      ((xs.filterMap fun r_in =>
        (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_p =>
          (id_p, ([] : List DataTy))).flatMap Prod.snd) = [] := by
    intro xs; rw [List.flatMap_eq_nil_iff]; intro q hq
    obtain ⟨_, _, hm⟩ := List.mem_filterMap.mp hq
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm; rfl
  let perReg : RegionVar → List RegionAbs := fun ρ =>
    let id_main := (lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0
    if fd.nestedInnerRegions.contains ρ then
      let id_pipe := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) ρ).getD 0
      [ { absId := id_pipe, regions := [ρ], vals := [], projs := P_in ρ
          waitsOn := (outerRegionsOfInnerTys paramTys fd.retTy ρ).filterMap
            (lookupRegionAbsId? (absIds.zip fd.regions))
          edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
        { absId := id_main, regions := [ρ], vals := (A_in ρ).1, projs := (A_in ρ).2
          waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr } ]
    else
      [ { absId := id_main, regions := [ρ], vals := (A_in ρ).1, projs := (A_in ρ).2
          waitsOn := []
          edgeOutTys := (fd.nestedInnerRegions.filter fun r_in =>
            (outerRegionsOfInnerTys paramTys fd.retTy r_in).contains ρ).filterMap fun r_in =>
              (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_p => (id_p, [])
          noPureShr := noPureShr } ]
  have hgo : ∀ (rs : List RegionVar) (bs : List (BackClosure Eff)) (ρ : SemEnv Eff),
      bindCallPanicBacksNestedAux fd rs (rs.flatMap perReg) bs ρ =
        bindCallPanicBacksDagAux fd rs (rs.flatMap perReg) bs ρ := by
    intro rs; induction rs with
    | nil => intro bs ρ; cases bs <;> rfl
    | cons r rs ih =>
      intro bs ρ
      rw [List.flatMap_cons]
      dsimp only [bindCallPanicBacksNestedAux, bindCallPanicBacksDagAux]
      rw [hni_dag]
      by_cases hc : fd.nestedInnerRegions.contains r = Bool.true
      · dsimp only [perReg]; simp only [hc, ↓reduceIte, List.cons_append, List.nil_append]
        rcases bs with _ | ⟨bp, _ | ⟨bm, bs'⟩⟩ <;> try rfl
        dsimp only
        have hch : ({ absId := (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0
                      regions := [r], vals := (A_in r).1, projs := (A_in r).2
                      waitsOn := [(lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r).getD 0]
                      edgeOutTys := [], noPureShr := noPureShr } : RegionAbs).childOutTys = [] := rfl
        rw [hmain_out_in r hc, hch, List.append_nil]
        exact ih bs' _
      · have hcf : fd.nestedInnerRegions.contains r = Bool.false := Bool.eq_false_iff.mpr hc
        dsimp only [perReg]; simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        rcases bs with _ | ⟨bm, bs'⟩ <;> try rfl
        dsimp only
        have hch : ({ absId := (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0
                      regions := [r], vals := (A_in r).1, projs := (A_in r).2, waitsOn := []
                      edgeOutTys := (fd.nestedInnerRegions.filter fun r_in =>
                        (outerRegionsOfInnerTys paramTys fd.retTy r_in).contains r).filterMap fun r_in =>
                          (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_p => (id_p, [])
                      noPureShr := noPureShr } : RegionAbs).childOutTys = [] := hnil_ch _
        rw [hmain_out_out r hcf, hch, List.append_nil]
        exact ih bs' _
  exact hgo fd.regions backs ρ₀

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_no_symWithTy_np {Ω : State} {r : RegionVar} (σ : SymId) (τ : Ty) :
    ∀ {v : Val} {t : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v t vals projs → ∀ w ∈ vals, valContainsSymWithTy w σ τ = Bool.false
  | _, _, _, _, .ignore _ | _, _, _, _, .symProj _ _ _ _ _ => fun _ hw => nomatch hw
  | _, _, _, _, .shared _ | _, _, _, _, .mut _ => fun _ hw => by
    simp only [List.mem_singleton] at hw; subst hw; rfl
  | _, _, _, _, .sharedOpaque _ _ _ _ _ => fun _ hw => by
    split at hw; (simp only [List.mem_singleton] at hw; subst hw; rfl); nomatch hw
  | _, _, _, _, .pair h0 h1 => fun w hw =>
    (List.mem_append.mp hw).elim (projInput_no_symWithTy_np σ τ h0 w) (projInput_no_symWithTy_np σ τ h1 w)
  | _, _, _, _, .sumLeft h _ _ | _, _, _, _, .sumRight h _ _ => projInput_no_symWithTy_np σ τ h
  | _, _, _, _, .sharedNested _ _ _ _ h => fun w hw => by
    rcases List.mem_append.mp hw with hw0 | hw1
    · split at hw0; (simp only [List.mem_singleton] at hw0; subst hw0; rfl); nomatch hw0
    · exact projInput_no_symWithTy_np σ τ h w hw1

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputNested_no_symWithTy_np {Ω : State} {r : RegionVar} (σ : SymId) (τ : Ty) :
    ∀ {aa : Bool} {v : Val} {t : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r aa v t dir nest projs pipe →
      ∀ w ∈ dir ++ nest, valContainsSymWithTy w σ τ = Bool.false
  | _, _, _, _, _, _, _, .base h => fun w hw => by
    rw [List.append_nil] at hw; exact projInput_no_symWithTy_np σ τ h w hw
  | _, _, _, _, _, _, _, .symProjInner _ _ _ _ => fun _ hw => nomatch hw
  | _, _, _, _, _, _, _, .pair h0 h1 => fun w hw => by
    rcases List.mem_append.mp hw with h | h <;> rcases List.mem_append.mp h with ha | hb
    · exact projInputNested_no_symWithTy_np σ τ h0 w (List.mem_append_left _ ha)
    · exact projInputNested_no_symWithTy_np σ τ h1 w (List.mem_append_left _ hb)
    · exact projInputNested_no_symWithTy_np σ τ h0 w (List.mem_append_right _ ha)
    · exact projInputNested_no_symWithTy_np σ τ h1 w (List.mem_append_right _ hb)
  | _, _, _, _, _, _, _, .sumLeft h _ _ | _, _, _, _, _, _, _, .sumRight h _ _ =>
    projInputNested_no_symWithTy_np σ τ h
  | _, _, _, _, _, _, _, .mutNested _ _ _ h => fun w hw => by
    split at hw
    · simp only [List.append_nil, List.mem_singleton] at hw; subst hw; rfl
    · exact projInputNested_no_symWithTy_np σ τ h w hw

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projInputsNested_no_symWithTy_np {Ω : State} {r : RegionVar} (σ : SymId) (τ : Ty) :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      ∀ w ∈ dir ++ nest, valContainsSymWithTy w σ τ = Bool.false
  | _, _, _, _, _, _, .nil => fun _ hw => nomatch hw
  | _, _, _, _, _, _, .cons h0 h1 => fun w hw => by
    rcases List.mem_append.mp hw with h | h <;> rcases List.mem_append.mp h with ha | hb
    · exact projInputNested_no_symWithTy_np σ τ h0 w (List.mem_append_left _ ha)
    · exact projInputsNested_no_symWithTy_np σ τ h1 w (List.mem_append_left _ hb)
    · exact projInputNested_no_symWithTy_np σ τ h0 w (List.mem_append_right _ ha)
    · exact projInputsNested_no_symWithTy_np σ τ h1 w (List.mem_append_right _ hb)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem dagExtractors_list_eq_nested_np {params : List (Var × Ty)}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    (hlen_llbcs : params.length = arg_llbcs.length)
    (hlen_hvs : arg_hvs.length = params.length)
    (htm_args : List.Forall₂ (fun τ q => TyMatchesLLBC τ q.1 q.2)
      (params.map Prod.snd) (arg_llbcs.zip arg_hvs)) (r : RegionVar) :
    llbcDagPendingLoansListAt r params arg_llbcs = llbcNestedPendingLoansListAt r params arg_llbcs ∧
    (params.zip arg_llbcs).flatMap (fun q => llbcDagPendingLoansAt r q.1.2 q.2) =
      (params.zip arg_llbcs).flatMap (fun q => llbcNestedPendingLoansAt r q.1.2 q.2) ∧
    (params.zip arg_llbcs).flatMap (fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) =
      (params.zip arg_llbcs).flatMap (fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) ∧
    (params.zip arg_llbcs).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) =
      (params.zip arg_llbcs).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) := by
  have go : ∀ {ps : List (Var × Ty)} {zs : List (LLBC.Val × DataVal)},
      List.Forall₂ (fun τ q => TyMatchesLLBC τ q.1 q.2) (ps.map Prod.snd) zs →
      llbcDagPendingLoansListAt r ps (zs.map Prod.fst) = llbcNestedPendingLoansListAt r ps (zs.map Prod.fst) ∧
      (ps.zip (zs.map Prod.fst)).flatMap (fun q => llbcDagPendingLoansAt r q.1.2 q.2) =
        (ps.zip (zs.map Prod.fst)).flatMap (fun q => llbcNestedPendingLoansAt r q.1.2 q.2) ∧
      (ps.zip (zs.map Prod.fst)).flatMap (fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) =
        (ps.zip (zs.map Prod.fst)).flatMap (fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) ∧
      (ps.zip (zs.map Prod.fst)).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) =
        (ps.zip (zs.map Prod.fst)).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) := by
    intro ps zs hf; induction ps generalizing zs with
    | nil => cases hf; exact ⟨rfl, rfl, rfl, rfl⟩
    | cons hd tl ih =>
      rcases zs with _ | ⟨q, qs⟩; (cases hf)
      cases hf with
      | cons hhd htl =>
        obtain ⟨he1, he2, he3⟩ := dagExtractors_eq_nested_of_tyMatchesLLBC r hhd
        obtain ⟨ih1, ih2, ih3, ih4⟩ := ih htl
        exact ⟨by simp only [List.map_cons, llbcDagPendingLoansListAt, llbcNestedPendingLoansListAt, he1, ih1],
          by simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, he1, ih2],
          by simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, he2, ih3],
          by simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, he3, ih4]⟩
  have hfst : (arg_llbcs.zip arg_hvs).map Prod.fst = arg_llbcs := List.map_fst_zip (by omega)
  simpa only [hfst] using go htm_args

theorem funSpecPostNested_panic_nested2_to_dag {γt : LLBC.ThreadId} {E : CoPset} {prog : Prog}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog} {arg_hvs : List DataVal}
    (hfl_f : i.fd.isStage1aFlatSig = Bool.false) (hisN2 : i.fd.isStage1bNested2Sig = Bool.true)
    (hlen_llbcs : i.fd.params.length = i.arg_llbcs.length) (hlen_hvs : arg_hvs.length = i.fd.params.length)
    (htm_args : List.Forall₂ (fun τ q => TyMatchesLLBC τ q.1 q.2)
      (i.fd.params.map Prod.snd) (i.arg_llbcs.zip arg_hvs)) :
    funSpecPostNested (hlc := hlc) (GF := GF) γt E i (.eff .panic) ⊢
      let paramTys := i.fd.params.map Prod.snd
      let hasMut := i.fd.hasNonStaticMutSignature
      let nestedInnerDag := nestedInnerRegionsDagOf i.fd.regions paramTys i.fd.retTy
      let outerOfDag := outerRegionsOfInnerDagTys paramTys i.fd.retTy
      let outlChildren := outlivesChildrenFor i.fd.regions nestedInnerDag outerOfDag i.fd.outlives
      iprop(∃ (panicBacks : List (BackClosure Eff)) (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
          (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
          (remAbs : RegionVar → List DataVal → IProp GF) (outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF)
          (remAbsShr : RegionVar → IProp GF) (outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF),
        ⌜panicBacks.length = (if hasMut then i.fd.regions.length + nestedInnerDag.length else 0) ∧
          (∀ ℓ v shr hv₁ hv₂, resLoan ℓ v shr hv₁ ⊢ resLoan ℓ v shr hv₂) ∧
          (∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr) ∧
          (∀ ℓ v shr hv, resLoan ℓ v shr hv ⊢ resLoan ℓ v shr hv ∗ resLoan ℓ v shr hv)⌝ ∗
        (|={E}=> i.Ψ_itree (.inr (if hasMut then panicBacks else []))) ∗
        ([∗list] entry ∈ pairRegionsWithDagBacks i.fd.regions nestedInnerDag
            (if hasMut then panicBacks else i.fd.regions.flatMap fun r =>
              if nestedInnerDag.contains r then [unitBackITreeNested, unitBackITreeNested] else [unitBackITreeNested]),
          let r := entry.1
          let outlInEdges := (outlChildren r).map (fun rs => (rs, (i.fd.remEdgeSlotTysPanicFor rs r).length))
          let nestOutTargets := (nestedInnerDag.filter (fun ρ_in => (outerOfDag ρ_in).contains r)).map (fun ρ_in => (ρ_in, 0))
          let outlOutTargets := (i.fd.regions.filter (fun rl => (outlChildren rl).contains r)).map (fun rl => (rl, (i.fd.remEdgeSlotTysPanicFor r rl).length))
          if entry.2.1 then
            match entry.2.2 with
            | [b_pipe, b_main] =>
                let outerParents := ((outerOfDag r).filter (fun ρ' => i.fd.regions.contains ρ')).map (fun ρ' => (ρ', 0))
                iprop(ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr r
                  (llbcDagPendingLoansListAt r i.fd.params i.arg_llbcs) outerParents []
                  (i.fd.remSlotTysPanicFor r).length b_pipe (!i.fd.emitBack && !hasMut) ∗
                ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge remAbsShr outerChildEdgeShr outlEdgeShr r
                  Bool.true [] [] [] (i.fd.remSlotTysPanicFor r).length outlInEdges
                  (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  (((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2))
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets [] (shrTokAt r i.shrArgs) b_main (!i.fd.emitBack && !hasMut))
            | _ => iprop(False)
          else
            match entry.2.2 with
            | [b_main] =>
                ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge remAbsShr outerChildEdgeShr outlEdgeShr r
                  Bool.false [] [] [] 0 outlInEdges (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets [] (shrTokAt r i.shrArgs) b_main (!i.fd.emitBack && !hasMut)
            | _ => iprop(False))) := by
  have hns2' := hisN2
  simp only [FunDecl.isStage1bNested2Sig, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hns2'
  rcases hns2' with ⟨⟨⟨hne_b, hout_nil⟩, hws2⟩, _⟩
  have hne_ni : nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy ≠ [] := fun h => by
    rw [h] at hne_b; cases hne_b
  have hout_fd : i.fd.outlives = [] := by simpa [List.isEmpty_iff] using hout_nil
  have hret_erase := wellShapedNested2Sig_retNestedChildMatchesErase hne_ni hws2
  have hret_clean_mem : ∀ r ∈ nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy,
      ∀ τ ∈ i.fd.params.map Prod.snd, τ.noNestedMutUnderRegion r = Bool.true := fun r hr τ hτ => by
    have hre := hret_erase
    simp only [retNestedChildMatchesErase, List.all_eq_true, Bool.and_eq_true] at hre
    exact (hre r hr).1.1.1.2 τ (by simpa using hτ)
  have hni_eq' := nestedInnerRegionsDagOf_eq_of_wellShapedNested2Sig hne_ni hws2
  have houter_eq := outerRegionsOfInnerDagTys_eq_of_wellShapedNested2Sig hne_ni hws2
  dsimp only [funSpecPostNested]; rw [hfl_f, hisN2]; simp only [Bool.false_eq_true, ↓reduceIte]
  iintro ⟨%panicBacks, %resBor, %resLoan, %remAbs, %outerChildEdge, %remAbsShr, %outerChildEdgeShr,
    ⟨%hback_len, %hresLoan_indep, %hresBor_dup, %hresLoan_dup⟩, HΨ, Hconc⟩
  iexists panicBacks, resBor, resLoan, remAbs, outerChildEdge, (fun _ _ _ => iprop(emp)),
    remAbsShr, outerChildEdgeShr, (fun _ _ => iprop(emp))
  isplitl []; · ipureintro; exact ⟨by rw [hni_eq']; exact hback_len, hresLoan_indep, hresBor_dup, hresLoan_dup⟩
  iframe HΨ
  rw [hni_eq', pairRegionsWithDagBacks_eq_nested]
  iapply (bigSepL_mem_conseq (GF := GF) _) $$ Hconc
  intro entry hentry
  have hflag : entry.2.1 = (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).contains entry.1 := by
    rw [← pairRegionsWithDagBacks_eq_nested] at hentry
    exact mem_pairRegionsWithDagBacks_flag _ _ _ hentry
  have houtl_nil : ∀ rl, outlivesChildrenFor i.fd.regions
      (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy)
      (outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy) i.fd.outlives rl = [] :=
    fun _ => by simp [hout_fd, outlivesChildrenFor]
  have houtlOut_nil : (i.fd.regions.filter fun rl =>
      (outlivesChildrenFor i.fd.regions
        (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy)
        (outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy) i.fd.outlives rl).contains entry.1) = [] :=
    List.filter_eq_nil_iff.mpr fun rl _ => by simp [houtl_nil rl]
  cases hfl_e : entry.2.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases entry.2.2 with _ | ⟨b_main, _ | _⟩ <;> try exact .rfl
    simp only [houtl_nil entry.1, houtlOut_nil, List.map_nil]
    have hwi_eq : ((nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).filter
        (fun ρ_in => (outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy ρ_in).contains entry.1)) =
      ((nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).filter
        (fun ρ_in => (outerRegionsOfInnerTys (i.fd.params.map Prod.snd) i.fd.retTy ρ_in).contains entry.1)) :=
      List.filter_congr fun ρ_in _ => by rw [houter_eq ρ_in]
    rw [hwi_eq]
    let wi := (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).filter
      (fun ρ_in => (outerRegionsOfInnerTys (i.fd.params.map Prod.snd) i.fd.retTy ρ_in).contains entry.1)
    have hfst_wi : (wi.map fun ρ_in => (ρ_in, 0)).map Prod.fst = wi := by
      induction wi with | nil => rfl | cons _ _ ih => simp [ih]
    have hsum_wi : ((wi.map fun ρ_in => (ρ_in, 0)).map Prod.snd).sum = 0 := by
      induction wi with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add, ih]
    exact ConcreteAbsInterpOuterNestedG_to_dag hfst_wi hsum_wi (fun _ => ⟨rfl, rfl⟩)
  · simp only [↓reduceIte]
    rcases entry.2.2 with _ | ⟨b_pipe, _ | ⟨b_main, _ | _⟩⟩ <;> try exact .rfl
    have hr_ni : entry.1 ∈ nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy :=
      List.contains_iff_mem.mp (hflag ▸ hfl_e)
    have hnestOut_nil : ((nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).filter
        (fun ρ_in => (outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy ρ_in).contains entry.1)) = [] :=
      List.filter_eq_nil_iff.mpr fun ρ_in hρ_in => by
        rw [houter_eq ρ_in]; intro hcon
        have hno := (wellShapedNested2Sig_outer_closed hne_ni hws2 hρ_in entry.1
          (List.contains_iff_mem.mp hcon)).2
        rw [List.contains_iff_mem.mpr hr_ni] at hno; nomatch hno
    simp only [houtl_nil entry.1, houtlOut_nil, hnestOut_nil, List.map_nil]
    obtain ⟨he1, _, he2, he3⟩ := dagExtractors_list_eq_nested_np hlen_llbcs hlen_hvs htm_args entry.1
    rw [he1, he2, he3, houter_eq entry.1]
    exact BI.sep_mono ConcreteAbsInterpPipeG_to_dag
      (ConcreteAbsInterpMainNestedG_to_dag (fun _ h => nomatch h)
        (isNestedMutSlot_false_of_noNestedMutUnderRegion_borrowsList entry.1
          (hret_clean_mem entry.1 hr_ni)))

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nested2_main_panic_slot_spec {L : Loan → LLBC.Loan} {ctx' : NestedResCtx GF}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {A_in_dir A_in_nest : List Val} {projs_r pipe_r : List AbsProj}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {r : RegionVar} {A_main : RegionAbs} {id_pipe : AbsId}
    {outlInEdges : List (RegionVar × Nat)} {outlInIds : List AbsId}
    (hlen_llbcs : fd.params.length = arg_llbcs.length) (hlen_hvs : arg_hvs.length = fd.params.length)
    (htm_dag : List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) (fd.params.map Prod.snd) (arg_llbcs.zip arg_hvs))
    (hr : r ∈ fd.regions)
    (hin_r : ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) A_in_dir A_in_nest projs_r pipe_r)
    (hA_main_vals : A_main.vals = A_in_dir ++ A_in_nest) (hA_main_projs : A_main.projs = projs_r)
    (hbor_fa_r : List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
      (llbcBorrowsOutListAtNested r fd.params arg_llbcs) (A_in_dir.flatMap activeBorrowMutTys))
    (hctx_resBor_dir_r : ∀ sl ∈ A_in_dir.flatMap activeBorrowMutTys,
      isNestedMutSlot sl.2 = Bool.true → ctx'.resBor sl.1 = resBor (L sl.1))
    (hwaits : A_main.waitsOn = (if fd.nestedInnerRegionsDag.contains r then [id_pipe] else []) ++ outlInIds)
    (hpipe_len : fd.nestedInnerRegionsDag.contains r = Bool.true →
      (ctx'.edgeChildTys id_pipe A_main.absId).length =
        (if fd.nestedInnerRegionsDag.contains r then (fd.remSlotTysPanicFor r).length else 0))
    (hfa_outlIn : List.Forall₂ (fun p pid => (ctx'.edgeChildTys pid A_main.absId).length = p.2) outlInEdges outlInIds) :
    let isInner := fd.nestedInnerRegionsDag.contains r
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
    List.Forall₂ (fun a (b : LLBC.Loan × Ty) => L a.1 = b.1 ∧ a.2 = b.2) (regionAbsLoanMutTys A_main) [] ∧
    (∀ a ∈ regionAbsLoanMutTys A_main, isNestedMutSlot a.2 = Bool.true → ctx'.resLoan a.1 = resLoan (L a.1)) ∧
    (regionAbsBorrowMutTys A_main = A_in_dir.flatMap activeBorrowMutTys ++ A_in_nest.flatMap activeBorrowMutTys) ∧
    (A_main.numLoansMutI = ([] : List (LLBC.Loan × Ty)).length) ∧
    (A_main.projLoansData.length = ([] : List (Ty × LLBC.Val)).length) ∧
    (A_main.numInSlots = ([] : List (LLBC.Loan × Ty)).length + ([] : List (Ty × LLBC.Val)).length) ∧
    ((A_main.allInSlotData ctx'.edgeChildTys).length =
      (([] : List (LLBC.Loan × Ty)).length + ([] : List (Ty × LLBC.Val)).length) +
      ((if isInner then (if isInner then (fd.remSlotTysPanicFor r).length else 0) else 0) +
        (outlInEdges.map Prod.snd).sum)) ∧
    (borrowsOut.length = (A_in_dir.flatMap activeBorrowMutTys).length) ∧
    (A_main.numBorrowsMutI = borrowsOut.length + (A_in_nest.flatMap activeBorrowMutTys).length) ∧
    (A_main.allOutSlotData.map Prod.snd =
      borrowsOut.map (fun kp => eraseTyData kp.2) ++
      ((A_in_nest.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)) ∧
    (A_main.allOutSlotData.length =
      borrowsOut.length + (A_in_nest.flatMap activeBorrowMutTys).length +
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).length) ∧
    (A_main.numOutSlots =
      borrowsOut.length + (A_in_nest.flatMap activeBorrowMutTys).length +
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).length) ∧
    List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2) borrowsOut (A_in_dir.flatMap activeBorrowMutTys) ∧
    (∀ sl ∈ A_in_dir.flatMap activeBorrowMutTys,
      isNestedMutSlot sl.2 = Bool.true → ctx'.resBor sl.1 = resBor (L sl.1)) := by
  intro isInner borrowsOut projMutOut_dir projMutOut srcSlotTys
  have hclean_in := (projInputsNested_vals_clean hin_r).1
  have hsrcSlotTys : srcSlotTys = borrowsOut.map (fun kp => eraseTyData kp.2) ++
      projMutOut.map (fun q => giveBackDataTy [r] q.1) :=
    dag_mainOutDataTysDagAt_eq_srcSlotTys hlen_llbcs hlen_hvs htm_dag hr (by
      dsimp only [projMutOut, projMutOut_dir, isInner]
      by_cases hc : fd.nestedInnerRegionsDag.contains r = Bool.true
      · simp only [hc, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, List.append_nil])
  have hno_pend_all : ∀ p ∈ A_main.projs, p.isPending = Bool.false := fun p hp => by
    rw [hA_main_projs] at hp; obtain ⟨_, _, rfl⟩ := projInputsNested_projs_projBorrows_np hin_r p hp; rfl
  have hloans_nil : regionAbsLoanMutTys A_main = [] := by
    dsimp only [regionAbsLoanMutTys]; rw [hA_main_vals]
    exact List.flatMap_eq_nil_iff.mpr fun w hw =>
      activeLoanMutTys_eq_nil_of_containsLoanMut_false w (hclean_in w hw).2.2.2
  have hbms_eq : regionAbsBorrowMutTys A_main =
      A_in_dir.flatMap activeBorrowMutTys ++ A_in_nest.flatMap activeBorrowMutTys := by
    dsimp only [regionAbsBorrowMutTys]; rw [hA_main_vals, List.flatMap_append]
  have hlen_loans : A_main.numLoansMutI = 0 := by
    have hval_len : ∀ v : Val, v.activeLoansMutI.length = (activeLoanMutTys v).length := fun v => by
      induction v <;> simp [activeLoanMutTys, Val.activeLoansMutI, *]
    have h1 : A_main.numLoansMutI = (regionAbsLoanMutTys A_main).length := by
      simp only [RegionAbs.numLoansMutI, RegionAbs.loansMutI, regionAbsLoanMutTys, List.length_flatMap]
      congr 1; exact List.map_congr_left fun v _ => hval_len v
    rw [h1, hloans_nil]; rfl
  have hlen_projLoans : A_main.projLoansData.length = 0 := by
    dsimp only [RegionAbs.projLoansData]; rw [hA_main_projs, List.length_eq_zero_iff, List.filterMap_eq_nil_iff]
    intro p hp; obtain ⟨_, _, rfl⟩ := projInputsNested_projs_projBorrows_np hin_r p hp; rfl
  have hlen_inSlots : A_main.numInSlots = 0 := by
    rw [RegionAbs.numInSlots_eq]; change A_main.numLoansMutI + A_main.projLoansData.length = 0
    rw [hlen_loans, hlen_projLoans]
  have hpend_in_nil : A_main.pendingProjLoansData = [] := by
    dsimp only [RegionAbs.pendingProjLoansData]; rw [hA_main_projs]
    exact List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨_, _, rfl⟩ := projInputsNested_projs_projBorrows_np hin_r p hp; rfl
  have hpend_out_nil : A_main.pendingProjBorrowsData = [] := by
    dsimp only [RegionAbs.pendingProjBorrowsData]; rw [hA_main_projs]
    exact List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨_, _, rfl⟩ := projInputsNested_projs_projBorrows_np hin_r p hp; rfl
  have hlen_allIn : (A_main.allInSlotData ctx'.edgeChildTys).length = (0 + 0) +
      ((if isInner then (if isInner then (fd.remSlotTysPanicFor r).length else 0) else 0) +
        (outlInEdges.map Prod.snd).sum) := by
    rw [RegionAbs.allInSlotData, List.length_append, List.length_append,
      RegionAbs.inSlotData_length, hlen_loans, hlen_projLoans, hpend_in_nil, List.length_nil, Nat.add_zero]
    congr 1; dsimp only [RegionAbs.childOutSlotData]; rw [List.length_flatMap, hwaits]
    have hsum_outl : (outlInIds.map fun pid => (ctx'.edgeChildTys pid A_main.absId).length).sum =
        (outlInEdges.map Prod.snd).sum := by
      clear hwaits; induction hfa_outlIn with
      | nil => rfl
      | cons h0 _ ih => simp only [List.map_cons, List.sum_cons, h0, ih]
    by_cases his : isInner = Bool.true
    · have his' : fd.nestedInnerRegionsDag.contains r = Bool.true := his
      have hpl := hpipe_len his'
      simp only [his, his', ↓reduceIte, List.singleton_append, List.map_cons, List.sum_cons, List.length_mapIdx] at hpl ⊢
      rw [hpl, hsum_outl]
    · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr his
      have hnf' : fd.nestedInnerRegionsDag.contains r = Bool.false := hnf
      simp only [hnf, hnf', Bool.false_eq_true, ↓reduceIte, List.nil_append, Nat.zero_add, List.length_mapIdx]
      exact hsum_outl
  have hlen_bms_dir : borrowsOut.length = (A_in_dir.flatMap activeBorrowMutTys).length := hbor_fa_r.length_eq
  have hlen_bms : A_main.numBorrowsMutI = borrowsOut.length + (A_in_nest.flatMap activeBorrowMutTys).length := by
    have hval_len : ∀ v : Val, v.activeBorrowsMutI.length = (activeBorrowMutTys v).length := fun v => by
      induction v <;> simp [activeBorrowMutTys, Val.activeBorrowsMutI, *]
    have h1 : A_main.numBorrowsMutI = (regionAbsBorrowMutTys A_main).length := by
      simp only [RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI, regionAbsBorrowMutTys, List.length_flatMap]
      congr 1; exact List.map_congr_left fun v _ => hval_len v
    rw [h1, hbms_eq, List.length_append, hlen_bms_dir]
  have hallOut_tys : A_main.allOutSlotData.map Prod.snd =
      borrowsOut.map (fun kp => eraseTyData kp.2) ++
      ((A_in_nest.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) := by
    rw [RegionAbs.allOutSlotData_of_no_pending hpend_out_nil]; dsimp only [RegionAbs.outSlotData]
    have hval_map : ∀ v : Val, v.activeBorrowsMutData.map Prod.snd =
        (activeBorrowMutTys v).map (fun p => eraseTyData p.2) := fun v => by
      induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, *]
    have hbm_map : (A_main.borrowsMutData.map fun x => (SlotKey.loan x.1, x.2)).map Prod.snd =
        (regionAbsBorrowMutTys A_main).map (fun p => eraseTyData p.2) := by
      rw [List.map_map]; simp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys, List.map_flatMap]
      congr 1; funext v; exact hval_map v
    rw [List.map_append, hbm_map, hbms_eq, List.map_append]
    have hdir_map : (A_in_dir.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) =
        borrowsOut.map (fun kp => eraseTyData kp.2) := by
      have hgo : ∀ {bs : List (LLBC.Loan × Ty)} {sls : List (Loan × Ty)},
          List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2) bs sls →
          sls.map (fun p => eraseTyData p.2) = bs.map (fun kp => eraseTyData kp.2) := by
        intro bs sls hfa; induction hfa with
        | nil => rfl
        | cons h0 _ ih => simp only [List.map_cons, h0.2, ih]
      exact hgo hbor_fa_r
    rw [hdir_map, List.append_assoc]; rfl
  have hlen_allOut : A_main.allOutSlotData.length =
      borrowsOut.length + (A_in_nest.flatMap activeBorrowMutTys).length +
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).length := by
    rw [← List.length_map (f := Prod.snd), hallOut_tys]; simp only [List.length_append, List.length_map]; omega
  have hlen_outSlots : A_main.numOutSlots =
      borrowsOut.length + (A_in_nest.flatMap activeBorrowMutTys).length +
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).length := by
    dsimp only [RegionAbs.numOutSlots, RegionAbs.projBorrowsData]; rw [RegionAbs.outSlotData_length, hlen_bms]; rfl
  exact ⟨hsrcSlotTys, hno_pend_all, (by rw [hloans_nil]; exact .nil),
    (fun a ha => by rw [hloans_nil] at ha; cases ha), hbms_eq, hlen_loans, hlen_projLoans,
    hlen_inSlots, hlen_allIn, hlen_bms_dir, hlen_bms, hallOut_tys, hlen_allOut, hlen_outSlots,
    hbor_fa_r, hctx_resBor_dir_r⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem llbcNestedParamMutSlotsAt_eq_nil_of_tys_nil_np {r : RegionVar} (τ : Ty) (v : LLBC.Val)
    (h : τ.nestedMutInnerDataTysAt r = []) : llbcNestedParamMutSlotsAt r τ v = [] := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    obtain ⟨h₀, h₁⟩ := List.append_eq_nil_iff.mp h
    cases v <;> simp [llbcNestedParamMutSlotsAt, ih₀ _ h₀, ih₁ _ h₁]
  | refMut ρ' τ_in _ =>
    cases v <;> try rfl
    dsimp only [Ty.nestedMutInnerDataTysAt] at h; dsimp only [llbcNestedParamMutSlotsAt]
    split <;> rename_i hc
    · rw [ite_eq_left hc] at h; cases hg : giveBackDataTy? [r] τ_in <;> simp [hg] at h ⊢
    · rfl
  | _ => rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nested2_main_panic_projMut_spec {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S_sym : SymCtx} {ctx' : NestedResCtx GF} {Ω_n : State} {fd : FunDecl}
    {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {A_in_dir A_in_nest : List Val} {projs_r pipe_r : List AbsProj}
    {r : RegionVar} {A_main : RegionAbs}
    {pm_dir pm_conc pm_sym : List (Ty × LLBC.Val)}
    (hpm_dir : pm_dir = (fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
    (hni_eq : fd.nestedInnerRegionsDag = nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    (hdag_pm_eq : ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) =
      (fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2)
    (hnoMix_r : (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r) = [] ∨
      (fd.params.map Prod.snd).all (fun τ => !τ.mayEmitDirectMutProj r) = Bool.true)
    (hr : r ∈ fd.regions)
    (hin_r : ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) A_in_dir A_in_nest projs_r pipe_r)
    (hA_main_projs : A_main.projs = projs_r)
    (hsplit_r : ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) = pm_conc ++ pm_sym)
    (hfm_conc_r : TyFlattenTargetMatchList r (pm_conc.map Prod.fst)
      ((A_in_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2))
    (hfm_sym_r : TyFlattenTargetMatchList r ((pm_dir ++ pm_sym).map Prod.fst)
      ((projs_r.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (h_concMut_r : ∀ hvs : List DataVal, hvs.length = pm_conc.length →
      concreteProjMut (hlc := hlc) (GF := GF) γt r pm_conc hvs ⊢
        absMutBorrowOutputsNested (hlc := hlc) (GF := GF) γt L ctx' (A_in_nest.flatMap activeBorrowMutTys)
          (flattenDataValsToTys (pm_conc.map fun q => giveBackDataTy [r] q.1)
            ((A_in_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs))
    (h_projMut_r : ∀ hvs : List DataVal, hvs.length = (pm_dir ++ pm_sym).length →
      concreteProjMut (hlc := hlc) (GF := GF) γt r (pm_dir ++ pm_sym) hvs ⊢
        absProjMutOutputs (hlc := hlc) (GF := GF) γt S_sym projs_r
          (flattenDataValsToTys ((pm_dir ++ pm_sym).map fun q => giveBackDataTy [r] q.1)
            ((projs_r.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)) :
    let isInner := fd.nestedInnerRegionsDag.contains r
    let projMutOut_nestConc := if isInner then pm_conc else []
    let projMutOut_nestSym := if isInner then pm_sym else []
    let projMutOut := if isInner then
      pm_dir ++ ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2)
      else pm_dir
    (projMutOut = pm_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym)) ∧
    (pm_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = []) ∧
    TyFlattenTargetMatchDagList r (projMutOut_nestConc.map Prod.fst)
      ((A_in_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
    TyFlattenTargetMatchDagList r ((pm_dir ++ projMutOut_nestSym).map Prod.fst)
      ((A_main.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) ∧
    ((∀ hvs, hvs.length = projMutOut_nestConc.length →
      concreteProjMut (hlc := hlc) (GF := GF) γt r projMutOut_nestConc hvs ⊢
        absMutBorrowOutputsNested (hlc := hlc) (GF := GF) γt L ctx' (A_in_nest.flatMap activeBorrowMutTys)
          (flattenDataValsToTys (projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1)
            ((A_in_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)) ∧
     (∀ hvs, hvs.length = ([] : List (Ty × LLBC.Val)).length →
      absProjMutInputs (hlc := hlc) (GF := GF) γt S_sym A_main.projs hvs ⊢
        concreteProjMut (hlc := hlc) (GF := GF) γt r [] hvs) ∧
     (∀ hvs, hvs.length = (pm_dir ++ projMutOut_nestSym).length →
      concreteProjMut (hlc := hlc) (GF := GF) γt r (pm_dir ++ projMutOut_nestSym) hvs ⊢
        absProjMutOutputs (hlc := hlc) (GF := GF) γt S_sym A_main.projs
          (flattenDataValsToTys ((pm_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
            ((A_main.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))) := by
  intro isInner projMutOut_nestConc projMutOut_nestSym projMutOut
  have hpm_out_eq : projMutOut = pm_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym) := by
    by_cases his : isInner = Bool.true
    · simp only [projMutOut, projMutOut_nestConc, projMutOut_nestSym, his, ↓reduceIte, hdag_pm_eq, hsplit_r]
    · simp only [projMutOut, projMutOut_nestConc, projMutOut_nestSym,
        Bool.eq_false_iff.mpr his, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have hnot_in_vanish : isInner = Bool.false →
      A_in_nest = [] ∧ ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) = [] := fun hnf => by
    have hnf' : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains r = Bool.false := by
      dsimp only [isInner] at hnf; rwa [← hni_eq]
    have hcol := (collectNestedOuterRegions_empty_of_not_inner hr hnf').1
    exact ⟨projInputsNested_nest_nil_of_not_inner_np hr hnf' hin_r,
      List.flatMap_eq_nil_iff.mpr fun q hq =>
        llbcNestedParamMutSlotsAt_eq_nil_of_tys_nil_np q.1.2 q.2
          (nestedMutInnerDataTysAt_eq_nil_of_collectNestedOuter_nil
            (hcol q.1.2 (List.mem_map_of_mem (List.of_mem_zip hq).1)))⟩
  have hno_mix_in : pm_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = [] := by
    by_cases his : isInner = Bool.true
    · rcases hnoMix_r with hnest_nil | hmay_f
      · right; rw [List.flatMap_eq_nil_iff] at hnest_nil
        have hnat : ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) = [] :=
          List.flatMap_eq_nil_iff.mpr fun q hq =>
            llbcNestedParamMutSlotsAt_eq_nil_of_tys_nil_np q.1.2 q.2
              (hnest_nil q.1.2 (List.mem_map_of_mem (List.of_mem_zip hq).1))
        dsimp only [projMutOut_nestConc, projMutOut_nestSym]
        simp only [his, ↓reduceIte, ← hsplit_r, hnat]
      · left; rw [hpm_dir]; exact List.flatMap_eq_nil_iff.mpr fun q hq =>
          llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false
            (by simpa [Bool.not_eq_true'] using List.all_eq_true.mp hmay_f q.1.2 (List.mem_map_of_mem (List.of_mem_zip hq).1))
    · right; dsimp only [projMutOut_nestConc, projMutOut_nestSym]; simp [Bool.eq_false_iff.mpr his]
  have hm_conc_dag : TyFlattenTargetMatchDagList r (projMutOut_nestConc.map Prod.fst)
      ((A_in_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) := by
    by_cases his : isInner = Bool.true
    · dsimp only [projMutOut_nestConc]; simp only [his, ↓reduceIte]
      exact tyFlattenTargetMatchList_to_dag_np hfm_conc_r
    · have hnf := Bool.eq_false_iff.mpr his
      rw [(hnot_in_vanish hnf).1]; dsimp only [projMutOut_nestConc]; simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact .nil
  have hm_sym_dag : TyFlattenTargetMatchDagList r ((pm_dir ++ projMutOut_nestSym).map Prod.fst)
      ((A_main.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) := by
    rw [hA_main_projs]
    by_cases his : isInner = Bool.true
    · dsimp only [projMutOut_nestSym]; simp only [his, ↓reduceIte]
      exact tyFlattenTargetMatchList_to_dag_np hfm_sym_r
    · have hnf := Bool.eq_false_iff.mpr his
      have hsym_nil : pm_sym = [] := by
        have h := (hnot_in_vanish hnf).2; rw [hsplit_r, List.append_eq_nil_iff] at h; exact h.2
      have hf' := hfm_sym_r; rw [hsym_nil, List.append_nil] at hf'
      dsimp only [projMutOut_nestSym]; simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact tyFlattenTargetMatchList_to_dag_np hf'
  refine ⟨hpm_out_eq, hno_mix_in, hm_conc_dag, hm_sym_dag, ?_, ?_, ?_⟩
  · intro hvs hlen
    by_cases his : isInner = Bool.true
    · have hnc : projMutOut_nestConc = pm_conc := ite_eq_left his
      rw [hnc] at hlen ⊢; exact h_concMut_r hvs hlen
    · have hnf := Bool.eq_false_iff.mpr his
      have hnc : projMutOut_nestConc = [] := ite_eq_right his
      rw [hnc] at hlen ⊢
      cases hvs with
      | nil =>
        rw [(hnot_in_vanish hnf).1]
        simp only [List.flatMap_nil, List.map_nil, flattenDataValsToTys, absMutBorrowOutputsNested, concreteProjMut]
        iintro _; ipureintro; trivial
      | cons _ _ => cases hlen
  · intro hvs hlen
    cases hvs with
    | nil => dsimp only [concreteProjMut]; iintro _; ipureintro; trivial
    | cons _ _ => cases hlen
  · intro hvs hlen; rw [hA_main_projs]
    by_cases his : isInner = Bool.true
    · have hns : projMutOut_nestSym = pm_sym := ite_eq_left his
      rw [hns] at hlen ⊢; exact h_projMut_r hvs hlen
    · have hnf := Bool.eq_false_iff.mpr his
      have hsym_nil : pm_sym = [] := by
        have h := (hnot_in_vanish hnf).2; rw [hsplit_r, List.append_eq_nil_iff] at h; exact h.2
      have hns : projMutOut_nestSym = pm_sym := by rw [hsym_nil]; exact ite_eq_right his
      rw [hns] at hlen ⊢; exact h_projMut_r hvs hlen

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nested2_main_panic_shr_spec {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {A_in_dir A_in_nest : List Val} {projs_r pipe_r : List AbsProj}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {r : RegionVar} {A_main : RegionAbs}
    (hni_eq : fd.nestedInnerRegionsDag = nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    (hdag_shr_eq : ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) =
      (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)
    (hr : r ∈ fd.regions) (hr_ns : r ≠ staticRegion)
    (hin_r : ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) A_in_dir A_in_nest projs_r pipe_r)
    (hA_main_vals : A_main.vals = A_in_dir ++ A_in_nest) (hA_main_projs : A_main.projs = projs_r)
    (hperm : (allShrs.filter (·.1 != staticRegion)).Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_ok : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (h_inShr_dom_r : ∀ ℓ, ((A_in_dir ++ A_in_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
      ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (h_projShr_r : rawShrTokBag (hlc := hlc) (GF := GF) γt (shrTokAt r symShrs) ∗
      concreteProjShr (hlc := hlc) (GF := GF) γt r ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) ⊢
      absProjShrOutputs (hlc := hlc) (GF := GF) γt S_sym projs_r) :
    let isInner := fd.nestedInnerRegionsDag.contains r
    let projShrOut := if isInner then
      (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2
      else (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2
    let inShrs_r := inShrs.filter fun x => x.1 == r
    let shrs_r : List (RegionVar × Loan × PosFrac × LLBC.Val) := []
    let tok_args := shrTokAt r allShrs
    let tok_inShrs := inShrs_r.map fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)
    let tok_symOut := shrTokAt r symShrs
    (absProjShrInputs (hlc := hlc) (GF := GF) γt S_sym A_main.projs ⊢
      rawShrTokBag (hlc := hlc) (GF := GF) γt [] ∗ concreteProjShr (hlc := hlc) (GF := GF) γt r []) ∧
    (rawShrTokBag (hlc := hlc) (GF := GF) γt tok_symOut ∗ concreteProjShr (hlc := hlc) (GF := GF) γt r projShrOut ⊢
      absProjShrOutputs (hlc := hlc) (GF := GF) γt S_sym A_main.projs) ∧
    (∀ ℓ, ((shrFoldNested shrs_r) ℓ).isSome = Bool.true → A_main.containsLoanShr ℓ = Bool.true) ∧
    (∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = A_main.containsTopBorrowShrRes ℓ) ∧
    ([] : List (LLBC.Loan × ShrFrac × LLBC.Val)).Perm ([] ++ []) ∧
    tok_args.Perm (tok_inShrs ++ tok_symOut) ∧
    (shrs_r.map (fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = []) ∧
    (inShrs_r.map (fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_inShrs) ∧
    (∀ x ∈ shrs_r, ∃ hv, S x.2.1 = some (x.2.2.2, hv)) ∧
    (∀ x ∈ inShrs_r, ∃ hv, S x.2.1 = some (x.2.2.2, hv)) := by
  intro isInner projShrOut inShrs_r shrs_r tok_args tok_inShrs tok_symOut
  have hclean_in := (projInputsNested_vals_clean hin_r).1
  have hno_pl_in : ∀ p ∈ A_main.projs, p.isProjLoans = Bool.false := fun p hp => by
    rw [hA_main_projs] at hp; obtain ⟨_, _, rfl⟩ := projInputsNested_projs_projBorrows_np hin_r p hp; rfl
  have hps_in' : absProjShrInputs (hlc := hlc) (GF := GF) γt S_sym A_main.projs ⊢
      rawShrTokBag (hlc := hlc) (GF := GF) γt [] ∗ concreteProjShr (hlc := hlc) (GF := GF) γt r [] := by
    rw [absProjShrInputs_of_noProjLoans hno_pl_in]; dsimp only [rawShrTokBag, concreteProjShr]
    iintro _; isplitl []; (ipureintro; trivial); (ipureintro; trivial)
  have hps_out' : rawShrTokBag (hlc := hlc) (GF := GF) γt tok_symOut ∗ concreteProjShr (hlc := hlc) (GF := GF) γt r projShrOut ⊢
      absProjShrOutputs (hlc := hlc) (GF := GF) γt S_sym A_main.projs := by
    rw [hA_main_projs]
    by_cases his : isInner = Bool.true
    · have hpso : projShrOut = (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2 := by
        dsimp only [projShrOut]; rw [ite_eq_left his, hdag_shr_eq]
      rw [hpso]; exact h_projShr_r
    · have hnf := Bool.eq_false_iff.mpr his
      have hnf' : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains r = Bool.false := by
        dsimp only [isInner] at hnf; rwa [← hni_eq]
      have hcol := (collectNestedOuterRegions_empty_of_not_inner hr hnf').1
      have hflat_eq' : ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) =
          (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 := by
        simp only [List.flatMap_def]; congr 1
        exact List.map_congr_left fun q hq => by
          rw [llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil
            (hcol q.1.2 (List.mem_map_of_mem (List.of_mem_zip hq).1)), List.append_nil]
      have hpso : projShrOut = (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2 := by
        dsimp only [projShrOut]; rw [ite_eq_right his, hflat_eq']
      rw [hpso]; exact h_projShr_r
  have hfout_dom : ∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = A_main.containsTopBorrowShrRes ℓ := fun ℓ => by
    have htop : A_main.containsTopBorrowShrRes ℓ = ((A_in_dir ++ A_in_nest).any (Val.containsBorrowShrRes ℓ)) := by
      dsimp only [RegionAbs.containsTopBorrowShrRes]; rw [hA_main_vals]
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
      refine ⟨fun ⟨w, hw, hwt⟩ => ⟨w, hw, Val.containsBorrowShrRes_of_containsTopBorrowShrRes hwt⟩,
        fun ⟨w, hw, hwb⟩ => ⟨w, hw, ?_⟩⟩
      rwa [Val.containsTopBorrowShrRes_eq_containsBorrowShrRes_of_no_loanShr (hclean_in w hw).2.2.1]
    rw [htop]; apply Bool.eq_iff_iff.mpr
    constructor
    · intro hls
      obtain ⟨x, hx, rfl⟩ := (shrFoldNested_isSome_iff inShrs_r ℓ).mp hls
      have hxf := List.mem_filter.mp hx
      exact (h_inShr_dom_r x.2.1).mpr ⟨x, hxf.1, beq_iff_eq.mp hxf.2, rfl⟩
    · intro hb_t
      obtain ⟨x, hx, hxr, rfl⟩ := (h_inShr_dom_r ℓ).mp hb_t
      exact (shrFoldNested_isSome_iff inShrs_r x.2.1).mpr
        ⟨x, List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hxr⟩, rfl⟩
  have hall_shrs_perm : tok_args.Perm (tok_inShrs ++ tok_symOut) := by
    have hp := (hperm.filter fun x => x.1 == r).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)
    dsimp only [tok_args, tok_inShrs, inShrs_r, tok_symOut]
    rw [← shrTokAt_filter_nonStatic_eq hr_ns allShrs]; dsimp only [shrTokAt]
    refine hp.trans ?_; rw [List.filter_append, List.map_append, List.filter_map, List.map_map]
    simp only [Function.comp_def]; exact .rfl
  exact ⟨hps_in', hps_out', (fun ℓ hls => by simp [shrs_r, shrFoldNested, FracMap.empty] at hls),
    hfout_dom, List.Perm.refl [], hall_shrs_perm, rfl, rfl,
    (fun _ hx => by dsimp only [shrs_r] at hx; cases hx),
    (fun x hx => (hin_ok x (List.mem_filter.mp hx).1).2.2)⟩

end Nested2PanicPostInstall

/-! ## Section 2: Top-Level Stage 1a/1b Unwind-Edge Call Soundness (`stmt_callSymbolicNestedWithPanic_sound`) -/

section StmtCallSymbolicNestedWithPanicSound

private theorem val_containsLoan_of_mem_flattenProjInput_np {ℓ : Loan} :
    ∀ {v w : Val}, w ∈ v.flattenProjInput → w.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.true := by
  intro v; induction v with
  | pair _ _ ih₀ ih₁ =>
    intro w hm hc; simp only [Val.flattenProjInput, List.mem_append] at hm
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact hm.elim (fun h => .inl (ih₀ h hc)) (fun h => .inr (ih₁ h hc))
  | ignored _ => intro _ hm _; simp [Val.flattenProjInput] at hm
  | _ => intro _ hm hc; simp only [Val.flattenProjInput, List.mem_singleton] at hm; subst hm; exact hc

private theorem projInput_hasMutBorrows_false_no_bm_np {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs → τ.hasMutBorrows = Bool.false → vals.flatMap activeBorrowMutTys = []
  | _, _, _, _, .ignore _, _ | _, _, _, _, .shared _, _ | _, _, _, _, .symProj _ _ _ _ _, _ => rfl
  | _, _, _, _, .sharedOpaque _ _ _ _ _, _ => by split <;> rfl
  | _, .pair _ _, _, _, .pair h₀ h₁, hm => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    simp [projInput_hasMutBorrows_false_no_bm_np h₀ hm.1, projInput_hasMutBorrows_false_no_bm_np h₁ hm.2]
  | _, .sum _ _, _, _, .sumLeft hi _ _, hm => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    exact projInput_hasMutBorrows_false_no_bm_np hi hm.1
  | _, .sum _ _, _, _, .sumRight hi _ _, hm => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hm
    exact projInput_hasMutBorrows_false_no_bm_np hi hm.2
  | _, _, _, _, .sharedNested _ hunf _ _ hi, _ => by
    rw [List.flatMap_append, projInput_hasMutBorrows_false_no_bm_np hi (Ty.canUnfoldShared_hasMutBorrows_false hunf)]
    split <;> rfl
  | _, _, _, _, .mut _, hm => by simp [Ty.hasMutBorrows] at hm

private theorem projInputNested_dir_pipe_bm_pos_np {Ω : State} {r : RegionVar} :
    ∀ {aa : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r aa v τ dir nest projs pipe → ∀ {ℓ : Loan},
        ((∃ p ∈ dir.flatMap activeBorrowMutTys, p.1 = ℓ) ∨
         (∃ p ∈ pipe, ∃ τ_p R, p = .pendingProjLoans ℓ τ_p R)) → 1 ≤ v.countBorrowMut ℓ := by
  intro aa v τ dir nest projs pipe hpi ℓ hmem; induction hpi with
  | base h =>
    rcases hmem with ⟨p, hp, rfl⟩ | ⟨_, hp, _⟩
    · induction h with
      | ignore _ | shared _ | symProj _ _ _ _ _ => simp [activeBorrowMutTys] at hp
      | sharedOpaque _ _ _ _ _ => split at hp <;> simp [activeBorrowMutTys] at hp
      | sharedNested _ hunf _ _ hi _ =>
        rw [List.flatMap_append, projInput_hasMutBorrows_false_no_bm_np hi (Ty.canUnfoldShared_hasMutBorrows_false hunf),
          List.append_nil] at hp; split at hp <;> simp [activeBorrowMutTys] at hp
      | «mut» _ =>
        simp only [activeBorrowMutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at hp
        rcases hp with ⟨rfl, _⟩; simp [Val.countBorrowMut]
      | pair _ _ ih₀ ih₁ =>
        rcases List.mem_append.mp (by simpa only [List.flatMap_append] using hp) with h0 | h1
        · have := ih₀ h0; simp only [Val.countBorrowMut]; omega
        · have := ih₁ h1; simp only [Val.countBorrowMut]; omega
      | sumLeft _ _ _ ih | sumRight _ _ _ ih => have := ih hp; simp only [Val.countBorrowMut]; exact this
    · nomatch hp
  | pair _ _ ih₀ ih₁ =>
    rcases hmem with ⟨p, hp, hpeq⟩ | ⟨q, hq, τ_p, R, hqeq⟩
    · rcases List.mem_append.mp (by simpa only [List.flatMap_append] using hp) with h0 | h1
      · have := ih₀ (.inl ⟨p, h0, hpeq⟩); simp only [Val.countBorrowMut]; omega
      · have := ih₁ (.inl ⟨p, h1, hpeq⟩); simp only [Val.countBorrowMut]; omega
    · rcases List.mem_append.mp hq with h0 | h1
      · have := ih₀ (.inr ⟨q, h0, τ_p, R, hqeq⟩); simp only [Val.countBorrowMut]; omega
      · have := ih₁ (.inr ⟨q, h1, τ_p, R, hqeq⟩); simp only [Val.countBorrowMut]; omega
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => have := ih hmem; simp only [Val.countBorrowMut]; exact this
  | mutNested _ _ _ _ ih =>
    rcases hmem with ⟨p, hp, hpeq⟩ | ⟨q, hq, τ_p, R, hqeq⟩
    · split at hp
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          activeBorrowMutTys, List.mem_singleton] at hp
        subst hpeq; rcases hp with ⟨rfl, _⟩; simp [Val.countBorrowMut]
      · simp at hp
    · split at hq
      · rcases List.mem_append.mp hq with h_cur | h_in
        · simp only [List.mem_singleton] at h_cur; cases h_cur ▸ hqeq; simp [Val.countBorrowMut]
        · have := ih (.inr ⟨q, h_in, τ_p, R, hqeq⟩); simp only [Val.countBorrowMut]; omega
      · nomatch hq
  | symProjInner _ _ _ _ => rcases hmem with ⟨_, hp, _⟩ | ⟨_, hq, _⟩; (nomatch hp); (nomatch hq)

private theorem projInputsNested_dir_pipe_bm_sum_pos_np {Ω : State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested Ω r vs τs dir nest projs pipe → ∀ {ℓ : Loan},
        ((∃ p ∈ dir.flatMap activeBorrowMutTys, p.1 = ℓ) ∨
         (∃ p ∈ pipe, ∃ τ_p R, p = .pendingProjLoans ℓ τ_p R)) →
        1 ≤ (vs.map (Val.countBorrowMut ℓ)).sum
  | _, _, _, _, _, _, .nil, _, hmem => by rcases hmem with ⟨_, hp, _⟩ | ⟨_, hq, _⟩; (nomatch hp); (nomatch hq)
  | _ :: _, _ :: _, _, _, _, _, .cons hh _, _, hmem => by
    simp only [List.map_cons, List.sum_cons]
    rcases hmem with ⟨p, hp, hpeq⟩ | ⟨q, hq, τ_p, R, hqeq⟩
    · rcases List.mem_append.mp (by simpa only [List.flatMap_append] using hp) with h0 | h1
      · have := projInputNested_dir_pipe_bm_pos_np hh (.inl ⟨p, h0, hpeq⟩); omega
      · have := projInputsNested_dir_pipe_bm_sum_pos_np ‹_› (.inl ⟨p, h1, hpeq⟩); omega
    · rcases List.mem_append.mp hq with h0 | h1
      · have := projInputNested_dir_pipe_bm_pos_np hh (.inr ⟨q, h0, τ_p, R, hqeq⟩); omega
      · have := projInputsNested_dir_pipe_bm_sum_pos_np ‹_› (.inr ⟨q, h1, τ_p, R, hqeq⟩); omega

theorem stmt_callSymbolicNestedWithPanic_sound {hlc : HasLC} (GF : BundledGFunctors)
    [LLBC.Iris.LLBCGS hlc GF] (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (prog : Prog)
    (hprog_wf : ∀ (fn : FunName) (fd : FunDecl), prog.findFun? fn = some fd →
      fd.regions.Nodup ∧
      (∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) ∧
      (∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions) ∧
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
        (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true ∧
        fd.retTy.hasNestedMut = Bool.false) ∧
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
        (fd.params.map Prod.snd).all Ty.noRefInRef = Bool.true)) :
    CallNestedWithPanicSoundProp GF Eff UniversalNestedCtxWF prog := by
  intro R γt st E fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω₀ Ω_n Ω_abs Ω'
    dest fnName args onUnwind fd argVals As_ok As_panic v_out v_p h u S_unw K_unw k_ok k_unw
    hsub _hregions henv hfn hargs hinst_ok habs hres hlook hoverwrite hupd hfresh
    hsize_p hsize_v _htys hret_regs _hcompat_out _hcompat_in _hcompat_bor hchild_ok hnoPure_ok hout_fd
    hinst_panic hchild_panic hnoPure_panic _hsym_unw Hgoal_unw
  dsimp only [StmtGoalNested]
  iintro #HfnSpecs %ρ₀ %ctx %Φ_fail %Ψ ⟨%hwf₀, %hctx₀⟩ Hst Hwp
  obtain ⟨hndR, hparam_regs, _hret_regs', hflat_wf, hnested_noRef⟩ := hprog_wf fnName fd hfn
  icases (OwnStateNestedBaseFrameAt.extract_semWF (GF := GF) (Eff := Eff) hwf₀) $$ Hst with ⟨%hsemWF₀, Hst⟩
  dsimp only [OwnStateNestedBaseFrameAt]
  icases Hst with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut,
    %f_pool, %ls_pool, %hpin₀, Hst⟩
  icases OwnStateNested.keep_pure_dom $$ Hst with ⟨Hst, %hL_ext_dom, _⟩
  ihave Hinterm := OwnStateNested.to_interm $$ Hst
  obtain ⟨ρ_args, heval_env⟩ := EvalArgs.exists_envI (S₀ := { Ω := Ω₀, ρ := ρ₀ }) hargs hsemWF₀
  have hev_props := evalArgsEnvI_props_nl heval_env
  have hstep_n : EnvStepRel Ω₀ Ω_n := hev_props.1
  have habs_n : Ω_n.abs = Ω₀.abs := hev_props.2.1
  have hu_fresh_n : Ω_n (.unnamed u) = none := env_unnamed_none_of_call_upd habs hres hlook hupd hfresh
  icases (callSymbolic_peek_dest_nl henv hstep_n habs hres hlook hoverwrite) $$ Hinterm with ⟨Hinterm, %hpeek_raw⟩
  have ⟨dv_p, hpeek_dest⟩ : ∃ dv_p : DataVal, v_p.isBot = Bool.false →
      translatePlaceITree Ω₀ dest ρ₀ = LeanDev.ITree.ITree.ret dv_p ∧
      ∃ hv_r, ρ₀.getVar (.prog dest.rootVar) = some hv_r ∧
        dataValLookup? hv_r (holeToValHole h) = some dv_p := by
    by_cases hnb : v_p.isBot = Bool.false
    · obtain ⟨dv_p, htr, hv_r, hget, hlu⟩ := hpeek_raw hnb; exact ⟨dv_p, fun _ => ⟨htr, hv_r, hget, hlu⟩⟩
    · exact ⟨.unit, fun hcon => False.elim (hnb hcon)⟩
  let ρ_anon : SemEnv Eff := if v_p.isBot then ρ₀ else ρ₀.setVar (.anon u) dv_p
  dsimp only [ofSymbolicStmt]
  iapply (lwp_call_cps_onUnwind_or_abort_nl (γt := γt) (s := st) (E := E)
    (env := env) (dest := ofSymbolicPlace dest) (fnName := fnName)
    (args := args.map ofSymbolicOperand) (onUnwind := ofSymbolicStmt onUnwind)
    (Φ := BranchPostNested UniversalNestedCtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
      ((Outcome.unit, Ω'.set (.unnamed u) v_p) :: S_unw) (k_ok :: K_unw) Φ_fail Ψ))
  rw [List.map_map, ← List.nil_append (args.map (LLBC.Iris.toRuntimeOperand env ∘ ofSymbolicOperand)),
    ← show PL.Iris.EctxItem.valExprs [] = [] from rfl]
  iapply lwp_call_eval_args
  iapply (evalArgs_lwp_nested_sound (hlc := hlc) (GF := GF) (Eff := Eff)
    (γt := γt) (s := st) (E := E) (env := env) (bMap := bMap) (fnName := fnName)
    (Ω_tr := Ω₀) (ρ_tr := ρ₀) (S_cur := { Ω := Ω₀, ρ := ρ₀ }) (S_fin := { Ω := Ω_n, ρ := ρ_args })
    henv hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr heval_env hwf₀.wf.allUniqueAbs
    hwf₀.uniqueLoanShr hwf₀.loanShrClean hwf₀.sharedLoansBorrowsHaveLoan hsemWF₀
    (EnvStepRel.refl Ω₀) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)) $$ Hinterm
  iintro %arg_llbcs %arg_hvs %arg_pls %u_anons %arg_fs %f_pool' %fracsEnv'
    ⟨%hl1, %hl2, %hl3, %hl4, %hl5, %hf_pool', %hfa_op⟩ Hlist Hinterm_n
  have hargs_itree : EvalArgsListITree Ω₀ args ρ₀ = LeanDev.ITree.ITree.ret arg_hvs :=
    EvalArgsListITree_eq_ret_of_forall2 Ω₀ ρ₀ hfa_op
  cases hfn_sem : fnEnv fnName with
  | none =>
    irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [wpWithFail_applyCallSymbolicWithPanicITree_none _ E Φ_fail fnEnv Ω₀ dest fnName args fd
      As_ok As_panic v_out v_p u k_ok k_unw ρ₀ hargs_itree hfn_sem Ψ]
    iintro Hwp; imod Hwp; iexfalso; iexact Hwp
  | some f_sem =>
    irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [wpWithFail_applyCallSymbolicWithPanicITree _ E Φ_fail fnEnv Ω₀ dest fnName args fd
      As_ok As_panic v_out v_p u k_ok k_unw ρ₀ dv_p (fun hnb => (hpeek_dest hnb).1) hargs_itree hfn_sem Ψ]
    iintro Hwp; imod Hwp
    obtain ⟨hall_n, huniq_n, _, _⟩ :=
      hargs.preserves_loanShr hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr hwf₀.loanShrClean
    have hnd_As_ok : (As_ok.map RegionAbs.absId).Nodup := InstSig.abs_nodup hinst_ok
    have hρ_anon_prog : ∀ x, ρ_anon.getVar (.prog x) = ρ₀.getVar (.prog x) := fun x => by
      dsimp only [ρ_anon]; split <;> simp [SemEnv.getVar, SemEnv.setVar]
    have hρ_anon_sym : ∀ σ, ρ_anon.getVar (.sym σ) = ρ₀.getVar (.sym σ) := fun σ => by
      dsimp only [ρ_anon]; split <;> simp [SemEnv.getVar, SemEnv.setVar]
    have hρ_anon_anon : ∀ u', u' ≠ u → ρ_anon.getVar (.anon u') = ρ₀.getVar (.anon u') := fun u' hne => by
      dsimp only [ρ_anon]; split; (rfl); (simp [SemEnv.getVar, SemEnv.setVar, hne])
    have hρ_anon_back : ∀ a, ρ_anon.getBack a = ρ₀.getBack a := fun a => by
      dsimp only [ρ_anon]; split <;> simp [SemEnv.getBack, SemEnv.setVar]
    have hρ_anon_peek : v_p.isBot = Bool.false → ρ_anon.getVar (.anon u) = some dv_p ∧
        ∃ hv_r, ρ_anon.getVar (.prog dest.rootVar) = some hv_r ∧
          dataValLookup? hv_r (holeToValHole h) = some dv_p := fun hnb => by
      obtain ⟨_, hv_r, hget, hlu⟩ := hpeek_dest hnb
      refine ⟨?_, hv_r, by rw [hρ_anon_prog, hget], hlu⟩
      dsimp only [ρ_anon]; rw [hnb]; simp [SemEnv.getVar, SemEnv.setVar]
    ihave Hinterm_anon := (OwnIntermNested.congr_env (ρ' := ρ_anon)
      (fun σ hnf => by
        rw [hρ_anon_sym]
        exact Classical.byContradiction fun hne => by
          obtain ⟨σ', heq, hfr⟩ := hev_props.2.2.2.1 (.sym σ) (Ne.symm hne); cases heq; exact hnf hfr)
      (fun id v hget _ => by
        cases id with
        | var x => dsimp only [identKey]; rw [hρ_anon_prog]; exact (hev_props.2.2.2.2 (.prog x) (fun _ hc => by cases hc)).symm
        | unnamed u' =>
          have hne_u : u' ≠ u := fun heq => by subst heq; rw [hu_fresh_n] at hget; cases hget
          dsimp only [identKey]; rw [hρ_anon_anon u' hne_u]; exact (hev_props.2.2.2.2 (.anon u') (fun _ hc => by cases hc)).symm)
      (fun A _ => by rw [hρ_anon_back]; exact (hev_props.2.2.1 A.absId).symm)) $$ Hinterm_n
    icases OwnIntermNested.symBs_nodup $$ Hinterm_anon with ⟨%hsym_nodup, Hinterm_anon⟩
    icases ownIntermNested_focus_pool_static huniq_n $$ Hinterm_anon with
      ⟨⟨%hpool_nodup, %hf_pool_mem, %hshr_pos, %hfind_shr⟩, Hpool, Hclose_pool⟩
    have ⟨hlen_argVals, hws2, hnoStaticReg, hpShape_fd, hrShape_fd⟩ :
        argVals.length = (fd.params.map Prod.snd).length ∧
        wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true ∧
        fd.regions.contains staticRegion = Bool.false ∧
        (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true ∧
        fd.retTy.staticShapeOk = Bool.true := by
      by_cases hne : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []
      · obtain ⟨_, _, _, _, _, _, _, _, hwt_flat, _, _, _, _, _, _, _, _, hnoSt, hpSh, hrSh, _⟩ :=
          InstSig.abs_spec hinst_ok hne
        refine ⟨wellTypedArgsNested_length_eq (WellTypedArgs.to_nested hwt_flat), ?_, hnoSt, hpSh, hrSh⟩
        dsimp only [wellShapedNested2Sig]; rw [hne]; rfl
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwt_n, _, _, _, _, _, _, _, hws2, _, _, _, hnoSt, hpSh, hrSh, _⟩ :=
          InstSig.abs_nested_spec hinst_ok hne
        exact ⟨wellTypedArgsNested_length_eq hwt_n, hws2, hnoSt, hpSh, hrSh⟩
    have hlen_params_argVals : argVals.length = fd.params.length := by simpa [List.length_map] using hlen_argVals
    have hlen_llbcs : fd.params.length = arg_llbcs.length := by omega
    have hlen_hvs : arg_hvs.length = fd.params.length := by omega
    have hlen_pls_llbcs : arg_pls.length = arg_llbcs.length := by omega
    have hlen_pls_u : arg_pls.length = u_anons.length := by omega
    have h_ext :
        (([∗list] p ∈ argVals.zip (arg_fs.zip (arg_llbcs.zip (arg_hvs.zip (arg_pls.zip u_anons)))),
          LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗ (p.2.2.2.2.2 ↦anon[γt] p.2.2.1) ∗
          symRawShrBagOf γt S_sym (valAllSymBs p.1) ∗
          (∃ ρ_arg, OwnValFrac (GF := GF) γt L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1 S_sym)) ∗
          shrTokBag (GF := GF) γt L S f_pool' ls_pool) ⊢
        ∃ (envInShrs poolInShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
          (symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) (f_pool'' : FracMap),
          ⌜List.Forall₂ (fun τ v_hv => TyMatchesLLBC τ v_hv.1 v_hv.2) (fd.params.map Prod.snd) (arg_llbcs.zip arg_hvs) ∧
            ShrTokMatch allShrs (((fd.params.map Prod.snd).zip (arg_llbcs.zip arg_hvs)).flatMap fun q => llbcShrLeavesNested q.1 q.2.1 q.2.2) ∧
            ((fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true →
              ShrTokMatch allShrs (((fd.params.map Prod.snd).zip (arg_llbcs.zip arg_hvs)).flatMap fun q => llbcShrLeaves q.1 q.2.1 q.2.2)) ∧
            allShrs.Perm ((envInShrs ++ poolInShrs).map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) ∧
            (∀ acc, arg_fs.foldl FracMap.add acc = FracMap.add acc (shrFoldNested envInShrs)) ∧
            f_pool' = FracMap.add (shrFoldNested poolInShrs) f_pool'' ∧
            (∀ ℓ, (f_pool'' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, Ω_n.containsLoanShr ℓ → optFracIsPos (f_pool'' ℓ)) ∧
            (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
              ps.map Prod.snd = fd.params.map Prod.snd →
              ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
              List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2) (llbcBorrowsOutListAtNested r ps arg_llbcs) (ps_dir.flatMap activeBorrowMutTys) ∧
              ((ps.zip arg_llbcs).flatMap fun q => llbcNestedPendingLoansAt r q.1.2 q.2) =
                pipe_in.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
              (∀ p ∈ pipe_in, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
              ((ps.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) =
                ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
                ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) ∧
              (∀ p ∈ ps_nest.flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
              (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
                (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
                  (((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length) ∧
              (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
                TyFlattenTargetMatchList r (((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map Prod.fst)
                  ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
                TyFlattenTargetMatchList r ((((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                  ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map Prod.fst)
                  ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))) ∧
            (∀ r ps_dir ps_nest projs_in pipe_in,
              ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
              ∀ ℓ, ((ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
                ∃ x ∈ envInShrs ++ poolInShrs, x.1 = r ∧ x.2.1 = ℓ) ∧
            (∀ x ∈ envInShrs ++ poolInShrs,
              (x.1 ∈ fd.regions ∨ (x.1 = staticRegion ∧ ∃ A ∈ Ω_n.abs, A.isStatic = Bool.true ∧ A.containsLoanShr x.2.1 = Bool.true)) ∧
              Ω_n.containsLoanShr x.2.1 ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
            (∀ x ∈ symShrs, x.1 ∈ fd.regions)⌝ ∗
          ([∗list] p ∈ arg_pls.zip (arg_llbcs.zip u_anons),
            LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon[γt] p.2.1)) ∗
          rawShrTokBag γt (allShrs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag (GF := GF) γt L S f_pool'' ls_pool ∗
          ⌜nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
            ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
              ps.map Prod.snd = fd.params.map Prod.snd →
              ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
              ∀ (ctx : NestedResCtx GF) hvs,
                hvs.length = ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length →
                concreteProjMut (hlc := hlc) (GF := GF) γt r
                  ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) hvs ⊢
                  absMutBorrowOutputsNested (hlc := hlc) (GF := GF) γt L ctx (ps_nest.flatMap activeBorrowMutTys)
                    (flattenDataValsToTys
                      (((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map fun q => giveBackDataTy [r] q.1)
                      ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)⌝ ∗
          ⌜(nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
              ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
                ps.map Prod.snd = fd.params.map Prod.snd →
                ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
                ∀ hvs, hvs.length = (((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                  ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
                  concreteProjMut (hlc := hlc) (GF := GF) γt r
                    (((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                      ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
                    absProjMutOutputs (hlc := hlc) (GF := GF) γt S_sym projs_in hvs) ∧
            (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
              ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
                ps.map Prod.snd = fd.params.map Prod.snd →
                ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
                ∀ hvs, hvs.length = (((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                  ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
                  concreteProjMut (hlc := hlc) (GF := GF) γt r
                    (((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                      ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
                    absProjMutOutputs (hlc := hlc) (GF := GF) γt S_sym projs_in
                      (flattenDataValsToTys
                        ((((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                          ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map fun q => giveBackDataTy [r] q.1)
                        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))⌝ ∗
          ⌜∀ r ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
            ps.map Prod.snd = fd.params.map Prod.snd →
            ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
            rawShrTokBag (hlc := hlc) (GF := GF) γt (shrTokAt r symShrs) ∗
              concreteProjShr (hlc := hlc) (GF := GF) γt r
                ((ps.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) ⊢
              absProjShrOutputs (hlc := hlc) (GF := GF) γt S_sym projs_in⌝ := by
      iintro ⟨H_in, H_pool⟩
      by_cases hne : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []
      · obtain ⟨_, _, _, _, _, _, _, _, hwt_flat, _⟩ := InstSig.abs_spec hinst_ok hne
        obtain ⟨hnn, _⟩ := hflat_wf hne
        icases callArgsFlatInNested_extract (γt := γt) (L := L) (S := S) (S_sym := S_sym)
          (Ω := Ω_n) (regions := fd.regions) (ρ_s := ρ_anon.vars) hfind_shr hall_n huniq_n hpool_nodup hwt_flat hnn
          hl5 hl1 hl2 hl3 hl4 hf_pool_mem hshr_pos $$ [H_in H_pool] with
          ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool'',
            ⟨%hp_e, Hconcs, Hshr_all, Hpool'', %_hpm_n, %hpm_o, %hps_o⟩⟩
        · iframe H_in H_pool
        rcases hp_e with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
        iexists envInShrs, poolInShrs, symShrs, allShrs, f_pool''
        isplitl []
        · ipureintro; refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun r hr ps_dir ps_nest projs_in pipe_in ps hps hpj => ?_, h10, h11, h12⟩
          have hq := h9 r hr ps_dir ps_nest projs_in pipe_in ps hps hpj
          exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.1, fun _ => hq.2.2.2.2.2.2, fun hne' => absurd hne hne'⟩
        isplitl [Hconcs]; (iexact Hconcs); isplitl [Hshr_all]; (iexact Hshr_all); isplitl [Hpool'']; (iexact Hpool'')
        isplitl []; (ipureintro; intro hne'; exact absurd hne hne')
        isplitl []; (ipureintro; exact ⟨fun _ => hpm_o, fun hne' => absurd hne hne'⟩)
        ipureintro; exact hps_o
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwt_n, _, _, _, _, _, _, _, hws2', hord, _⟩ :=
          InstSig.abs_nested_spec hinst_ok hne
        obtain ⟨hnsum, hbms, hnoMix⟩ := ws2_callArgsNested_guards hws2' hne (wellTypedArgsNested_length_eq hwt_n)
        have hord_n : ∀ r ∈ fd.regions, nestedArgMutOrderListAux r argVals (fd.params.map Prod.snd) = Bool.true :=
          fun r hr => List.all_eq_true.mp hord r hr
        icases callArgsNested_extract (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
          (Ω := Ω_n) (regions := fd.regions) (ρ_s := ρ_anon.vars) hfind_shr hall_n huniq_n hpool_nodup hwt_n hnsum
          hbms hnoMix hord_n hl5 hl1 hl2 hl3 hl4 hf_pool_mem hshr_pos $$ [H_in H_pool] with
          ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool'',
            ⟨%hp_e, Hconcs, Hshr_all, Hpool'', %hpm_n, %hpm_o, %hps_o⟩⟩
        · iframe H_in H_pool
        rcases hp_e with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
        iexists envInShrs, poolInShrs, symShrs, allShrs, f_pool''
        isplitl []
        · ipureintro; refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun r hr ps_dir ps_nest projs_in pipe_in ps hps hpj => ?_, h10, h11, h12⟩
          have hq := h9 r hr ps_dir ps_nest projs_in pipe_in ps hps hpj
          exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.1, fun hne' => absurd hne' hne, fun _ => ⟨hq.2.2.2.2.1, hq.2.2.2.2.2.2⟩⟩
        isplitl [Hconcs]; (iexact Hconcs); isplitl [Hshr_all]; (iexact Hshr_all); isplitl [Hpool'']; (iexact Hpool'')
        isplitl []; (ipureintro; intro _; exact hpm_n)
        isplitl []; (ipureintro; exact ⟨fun hne' => absurd hne' hne, fun _ => hpm_o⟩)
        ipureintro; exact hps_o
    icases (ownValFrac_list_valMatchesLLBC_peek (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym) _) $$ Hlist with
      ⟨Hlist, %hm_args⟩
    have hin_projs_spine : ∀ r ps_dir ps_nest projs_in pipe_in,
        ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
        ∀ p ∈ projs_in, p.isPending = Bool.false →
          ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
      intro r ps_dir ps_nest projs_in pipe_in hpj p hp hnp
      let us := (arg_llbcs.zip arg_hvs).map fun q => (q.1.stripShrLoans, q.2)
      refine valMatchesLLBCOwn_projInputsNested_shrSpine (L := L) (S := S) (us := us) (fun q hq => ?_)
        (by simp [us, List.length_zip]; omega) hpj p hp hnp
      obtain ⟨k_i, hk, hqk⟩ := List.getElem_of_mem hq
      have hmem_k := List.getElem_mem
        (l := argVals.zip (arg_fs.zip (arg_llbcs.zip (arg_hvs.zip (arg_pls.zip u_anons)))))
        (n := k_i) (by simp [List.length_zip, us] at hk ⊢; omega)
      obtain ⟨ρ_arg, hvm⟩ := hm_args _ hmem_k
      simp only [List.getElem_zip, List.getElem_map, us] at hqk hvm
      rw [← hqk]; exact ⟨ρ_arg, hvm⟩
    icases h_ext $$ [Hlist Hpool] with ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool'', Hrest⟩
    · iframe Hlist Hpool
    icases Hrest with ⟨%h_extract_pure, Hconcs, Hshr_all, Hpool'', %h_ext_pm_nest, %h_ext_pm_out, %h_ext_ps_out⟩
    obtain ⟨htm_args, hshr_args_nest, hshr_args_flat, hperm, hfold_acc, hf_pool_split,
      hf_pool''_cov, hf_pool''_pos, h_region_all, h_inShr_dom, hin_ok, hsym_ok⟩ := h_extract_pure
    let rawInShrs := envInShrs ++ poolInShrs
    let inShrs := rawInShrs.filter (fun x => x.1 != staticRegion)
    let dropShrs := rawInShrs.filter (fun x => x.1 == staticRegion)
    obtain ⟨hpart_shr, hperm_filt, hin_inShrs, hdrop_static, hheld_imp_env, hdom_iff⟩ :=
      shrFoldNested_split_static hnoStaticReg hperm hin_ok hsym_ok
    have hfold_eq : List.foldl FracMap.add FracMap.empty arg_fs = shrFoldNested envInShrs := by
      rw [hfold_acc FracMap.empty, FracMap.empty_add]
    have hheld_imp : ∀ ℓ, ((arg_fs.foldl FracMap.add FracMap.empty) ℓ).isSome = Bool.true →
        (shrFoldNested inShrs ℓ).isSome = Bool.true ∨ (shrFoldNested dropShrs ℓ).isSome = Bool.true :=
      fun ℓ hs => hheld_imp_env ℓ (hfold_eq ▸ hs)
    have hsum_pool_eq :
        FracMap.add (FracMap.add (shrFoldNested inShrs) (shrFoldNested dropShrs)) f_pool'' =
          FracMap.add (arg_fs.foldl FracMap.add FracMap.empty) f_pool' := by
      rw [hpart_shr, hfold_eq, shrFoldNested_append, FracMap.add_assoc, ← hf_pool_split]
    have h_inShr_dom_fin : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
        ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
        ∀ ℓ, ((ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
          ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ :=
      fun r hr ps_dir ps_nest projs_in pipe_in hpj ℓ =>
        (h_inShr_dom r ps_dir ps_nest projs_in pipe_in hpj ℓ).trans (hdom_iff r hr ℓ)
    ihave Hinterm_fin := Hclose_pool $$ %f_pool'' %(shrFoldNested inShrs) %(shrFoldNested dropShrs)
      %⟨hf_pool''_cov, hf_pool''_pos, hdrop_static, hheld_imp, hsum_pool_eq⟩ Hpool''
    irevert Hinterm_fin; rw [List.nil_append]; iintro Hinterm_fin
    imod (unpack_anon_ownVal_list_nl (E := E) hlen_pls_llbcs hlen_pls_u) $$ Hconcs with ⟨%hval_llbcs, Hown_args⟩
    let paramTys := fd.params.map Prod.snd
    let Ψ_unw : List (BackClosure Eff) → IProp GF := fun panicBacks =>
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (if fd.hasNonStaticMutSignature then
          match bindCallPanicBacksFor fd As_panic panicBacks ρ₀ with
          | some ρ_p => k_unw ρ_p | none => LeanDev.ITree.ITree.ub
        else k_unw (bindDefaultCallBacks As_panic ρ₀)) Ψ
    let idx : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog :=
      { fnName := fnName, fd := fd, hfd := hfn, arg_pls := arg_pls, arg_llbcs := arg_llbcs,
        arg_hvs := arg_hvs, shrArgs := allShrs, hlen_pls := by omega, Φ_fail := Φ_fail,
        Ψ_itree := fun
          | .inl (hv_ret, okBacks) =>
            LeanDev.ITree.Iris.wpMWithFail E Φ_fail (runCallOkBranch Ω₀ dest fd As_ok v_out hv_ret okBacks k_ok ρ_anon) Ψ
          | .inr panicBacks => Ψ_unw panicBacks }
    rw [show ([] ++ arg_pls) = idx.arg_pls from rfl]
    ihave HfnSpecs_box : □ (∀ j, funSpecPreNested γt E fnEnv j -∗
        LLBC.Iris.LWP γt (.call (funSpecFnNested j) (PL.Iris.EctxItem.valExprs (funSpecArgsNested j))) st E
          (funSpecPostNested γt E j)) $$ []
    · imodintro; ihave Htmp := HfnSpecs; irevert Htmp
      dsimp only [ProgFnSpecsNested, LLBC.Iris.LAllFnSpecs]; iintro Htmp; iexact Htmp
    icases HfnSpecs_box with #HfnSpecs_unp
    ihave Hpre : funSpecPreNested γt E fnEnv idx $$ [Hown_args Hshr_all Hwp]
    · dsimp only [funSpecPreNested, idx]; iexists f_sem; isplitl []
      · ipureintro
        by_cases his : (!(nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty) = Bool.true
        · have his_empty : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty = Bool.false := by simpa using his
          have hisN2 : fd.isStage1bNested2Sig = Bool.true := isStage1bNested2Sig_of_ws2_outlives_empty fd his_empty hws2 hout_fd
          have hfl_f : fd.isStage1aFlatSig = Bool.false := FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig hisN2
          refine ⟨hfn_sem, by omega, by omega, by simp [hfl_f, hisN2, hws2],
            by simpa [hfl_f, hisN2] using forall₂_param_tyMatches_of_map_snd htm_args, ?_⟩
          simp only [hfl_f, hisN2, Bool.false_eq_true, ↓reduceIte]
          rw [← flatMap_leaves_map_snd llbcShrLeavesNested]; exact hshr_args_nest
        · have his_f : (!(nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty) = Bool.false := Bool.eq_false_iff.mpr his
          have hne_nil : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] := by
            cases hni : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy with
            | nil => rfl | cons _ _ => rw [hni] at his_f; simp at his_f
          have ⟨hnn_p, hnn_ret⟩ := hflat_wf hne_nil
          have hfl_t : fd.isStage1aFlatSig = Bool.true :=
            isStage1aFlatSig_of_hasNestedMut_false_outlives_empty fd
              (fun τ hτ => by simpa [Bool.not_eq_true'] using List.all_eq_true.mp hnn_p τ hτ) hnn_ret hout_fd
          refine ⟨hfn_sem, by omega, by omega, by simp [hfl_t],
            by simpa [hfl_t] using forall₂_param_tyMatches_of_map_snd htm_args, ?_⟩
          simp only [hfl_t, ↓reduceIte]; rw [← flatMap_leaves_map_snd llbcShrLeaves]; exact hshr_args_flat hnn_p
      isplitl [Hown_args]; · iapply (ownVal_list_add_isLLBC_front hval_llbcs); iexact Hown_args
      isplitl [Hshr_all]; (iexact Hshr_all); (iexact Hwp)
    ihave Hcall := HfnSpecs_unp $$ %idx Hpre
    irevert Hcall; dsimp only [funSpecFnNested, funSpecArgsNested]; iintro Hcall
    iapply LLBC.Iris.lwp_wand $$ Hcall
    · iintro %w_call Hpost
      cases w_call with
      | val vs_ret =>
        imodintro; ileft; iexists vs_ret; isplitl []; (ipureintro; rfl)
        iapply LLBC.Iris.fupd_lwp
        iapply (LLBC.Iris.lwp_mono
          (branchPostSingleNested_to_BranchPostNested_cons (CtxWF := UniversalNestedCtxWF) (γt := γt) (E := E)
            (bMap := bMap) (qTargets := qTargets) (L_ext := L_ext) (S_ext := S_ext) (S_sym_ext := S_sym_ext)
            (Ω' := Ω'.set (.unnamed u) v_p) (k := k_ok) (S_tail := S_unw) (K_tail := K_unw) (Φ_fail := Φ_fail) (Ψ := Ψ)))
        have h_bor_fa : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
            ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
            List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
              (llbcBorrowsOutListAtNested r fd.params arg_llbcs) (ps_dir.flatMap activeBorrowMutTys) :=
          fun r hr ps_dir ps_nest projs_in pipe_in hpj =>
            (h_region_all r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj).1
        have hsymWT_anon : ∀ σ τ,
            (∃ A ∈ Ω_n.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
            ∃ hv, ρ_anon.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := fun σ τ ⟨A, hA, w, hw, hct⟩ => by
          obtain ⟨hv, hget, hty⟩ := hwf₀.symWT σ τ (.inr ⟨A, habs_n ▸ hA, w, hw, hct⟩)
          exact ⟨hv, by rw [hρ_anon_sym, hget], hty⟩
        by_cases hne_ni : nestedInnerRegionsOf fd.regions paramTys fd.retTy = []
        · have h_proj_len : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
              ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
              (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
                (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                  ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length :=
            fun r hr ps_dir ps_nest projs_in pipe_in hpj =>
              (h_region_all r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj).2.2.2.2.2.1 hne_ni
          have ⟨hnn_p, hnn_ret⟩ := hflat_wf hne_ni
          have hfl_t : fd.isStage1aFlatSig = Bool.true :=
            isStage1aFlatSig_of_hasNestedMut_false_outlives_empty fd
              (fun τ hτ => by simpa [Bool.not_eq_true'] using List.all_eq_true.mp hnn_p τ hτ) hnn_ret hout_fd
          irevert Hpost; dsimp only [funSpecPostNested, idx]; rw [hfl_t]; simp only [↓reduceIte]; iintro Hpost
          icases Hpost with ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets,
            ⟨%hvs_len, %hvret_llbc, %hvret_nool, %hvret_sz, %htm_ret, %hback_len, %hshr_ret⟩,
            Hown_ret, Hshr_rets, HΨ, Hconc⟩
          imod HΨ; imodintro; irevert HΨ; dsimp only [runCallOkBranch]; iintro HΨ
          have hni_fd : fd.nestedInnerRegions = [] := (funDecl_nestedInnerRegions_eq fd).trans hne_ni
          have hpure_flat : ∀ A ∈ As_ok, A.isStatic = Bool.false → ITree.Iris.pureShrM GF Eff = Bool.true →
              A.noPureShr = Bool.false → !fd.emitBack = Bool.true := fun A hA hns _ hnp => by
            have h1 := hnoPure_ok A hA; rw [hnp, hns, List.isEmpty_iff.mpr hni_fd] at h1
            simp only [Bool.false_eq_true, ↓reduceIte] at h1
            have h2 : fd.isPureShrCallee = Bool.true := by
              cases hpc : fd.isPureShrCallee
              · simp only [hpc, Bool.not_false] at h1; exact Bool.noConfusion h1
              · rfl
            exact ((Bool.and_eq_true _ _).mp (FunDecl.isPureShrCallee_eq fd ▸ h2)).2
          have hAs_filt_len : (As_ok.filter (!·.isStatic)).length = fd.regions.length := by
            obtain ⟨absIds, A_in, A_out, noPureShr, staticId, hlen_a, _, _, _, _, _, _, _, _, _, _, _, hnoSt, _, _, rfl⟩ :=
              InstSig.abs_spec hinst_ok hne_ni
            rw [List.filter_append, filter_not_isStatic_zip_map _ hnoSt (fun _ _ => rfl),
              mkStaticOutAbs_filter_not_isStatic, List.append_nil]; simp [List.length_map, hlen_a]
          have hnd_As_filt : ((As_ok.filter (!·.isStatic)).map RegionAbs.absId).Nodup :=
            ((List.filter_sublist).map RegionAbs.absId).nodup hnd_As_ok
          have Hflat_post : FlatCallPostHook GF Eff UniversalNestedCtxWF :=
            call_flat_in_nested_post_assign_hook UniversalNestedCtxWF
          have hCtx_flat : ∀ (ctx0 : NestedResCtx GF) c0 e0,
              UniversalNestedCtxWF ctx0 →
              UniversalNestedCtxWF { ctx0 with consumers := c0, edgeChildTys := e0 } :=
            fun _ _ _ hc => ⟨hc.loanChildSlot_isChildOut, hc.hresLoan_indep, hc.hresLoan_dup, hc.hresBor_dup⟩
          have happly_flat := fun (ρ_backs : SemEnv Eff)
              (hbl : backHVs.length = if fd.hasNonStaticMutSignature then fd.regions.length else 0)
              (hvp : ∀ x, ρ_backs.getVar (.prog x) = ρ_anon.getVar (.prog x))
              (hvs : ∀ σ, ρ_backs.getVar (.sym σ) = ρ_anon.getVar (.sym σ))
              (hvu : ∀ u', ρ_backs.getVar (.anon u') = ρ_anon.getVar (.anon u'))
              (hbo : ∀ A ∈ Ω_n.abs, ρ_backs.getBack A.absId = ρ_anon.getBack A.absId)
              (hbn : ∀ (k_i : Nat) (A : RegionAbs) b, (As_ok.filter (!·.isStatic))[k_i]? = some A →
                (if fd.hasNonStaticMutSignature then backHVs else fd.regions.map (fun _ => unitBackITreeNested))[k_i]? = some b →
                ρ_backs.getBack A.absId = some b)
              (hbs : ∀ A ∈ As_ok, A.isStatic = Bool.true → (ρ_backs.getBack A.absId).isSome = Bool.true) =>
            @Hflat_post γt st E env bMap qTargets L_ext S_ext S_sym_ext L S S_sym uMap ctx
              fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut f_pool'' ls_pool (argVals.flatMap valAllSymBs)
              Ω₀ Ω_n Ω_abs Ω' ρ_anon ρ_backs fd args argVals arg_llbcs As_ok v_out v_p dest h u
              v_ret_llbc vs_ret hv_ret dv_p backHVs shrRets inShrs symShrs allShrs R k_ok Φ_fail Ψ
              hCtx_flat hctx₀ henv hstep_n hL_ext_dom hpin₀ hwf₀.wf hwf₀.uniqueLoanShr hwf₀.loanShrClean
              hwf₀.envBorrowsHaveLoan hwf₀.sharedLoansBorrowsHaveLoan hwf₀.projWF hwf₀.waitsOnWF hwf₀.pendingProjWF
              hwf₀.pendingProjSlotWF hwf₀.absNoNestedRef hwf₀.staticRegionsWF
              habs_n hndR hret_regs hne_ni hws2 hnn_p hnn_ret hpure_flat hargs hinst_ok habs
              hres hlook hoverwrite hupd hfresh hsize_p hsize_v
              ⟨hvret_llbc, hvret_nool, hvret_sz, hvs_len⟩ htm_ret hshr_ret hbl hvp hvs hvu hbo hbn hbs
              hρ_anon_peek hsymWT_anon hlen_llbcs hperm_filt hin_inShrs hsym_ok (fun _ h => h) hin_projs_spine
              h_inShr_dom_fin h_proj_len h_bor_fa
              (fun r hr ps_dir ps_nest projs_in pipe_in hpj hvs hlen =>
                h_ext_pm_out.1 hne_ni r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj hvs hlen)
              (fun r _ ps_dir ps_nest projs_in pipe_in hpj =>
                h_ext_ps_out r ps_dir ps_nest projs_in pipe_in fd.params rfl hpj)
          by_cases hms : fd.hasNonStaticMutSignature = Bool.true
          · simp only [hms, ↓reduceIte] at hback_len
            obtain ⟨ρ_backs, hbind⟩ := bindCallBacks_exists_of_length_eq (As_ok.filter (!·.isStatic)) backHVs
              (bindStaticCallBacks As_ok ρ_anon) (hAs_filt_len.trans hback_len.symm)
            have hbindFor : bindCallBacksFor fd As_ok backHVs ρ_anon = some ρ_backs := by
              rw [bindCallBacksFor_of_empty fd As_ok backHVs ρ_anon hni_fd]; exact hbind
            irevert HΨ; simp only [hms, hbindFor, ↓reduceIte]; iintro HΨ
            have hflat_inst := happly_flat ρ_backs (by simpa [hms] using hback_len)
              (fun x => getVar_bindCallBacksFor hbindFor (.prog x))
              (fun σ => getVar_bindCallBacksFor hbindFor (.sym σ))
              (fun u' => getVar_bindCallBacksFor hbindFor (.anon u'))
              (fun A hA => getBack_bindCallBacksFor_of_not_mem hbindFor fun hm =>
                let ⟨B, hB, hBid⟩ := List.mem_map.mp hm; InstSig.freshAbs hinst_ok B hB ⟨A, hA, hBid.symm⟩)
              (by simpa [hms] using fun (k_i : Nat) (A : RegionAbs) b hA hb =>
                getBack_bindCallBacks_of_nodup hbind hnd_As_filt hA hb)
              (fun A hA hs => getBack_bindCallBacksFor_static_isSome hbindFor hnd_As_ok hA hs)
            dsimp only at hflat_inst; simp only [hms, ↓reduceIte] at hflat_inst
            iapply hflat_inst $$ Hinterm_fin Hown_ret Hshr_rets Hconc HΨ
          · have hms_f : fd.hasNonStaticMutSignature = Bool.false := Bool.eq_false_iff.mpr hms
            simp only [hms_f, Bool.false_eq_true, ↓reduceIte] at hback_len
            let ρ_backs := bindDefaultCallBacks As_ok ρ_anon
            irevert HΨ; simp only [hms_f, Bool.false_eq_true, ↓reduceIte]; iintro HΨ
            have hbm_nil := flatCall_borrowMutTys_eq_nil_of_hasNonStaticMut_false hinst_ok hne_ni hms_f
            have hρ_backs_new : ∀ (k_i : Nat) (A : RegionAbs) b,
                (As_ok.filter (!·.isStatic))[k_i]? = some A →
                (fd.regions.map (fun _ => unitBackITreeNested))[k_i]? = some b →
                ρ_backs.getBack A.absId = some b := fun k_i A b hA_f hb => by
              have hA_mem : A ∈ As_ok := (List.mem_filter.mp (List.mem_of_getElem? hA_f)).1
              obtain ⟨j, hj, hAj⟩ := List.mem_iff_getElem.mp hA_mem
              have hgb := getBack_bindDefaultCallBacks_of_nodup As_ok ρ_anon hnd_As_ok (List.getElem?_eq_some_iff.mpr ⟨hj, hAj⟩)
              have hb_eq : b = unitBackITreeNested := by
                simp only [List.getElem?_map] at hb
                cases hreg : fd.regions[k_i]? with
                | none => rw [hreg] at hb; cases hb | some _ => rw [hreg] at hb; cases hb; rfl
              dsimp only [ρ_backs]; rw [hb_eq, hgb, hbm_nil A hA_mem]; rfl
            have hflat_inst := happly_flat ρ_backs (by simp [hms_f, hback_len])
              (fun x => getVar_bindDefaultCallBacks As_ok ρ_anon (.prog x))
              (fun σ => getVar_bindDefaultCallBacks As_ok ρ_anon (.sym σ))
              (fun u' => getVar_bindDefaultCallBacks As_ok ρ_anon (.anon u'))
              (fun A hA => getBack_bindDefaultCallBacks_of_not_mem As_ok ρ_anon fun hm =>
                let ⟨B, hB, hBid⟩ := List.mem_map.mp hm; InstSig.freshAbs hinst_ok B hB ⟨A, hA, hBid.symm⟩)
              (by simpa [hms_f] using hρ_backs_new)
              (fun A hA _ => getBack_bindDefaultCallBacks_isSome As_ok ρ_anon hnd_As_ok hA)
            dsimp only at hflat_inst; simp only [hms_f, Bool.false_eq_true, ↓reduceIte] at hflat_inst
            iapply hflat_inst $$ Hinterm_fin Hown_ret Hshr_rets Hconc HΨ
        · have hne_ni' : nestedInnerRegionsOf fd.regions paramTys fd.retTy ≠ [] := hne_ni
          have his_empty : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty = Bool.false := by
            change (nestedInnerRegionsOf fd.regions paramTys fd.retTy).isEmpty = Bool.false
            cases hni : nestedInnerRegionsOf fd.regions paramTys fd.retTy with
            | nil => exact absurd hni hne_ni' | cons _ _ => rfl
          have hmut : fd.hasNonStaticMutSignature = Bool.true :=
            hasNonStaticMutSignature_true_of_nestedInner_ne_nil_call rfl rfl hpShape_fd hrShape_fd hne_ni'
          have hisN2 : fd.isStage1bNested2Sig = Bool.true :=
            isStage1bNested2Sig_of_ws2_outlives_empty fd his_empty hws2 hout_fd
          have hfl_f : fd.isStage1aFlatSig = Bool.false :=
            FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig hisN2
          irevert Hpost; dsimp only [funSpecPostNested, idx]; rw [hfl_f, hisN2]
          simp only [Bool.false_eq_true, ↓reduceIte, hmut]; iintro Hpost
          icases Hpost with ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets, %resBor, %resLoan, %remAbs, %outerChildEdge,
            %remAbsShr, %outerChildEdgeShr,
            ⟨%hvs_len, %hvret_llbc, %hvret_nool, %hvret_sz, %htm_ret, %hback_len, %hshr_ret,
              %hresLoan_indep, %hresBor_dup, %hresLoan_dup⟩,
            Hown_ret, Hshr_rets, HΨ, Hconc⟩
          imod HΨ; imodintro; irevert HΨ; dsimp only [runCallOkBranch]; iintro HΨ
          obtain ⟨absIds, pipeIds, A_in, A_out, _, _, P_in, P_out, pipeChildTys, outerEdgeTys, noPureShr,
              _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnoSt, _, _, hAs_eq⟩ :=
            InstSig.abs_nested_spec hinst_ok hne_ni'
          have hni_fd : fd.nestedInnerRegions = nestedInnerRegionsOf fd.regions paramTys fd.retTy := funDecl_nestedInnerRegions_eq fd
          have hlen_backs_filt : backHVs.length = fd.regions.length + (fd.regions.filter (fun r => fd.nestedInnerRegions.contains r)).length := by
            rw [hback_len, hni_fd]; congr 2; dsimp only [nestedInnerRegionsOf, paramTys]
            exact List.filter_congr fun r hr => by simp [hr]
          have hAs_filt_eq : As_ok.filter (!·.isStatic) =
              buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds
                (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
                (fun _ => []) (fun r => P_in r ++ P_out r)
                (fun r => (A_in r).1 ++ (A_out r).1) (fun r => (A_in r).2 ++ (A_out r).2)
                pipeChildTys outerEdgeTys noPureShr := by
            rw [hAs_eq, List.filter_append, buildNestedAbsList_filter_not_isStatic hnoSt,
              mkStaticOutAbs_filter_not_isStatic, List.append_nil, hni_fd]
          obtain ⟨ρ_backs, hbind⟩ := bindCallBacksNestedAux_exists_of_buildNestedAbsList
            (As_ok.filter (!·.isStatic)) hAs_filt_eq backHVs (bindStaticCallBacks As_ok ρ_anon) hlen_backs_filt
          have his_empty_fd : fd.nestedInnerRegions.isEmpty = Bool.false := hni_fd ▸ his_empty
          have hbindFor : bindCallBacksFor fd As_ok backHVs ρ_anon = some ρ_backs := by
            dsimp only [bindCallBacksFor]; rw [his_empty_fd]; exact hbind
          irevert HΨ; rw [hbindFor]; simp only [hmut, ↓reduceIte]; iintro HΨ
          have hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true := by
            have hws' := hws2; dsimp only [wellShapedNested2Sig] at hws'; rw [his_empty] at hws'
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hws'; exact hws'.2
          have hpure_nested : ∀ A ∈ As_ok, A.isStatic = Bool.false → ITree.Iris.pureShrM GF Eff = Bool.true →
              A.noPureShr = Bool.false → (!fd.emitBack && !fd.hasNonStaticMutSignature) = Bool.true :=
            fun A hA hns _ hnp => by
              have h1 := hnoPure_ok A hA; rw [hnp, hns, his_empty_fd] at h1
              simp only [Bool.false_eq_true, ↓reduceIte, hmut, Bool.true_or] at h1
          irevert Hconc; rw [show (!fd.emitBack && !true) = (!fd.emitBack && !fd.hasNonStaticMutSignature) by rw [hmut]]; iintro Hconc
          have Hnested_post : NestedCallPostHook (hlc := hlc) GF Eff UniversalNestedCtxWF :=
            call_nested_post_assign_hook UniversalNestedCtxWF
          iapply (@Hnested_post γt st E env bMap qTargets L_ext S_ext S_sym_ext L S S_sym uMap ctx
            fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut f_pool'' ls_pool (argVals.flatMap valAllSymBs)
            Ω₀ Ω_n Ω_abs Ω' ρ_anon ρ_backs dest h u fd args argVals As_ok v_out v_p arg_llbcs
            v_ret_llbc vs_ret hv_ret dv_p backHVs shrRets inShrs symShrs allShrs
            resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr R k_ok Φ_fail Ψ
            (fun _ _ _ _ _ _ _ _ hc hbor hloan hloan_dup hmono =>
              { loanChildSlot_isChildOut := fun ℓ k hk => (hmono ℓ k hk).elim id (hc.loanChildSlot_isChildOut ℓ k)
                hresLoan_indep := fun ℓ v shr hv₁ hv₂ =>
                  (hloan ℓ).elim (fun h => h v shr hv₁ hv₂) (fun heq => by dsimp only; rw [heq]; exact hc.hresLoan_indep ℓ v shr hv₁ hv₂)
                hresLoan_dup := fun ℓ v shr hv =>
                  (hloan_dup ℓ).elim (fun h => h v shr hv) (fun heq => by dsimp only; rw [heq]; exact hc.hresLoan_dup ℓ v shr hv)
                hresBor_dup := fun ℓ v shr =>
                  (hbor ℓ).elim (fun h => h v shr) (fun heq => by dsimp only; rw [heq]; exact hc.hresBor_dup ℓ v shr) })
            hctx₀ henv hstep_n hL_ext_dom hpin₀ hwf₀.wf hwf₀.uniqueLoanShr hwf₀.loanShrClean
            hwf₀.envBorrowsHaveLoan hwf₀.sharedLoansBorrowsHaveLoan hwf₀.projWF hwf₀.waitsOnWF hwf₀.pendingProjWF
            hwf₀.pendingProjSlotWF hwf₀.absNoNestedRef hwf₀.staticRegionsWF
            (fun τ hτ => List.all_eq_true.mp (hnested_noRef hne_ni') τ hτ)
            habs_n hndR hret_regs hne_ni' hws2 hret_child hpure_nested hargs hinst_ok hchild_ok habs hres hlook hoverwrite hupd hfresh
            hsize_p hsize_v ⟨hvret_llbc, hvret_nool, hvret_sz, hvs_len⟩ htm_ret hshr_ret hresLoan_indep hresBor_dup hresLoan_dup hback_len
            (fun x => getVar_bindCallBacksFor hbindFor (.prog x))
            (fun σ => getVar_bindCallBacksFor hbindFor (.sym σ))
            (fun u' => getVar_bindCallBacksFor hbindFor (.anon u'))
            (fun A hA => getBack_bindCallBacksFor_of_not_mem hbindFor fun hm =>
              let ⟨B, hB, hBid⟩ := List.mem_map.mp hm; InstSig.freshAbs hinst_ok B hB ⟨A, hA, hBid.symm⟩)
            hbind hρ_anon_peek hsymWT_anon
            hlen_llbcs hperm_filt hin_inShrs hsym_ok (fun _ h => h) hin_projs_spine h_inShr_dom_fin
            (fun r hr ps_dir ps_nest projs_in pipe_in hpj =>
              let hq := h_region_all r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj
              let hni := hq.2.2.2.2.2.2 hne_ni'
              ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hni.1, hq.2.2.2.2.1, hni.2⟩)
            (fun r hr ps_dir ps_nest projs_in pipe_in hpj ctx_cur hvs hlen =>
              h_ext_pm_nest hne_ni' r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj ctx_cur hvs hlen)
            (fun r hr ps_dir ps_nest projs_in pipe_in hpj hvs hlen =>
              h_ext_pm_out.2 hne_ni' r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj hvs hlen)
            (fun r _ ps_dir ps_nest projs_in pipe_in hpj =>
              h_ext_ps_out r ps_dir ps_nest projs_in pipe_in fd.params rfl hpj)) $$
            Hinterm_fin Hown_ret Hshr_rets Hconc HΨ
      | eff e =>
        cases e with
        | abort =>
          irevert Hpost; dsimp only [funSpecPostNested, idx]; iintro Hpost; imod Hpost; imodintro
          iright; iright; isplitl []; (ipureintro; rfl)
          unfold BranchPostNested; ileft; isplitl []; (ipureintro; rfl); iexact Hpost
        | panic =>
          have ⟨hΩ_p, hu_p, hclean_p, hebor_p, hsbor_p, hproj_p, hwaits_p, hpend_p, hslot_p,
              habs_nr_p, hstatic_p, hpin_p⟩ :=
            callSymbolicNestedPanic_wf_and_pin hwf₀ hpin₀ hargs hinst_ok hinst_panic hndR
              (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hparam_regs p hp)
              hret_regs (fun hne τ hτ => List.all_eq_true.mp (hnested_noRef hne) τ hτ)
              habs hres hlook hupd hfresh
          have hwaits_n := EvalArgs.preserves_waitsOnWF_nl hargs hwf₀.waitsOnWF
          have hAs_p_nd : (As_panic.map RegionAbs.absId).Nodup := InstSigPanic.abs_nodup hinst_panic
          have hAs_p_fresh : ∀ A ∈ As_panic, A.absId ∉ Ω_n.abs.map RegionAbs.absId := fun A hA hm => by
            obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
            exact InstSigPanic.freshAbs hinst_panic A hA ⟨B, hB, hBid⟩
          have hΩ_not_in_As : ∀ A ∈ Ω_n.abs, A.absId ∉ As_panic.map RegionAbs.absId := fun A hA hm => by
            obtain ⟨C, hC, hCid⟩ := List.mem_map.mp hm
            exact hAs_p_fresh C hC (hCid ▸ List.mem_map_of_mem hA)
          have heds : (edgesExtraOuts (GF := GF) [] = fun _ => []) ∧ (edgesExtraIns (GF := GF) [] = fun _ => []) ∧
              (edgesExtraShrOuts (GF := GF) [] = fun _ => []) ∧ (edgesExtraShrIns (GF := GF) [] = fun _ => []) :=
            ⟨funext edgesExtraOuts_nil, funext edgesExtraIns_nil, funext edgesExtraShrOuts_nil, funext edgesExtraShrIns_nil⟩
          let panicBranchGoal : IProp GF := iprop(
            (∃ v, ⌜PL.Iris.RtVal.eff .panic = .val v⌝ ∗
              LLBC.Iris.LWP γt (.store (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace dest)) (.val (.val v))) st E
                (fun w' => iprop(⌜w' ≠ .eff .panic⌝ ∗
                  |={E}=> BranchPostNested UniversalNestedCtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
                    ((Outcome.unit, Ω'.set (.unnamed u) v_p) :: S_unw) (k_ok :: K_unw) Φ_fail Ψ w'))) ∨
            (⌜(PL.Iris.RtVal.eff .panic : PL.Iris.RtVal) = .eff .panic⌝ ∗
              LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (ofSymbolicStmt onUnwind)) st E
                (BranchPostNested UniversalNestedCtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
                  ((Outcome.unit, Ω'.set (.unnamed u) v_p) :: S_unw) (k_ok :: K_unw) Φ_fail Ψ)) ∨
            (⌜(PL.Iris.RtVal.eff .panic : PL.Iris.RtVal) = .eff .abort⌝ ∗
              BranchPostNested UniversalNestedCtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
                ((Outcome.unit, Ω'.set (.unnamed u) v_p) :: S_unw) (k_ok :: K_unw) Φ_fail Ψ (.eff .abort)))
          have hfinish : ∀ (ctx' : NestedResCtx GF) (fracsReq' fracsOut' : AbsId → FracMap) (ρ_p : SemEnv Eff),
              UniversalNestedCtxWF ctx' → (∀ vk, ρ_p.getVar vk = ρ₀.getVar vk) →
              (∀ A ∈ Ω_n.abs, ρ_p.getBack A.absId = ρ₀.getBack A.absId) →
              (∀ A ∈ As_panic, ∀ w ∈ A.vals, valAllSymBs w = [] ∧ (∀ ℓ, w.findSharedLoan? ℓ = none) ∧
                (∀ ℓ, w.containsLoanShr ℓ = Bool.false) ∧ (∀ ℓ, w.containsLoanMut ℓ = Bool.false) ∧
                (∀ σ τ, valContainsSymWithTy w σ τ = Bool.false)) →
              (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → (Ω_n.pushAbsList As_panic).containsLoan ℓ) →
              (∀ A ∈ Ω_n.abs,
                (∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
                (∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
                (∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true → ctx'.resLoan ℓ = ctx.resLoan ℓ) ∧
                (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs → ctx'.resLoan ℓ = ctx.resLoan ℓ ∧ ctx'.loanChildSlot? ℓ = ctx.loanChildSlot? ℓ) ∧
                ctx'.consumers A.absId = ctx.consumers A.absId ∧ (∀ cid, ctx'.edgeChildTys A.absId cid = ctx.edgeChildTys A.absId cid) ∧
                (∀ pid ∈ A.waitsOn, ctx'.edgeChildTys pid A.absId = ctx.edgeChildTys pid A.absId) ∧
                (∀ cid ∈ ctx.consumers A.absId, ∀ v, ctx'.remAbs A.absId cid v = ctx.remAbs A.absId cid v) ∧
                (∀ pid ∈ A.waitsOn, ∀ v, ctx'.remAbs pid A.absId v = ctx.remAbs pid A.absId v) ∧
                (∀ cid ∈ ctx.consumers A.absId, ctx'.remAbsShr A.absId cid = ctx.remAbsShr A.absId cid) ∧
                (∀ pid ∈ A.waitsOn, ctx'.remAbsShr pid A.absId = ctx.remAbsShr pid A.absId)) →
              (∀ B ∈ As_panic, (ctx'.consumers B.absId).Nodup ∧
                (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As_panic, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
                (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧ ctx'.consumers B.absId = B.consumers) →
              (∀ A ∈ Ω_n.abs, ∀ C ∈ As_panic, C.waitsOn.contains A.absId = Bool.false) →
              (∀ A ∈ As_panic, ∀ p ∈ A.projs, p.isPending = Bool.false →
                ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) →
              (∀ B ∈ Ω_n.abs, fracsReq' B.absId = fracsAbsReq B.absId) → (∀ B ∈ Ω_n.abs, fracsOut' B.absId = fracsAbsOut B.absId) →
              (∀ A ∈ As_panic, fracsReq' A.absId = FracMap.empty) → foldAbsFrac As_panic fracsOut' = shrFoldNested inShrs →
              □ ProgFnSpecsNested γt st E prog fnEnv ∗
              OwnAbsListNested γt E L S S_sym ρ_p ctx' fracsReq' fracsOut' As_panic
                (edgesExtraOuts []) (edgesExtraIns []) (edgesExtraShrOuts []) (edgesExtraShrIns []) ∗
              LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_unw ρ_p) Ψ ∗
              OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
                f_pool'' (shrFoldNested inShrs) qTargets ls_pool (argVals.flatMap valAllSymBs) L_ext S_ext Ω_n ρ_anon ⊢
              |={E}=> panicBranchGoal := by
            intro ctx' fracsReq' fracsOut' ρ_p hCtxWF' hρ_p_var hρ_p_back hAs_clean hL_ext_dom_p
              hctx_old hdag_As hAs_no_wait_old hAs_projs_some hreq_old hout_old hreq_empty hfold_As
            have hsym_eq : ∀ σ, ¬Ω_n.FreshSym σ → ρ_p.getVar (.sym σ) = ρ_anon.getVar (.sym σ) :=
              fun σ _ => (hρ_p_var (.sym σ)).trans (hρ_anon_sym σ).symm
            have hid_eq : ∀ id v, Ω_n.get? id = some v → v.isBot = Bool.false →
                ρ_p.getVar (identKey id) = ρ_anon.getVar (identKey id) := fun id v hget _ => by
              cases id with
              | var x => exact (hρ_p_var (.prog x)).trans (hρ_anon_prog x).symm
              | unnamed u' =>
                have hne_u : u' ≠ u := fun heq => by subst heq; rw [hu_fresh_n] at hget; cases hget
                exact (hρ_p_var (.anon u')).trans (hρ_anon_anon u' hne_u).symm
            have hback_eq : ∀ A ∈ Ω_n.abs, ρ_p.getBack A.absId = ρ_anon.getBack A.absId :=
              fun A hA => (hρ_p_back A hA).trans (hρ_anon_back A.absId).symm
            have habs_p_wf : ∀ σ τ,
                (∃ A ∈ (Ω_n.pushAbsList As_panic).abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
                ∃ hv, ρ_p.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := by
              rintro σ τ ⟨A, hA, w, hw, hc⟩
              rcases List.mem_append.mp hA with hA_old | hA_new
              · obtain ⟨hv, hgv, hdt⟩ := hwf₀.symWT σ τ (.inr ⟨A, habs_n ▸ hA_old, w, hw, hc⟩)
                exact ⟨hv, (hρ_p_var (.sym σ)).trans hgv, hdt⟩
              · rw [(hAs_clean A hA_new w hw).2.2.2.2 σ τ] at hc; cases hc
            have hval_split_perm : (valAllSymBs ((Val.lit .unit).expandShrLoans As_panic)).Perm
                (valAllSymBs (.lit .unit) ++ As_panic.flatMap (fun A => A.vals.flatMap valAllSymBs)) := by
              have hnil : As_panic.flatMap (fun A => A.vals.flatMap valAllSymBs) = [] :=
                List.flatMap_eq_nil_iff.mpr fun A hA => List.flatMap_eq_nil_iff.mpr fun w hw => (hAs_clean A hA w hw).1
              rw [hnil]; exact List.Perm.refl []
            have hAs_ls_iff : ∀ ℓ, (∃ A ∈ As_panic, A.containsLoanShr ℓ = Bool.true) ↔
                ℓ ∈ ([] : List RetShrLeafDag).map RetShrLeafDag.ℓ_out :=
              fun ℓ => ⟨(fun ⟨A, hA, hc⟩ => by
                obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
                rw [(hAs_clean A hA w hw).2.2.1 ℓ] at hwc; cases hwc), (fun h => nomatch h)⟩
            have hL_ext_not_As : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ∀ A ∈ As_panic, A.containsLoanMut ℓ = Bool.false :=
              fun ℓ _ _ A hA => List.any_eq_false.mpr fun w hw => by simp [(hAs_clean A hA w hw).2.2.2.1 ℓ]
            have hfsl_not : ∀ ℓ, ℓ ∉ ([] : List RetShrLeafDag).map RetShrLeafDag.ℓ_out →
                (Ω_n.pushAbsList As_panic).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ := fun ℓ _ => by
              have hfind_nil : ∀ (As_l : List RegionAbs),
                  (∀ B ∈ As_l, ∀ w ∈ B.vals, w.findSharedLoan? ℓ = none) →
                  As_l.findSome? (fun B => B.vals.findSome? (Val.findSharedLoan? ℓ)) = none := by
                intro As_l hB; induction As_l with
                | nil => rfl
                | cons B As_l ih =>
                  have hv_nil : B.vals.findSome? (Val.findSharedLoan? ℓ) = none :=
                    List.findSome?_eq_none_iff.mpr fun w hw => hB B (.head _) w hw
                  simp [hv_nil, ih fun C hC => hB C (.tail _ hC)]
              have hAs_fsl := hfind_nil As_panic fun B hB w hw => (hAs_clean B hB w hw).2.1 ℓ
              dsimp only [State.findSharedLoanVal?, State.pushAbsList]
              cases Ω_n.env.toList.findSome? (fun p => p.2.findSharedLoan? ℓ) with
              | some _ => rfl | none => simp [List.findSome?_append, hAs_fsl]
            have hreq_new : ∀ A ∈ As_panic, ∀ ℓ, optQpLe (fracsReq' A.absId ℓ)
                (shrFoldNested (([] : List RetShrLeafDag).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ) :=
              fun A hA _ => by rw [hreq_empty A hA]; exact optQpLe_none _
            iintro ⟨#Hfn_sp, Habs_p, Hwp_unw, Hint_fin⟩
            ihave Hpushed := OwnIntermNested.pushAbsList_dag (GF := GF) (Eff := Eff)
              (L := L) (L' := L) (S := S) (S' := S) (S_sym := S_sym) (S_sym' := S_sym)
              (ctx := ctx) (ctx' := ctx') (ρ_n := ρ_anon) (ρ_abs := ρ_p)
              (As := As_panic) (v_out := .lit .unit)
              (shrs := []) (syms := []) (symBs := []) (newEdges := [])
              hsym_eq hid_eq hback_eq (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
              hctx_old hdag_As hwaits_n hAs_no_wait_old
              (fun _ h => nomatch h) (fun _ h => nomatch h)
              hAs_p_nd hAs_p_fresh List.nodup_nil (fun _ h => nomatch h)
              (List.Perm.refl []) hval_split_perm hAs_projs_some
              hreq_old hout_old hreq_new hfold_As
              (fun _ h => nomatch h) (fun x hx => (hin_inShrs x hx).2.1)
              hAs_ls_iff hL_ext_not_As (fun _ h => nomatch h) hfsl_not
              (fun _ h => nomatch h) (fun _ h => nomatch h) List.nodup_nil
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ h => nomatch h)
              $$ Hint_fin Habs_p [] []
            · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
            · dsimp only [List.flatMap, List.flatten, List.map, rawShrTokBag]; ipureintro; trivial
            icases Hpushed with ⟨_, Hint_p⟩
            irevert Hint_p; dsimp only [List.filter, List.map, shrFoldNested, List.foldr, valAllSymBs]; iintro Hint_p
            ihave Hst_p := OwnIntermNested.to_state hL_ext_dom_p $$ Hint_p
            ihave Hfr_p : OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' (Ω_n.pushAbsList As_panic) ρ_p S_sym_ext $$ [Hst_p]
            · unfold OwnStateNestedBaseFrameAt
              iexists L, S, S_sym, uMap, fracsEnv', loanFracsEnv, fracsReq', fracsOut', (FracMap.empty.add f_pool''), (dedupLoansN (ls_pool ++ []))
              isplitl []; (ipureintro; exact hpin_p); iexact Hst_p
            icases (NestedReorgBaseWF.of_frame_and_abs_nl hΩ_p hu_p hclean_p hebor_p hsbor_p
              habs_p_wf hproj_p hwaits_p hpend_p hslot_p habs_nr_p hstatic_p) $$ Hfr_p with ⟨%hwf_p, Hfr_p⟩
            imodintro; iright; ileft; isplitl []; (ipureintro; rfl)
            iapply (LLBC.Iris.lwp_mono (fun _ => branchPostNested_mono_cons))
            dsimp only [StmtGoalNested] at Hgoal_unw
            iapply Hgoal_unw $$ [] %ρ_p %ctx' %Φ_fail %Ψ %(⟨hwf_p, hCtxWF'⟩) Hfr_p Hwp_unw
            imodintro; dsimp only [ProgFnSpecsNested, LLBC.Iris.LAllFnSpecs]; iexact Hfn_sp
          have hor_loan : ∀ (ℓ : Loan), Ω₀.containsLoan ℓ →
              Ω_n.containsLoan ℓ ∨ ∃ v ∈ argVals, v.containsLoan ℓ = Bool.true := fun ℓ hc₀ => by
            have hgo : ∀ {Ω_a Ω_b : State} {ops : List Operand} {vs : List Val},
                EvalArgs .llbcSharp Ω_a ops vs Ω_b → Ω_a.containsLoan ℓ →
                  Ω_b.containsLoan ℓ ∨ ∃ v ∈ vs, v.containsLoan ℓ = Bool.true := by
              intro _ _ _ _ ha hc; induction ha with
              | nil _ => exact .inl hc
              | cons hop _ ih =>
                exact (evalOp_containsLoan_sub_dag hop hc).elim
                  (fun h₁ => (ih h₁).imp id fun ⟨v', hm', hc'⟩ => ⟨v', .tail _ hm', hc'⟩)
                  (fun hv => .inr ⟨_, .head _, hv⟩)
            exact hgo hargs hc₀
          by_cases hne_ni : nestedInnerRegionsOf fd.regions paramTys fd.retTy = []
          · obtain ⟨absIds, A_in, noPureShr, hlen_abs, hnd_abs, hfresh_ids, htyped_f, hin_f,
                _, _, hnoSt, _, _, hAs_p_eq⟩ := InstSigPanic.abs_spec hinst_panic hne_ni
            have ⟨hnn_p, hnn_ret⟩ := hflat_wf hne_ni
            have hfl_t : fd.isStage1aFlatSig = Bool.true :=
              isStage1aFlatSig_of_hasNestedMut_false_outlives_empty fd
                (fun τ hτ => by simpa [Bool.not_eq_true'] using List.all_eq_true.mp hnn_p τ hτ) hnn_ret hout_fd
            have hni_fd : fd.nestedInnerRegions = [] := (funDecl_nestedInnerRegions_eq fd).trans hne_ni
            irevert Hpost; dsimp only [funSpecPostNested, idx]; rw [ite_eq_left hfl_t]; iintro Hpost
            icases Hpost with ⟨%panicBacks, %hback_len, HΨ_it, Hbacks_list⟩
            imod HΨ_it
            let ctx' : NestedResCtx GF := ctx.withEdges
              (fun aid => if aid ∈ absIds then [] else ctx.consumers aid)
              (fun pid cid => if pid ∈ absIds then [] else ctx.edgeChildTys pid cid)
              ctx.remAbs ctx.remAbsShr
            let fracsReq' : AbsId → FracMap :=
              overrideAbsFracN fracsAbsReq (absIds.map fun aid => (aid, FracMap.empty))
            let fracsOut' : AbsId → FracMap :=
              overrideAbsFracN fracsAbsOut ((absIds.zip fd.regions).map fun (aid, r) =>
                (aid, shrFoldNested (inShrs.filter fun x => x.1 == r)))
            have hCtxWF' : UniversalNestedCtxWF ctx' := UniversalNestedCtxWF.with_edges hctx₀ _ _ _ _
            have hAs_len : As_panic.length = fd.regions.length := by
              rw [hAs_p_eq, List.length_map, List.length_zip, hlen_abs, Nat.min_self]
            have hAs_clean : ∀ A ∈ As_panic, ∀ w ∈ A.vals,
                valAllSymBs w = [] ∧ (∀ ℓ, w.findSharedLoan? ℓ = none) ∧
                (∀ ℓ, w.containsLoanShr ℓ = Bool.false) ∧ (∀ ℓ, w.containsLoanMut ℓ = Bool.false) ∧
                (∀ σ τ, valContainsSymWithTy w σ τ = Bool.false) := by
              intro A hA w hw; rw [hAs_p_eq] at hA
              obtain ⟨⟨aid, r⟩, hmem_z, rfl⟩ := List.mem_map.mp hA
              have hr := (List.of_mem_zip hmem_z).2
              have hin_rn := ProjInputs.to_nested (hin_f r hr)
              have hc := (projInputsNested_vals_clean hin_rn).1 w (List.mem_append_left _ hw)
              have hns : ∀ σ τ, valContainsSymWithTy w σ τ = Bool.false := fun σ τ =>
                projInputsNested_no_symWithTy_np σ τ hin_rn w (List.mem_append_left _ hw)
              exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hns⟩
            have hL_ext_dom_p : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → (Ω_n.pushAbsList As_panic).containsLoan ℓ := by
              intro ℓ ℓ_pl hLe
              have hpush_sub : Ω_n.containsLoan ℓ → (Ω_n.pushAbsList As_panic).containsLoan ℓ := fun h =>
                h.elim (fun he => .inl he) (fun ⟨A, hA, hAc⟩ => .inr ⟨A, List.mem_append_left _ hA, hAc⟩)
              rcases hor_loan ℓ (hL_ext_dom ℓ ℓ_pl hLe) with hΩc | ⟨v, hv, hvc⟩
              · exact hpush_sub hΩc
              · rcases wellTypedArgsNested_projInputs_containsLoan_nl (WellTypedArgs.to_nested htyped_f) hv hvc with hΩc | ⟨r, hr, hfn_r⟩
                · exact hpush_sub hΩc
                · obtain ⟨w, hw, hwc⟩ := hfn_r _ _ _ _ (ProjInputs.to_nested (hin_f r hr))
                  rw [List.append_nil] at hw
                  obtain ⟨u_v, hu_v, hfl_w⟩ := List.mem_flatMap.mp hw
                  obtain ⟨k_i, hk_i, hrk⟩ := List.mem_iff_getElem.mp hr
                  have haidk : k_i < absIds.length := hlen_abs.symm ▸ hk_i
                  let A_r : RegionAbs := { absId := absIds[k_i]'haidk, regions := [r], vals := (A_in r).1, projs := (A_in r).2, noPureShr := noPureShr }
                  have hA_r_mem : A_r ∈ As_panic := by
                    rw [hAs_p_eq]; apply List.mem_map.mpr
                    refine ⟨(absIds[k_i]'haidk, fd.regions[k_i]'hk_i), ?_, by simp [A_r, hrk]⟩
                    have hmem_idx := List.getElem_mem (l := absIds.zip fd.regions) (n := k_i) (by simp [List.length_zip, hlen_abs]; exact hk_i)
                    simpa [List.getElem_zip] using hmem_idx
                  refine .inr ⟨A_r, List.mem_append_right _ hA_r_mem, ?_⟩
                  simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
                  exact .inl ⟨u_v, hu_v, val_containsLoan_of_mem_flattenProjInput_np hfl_w hwc⟩
            have hctx_old : ∀ A ∈ Ω_n.abs,
                (∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
                (∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
                (∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true → ctx'.resLoan ℓ = ctx.resLoan ℓ) ∧
                (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs →
                  ctx'.resLoan ℓ = ctx.resLoan ℓ ∧ ctx'.loanChildSlot? ℓ = ctx.loanChildSlot? ℓ) ∧
                ctx'.consumers A.absId = ctx.consumers A.absId ∧
                (∀ cid, ctx'.edgeChildTys A.absId cid = ctx.edgeChildTys A.absId cid) ∧
                (∀ pid ∈ A.waitsOn, ctx'.edgeChildTys pid A.absId = ctx.edgeChildTys pid A.absId) ∧
                (∀ cid ∈ ctx.consumers A.absId, ∀ v, ctx'.remAbs A.absId cid v = ctx.remAbs A.absId cid v) ∧
                (∀ pid ∈ A.waitsOn, ∀ v, ctx'.remAbs pid A.absId v = ctx.remAbs pid A.absId v) ∧
                (∀ cid ∈ ctx.consumers A.absId, ctx'.remAbsShr A.absId cid = ctx.remAbsShr A.absId cid) ∧
                (∀ pid ∈ A.waitsOn, ctx'.remAbsShr pid A.absId = ctx.remAbsShr pid A.absId) := fun A hA => by
              have hnot_A : A.absId ∉ absIds := fun hm => hfresh_ids A.absId hm ⟨A, hA, rfl⟩
              refine ⟨(fun _ _ _ _ => rfl), (fun _ _ _ _ => rfl), (fun _ _ _ _ => rfl),
                (fun _ _ _ _ => ⟨rfl, rfl⟩), ?_, (fun cid => ?_), (fun pid hpid => ?_),
                (fun _ _ _ => rfl), (fun _ _ _ => rfl), (fun _ _ => rfl), (fun _ _ => rfl)⟩
              · dsimp only [ctx', NestedResCtx.withEdges]; exact ite_eq_right hnot_A
              · dsimp only [ctx', NestedResCtx.withEdges]; exact ite_eq_right hnot_A
              · obtain ⟨B, hB, hBid⟩ := hwaits_n.targets_exist A hA pid hpid
                have hnot_p : pid ∉ absIds := fun hm => hfresh_ids pid hm ⟨B, hB, hBid⟩
                dsimp only [ctx', NestedResCtx.withEdges]; exact ite_eq_right hnot_p
            have hdag_As : ∀ B ∈ As_panic, (ctx'.consumers B.absId).Nodup ∧
                (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As_panic, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
                (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
                ctx'.consumers B.absId = B.consumers := fun B hB => by
              rw [hAs_p_eq] at hB
              obtain ⟨⟨aid, r⟩, hmem_z, rfl⟩ := List.mem_map.mp hB
              have haid : aid ∈ absIds := (List.of_mem_zip hmem_z).1
              have hcons_nil : ctx'.consumers aid = [] := by
                dsimp only [ctx', NestedResCtx.withEdges]; exact ite_eq_left haid
              refine ⟨(by rw [hcons_nil]; exact .nil),
                fun cid => ⟨(fun hm => by rw [hcons_nil] at hm; nomatch hm),
                  (fun ⟨C, hC, _, hw⟩ => by rw [hAs_p_eq] at hC; obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hC; nomatch hw)⟩,
                fun cid => by dsimp only [ctx', NestedResCtx.withEdges, RegionAbs.edgeOutTysFor]; rw [ite_eq_left haid]; rfl,
                by dsimp only [RegionAbs.consumers]; exact hcons_nil⟩
            have hAs_no_wait_old : ∀ A ∈ Ω_n.abs, ∀ C ∈ As_panic, C.waitsOn.contains A.absId = Bool.false := by
              intro _ _ C hC; rw [hAs_p_eq] at hC; obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hC; rfl
            have hAs_projs_some : ∀ A ∈ As_panic, ∀ p ∈ A.projs, p.isPending = Bool.false →
                ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
              intro A hA p hp hnp; rw [hAs_p_eq] at hA
              obtain ⟨⟨_, r⟩, hmem_z, rfl⟩ := List.mem_map.mp hA
              exact hin_projs_spine r _ _ _ _ (ProjInputs.to_nested (hin_f r (List.of_mem_zip hmem_z).2)) p hp hnp
            have hnd_req_fst : ((absIds.map fun aid => (aid, FracMap.empty)).map Prod.fst).Nodup := by
              rw [List.map_map]; simpa [Function.comp_def] using hnd_abs
            have hnd_out_fst : (((absIds.zip fd.regions).map fun (aid, r) =>
                (aid, shrFoldNested (inShrs.filter fun x => x.1 == r))).map Prod.fst).Nodup := by
              have hfst : (((absIds.zip fd.regions).map fun (aid, r) =>
                  (aid, shrFoldNested (inShrs.filter fun x => x.1 == r))).map Prod.fst) = absIds := by
                rw [List.map_map]
                have hc : (Prod.fst ∘ fun (aid, r) =>
                    (aid, shrFoldNested (inShrs.filter fun x => x.1 == r))) = (Prod.fst : AbsId × RegionVar → AbsId) :=
                  funext fun ⟨_, _⟩ => rfl
                rw [hc, List.map_fst_zip (by omega)]
              rw [hfst]; exact hnd_abs
            have hreq_old : ∀ B ∈ Ω_n.abs, fracsReq' B.absId = fracsAbsReq B.absId := fun B hB =>
              overrideAbsFracN_not_mem fun hm => by
                rw [List.map_map] at hm; simp only [Function.comp_def, List.map_id'] at hm
                exact hfresh_ids B.absId hm ⟨B, hB, rfl⟩
            have hout_old : ∀ B ∈ Ω_n.abs, fracsOut' B.absId = fracsAbsOut B.absId := fun B hB =>
              overrideAbsFracN_not_mem fun hm => by
                obtain ⟨q, hq, hq1⟩ := List.mem_map.mp hm
                obtain ⟨⟨aid, _⟩, hz, rfl⟩ := List.mem_map.mp hq
                exact hfresh_ids aid (List.of_mem_zip hz).1 ⟨B, hB, hq1.symm⟩
            have hreq_empty : ∀ A ∈ As_panic, fracsReq' A.absId = FracMap.empty := fun A hA => by
              rw [hAs_p_eq] at hA; obtain ⟨⟨aid, _⟩, hz, rfl⟩ := List.mem_map.mp hA
              exact overrideAbsFracN_mem hnd_req_fst (List.mem_map_of_mem (List.of_mem_zip hz).1)
            have hfold_As : foldAbsFrac As_panic fracsOut' = shrFoldNested inShrs := by
              rw [hAs_p_eq]
              dsimp only [fracsOut']
              rw [flat_foldAbsFrac_override (valF := fun ρ => (A_in ρ).1) (projF := fun ρ => (A_in ρ).2)
                hnd_abs hlen_abs (fun r => shrFoldNested (inShrs.filter fun x => x.1 == r)) (noPureShr := noPureShr)]
              exact shrFoldNested_regions_sum hndR fun x hx => (hin_inShrs x hx).1
            have h_proj_len : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
                ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
                (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
                  (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length :=
              fun r hr ps_dir ps_nest projs_in pipe_in hpj =>
                (h_region_all r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj).2.2.2.2.2.1 hne_ni
            have h_bor_fa : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
                ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
                List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
                  (llbcBorrowsOutListAtNested r fd.params arg_llbcs) (ps_dir.flatMap activeBorrowMutTys) :=
              fun r hr ps_dir ps_nest projs_in pipe_in hpj =>
                (h_region_all r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj).1
            have hrun_flat : ∀ (effBacks : List (BackClosure Eff)) (ρ_p : SemEnv Eff),
                effBacks.length = fd.regions.length → (∀ vk, ρ_p.getVar vk = ρ₀.getVar vk) →
                (∀ A ∈ Ω_n.abs, ρ_p.getBack A.absId = ρ₀.getBack A.absId) →
                (∀ q ∈ absIds.zip (fd.regions.zip effBacks), ρ_p.getBack q.1 = some q.2.2) →
                □ ProgFnSpecsNested γt st E prog fnEnv ∗ LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_unw ρ_p) Ψ ∗
                ([∗list] p ∈ fd.regions.zip effBacks, flatPanicRegionPred (hlc := hlc) (GF := GF) (Eff := Eff) γt E fd arg_llbcs allShrs p) ∗
                OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
                  f_pool'' (shrFoldNested inShrs) qTargets ls_pool (argVals.flatMap valAllSymBs) L_ext S_ext Ω_n ρ_anon ⊢
                |={E}=> panicBranchGoal := by
              intro effBacks ρ_p hlen_eff hρ_var hρ_back hback_new
              iintro ⟨#Hfn_sp, Hwp_unw, Hbacks_e, Hint_fin⟩
              ihave Habs_p : OwnAbsListNested γt E L S S_sym ρ_p ctx' fracsReq' fracsOut' As_panic
                  (edgesExtraOuts []) (edgesExtraIns []) (edgesExtraShrOuts []) (edgesExtraShrIns []) $$ [Hbacks_e]
              · rw [heds.1, heds.2.1, heds.2.2.1, heds.2.2.2]
                by_cases hreg_nil : fd.regions = []
                · have hnil_As : As_panic = [] := by
                    have hnil_abs : absIds = [] := List.eq_nil_of_length_eq_zero (by rw [hlen_abs, hreg_nil]; rfl)
                    rw [hAs_p_eq, hreg_nil, hnil_abs]; rfl
                  rw [hnil_As]; unfold OwnAbsListNested; exact BigSepL.bigSepL_nil_intro
                · obtain ⟨r0, rs0, hreg⟩ := List.exists_cons_of_ne_nil hreg_nil
                  have habs_ne : absIds ≠ [] := fun h => by simp [h, hreg] at hlen_abs
                  obtain ⟨aid0, _, habs_c⟩ := List.exists_cons_of_ne_nil habs_ne
                  have hA0_mem : RegionAbs.mk aid0 [r0] (A_in r0).1 (A_in r0).2 [] [] noPureShr ∈ As_panic := by
                    rw [hAs_p_eq, habs_c, hreg]; exact .head _
                  have hpure_f : ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → !fd.emitBack = Bool.true :=
                    fun _ hnp => by
                      have h1 := hnoPure_panic _ hA0_mem
                      dsimp only at h1; rw [hnp, List.isEmpty_iff.mpr hni_fd] at h1
                      simp only [↓reduceIte] at h1
                      have h2 : fd.isPureShrCallee = Bool.true := by
                        cases hpc : fd.isPureShrCallee
                        · simp only [hpc, Bool.not_false] at h1; exact Bool.noConfusion h1
                        · rfl
                      exact ((Bool.and_eq_true _ _).mp (FunDecl.isPureShrCallee_eq fd ▸ h2)).2
                  iapply (flat_panic_to_ownAbsList (hlc := hlc) (GF := GF) (Eff := Eff) (E := E)
                    (ρ_abs := ρ_p) (ctx' := ctx') (fracsReq' := fracsReq') (fracsOut' := fracsOut')
                    hpure_f hnoStaticReg hlen_abs hlen_eff hAs_p_eq hnn_p hin_f hback_new
                    (fun aid haid => by dsimp only [ctx', NestedResCtx.withEdges]; exact ite_eq_left haid)
                    (fun aid r hm => overrideAbsFracN_mem hnd_req_fst (List.mem_map_of_mem (List.of_mem_zip hm).1))
                    (fun aid r hm => overrideAbsFracN_mem hnd_out_fst (List.mem_map.mpr ⟨(aid, r), hm, rfl⟩))
                    hperm_filt hin_inShrs h_inShr_dom_fin h_proj_len h_bor_fa
                    (fun r hr ps_dir ps_nest projs_in pipe_in hpj hvs hlen =>
                      h_ext_pm_out.1 hne_ni r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj hvs hlen)
                    (fun r _ ps_dir ps_nest projs_in pipe_in hpj =>
                      h_ext_ps_out r ps_dir ps_nest projs_in pipe_in fd.params rfl hpj)) $$ Hbacks_e
              iapply (hfinish ctx' fracsReq' fracsOut' ρ_p hCtxWF' hρ_var hρ_back hAs_clean hL_ext_dom_p
                hctx_old hdag_As hAs_no_wait_old hAs_projs_some hreq_old hout_old hreq_empty hfold_As)
              isplitl []; (imodintro; iexact Hfn_sp)
              iframe Habs_p Hwp_unw Hint_fin
            by_cases hms : fd.hasNonStaticMutSignature = Bool.true
            · simp only [hms, ↓reduceIte] at hback_len
              ihave Hbacks_e : ([∗list] p ∈ fd.regions.zip panicBacks,
                  flatPanicRegionPred (hlc := hlc) (GF := GF) (Eff := Eff) γt E fd arg_llbcs allShrs p) $$ [Hbacks_list]
              · irevert Hbacks_list; dsimp only [flatPanicRegionPred]; simp only [hms, ↓reduceIte]; iintro H; iexact H
              obtain ⟨ρ_p, hbind⟩ := bindCallBacks_exists_of_length_eq As_panic panicBacks ρ₀ (hAs_len.trans hback_len.symm)
              have hbindFor : bindCallPanicBacksFor fd As_panic panicBacks ρ₀ = some ρ_p := by
                rw [bindCallPanicBacksFor_of_empty fd As_panic panicBacks ρ₀ hni_fd]; exact hbind
              ihave Hwp_unw : LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_unw ρ_p) Ψ $$ [HΨ_it]
              · irevert HΨ_it; dsimp only [Ψ_unw]; simp only [hms, hbindFor, ↓reduceIte]; iintro H; iexact H
              have hback_new : ∀ q ∈ absIds.zip (fd.regions.zip panicBacks), ρ_p.getBack q.1 = some q.2.2 := by
                intro q hq; obtain ⟨i_k, hi_k, hqi⟩ := List.getElem_of_mem hq
                simp only [List.length_zip] at hi_k
                have hA_i : As_panic[i_k]? = some { absId := q.1, regions := [q.2.1], vals := (A_in q.2.1).1, projs := (A_in q.2.1).2, noPureShr := noPureShr } := by
                  rw [hAs_p_eq, List.getElem?_eq_some_iff.mpr ⟨by simp [List.length_zip]; omega, ?_⟩]
                  simp only [List.getElem_zip] at hqi
                  simp [List.getElem_map, List.getElem_zip, ← hqi]
                have hb_i : panicBacks[i_k]? = some q.2.2 := by
                  rw [List.getElem?_eq_some_iff.mpr ⟨by omega, ?_⟩]
                  simp only [List.getElem_zip] at hqi; exact congrArg (Prod.snd ∘ Prod.snd) hqi
                exact getBack_bindCallBacks_of_nodup hbind hAs_p_nd hA_i hb_i
              iapply (hrun_flat panicBacks ρ_p hback_len
                (fun vk => getVar_bindCallPanicBacksFor hbindFor vk)
                (fun A hA => getBack_bindCallBacks_of_not_mem hbind (hΩ_not_in_As A hA))
                hback_new)
              isplitl []; (imodintro; iexact HfnSpecs)
              iframe Hwp_unw Hinterm_fin; iexact Hbacks_e
            · have hms_f : fd.hasNonStaticMutSignature = Bool.false := Bool.eq_false_iff.mpr hms
              let ρ_p := bindDefaultCallBacks As_panic ρ₀
              let defBacks : List (BackClosure Eff) := fd.regions.map (fun _ => unitBackITreeNested)
              ihave Hbacks_e : ([∗list] p ∈ fd.regions.zip defBacks,
                  flatPanicRegionPred (hlc := hlc) (GF := GF) (Eff := Eff) γt E fd arg_llbcs allShrs p) $$ [Hbacks_list]
              · irevert Hbacks_list; dsimp only [flatPanicRegionPred, defBacks]; simp only [hms_f, Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H
              have hbm_nil := flatCallPanic_borrowMutTys_eq_nil_of_hasNonStaticMut_false hinst_panic hne_ni hms_f
              ihave Hwp_unw : LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_unw ρ_p) Ψ $$ [HΨ_it]
              · irevert HΨ_it; dsimp only [Ψ_unw]; simp only [hms_f, Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H
              have hback_new : ∀ q ∈ absIds.zip (fd.regions.zip defBacks), ρ_p.getBack q.1 = some q.2.2 := by
                intro q hq; obtain ⟨i_k, hi_k, hqi⟩ := List.getElem_of_mem hq
                simp only [List.length_zip, List.length_map, defBacks] at hi_k
                let A_k : RegionAbs := { absId := q.1, regions := [q.2.1], vals := (A_in q.2.1).1, projs := (A_in q.2.1).2, noPureShr := noPureShr }
                have hA_i : As_panic[i_k]? = some A_k := by
                  rw [hAs_p_eq, List.getElem?_eq_some_iff.mpr ⟨by simp [List.length_zip]; omega, ?_⟩]
                  simp only [List.getElem_zip] at hqi
                  simp [A_k, List.getElem_map, List.getElem_zip, ← hqi]
                have hgb := getBack_bindDefaultCallBacks_of_nodup As_panic ρ₀ hAs_p_nd hA_i
                have hq22 : q.2.2 = unitBackITreeNested := by
                  simp only [List.getElem_zip, List.getElem_map, defBacks] at hqi
                  exact (congrArg (Prod.snd ∘ Prod.snd) hqi).symm
                dsimp only [ρ_p]; rw [hq22, hgb, hbm_nil A_k (List.mem_of_getElem? hA_i)]; rfl
              iapply (hrun_flat defBacks ρ_p (by simp [defBacks])
                (fun vk => getVar_bindDefaultCallBacks As_panic ρ₀ vk)
                (fun A hA => getBack_bindDefaultCallBacks_of_not_mem As_panic ρ₀ (hΩ_not_in_As A hA))
                hback_new)
              isplitl []; (imodintro; iexact HfnSpecs)
              iframe Hwp_unw Hinterm_fin; iexact Hbacks_e
          · have hne_ni' : nestedInnerRegionsOf fd.regions paramTys fd.retTy ≠ [] := hne_ni
            have his_empty : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty = Bool.false := by
              change (nestedInnerRegionsOf fd.regions paramTys fd.retTy).isEmpty = Bool.false
              cases hni : nestedInnerRegionsOf fd.regions paramTys fd.retTy with
              | nil => exact absurd hni hne_ni' | cons _ _ => rfl
            have hmut : fd.hasNonStaticMutSignature = Bool.true :=
              hasNonStaticMutSignature_true_of_nestedInner_ne_nil_call rfl rfl hpShape_fd hrShape_fd hne_ni'
            have hisN2 : fd.isStage1bNested2Sig = Bool.true :=
              isStage1bNested2Sig_of_ws2_outlives_empty fd his_empty hws2 hout_fd
            have hfl_f : fd.isStage1aFlatSig = Bool.false :=
              FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig hisN2
            obtain ⟨absIds, pipeIds, A_in, A_in_dir, A_in_nest, P_in, pipeChildTys, noPureShr,
                _, _, hlenA, hlenP, hnd_ids, hfresh_ids, htyped_n, hin_n, hA_in_vals,
                _, _, _, _, _, _, _, hAs_p_nest⟩ :=
              InstSigPanic.abs_nested_spec hinst_panic hne_ni'
            have hni_eq : fd.nestedInnerRegionsDag = nestedInnerRegionsOf fd.regions paramTys fd.retTy :=
              nestedInnerRegionsDagOf_eq_of_wellShapedNested2Sig hne_ni' hws2
            have hlenP' : pipeIds.length = fd.nestedInnerRegionsDag.length := hni_eq.symm ▸ hlenP
            let nestedInner := fd.nestedInnerRegionsDag
            let outerOf := outerRegionsOfInnerDagTys paramTys fd.retTy
            let outlChildren := outlivesChildrenFor fd.regions nestedInner outerOf fd.outlives
            have hAs_p_eq : As_panic = buildDagAbsList fd.regions nestedInner absIds pipeIds outerOf fd.outlives
                (fun _ => []) P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
                pipeChildTys (fun _ _ => []) (fun _ _ => []) noPureShr :=
              hAs_p_nest.trans (buildNestedAbsList_panic_eq_dag_np hne_ni' hws2 hout_fd)
            have hsub_ni : ∀ r ∈ nestedInner, r ∈ fd.regions := fun r hr => (List.mem_filter.mp hr).1
            have hndNI : nestedInner.Nodup := list_nodup_filter _ hndR
            have hfinds := dag_mainPairs_find?_helpers hndR hsub_ni hndNI hlenA hlenP' hnd_ids
            have hedge_panic' := hedge_panic_of_hchild_panic_np hndR hne_ni' hws2 hout_fd hlenP hAs_p_nest hchild_panic
            have ⟨hpipe_eq, houtl_eq⟩ := buildDagAbsList_edgeOutTys_eq_of_hedge_panic hlenA hlenP' hedge_panic'
            let pipeAbs := dagPipePanicAbs fd absIds pipeIds P_in pipeChildTys noPureShr
            let mainAbs := dagMainPanicAbs fd absIds pipeIds A_in (fun _ _ => []) noPureShr
            have hmem_m_all : ∀ {r}, r ∈ fd.regions → mainAbs r ∈ As_panic := fun hr => by
              rw [hAs_p_eq]; exact buildDagAbsList_mem_main hr
            have hni_fd_ne : fd.nestedInnerRegions.isEmpty = Bool.false := (funDecl_nestedInnerRegions_eq fd) ▸ his_empty
            have hpure_panic : ∀ A ∈ As_panic, ITree.Iris.pureShrM GF Eff = Bool.true →
                A.noPureShr = Bool.false → (!fd.emitBack && !fd.hasNonStaticMutSignature) = Bool.true :=
              fun A hA _ hnp => by
                have h1 := hnoPure_panic A hA; rw [hnp, hni_fd_ne, hmut] at h1; simp at h1
            have hnoPure_eq : ∀ r ∈ fd.regions, noPureShr = (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) :=
              fun r hr => by simpa [mainAbs, dagMainPanicAbs, hni_fd_ne] using hnoPure_panic (mainAbs r) (hmem_m_all hr)
            icases (funSpecPostNested_panic_nested2_to_dag (i := idx) hfl_f hisN2 hlen_llbcs hlen_hvs htm_args) $$ Hpost with
              ⟨%panicBacks, %resBor, %resLoan, %remAbs, %outerChildEdge, %outlEdge,
                %remAbsShr, %outerChildEdgeShr, %outlEdgeShr,
                ⟨%hback_len, _hresLoan_indep, %hresBor_dup, _hresLoan_dup⟩, HΨ_it, Hbacks_list⟩
            imod HΨ_it
            let dirBorLoans : List Loan :=
              (fd.regions.flatMap fun r => ((A_in_dir r).flatMap activeBorrowMutTys).map Prod.fst) ++
              (fd.regions.flatMap fun r => (P_in r).filterMap fun p =>
                match p with | .pendingProjLoans ℓ _ _ => some ℓ | _ => none)
            let ctx' : NestedResCtx GF := callDagPanicCtxExt ctx resBor remAbs outerChildEdge outlEdge
              remAbsShr outerChildEdgeShr outlEdgeShr L fd absIds pipeIds dirBorLoans []
            let fracsReq' : AbsId → FracMap := fun aid =>
              if aid ∈ As_panic.map RegionAbs.absId then FracMap.empty else fracsAbsReq aid
            let fracsOut' : AbsId → FracMap := fun aid =>
              if aid ∈ As_panic.map RegionAbs.absId then
                match (pipeIds.zip nestedInner).find? (fun p => p.1 == aid) with
                | some _ => FracMap.empty
                | none =>
                  match (absIds.zip fd.regions).find? (fun p => p.1 == aid) with
                  | some (_, r) => shrFoldNested (inShrs.filter fun x => x.1 == r)
                  | none => FracMap.empty
              else fracsAbsOut aid
            have hCtxWF' : UniversalNestedCtxWF ctx' :=
              universalNestedCtxWF_callDagPanicCtxExt hctx₀ remAbs outerChildEdge outlEdge
                remAbsShr outerChildEdgeShr outlEdgeShr L fd absIds pipeIds dirBorLoans [] hresBor_dup
            have hinBor_pos : ∀ ℓ ∈ dirBorLoans ++ ([] : List Loan),
                1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum := fun ℓ hℓ => by
              rw [List.append_nil] at hℓ
              rcases List.mem_append.mp hℓ with hdir_m | hpipe_m
              · obtain ⟨r, hr, hp⟩ := List.mem_flatMap.mp hdir_m
                obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hp
                exact projInputsNested_dir_pipe_bm_sum_pos_np (hin_n r hr) (.inl ⟨sl, hsl, rfl⟩)
              · obtain ⟨r, hr, hp⟩ := List.mem_flatMap.mp hpipe_m
                obtain ⟨p, hp_m, hfm⟩ := List.mem_filterMap.mp hp
                cases p with
                | pendingProjLoans ℓ' τ R =>
                  simp only [Option.some.injEq] at hfm; subst hfm
                  exact projInputsNested_dir_pipe_bm_sum_pos_np (hin_n r hr) (.inr ⟨.pendingProjLoans ℓ' τ R, hp_m, τ, R, rfl⟩)
                | _ => cases hfm
            have hctx_old := dag_panic_ctx_old (ctx := ctx) (resBor := resBor)
              (remAbs := remAbs) (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
              (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
              (L := L) (fd := fd) (absIds := absIds) (pipeIds := pipeIds)
              (dirBorLoans := dirBorLoans) (nestEmpLoans := [])
              hwf₀.wf hwf₀.waitsOnWF hwf₀.pendingProjWF hargs hfresh_ids hinBor_pos
            have hdag_As : ∀ B ∈ As_panic, (ctx'.consumers B.absId).Nodup ∧
                (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As_panic, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
                (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
                ctx'.consumers B.absId = B.consumers := by
              have hd := dag_panic_hdag_As (ctx := ctx) (resBor := resBor)
                (remAbs := remAbs) (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
                (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
                (L := L) (dirBorLoans := dirBorLoans) (nestEmpLoans := [])
                hndR hsub_ni hndNI hlenA hlenP' hnd_ids hfinds hedge_panic'
              simpa [hAs_p_eq, nestedInner, FunDecl.nestedInnerRegionsDag, outerOf, paramTys] using hd
            have hwaits_mem_ids : ∀ C ∈ As_panic, ∀ w ∈ C.waitsOn, w ∈ absIds ++ pipeIds := by
              have hmain_fm : ∀ {xs : List RegionVar} {w : AbsId},
                  w ∈ xs.filterMap (lookupDagAbsId? (absIds.zip fd.regions)) → w ∈ absIds ++ pipeIds := fun hm => by
                obtain ⟨ρ', _, hfm⟩ := List.mem_filterMap.mp hm
                cases hlk0 : lookupDagAbsId? (absIds.zip fd.regions) ρ' with
                | none => simp [hlk0] at hfm
                | some id' =>
                  simp only [hlk0, Option.some.injEq] at hfm; rw [← hfm]
                  obtain ⟨k_i, _, _, hk2⟩ := (lookupDagAbsId?_some_iff hlenA hndR).mp hlk0
                  exact List.mem_append_left _ (hk2 ▸ List.getElem_mem (by omega))
              intro C hC w hmem_c; rw [hAs_p_eq] at hC
              rcases buildDagAbsList_mem_cases hC with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
              · exact hmain_fm hmem_c
              · dsimp only at hmem_c; split at hmem_c
                · exact (List.mem_cons.mp hmem_c).elim
                    (fun h_eq => h_eq ▸ List.mem_append_right _
                      (lookupDagAbsId?_getD_mem hlenP' hndNI (List.contains_iff_mem.mp (by assumption))))
                    hmain_fm
                · exact hmain_fm hmem_c
            have hAs_no_wait_old : ∀ A ∈ Ω_n.abs, ∀ C ∈ As_panic, C.waitsOn.contains A.absId = Bool.false := by
              intro A hA C hC; cases hc : C.waitsOn.contains A.absId with
              | false => rfl
              | true => exact False.elim (hfresh_ids A.absId (hwaits_mem_ids C hC A.absId (List.contains_iff_mem.mp hc)) ⟨A, hA, rfl⟩)
            have hAs_clean : ∀ A ∈ As_panic, ∀ w ∈ A.vals,
                valAllSymBs w = [] ∧ (∀ ℓ, w.findSharedLoan? ℓ = none) ∧
                (∀ ℓ, w.containsLoanShr ℓ = Bool.false) ∧ (∀ ℓ, w.containsLoanMut ℓ = Bool.false) ∧
                (∀ σ τ, valContainsSymWithTy w σ τ = Bool.false) := by
              intro A hA w hw; rw [hAs_p_eq] at hA
              rcases buildDagAbsList_mem_cases hA with ⟨_, _, _, rfl⟩ | ⟨r, hr, rfl⟩
              · nomatch hw
              · have hc := (projInputsNested_vals_clean (hin_n r hr)).1 w (hA_in_vals r hr ▸ hw)
                exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
                  fun σ τ => projInputsNested_no_symWithTy_np σ τ (hin_n r hr) w (hA_in_vals r hr ▸ hw)⟩
            have hL_ext_dom_p : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → (Ω_n.pushAbsList As_panic).containsLoan ℓ := by
              intro ℓ ℓ_pl hLe
              have hpush_sub : Ω_n.containsLoan ℓ → (Ω_n.pushAbsList As_panic).containsLoan ℓ := fun h =>
                h.elim (fun he => .inl he) (fun ⟨A, hA, hAc⟩ => .inr ⟨A, List.mem_append_left _ hA, hAc⟩)
              rcases hor_loan ℓ (hL_ext_dom ℓ ℓ_pl hLe) with hΩc | ⟨v, hv, hvc⟩
              · exact hpush_sub hΩc
              · rcases wellTypedArgsNested_projInputs_containsLoan_nl htyped_n hv hvc with hΩc | ⟨r, hr, hfn_r⟩
                · exact hpush_sub hΩc
                · obtain ⟨w, hw, hwc⟩ := hfn_r _ _ _ _ (hin_n r hr)
                  obtain ⟨u_v, hu_v, hfl_w⟩ := List.mem_flatMap.mp hw
                  refine .inr ⟨mainAbs r, List.mem_append_right _ (hmem_m_all hr), ?_⟩
                  simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
                  exact .inl ⟨u_v, show u_v ∈ (A_in r).1 from (hA_in_vals r hr).symm ▸ hu_v,
                    val_containsLoan_of_mem_flattenProjInput_np hfl_w hwc⟩
            have hAs_projs_some : ∀ A ∈ As_panic, ∀ p ∈ A.projs, p.isPending = Bool.false →
                ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
              intro A hA p hp hnp; rw [hAs_p_eq] at hA
              rcases buildDagAbsList_mem_cases hA with ⟨r, hr, _, rfl⟩ | ⟨r, hr, rfl⟩
              · obtain ⟨ℓ, τ_in, hpeq⟩ := (h_region_all r hr _ _ _ _ fd.params rfl (hin_n r hr)).2.2.1 p hp
                subst hpeq; cases hnp
              · exact hin_projs_spine r _ _ _ _ (hin_n r hr) p hp hnp
            have hreq_old : ∀ B ∈ Ω_n.abs, fracsReq' B.absId = fracsAbsReq B.absId := fun B hB => by
              dsimp only [fracsReq']; split
              · rename_i hm; obtain ⟨C, hC, hCid⟩ := List.mem_map.mp hm
                exact absurd (hCid ▸ List.mem_map_of_mem hB) (hAs_p_fresh C hC)
              · rfl
            have hout_old : ∀ B ∈ Ω_n.abs, fracsOut' B.absId = fracsAbsOut B.absId := fun B hB => by
              dsimp only [fracsOut']; split
              · rename_i hm; obtain ⟨C, hC, hCid⟩ := List.mem_map.mp hm
                exact absurd (hCid ▸ List.mem_map_of_mem hB) (hAs_p_fresh C hC)
              · rfl
            have hreq_empty : ∀ A ∈ As_panic, fracsReq' A.absId = FracMap.empty := fun A hA => by
              dsimp only [fracsReq']; simp [List.mem_map_of_mem hA]
            have hq_pipe : ∀ r ∈ nestedInner,
                fracsReq' (pipeAbs r).absId = FracMap.empty ∧ fracsOut' (pipeAbs r).absId = FracMap.empty := fun r hr => by
              have hmem_p : pipeAbs r ∈ As_panic := by rw [hAs_p_eq]; exact buildDagAbsList_mem_pipe (hsub_ni r hr) hr
              have hfp := (hfinds.2 r hr).1
              dsimp only [fracsReq', fracsOut']; simp only [List.mem_map_of_mem hmem_p, ↓reduceIte]
              exact ⟨trivial, by dsimp only [pipeAbs, dagPipePanicAbs]; rw [hfp]⟩
            have hq_main : ∀ r ∈ fd.regions, fracsReq' (mainAbs r).absId = FracMap.empty ∧
                fracsOut' (mainAbs r).absId = shrFoldNested (inShrs.filter fun x => x.1 == r) := fun r hr => by
              have hmem_m := hmem_m_all hr; have hfm := hfinds.1 r hr
              dsimp only [fracsReq', fracsOut']; simp only [List.mem_map_of_mem hmem_m, ↓reduceIte]
              exact ⟨trivial, by dsimp only [mainAbs, dagMainPanicAbs]; rw [hfm.1, hfm.2]⟩
            have hfold_As : foldAbsFrac As_panic fracsOut' = shrFoldNested inShrs := by
              rw [hAs_p_eq]; exact foldAbsFrac_buildDagAbsList_eq hndR hlenA hlenP' hndNI hnd_ids
                (fun x hx => (hin_inShrs x hx).1) (fun r hr => (hq_pipe r hr).2) (fun r hr => (hq_main r hr).2)
            have hctx_resBor_dir : ∀ r ∈ fd.regions, ∀ sl ∈ (A_in_dir r).flatMap activeBorrowMutTys,
                isNestedMutSlot sl.2 = Bool.true → ctx'.resBor sl.1 = resBor (L sl.1) := fun r hr sl hsl _ => by
              have hm_dir : sl.1 ∈ dirBorLoans := List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_map_of_mem hsl⟩)
              dsimp only [ctx', callDagPanicCtxExt]; simp only [List.contains_iff_mem.mpr hm_dir, ↓reduceIte]
            have hctx_pipe : ∀ r ∈ fd.regions, ∀ p ∈ P_in r, ∀ ℓ τ R,
                p = .pendingProjLoans ℓ τ R → ctx'.resBor ℓ = resBor (L ℓ) := fun r hr p hp ℓ τ R hpeq => by
              have hm_dir : ℓ ∈ dirBorLoans := List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr ⟨p, hp, by simp [hpeq]⟩⟩)
              dsimp only [ctx', callDagPanicCtxExt]; simp only [List.contains_iff_mem.mpr hm_dir, ↓reduceIte]
            let pipePred : RegionVar → BackClosure Eff → IProp GF := fun r bp =>
              let outerParents := ((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map (fun ρ' => (ρ', 0))
              ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr r
                (llbcDagPendingLoansListAt r fd.params arg_llbcs) outerParents [] (fd.remSlotTysPanicFor r).length
                bp (!fd.emitBack && !fd.hasNonStaticMutSignature)
            let mainPred : RegionVar → Bool → BackClosure Eff → IProp GF := fun r isInner bm =>
              let outlInEdges := (outlChildren r).map (fun rs => (rs, (fd.remEdgeSlotTysPanicFor rs r).length))
              let nestOutTargets := (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)).map (fun ρ_in => (ρ_in, 0))
              let outlOutTargets := (fd.regions.filter (fun rl => (outlChildren rl).contains r)).map (fun rl => (rl, (fd.remEdgeSlotTysPanicFor r rl).length))
              ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
                remAbsShr outerChildEdgeShr outlEdgeShr r isInner [] [] []
                (if isInner then (fd.remSlotTysPanicFor r).length else 0) outlInEdges
                (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
                (if isInner then ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                  ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2)
                 else (fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                (if isInner then (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2
                 else (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                nestOutTargets outlOutTargets [] (shrTokAt r allShrs) bm (!fd.emitBack && !fd.hasNonStaticMutSignature)
            have hpipe_ent : ∀ (ρ_p : SemEnv Eff) (r : RegionVar), r ∈ fd.regions →
                nestedInner.contains r = Bool.true → ∀ (bp : BackClosure Eff),
                ρ_p.getBack (pipeAbs r).absId = some bp →
                pipePred r bp ⊢ OwnAbsEntryNested γt E L S S_sym ρ_p ctx'
                  (fracsReq' (pipeAbs r).absId) (fracsOut' (pipeAbs r).absId) (pipeAbs r) := by
              intro ρ_p r hr hni bp hback_p
              exact dag_pipe_panic_entry_entails (GF := GF) (Eff := Eff) (γt := γt) (E := E)
                (L := L) (S := S) (S_sym := S_sym) (ρ_abs := ρ_p) (ctx := ctx) (ctx' := ctx')
                (fracsReq' := fracsReq') (fracsOut' := fracsOut') (fd := fd) (absIds := absIds) (pipeIds := pipeIds)
                (arg_llbcs := arg_llbcs) (P_in := P_in) (pipeChildTys := pipeChildTys) (noPureShr := noPureShr)
                (dirBorLoans := dirBorLoans) (nestEmpLoans := []) (resBor := resBor) (resLoan := resLoan) (remAbs := remAbs)
                (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
                (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
                rfl hndR hlenA hfinds
                (fun ρ hρ => by
                  have hq := h_region_all ρ hρ _ _ _ _ fd.params rfl (hin_n ρ hρ)
                  exact ⟨(dagExtractors_list_eq_nested_np hlen_llbcs hlen_hvs htm_args ρ).2.1.trans hq.2.1, hq.2.2.1⟩)
                hctx_pipe hnoPure_eq (fun ρ hρ hp1 hp2 => hpure_panic (mainAbs ρ) (hmem_m_all hρ) hp1 hp2)
                hq_pipe hr (ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr) hni hback_p
            have hnoMix_all := (ws2_callArgsNested_guards hws2 hne_ni' hlen_argVals).2.1
            have hmain_ent : ∀ (ρ_p : SemEnv Eff) (r : RegionVar), r ∈ fd.regions → ∀ (bm : BackClosure Eff),
                ρ_p.getBack (mainAbs r).absId = some
                  (let srcTys := fd.mainOutDataTysDagPanicAt r
                   let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
                   if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm) →
                mainPred r (nestedInner.contains r) bm ⊢ OwnAbsEntryNested γt E L S S_sym ρ_p ctx'
                  (fracsReq' (mainAbs r).absId) (fracsOut' (mainAbs r).absId) (mainAbs r) := by
              intro ρ_p r hr bm hback_m
              have hr_ns : r ≠ staticRegion := ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr
              have hns_m : (mainAbs r).isStatic = Bool.false := isStatic_false_of_regions_singleton_ne_call rfl hr_ns
              have hEdges := dag_main_panic_edge_spec (GF := GF) (fd := fd) (absIds := absIds) (pipeIds := pipeIds)
                (A_in := A_in) (outlEdgeTys := fun _ _ => []) (noPureShr := noPureShr)
                (ctx := ctx) (ctx' := ctx') (resBor := resBor) (remAbs := remAbs) (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
                (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
                (L := L) (dirBorLoans := dirBorLoans) (nestEmpLoans := []) rfl hlenA hlenP' hfinds houtl_eq hr
              have htm_dag := htm_args.imp fun h => TyMatchesLLBC.to_tyMatchesLLBCDag h
              obtain ⟨_, _, hdag_pm_eq, hdag_shr_eq⟩ := dagExtractors_list_eq_nested_np hlen_llbcs hlen_hvs htm_args r
              have hq_r := h_region_all r hr _ _ _ _ fd.params rfl (hin_n r hr)
              have hSlots := nested2_main_panic_slot_spec (GF := GF) (resLoan := resLoan)
                hlen_llbcs hlen_hvs htm_dag hr (hin_n r hr) (A_main := mainAbs r) (hA_in_vals r hr) rfl
                hq_r.1 (hctx_resBor_dir r hr) hEdges.1 (fun hi => (hEdges.2.1 hi).1) (hEdges.2.2.1.imp fun h => h.1)
              have hMut_all := nested2_main_panic_projMut_spec (hlc := hlc) (GF := GF) (γt := γt) (L := L) (S_sym := S_sym)
                (ctx' := ctx') rfl hni_eq hdag_pm_eq (hnoMix_all r hr) hr (hin_n r hr) (A_main := mainAbs r) rfl
                hq_r.2.2.2.1 (hq_r.2.2.2.2.2.2 hne_ni').1 (hq_r.2.2.2.2.2.2 hne_ni').2
                (h_ext_pm_nest hne_ni' r hr _ _ _ _ fd.params rfl (hin_n r hr) ctx')
                (h_ext_pm_out.2 hne_ni' r hr _ _ _ _ fd.params rfl (hin_n r hr))
              have hShrH := nested2_main_panic_shr_spec (hlc := hlc) (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
                hni_eq hdag_shr_eq hr hr_ns (hin_n r hr) (A_main := mainAbs r) (hA_in_vals r hr) rfl
                hperm_filt hin_inShrs (h_inShr_dom_fin r hr _ _ _ _ (hin_n r hr))
                (h_ext_ps_out r _ _ _ _ fd.params rfl (hin_n r hr))
              have hno_triples : ∀ w ∈ (mainAbs r).vals, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ := fun w hw ℓs p ℓ =>
                valShrTriples_false_of_no_findSharedLoan? (((projInputsNested_vals_clean (hin_n r hr)).1 w (hA_in_vals r hr ▸ hw)).2.1) ℓs p ℓ
              have hchild_m : (mainAbs r).childOutTys = fd.outerChildDataTysDagPanicAt r :=
                dag_A_main_panic_childOutTys_eq (mainVals := fun ρ => (A_in ρ).1) (mainProjs := fun ρ => (A_in ρ).2)
                  (noPureShr := noPureShr) rfl rfl hlenA houtl_eq hr
              have hback_m' : ρ_p.getBack (mainAbs r).absId = some
                  (let srcTys := (fd.backOutDataTysAt r ++
                    (if nestedInner.contains r then (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r) else [])) ++ (mainAbs r).childOutTys
                   let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
                   if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm) := by
                simpa [FunDecl.mainOutDataTysDagPanicAt, nestedInner, FunDecl.nestedInnerRegionsDag, hchild_m] using hback_m
              have hres := dag_main_of_specs (hlc := hlc) (GF := GF) (Eff := Eff) (E := E) hns_m
                (fun hp1 hp2 => hpure_panic (mainAbs r) (hmem_m_all hr) hp1 hp2)
                hback_m' hno_triples (hq_main r hr).1 (hq_main r hr).2 hEdges hSlots
                hMut_all.1 hMut_all.2.1 hMut_all.2.2.1 hMut_all.2.2.2.1 hMut_all.2.2.2.2 hShrH
              dsimp only [mainPred]
              cases hni_c : nestedInner.contains r
              · have hni_c' : fd.nestedInnerRegionsDag.contains r = Bool.false := hni_c
                rw [hni_c'] at hres; dsimp only [ConcreteAbsInterpDagMainG] at hres ⊢; exact hres
              · have hni_c' : fd.nestedInnerRegionsDag.contains r = Bool.true := hni_c
                rw [hni_c'] at hres; exact hres
            let srcEntryPred : RegionVar × Bool × List (BackClosure Eff) → IProp GF := fun entry =>
              let r := entry.1
              if entry.2.1 then
                match entry.2.2 with | [b_pipe, b_main] => iprop(pipePred r b_pipe ∗ mainPred r true b_main) | _ => iprop(False)
              else
                match entry.2.2 with | [b_main] => mainPred r false b_main | _ => iprop(False)
            have hAs_flat_eq : As_panic = fd.regions.flatMap (fun r =>
                if nestedInner.contains r = Bool.true then [pipeAbs r, mainAbs r] else [mainAbs r]) := by
              rw [hAs_p_eq]
              dsimp only [buildDagAbsList, pipeAbs, mainAbs, dagPipePanicAbs, dagMainPanicAbs,
                nestedInner, FunDecl.nestedInnerRegionsDag, outerOf, paramTys]
              refine congrArg (fun f => List.flatMap f fd.regions) (funext fun r => ?_)
              by_cases hc : (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains r = Bool.true
              · simp only [hc, ↓reduceIte]
              · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
            have hback_len' : panicBacks.length = fd.regions.length + (fd.regions.filter fun r => nestedInner.contains r).length :=
              Eq.trans (by simpa [idx, hmut, nestedInner, FunDecl.nestedInnerRegionsDag] using hback_len)
                (congrArg (fd.regions.length + ·) (list_filter_contains_length_eq_dag hndR hsub_ni hndNI).symm)
            obtain ⟨ρ_p, hbind_p⟩ := bindCallPanicBacksDagAux_exists_of_buildDagAbsList As_panic hAs_p_eq panicBacks ρ₀ hback_len'
            have hbind_dag : bindCallPanicBacksDagFor fd As_panic panicBacks ρ₀ = some ρ_p := hbind_p
            have hbind_for : bindCallPanicBacksFor fd As_panic panicBacks ρ₀ = some ρ_p :=
              (bindCallPanicBacksFor_eq_dag_np hne_ni' hws2 hout_fd hAs_p_nest panicBacks ρ₀).trans hbind_dag
            have hbacks_spec := bindCallPanicBacksDagAux_buildDagAbsList_hback hndR hsub_ni hndNI hlenA hlenP' hnd_ids panicBacks ρ₀ ρ_p hback_len' (hAs_p_eq ▸ hbind_p)
            ihave Hwp_unw : LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_unw ρ_p) Ψ $$ [HΨ_it]
            · irevert HΨ_it; dsimp only [idx, Ψ_unw]; simp only [hmut, hbind_for, ↓reduceIte]; iintro H; iexact H
            let pipePredG : RegionVar → BackClosure Eff → IProp GF := fun r bp => iprop(⌜ρ_p.getBack (pipeAbs r).absId = some bp⌝ ∗ pipePred r bp)
            let mainPredG : RegionVar → Bool → BackClosure Eff → IProp GF := fun r isInner bm =>
              iprop(⌜ρ_p.getBack (mainAbs r).absId = some
                (let srcTys := fd.mainOutDataTysDagPanicAt r
                 let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
                 if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)⌝ ∗ mainPred r isInner bm)
            ihave Hbacks_src : ([∗list] entry ∈ pairRegionsWithDagBacks fd.regions nestedInner panicBacks, srcEntryPred entry) $$ [Hbacks_list]
            · irevert Hbacks_list; dsimp only [idx, srcEntryPred, pipePred, mainPred, outerOf, outlChildren, nestedInner, FunDecl.nestedInnerRegionsDag, paramTys]
              simp only [hmut, Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H
            ihave Hbacks_norm : ([∗list] entry ∈ pairRegionsWithDagBacks fd.regions nestedInner panicBacks,
                if entry.2.1 then match entry.2.2 with | [b_pipe, b_main] => iprop(pipePredG entry.1 b_pipe ∗ mainPredG entry.1 true b_main) | _ => iprop(False)
                else match entry.2.2 with | [b_main] => mainPredG entry.1 false b_main | _ => iprop(False)) $$ [Hbacks_src]
            · iapply (bigSepL_mem_conseq (GF := GF) (P := srcEntryPred) _) $$ Hbacks_src
              intro entry hentry; have hsp := hbacks_spec entry hentry
              have hflag := mem_pairRegionsWithDagBacks_flag fd.regions nestedInner panicBacks hentry
              dsimp only [srcEntryPred]; cases hfl_e : entry.2.1
              · simp only [hfl_e, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
                rcases h_bs : entry.2.2 with _ | ⟨bm, tl⟩
                · rw [h_bs] at hsp
                · cases tl with
                  | nil => rw [h_bs] at hsp; iintro Hm; isplitl []; (ipureintro; dsimp only [mainAbs, dagMainPanicAbs]; rw [← hflag, hfl_e]; exact hsp); (dsimp only [mainPred]; iexact Hm)
                  | cons _ _ => rw [h_bs] at hsp
              · simp only [hfl_e, ↓reduceIte] at hsp ⊢
                rcases h_bs : entry.2.2 with _ | ⟨bp, tl⟩
                · rw [h_bs] at hsp
                · cases tl with
                  | nil => rw [h_bs] at hsp
                  | cons bm tl2 =>
                    cases tl2 with
                    | nil =>
                      rw [h_bs] at hsp; iintro ⟨Hp, Hm⟩
                      isplitl [Hp]; · isplitl []; (ipureintro; exact hsp.1); (dsimp only [pipePred]; iexact Hp)
                      · isplitl []; (ipureintro; dsimp only [mainAbs, dagMainPanicAbs]; rw [← hflag, hfl_e]; exact hsp.2); (dsimp only [mainPred]; iexact Hm)
                    | cons _ _ => rw [h_bs] at hsp
            ihave Habs_p : OwnAbsListNested γt E L S S_sym ρ_p ctx' fracsReq' fracsOut' As_panic
                (edgesExtraOuts []) (edgesExtraIns []) (edgesExtraShrOuts []) (edgesExtraShrIns []) $$ [Hbacks_norm]
            · rw [heds.1, heds.2.1, heds.2.2.1, heds.2.2.2, hAs_flat_eq]
              iapply (funSpecPostNested_dag_to_ownAbsList (GF := GF) (Eff := Eff) (γt := γt) (E := E)
                (L' := L) (S' := S) (S_sym' := S_sym) (ρ_abs := ρ_p) (ctx' := ctx')
                (fracsReq' := fracsReq') (fracsOut' := fracsOut')
                nestedInner pipeAbs mainAbs pipePredG mainPredG fd.regions panicBacks hback_len'
                (fun r hr hni bp => by iintro ⟨%hbp, Hp⟩; iapply (hpipe_ent ρ_p r hr hni bp hbp); iexact Hp)
                (fun r hr bm => by iintro ⟨%hbm, Hm⟩; iapply (hmain_ent ρ_p r hr bm hbm); iexact Hm))
              iexact Hbacks_norm
            iapply (hfinish ctx' fracsReq' fracsOut' ρ_p hCtxWF'
              (fun vk => getVar_bindCallPanicBacksDagFor hbind_dag vk)
              (fun A hA => getBack_bindCallPanicBacksDagFor_of_not_mem hbind_dag (hΩ_not_in_As A hA))
              hAs_clean hL_ext_dom_p hctx_old hdag_As hAs_no_wait_old hAs_projs_some
              hreq_old hout_old hreq_empty hfold_As)
            isplitl []
            · imodintro; iexact HfnSpecs
            · iframe Habs_p Hwp_unw Hinterm_fin
        | _ => irevert Hpost; dsimp only [funSpecPostNested, idx]; iintro Hpost; iexfalso; iexact Hpost

end StmtCallSymbolicNestedWithPanicSound

end LeanDev.LLBCSharp.IrisWP
