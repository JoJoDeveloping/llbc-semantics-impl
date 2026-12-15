import LeanDev.LLBCSharp.StateWF.NestedWF
import LeanDev.LLBCSharp.Basic.SemanticsDag

/-!
# Stage 2b General-DAG Well-Formedness (`InitSymDag`, `InstSigDag`, `FinalSymDag`, `ReorgITreeM` DAG)

Standalone companion module to `StateWF.NestedWF` proving:
1. `WaitsOnWF` for `InitSymDag`, `InstSigDag`, and `FinalSymDag`;
2. `ProjInputDag`/`ProjInputsDag` pending-projector witness and slot lemmas;
3. `PendingProjWF` for `InitSymDag`, `InstSigDag`, `expandSymRefMutNested`, and
   `splitPendingMutBorrowMulti`;
4. `PendingProjSlotWF` for `InitSymDag` and `InstSigDag`.
-/

namespace LeanDev.LLBCSharp

/-! ## 1. `State.WaitsOnWF` for `InitSymDag`, `InstSigDag`, & `FinalSymDag` -/

private theorem State.WaitsOnWF.of_dag_abs_props
    {As : List RegionAbs}
    (htarg : ∀ A ∈ As, ∀ w ∈ A.waitsOn, ∃ B ∈ As, B.absId = w)
    (hrank : ∃ rank : AbsId → Nat, ∀ A ∈ As, ∀ w ∈ A.waitsOn, rank w < rank A.absId)
    (hnd : ∀ A ∈ As, A.waitsOn.Nodup) :
    ({ env := ∅, abs := As } : State).WaitsOnWF where
  targets_exist := htarg
  irrefl := fun C hC hc => by
    obtain ⟨rank, hr⟩ := hrank
    exact Nat.lt_irrefl (rank C.absId) (hr C hC C.absId hc)
  nodup := hnd
  acyclic := hrank

theorem InitSymDag.waitsOnWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSymDag fd absIds A_ext paramVals Ω₀) :
    Ω₀.WaitsOnWF := by
  have hspec := InitSymDag.abs_spec hinit
  have hnd_waits : ∀ A ∈ Ω₀.abs, A.waitsOn.Nodup := by
    cases hinit with
    | mk _ _ hlenAbs hlenPipe hnodupAbs _ _ _ _ hA_in _ hnodupRegions _ _ _ _ =>
      intro A hA
      rw [FunDecl.initSymState_abs, hA_in] at hA
      rcases List.mem_append.mp hA with hfin | hstat
      · exact buildDagAbsList_waitsOn_nodup hlenAbs hlenPipe hnodupAbs hnodupRegions
          (fd.nestedInnerRegionsDag_nodup hnodupRegions)
          (fun ρ _ => outerRegionsOfInnerDag_nodup fd.params fd.retTy ρ) hfin
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; simp
  exact State.WaitsOnWF.of_abs_waitsOn_preserved
    (State.WaitsOnWF.of_dag_abs_props hspec.2.2.2.1 hspec.2.2.2.2.1 hnd_waits)
    (fun C hC => ⟨C, hC, rfl, rfl⟩) (fun C hC => ⟨C, hC, rfl⟩)

theorem InstSigDag.preserves_waitsOnWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out)
    (hwf : Ω.WaitsOnWF) :
    (Ω.pushAbsList As).WaitsOnWF := by
  have hspec := InstSigDag.abs_spec hinst
  cases hinst with
  | @mk A_in A_out _ _ P_in P_out absIds pipeIds _ _ _ hnodupReg hlen hlenPipe hnodupAbs
      hfreshAbs _ _ _ _ _ _ _ _ _ _ pipeChildTys outerEdgeTys outlEdgeTys noPureShr
      staticId _ hstaticFresh _ _ _ =>
    have hsub : ∀ ρ ∈ nestedInnerRegionsDagOf regions paramTys retTy, ρ ∈ regions :=
      fun _ h => (List.mem_filter.mp h).1
    have hnd_ni := nestedInnerRegionsDagOf_nodup hnodupReg paramTys retTy
    have hnd_waits : ∀ A ∈ buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy)
        absIds pipeIds (outerRegionsOfInnerDagTys paramTys retTy) outlives
        (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
        (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        pipeChildTys outerEdgeTys outlEdgeTys noPureShr ++
        mkStaticOutAbs staticId (A_out staticRegion).1, A.waitsOn.Nodup := by
      intro A hA
      rcases List.mem_append.mp hA with hfin | hstat
      · exact buildDagAbsList_waitsOn_nodup hlen hlenPipe hnodupAbs hnodupReg hnd_ni
          (fun ρ _ => outerRegionsOfInnerDagTys_nodup paramTys retTy ρ) hfin
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; simp
    have hwf_As : ({ env := ∅, abs := _ } : State).WaitsOnWF :=
      State.WaitsOnWF.of_dag_abs_props hspec.2.2.2.1 hspec.2.2.2.2.1 hnd_waits
    refine hwf.pushAbsList_fresh hwf_As (fun A hA => ?_)
    rcases List.mem_append.mp hA with hfin | hstat
    · have hmem := (buildDagAbsList_nodup_absId regions (nestedInnerRegionsDagOf regions paramTys retTy)
        absIds pipeIds (outerRegionsOfInnerDagTys paramTys retTy) outlives
        (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
        (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
        pipeChildTys outerEdgeTys outlEdgeTys noPureShr
        hnodupReg hsub hnd_ni hlen hlenPipe hnodupAbs).2 A hfin
      exact hfreshAbs A.absId hmem
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat
      exact hstaticFresh

theorem InstSigDagPanic.preserves_waitsOnWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs}
    (hinst : InstSigDagPanic Ω regions paramTys argVals retTy outlives As)
    (hwf : Ω.WaitsOnWF) :
    (Ω.pushAbsList As).WaitsOnWF := by
  have hspec := InstSigDagPanic.abs_spec hinst
  cases hinst with
  | @mk A_in _ _ P_in absIds pipeIds _ _ hnodupReg hlen hlenPipe hnodupAbs
      hfreshAbs _ _ _ _ _ _ _ pipeChildTys outlEdgeTys noPureShr _ _ _ =>
    have hsub : ∀ ρ ∈ nestedInnerRegionsDagOf regions paramTys retTy, ρ ∈ regions :=
      fun _ h => (List.mem_filter.mp h).1
    have hnd_ni := nestedInnerRegionsDagOf_nodup hnodupReg paramTys retTy
    have hnd_waits : ∀ A ∈ buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy)
        absIds pipeIds (outerRegionsOfInnerDagTys paramTys retTy) outlives
        (fun _ => []) P_in
        (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
        pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr, A.waitsOn.Nodup :=
      fun _ hA => buildDagAbsList_waitsOn_nodup hlen hlenPipe hnodupAbs hnodupReg hnd_ni
        (fun ρ _ => outerRegionsOfInnerDagTys_nodup paramTys retTy ρ) hA
    have hwf_As : ({ env := ∅, abs := _ } : State).WaitsOnWF :=
      State.WaitsOnWF.of_dag_abs_props hspec.2.2.2.1 hspec.2.2.2.2.1 hnd_waits
    refine hwf.pushAbsList_fresh hwf_As (fun A hA => ?_)
    have hmem := (buildDagAbsList_nodup_absId regions (nestedInnerRegionsDagOf regions paramTys retTy)
      absIds pipeIds (outerRegionsOfInnerDagTys paramTys retTy) outlives
      (fun _ => []) P_in
      (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
      pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr
      hnodupReg hsub hnd_ni hlen hlenPipe hnodupAbs).2 A hA
    exact hfreshAbs A.absId hmem

theorem FinalSymDag.waitsOnWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω₁ : State}
    (hfin : FinalSymDag fd absIds A_ext Ω₀ Ω' Ω₁)
    (hlenAbs : absIds.length = fd.regions.length)
    (hndReg : fd.regions.Nodup)
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true) :
    Ω₁.WaitsOnWF := by
  have hspec := FinalSymDag.abs_spec hfin hlenAbs hndReg hwsDag
  have hnd_waits : ∀ A ∈ Ω₁.abs, A.waitsOn.Nodup := by
    cases hfin with
    | mk _ _ hlenPipe hnodupAll _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA_sig _ _ _ =>
      intro A hA
      rw [FunDecl.finalSymState_abs, hA_sig] at hA
      rcases List.mem_append.mp hA with hfin' | hstat
      · exact buildDagAbsList_waitsOn_nodup hlenAbs hlenPipe hnodupAll hndReg
          (fd.nestedInnerRegionsDag_nodup hndReg)
          (fun ρ _ => outerRegionsOfInnerDag_nodup fd.params fd.retTy ρ) hfin'
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; simp
  exact State.WaitsOnWF.of_abs_waitsOn_preserved
    (State.WaitsOnWF.of_dag_abs_props hspec.2.2.2.1 hspec.2.2.2.2.1 hnd_waits)
    (fun C hC => ⟨C, hC, rfl, rfl⟩) (fun C hC => ⟨C, hC, rfl⟩)

theorem FinalSymDagPanic.waitsOnWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω₁ : State}
    (hfin : FinalSymDagPanic fd absIds A_ext Ω₀ Ω' Ω₁)
    (hlenAbs : absIds.length = fd.regions.length)
    (hndReg : fd.regions.Nodup)
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true) :
    Ω₁.WaitsOnWF := by
  have hspec := FinalSymDagPanic.abs_spec hfin hlenAbs hndReg hwsDag
  have hnd_waits : ∀ A ∈ Ω₁.abs, A.waitsOn.Nodup := by
    cases hfin with
    | mk _ _ hlenPipe hnodupAll _ _ _ _ _ _ _ _ _ _ _ _ hA_sig _ _ =>
      intro A hA
      rw [FunDecl.finalSymState_abs, hA_sig] at hA
      exact buildDagAbsList_waitsOn_nodup hlenAbs hlenPipe hnodupAll hndReg
        (fd.nestedInnerRegionsDag_nodup hndReg)
        (fun ρ _ => outerRegionsOfInnerDag_nodup fd.params fd.retTy ρ) hA
  exact State.WaitsOnWF.of_abs_waitsOn_preserved
    (State.WaitsOnWF.of_dag_abs_props hspec.2.2.2.1 hspec.2.2.2.2.1 hnd_waits)
    (fun C hC => ⟨C, hC, rfl, rfl⟩) (fun C hC => ⟨C, hC, rfl⟩)

/-! ## 2. `ProjInputDag` / `ProjInputsDag` Witness & Helpers -/

theorem ProjInputDag.pipe_empty_of_canUnfoldShared {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω ρ allowAny v τ dirVals nestVals projs pipe)
    (hunf : τ.canUnfoldShared = Bool.true) :
    ∀ p ∈ pipe, False := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _
  | symProj _ _ _ _ _ | symProjInner _ _ _ _ =>
    intro p hp; cases hp
  | sharedNested _ hunf_in _ _ _ ih => exact ih hunf_in
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    intro p hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ih₀ hunf.1 p hp₀
    · exact ih₁ hunf.2 p hp₁
  | sumLeft _ _ _ | sumRight _ _ _ | mutNested _ _ _ _ =>
    simp [Ty.canUnfoldShared] at hunf

private theorem mem_collectNestedOuterRegionsDag_refMut {ρ ρ' : RegionVar} {τ_in : Ty}
    (hne : ρ' ≠ ρ) (hbor : τ_in.hasBorrows = Bool.true) (hshape : τ_in.nestedMutShapeOk = Bool.true)
    (hreg : τ_in.containsRegion ρ = Bool.true) :
    ρ' ∈ (Ty.refMut ρ' τ_in).collectNestedOuterRegionsDag ρ := by
  simp [Ty.collectNestedOuterRegionsDag, hne, hbor, hshape, hreg]

theorem ProjInputDag.pendingProjLoans_witness {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω ρ allowAny v τ dirVals nestVals projs pipe) {ℓ : Loan} {τ_in : Ty}
    {R : List RegionVar} (hp : AbsProj.pendingProjLoans ℓ τ_in R ∈ pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.nestedMutShapeOk = Bool.true ∧
    ∃ ρ' ∈ τ.allRegions, τ.containsRegion ρ' = Bool.true ∧ ρ' ∈ τ.collectNestedOuterRegionsDag ρ ∧
      ∀ {allowAny' dirVals' nestVals' projs' pipe'},
        ProjInputDag Ω ρ' allowAny' v τ dirVals' nestVals' projs' pipe' →
        Val.borrowMut ℓ (.ignored τ_in) ∈ dirVals' ++ nestVals' := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _
  | symProj _ _ _ _ _ | symProjInner _ _ _ _ => cases hp
  | sharedNested _ hunf _ _ hinner =>
    exact False.elim (hinner.pipe_empty_of_canUnfoldShared hunf _ hp)
  | pair h₀ h₁ ih₀ ih₁ =>
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨hb, hs, ρ', hρ', hcr, hcol, hmem⟩ := ih₀ hp₀
      refine ⟨hb, hs, ρ', List.mem_append_left _ hρ', by simp [Ty.containsRegion, hcr], by
        simp [Ty.collectNestedOuterRegionsDag, List.mem_eraseDups, List.mem_append, hcol],
        fun hp' => ?_⟩
      cases hp' with
      | ignore hno => simp [Ty.containsRegion, hcr] at hno
      | pair h₀' _ =>
        rcases List.mem_append.mp (hmem h₀') with hd | hn
        · exact List.mem_append_left _ (List.mem_append_left _ hd)
        · exact List.mem_append_right _ (List.mem_append_left _ hn)
    · obtain ⟨hb, hs, ρ', hρ', hcr, hcol, hmem⟩ := ih₁ hp₁
      refine ⟨hb, hs, ρ', List.mem_append_right _ hρ', by simp [Ty.containsRegion, hcr], by
        simp [Ty.collectNestedOuterRegionsDag, List.mem_eraseDups, List.mem_append, hcol],
        fun hp' => ?_⟩
      cases hp' with
      | ignore hno => simp [Ty.containsRegion, hcr] at hno
      | pair _ h₁' =>
        rcases List.mem_append.mp (hmem h₁') with hd | hn
        · exact List.mem_append_left _ (List.mem_append_right _ hd)
        · exact List.mem_append_right _ (List.mem_append_right _ hn)
  | sumLeft _ _ _ ih =>
    obtain ⟨hb, hs, ρ', hρ', hcr, hcol, hmem⟩ := ih hp
    refine ⟨hb, hs, ρ', List.mem_append_left _ hρ', by simp [Ty.containsRegion, hcr], by
      simp [Ty.collectNestedOuterRegionsDag, List.mem_eraseDups, List.mem_append, hcol],
      fun hp' => ?_⟩
    cases hp' with
    | ignore hno => simp [Ty.containsRegion, hcr] at hno
    | sumLeft hinner' => exact hmem hinner'
  | sumRight _ _ _ ih =>
    obtain ⟨hb, hs, ρ', hρ', hcr, hcol, hmem⟩ := ih hp
    refine ⟨hb, hs, ρ', List.mem_append_right _ hρ', by simp [Ty.containsRegion, hcr], by
      simp [Ty.collectNestedOuterRegionsDag, List.mem_eraseDups, List.mem_append, hcol],
      fun hp' => ?_⟩
    cases hp' with
    | ignore hno => simp [Ty.containsRegion, hcr] at hno
    | sumRight hinner' => exact hmem hinner'
  | @mutNested _ ℓ₀ v_in ρ'₀ τ₀ _ _ _ _ hbor hshape _ _ =>
    split at hp
    · rename_i hcond
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      simp only [List.mem_singleton] at hp
      cases hp
      refine ⟨hbor, hshape, ρ'₀, by simp [Ty.allRegions], by simp [Ty.containsRegion],
        mem_collectNestedOuterRegionsDag_refMut (Ne.symm hcond.1) hbor hshape hcond.2, fun {allowAny' _ _ _ _} hp' => ?_⟩
      cases hp' with
      | ignore hno => simp [Ty.containsRegion] at hno
      | «mut» _ => cases allowAny' <;> simp
      | mutNested => cases allowAny' <;> simp
    · cases hp

theorem ProjInputsDag.pendingProjLoans_witness {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty}
    {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsDag Ω ρ vs τs dirVals nestVals projs pipe) {ℓ : Loan} {τ_in : Ty}
    {R : List RegionVar} (hp : AbsProj.pendingProjLoans ℓ τ_in R ∈ pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.nestedMutShapeOk = Bool.true ∧
    ∃ τ ∈ τs, ∃ ρ' ∈ τ.allRegions, ρ' ∈ τ.collectNestedOuterRegionsDag ρ ∧
      ∀ {dirVals' nestVals' projs' pipe'},
        ProjInputsDag Ω ρ' vs τs dirVals' nestVals' projs' pipe' →
        Val.borrowMut ℓ (.ignored τ_in) ∈ dirVals' ++ nestVals' := by
  induction h with
  | nil => cases hp
  | @cons v₀ vs₀ τ₀ τs₀ _ _ _ _ _ _ _ _ hhd _ ih =>
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨hb, hs, ρ', hρ', _, hcol, hmem⟩ := hhd.pendingProjLoans_witness hp₀
      refine ⟨hb, hs, τ₀, .head _, ρ', hρ', hcol, fun h' => ?_⟩
      cases h' with
      | cons hhd' _ =>
        rcases List.mem_append.mp (hmem hhd') with hd | hn
        · exact List.mem_append_left _ (List.mem_append_left _ hd)
        · exact List.mem_append_right _ (List.mem_append_left _ hn)
    · obtain ⟨hb, hs, τ', hτ', ρ', hρ', hcol, hmem⟩ := ih hp₁
      refine ⟨hb, hs, τ', .tail _ hτ', ρ', hρ', hcol, fun h' => ?_⟩
      cases h' with
      | cons _ htl' =>
        rcases List.mem_append.mp (hmem htl') with hd | hn
        · exact List.mem_append_left _ (List.mem_append_right _ hd)
        · exact List.mem_append_right _ (List.mem_append_right _ hn)

/-! ## 3. `State.PendingProjWF` for `InitSymDag` & `InstSigDag` -/

theorem InitSymDag.pendingProjWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSymDag fd absIds A_ext paramVals Ω₀)
    (hparams_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) :
    Ω₀.PendingProjWF := by
  cases hinit with
  | @mk pipeIds A_out_params P_ext P_out_params _ A_in _ _ _ hlenAbs hlenPipe _ hext hparams
      _ _ hA_in _ hndReg _ _ _ hparamShape =>
    have hp_shape : ∀ p ∈ fd.params, p.2.staticShapeOk = Bool.true := fun p hp =>
      List.all_eq_true.mp hparamShape p.2 (List.mem_map_of_mem hp)
    have hcol_outer : ∀ (p : Var × Ty) (_ : p ∈ fd.params) {ρ₀ ρ' : RegionVar},
        ρ' ∈ p.2.collectNestedOuterRegionsDag ρ₀ → ρ' ∈ fd.outerRegionsOfInnerDag ρ₀ := by
      intro p hp ρ₀ ρ' hmem
      simp only [FunDecl.outerRegionsOfInnerDag, outerRegionsOfInnerDag, List.mem_eraseDups,
        List.mem_append]
      exact .inl (List.mem_flatMap.mpr ⟨p, hp, hmem⟩)
    have hmain_mem : ∀ ρ' ∈ fd.regions,
        ∃ M ∈ A_in,
          M.absId = (lookupDagAbsId? (absIds.zip fd.regions) ρ').getD 0 ∧
          (A_ext ρ').1 ++ (A_out_params ρ').1 = M.vals := by
      intro ρ' hρ'
      rw [hA_in]
      exact ⟨_, List.mem_append_left _ (buildDagAbsList_mem_main hρ'), rfl, rfl⟩
    have hloan_aux : ∀ A ∈ A_in, ∀ ℓ τ R,
        AbsProj.pendingProjLoans ℓ τ R ∈ A.projs →
        (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true) ∧
        (∃ B ∈ A_in, Val.borrowMut ℓ (.ignored τ) ∈ B.vals ∧ B.absId ∈ A.waitsOn) := by
      intro A hA ℓ τ R hp
      rw [hA_in] at hA
      rcases List.mem_append.mp hA with hA | hstat
      · rcases buildDagAbsList_mem_cases hA with ⟨ρ, _, _, rfl⟩ | ⟨ρ, _, rfl⟩
        · rcases List.mem_append.mp hp with hp_ext | hp_out
          · obtain ⟨hb, hs, p, hp_mem, ρ', hρ', hcol, hm⟩ := hext.pendingProjLoans_witness hp_ext
            have hne_st : ρ' ≠ staticRegion := fun he =>
              Ty.staticRegion_not_mem_collectNestedOuterRegionsDag ρ (hp_shape p hp_mem) (he ▸ hcol)
            have hρ'_reg := hparams_regs p hp_mem ρ' ((Ty.mem_nonStaticRegions_iff ρ' p.2).mpr ⟨hρ', hne_st⟩)
            obtain ⟨B, hB, hBid, hBvals⟩ := hmain_mem ρ' hρ'_reg
            obtain ⟨id_m, _, heq_m⟩ := lookupDagAbsId?_mem hlenAbs hndReg hρ'_reg
            refine ⟨⟨hb, hs⟩, B, hB, hBvals ▸ List.mem_append_left _ hm, ?_⟩
            dsimp only; rw [List.mem_filterMap]
            exact ⟨ρ', List.mem_filter.mpr ⟨hcol_outer p hp_mem hcol, List.contains_iff_mem.mpr hρ'_reg⟩,
              by rw [hBid, heq_m]; rfl⟩
          · have := hparams.pendingProjBorrows_only ρ _ hp_out
            simp [AbsProj.isPendingProjBorrows] at this
        · rcases List.mem_append.mp hp with hp_ext | hp_out
          · have := hext.main_no_pending ρ _ hp_ext
            simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
          · have := hparams.main_no_pending ρ _ hp_out
            simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
    have hbor_aux : ∀ A ∈ A_in, ∀ ℓ τ R,
        AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
        (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true) ∧
        ∃ B ∈ A_in, B.containsLoanMut ℓ = Bool.true := by
      intro A hA ℓ τ R hp
      rw [hA_in] at hA
      rcases List.mem_append.mp hA with hA | hstat
      · rcases buildDagAbsList_mem_cases hA with ⟨ρ, _, _, rfl⟩ | ⟨ρ, _, rfl⟩
        · rcases List.mem_append.mp hp with hp_ext | hp_out
          · have := hext.pendingProjLoans_only ρ _ hp_ext
            simp [AbsProj.isPendingProjLoans] at this
          · obtain ⟨hb, hs, p, hp_mem, ρ', hρ', hm⟩ := hparams.pendingProjBorrows_witness hp_out
            have hne_st : ρ' ≠ staticRegion := fun he => by
              subst he
              have hst_val := (hparams.staticRegion_spec hparamShape).2.2 _ hm
              simp [Val.isStaticAbsVal, hb] at hst_val
            have hρ'_reg := hparams_regs p hp_mem ρ' ((Ty.mem_nonStaticRegions_iff ρ' p.2).mpr ⟨hρ', hne_st⟩)
            obtain ⟨B, hB, _, hBvals⟩ := hmain_mem ρ' hρ'_reg
            exact ⟨⟨hb, hs⟩, B, hB, List.any_eq_true.mpr
              ⟨.loanMut ℓ τ, hBvals ▸ List.mem_append_right _ hm, by simp [Val.containsLoanMut]⟩⟩
        · rcases List.mem_append.mp hp with hp_ext | hp_out
          · have := hext.main_no_pending ρ _ hp_ext
            simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
          · have := hparams.main_no_pending ρ _ hp_out
            simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
    exact {
      loan_ty := fun A hA ℓ τ R hp => by
        rw [FunDecl.initSymState_abs] at hA; exact (hloan_aux A hA ℓ τ R hp).1
      loan_borrow := fun A hA ℓ τ R hp => by
        rw [FunDecl.initSymState_abs] at hA
        obtain ⟨B, hB, hv, hw⟩ := (hloan_aux A hA ℓ τ R hp).2
        exact ⟨B, by rw [FunDecl.initSymState_abs]; exact hB, hv, hw⟩
      borrow_ty := fun A hA ℓ τ R hp => by
        rw [FunDecl.initSymState_abs] at hA; exact (hbor_aux A hA ℓ τ R hp).1
      borrow_loan := fun A hA ℓ τ R hp => by
        rw [FunDecl.initSymState_abs] at hA
        obtain ⟨B, hB, hc⟩ := (hbor_aux A hA ℓ τ R hp).2
        exact .inr ⟨B, by rw [FunDecl.initSymState_abs]; exact hB, hc⟩
    }

theorem InstSigDag.preserves_pendingProjWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out)
    (hwf : Ω.PendingProjWF)
    (hparams_regs : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ regions)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions) :
    (Ω.pushAbsList As).PendingProjWF := by
  have hkeep_lm : ∀ {ℓ}, Ω.containsLoanMut ℓ → (Ω.pushAbsList As).containsLoanMut ℓ := by
    rintro ℓ (⟨id, z, hid, hz⟩ | ⟨B, hB, hz⟩)
    · exact .inl ⟨id, z, hid, hz⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hz⟩
  cases hinst with
  | @mk A_in A_out A_in_dir A_in_nest P_in P_out absIds pipeIds _ _ _ hndReg hlen _ _ _ _
      hin hA_in_vals hout _ _ _ _ _ _ pipeChildTys outerEdgeTys outlEdgeTys noPureShr
      _ _ _ _ hparamShape hretShape =>
    let As' := buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
      (outerRegionsOfInnerDagTys paramTys retTy) outlives
      (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
      (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
      pipeChildTys outerEdgeTys outlEdgeTys noPureShr
    have hmain_mem : ∀ ρ' ∈ regions,
        ∃ M ∈ As',
          M.absId = (lookupDagAbsId? (absIds.zip regions) ρ').getD 0 ∧
          (A_in ρ').1 ++ (A_out ρ').1 = M.vals := fun ρ' hρ' =>
      ⟨_, buildDagAbsList_mem_main hρ', rfl, rfl⟩
    have hcol_outer : ∀ (τ₀ : Ty) (_ : τ₀ ∈ paramTys) {ρ₀ ρ' : RegionVar},
        ρ' ∈ τ₀.collectNestedOuterRegionsDag ρ₀ → ρ' ∈ outerRegionsOfInnerDagTys paramTys retTy ρ₀ := by
      intro τ₀ hτ₀ ρ₀ ρ' hmem
      simp only [outerRegionsOfInnerDagTys, outerRegionsOfInnerDag, List.mem_eraseDups, List.mem_append]
      exact .inl (List.mem_flatMap.mpr ⟨("", τ₀), List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩, hmem⟩)
    have hAs_spec : ∀ A ∈ As', ∀ ℓ τ R,
        (AbsProj.pendingProjLoans ℓ τ R ∈ A.projs →
          (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true) ∧
          ∃ B ∈ As', Val.borrowMut ℓ (.ignored τ) ∈ B.vals ∧ B.absId ∈ A.waitsOn) ∧
        (AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
          (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true) ∧
          ∃ B ∈ As', B.containsLoanMut ℓ = Bool.true) := by
      intro A hA ℓ τ R
      rcases buildDagAbsList_mem_cases hA with ⟨ρ, hρ, _, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · constructor
        · intro hp
          rcases List.mem_append.mp hp with hp_in | hp_out
          · obtain ⟨hb, hs, τ₀, hτ₀, ρ', hρ', hcol, hwit⟩ := (hin ρ hρ).pendingProjLoans_witness hp_in
            have hne_st : ρ' ≠ staticRegion := fun he =>
              Ty.staticRegion_not_mem_collectNestedOuterRegionsDag ρ
                (List.all_eq_true.mp hparamShape τ₀ hτ₀) (he ▸ hcol)
            have hρ'_reg := hparams_regs τ₀ hτ₀ ρ' ((Ty.mem_nonStaticRegions_iff ρ' τ₀).mpr ⟨hρ', hne_st⟩)
            obtain ⟨B, hB, hBid, hBvals⟩ := hmain_mem ρ' hρ'_reg
            obtain ⟨id_m, _, heq_m⟩ := lookupDagAbsId?_mem hlen hndReg hρ'_reg
            refine ⟨⟨hb, hs⟩, B, hB,
              hBvals ▸ List.mem_append_left _ (hA_in_vals ρ' hρ'_reg ▸ hwit (hin ρ' hρ'_reg)), ?_⟩
            dsimp only; rw [List.mem_filterMap]
            exact ⟨ρ', List.mem_filter.mpr ⟨hcol_outer τ₀ hτ₀ hcol, List.contains_iff_mem.mpr hρ'_reg⟩,
              by rw [hBid, heq_m]; rfl⟩
          · have := hout.pendingProjBorrows_only ρ _ hp_out
            simp [AbsProj.isPendingProjBorrows] at this
        · intro hp
          rcases List.mem_append.mp hp with hp_in | hp_out
          · have := (hin ρ hρ).pipe_pendingProjLoans_only _ hp_in
            simp [AbsProj.isPendingProjLoans] at this
          · obtain ⟨hb, hs, ρ', hρ', hm⟩ := hout.pendingProjBorrows_witness hp_out
            have hne_st : ρ' ≠ staticRegion := fun he => by
              subst he
              have hst_val := (hout.staticRegion_spec hretShape).2.2 _ hm
              simp [Val.isStaticAbsVal, hb] at hst_val
            have hρ'_reg := hret_regs ρ' ((Ty.mem_nonStaticRegions_iff ρ' retTy).mpr ⟨hρ', hne_st⟩)
            obtain ⟨B, hB, _, hBvals⟩ := hmain_mem ρ' hρ'_reg
            exact ⟨⟨hb, hs⟩, B, hB, List.any_eq_true.mpr
              ⟨.loanMut ℓ τ, hBvals ▸ List.mem_append_right _ hm, by simp [Val.containsLoanMut]⟩⟩
      · constructor
        · intro hp
          rcases List.mem_append.mp hp with hp_in | hp_out
          · have := (hin ρ hρ).main_no_pending _ hp_in
            simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
          · have := hout.main_no_pending ρ _ hp_out
            simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
        · intro hp
          rcases List.mem_append.mp hp with hp_in | hp_out
          · have := (hin ρ hρ).main_no_pending _ hp_in
            simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
          · have := hout.main_no_pending ρ _ hp_out
            simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
    exact {
      loan_ty := fun A hA ℓ τ R hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hwf.loan_ty A hΩ ℓ τ R hp
        · rcases List.mem_append.mp hAs with hfin | hstat
          · exact (hAs_spec A hfin ℓ τ R).1 hp |>.1
          · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
      loan_borrow := fun A hA ℓ τ R hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · obtain ⟨B, hB, hv, hw⟩ := hwf.loan_borrow A hΩ ℓ τ R hp
          exact ⟨B, List.mem_append_left _ hB, hv, hw⟩
        · rcases List.mem_append.mp hAs with hfin | hstat
          · obtain ⟨B, hB, hv, hw⟩ := (hAs_spec A hfin ℓ τ R).1 hp |>.2
            exact ⟨B, List.mem_append_right _ (List.mem_append_left _ hB), hv, hw⟩
          · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
      borrow_ty := fun A hA ℓ τ R hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hwf.borrow_ty A hΩ ℓ τ R hp
        · rcases List.mem_append.mp hAs with hfin | hstat
          · exact (hAs_spec A hfin ℓ τ R).2 hp |>.1
          · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
      borrow_loan := fun A hA ℓ τ R hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hkeep_lm (hwf.borrow_loan A hΩ ℓ τ R hp)
        · rcases List.mem_append.mp hAs with hfin | hstat
          · obtain ⟨B, hB, hc⟩ := (hAs_spec A hfin ℓ τ R).2 hp |>.2
            exact .inr ⟨B, List.mem_append_right _ (List.mem_append_left _ hB), hc⟩
          · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
    }

theorem InstSigDagPanic.preserves_pendingProjWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs}
    (hinst : InstSigDagPanic Ω regions paramTys argVals retTy outlives As)
    (hwf : Ω.PendingProjWF)
    (hparams_regs : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ regions) :
    (Ω.pushAbsList As).PendingProjWF := by
  have hkeep_lm : ∀ {ℓ}, Ω.containsLoanMut ℓ → (Ω.pushAbsList As).containsLoanMut ℓ := by
    rintro ℓ (⟨id, z, hid, hz⟩ | ⟨B, hB, hz⟩)
    · exact .inl ⟨id, z, hid, hz⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hz⟩
  cases hinst with
  | @mk A_in A_in_dir A_in_nest P_in absIds pipeIds _ _ hndReg hlen _ _ _ _
      hin hA_in_vals _ _ _ _ pipeChildTys outlEdgeTys noPureShr _ hparamShape _ =>
    let As' := buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
      (outerRegionsOfInnerDagTys paramTys retTy) outlives
      (fun _ => []) P_in
      (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
      pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr
    have hmain_mem : ∀ ρ' ∈ regions,
        ∃ M ∈ As',
          M.absId = (lookupDagAbsId? (absIds.zip regions) ρ').getD 0 ∧
          (A_in ρ').1 = M.vals := fun ρ' hρ' =>
      ⟨_, buildDagAbsList_mem_main hρ', rfl, rfl⟩
    have hcol_outer : ∀ (τ₀ : Ty) (_ : τ₀ ∈ paramTys) {ρ₀ ρ' : RegionVar},
        ρ' ∈ τ₀.collectNestedOuterRegionsDag ρ₀ → ρ' ∈ outerRegionsOfInnerDagTys paramTys retTy ρ₀ := by
      intro τ₀ hτ₀ ρ₀ ρ' hmem
      simp only [outerRegionsOfInnerDagTys, outerRegionsOfInnerDag, List.mem_eraseDups, List.mem_append]
      exact .inl (List.mem_flatMap.mpr ⟨("", τ₀), List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩, hmem⟩)
    have hAs_spec : ∀ A ∈ As', ∀ ℓ τ R,
        (AbsProj.pendingProjLoans ℓ τ R ∈ A.projs →
          (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true) ∧
          ∃ B ∈ As', Val.borrowMut ℓ (.ignored τ) ∈ B.vals ∧ B.absId ∈ A.waitsOn) ∧
        (AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs → False) := by
      intro A hA ℓ τ R
      rcases buildDagAbsList_mem_cases hA with ⟨ρ, hρ, _, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · constructor
        · intro hp_in
          obtain ⟨hb, hs, τ₀, hτ₀, ρ', hρ', hcol, hwit⟩ := (hin ρ hρ).pendingProjLoans_witness hp_in
          have hne_st : ρ' ≠ staticRegion := fun he =>
            Ty.staticRegion_not_mem_collectNestedOuterRegionsDag ρ
              (List.all_eq_true.mp hparamShape τ₀ hτ₀) (he ▸ hcol)
          have hρ'_reg := hparams_regs τ₀ hτ₀ ρ' ((Ty.mem_nonStaticRegions_iff ρ' τ₀).mpr ⟨hρ', hne_st⟩)
          obtain ⟨B, hB, hBid, hBvals⟩ := hmain_mem ρ' hρ'_reg
          obtain ⟨id_m, _, heq_m⟩ := lookupDagAbsId?_mem hlen hndReg hρ'_reg
          refine ⟨⟨hb, hs⟩, B, hB,
            hBvals ▸ (hA_in_vals ρ' hρ'_reg ▸ hwit (hin ρ' hρ'_reg)), ?_⟩
          dsimp only; rw [List.mem_filterMap]
          exact ⟨ρ', List.mem_filter.mpr ⟨hcol_outer τ₀ hτ₀ hcol, List.contains_iff_mem.mpr hρ'_reg⟩,
            by rw [hBid, heq_m]; rfl⟩
        · intro hp_in
          have := (hin ρ hρ).pipe_pendingProjLoans_only _ hp_in
          simp [AbsProj.isPendingProjLoans] at this
      · constructor
        · intro hp_in
          have := (hin ρ hρ).main_no_pending _ hp_in
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
        · intro hp_in
          have := (hin ρ hρ).main_no_pending _ hp_in
          simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
    exact {
      loan_ty := fun A hA ℓ τ R hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hwf.loan_ty A hΩ ℓ τ R hp
        · exact (hAs_spec A hAs ℓ τ R).1 hp |>.1
      loan_borrow := fun A hA ℓ τ R hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · obtain ⟨B, hB, hv, hw⟩ := hwf.loan_borrow A hΩ ℓ τ R hp
          exact ⟨B, List.mem_append_left _ hB, hv, hw⟩
        · obtain ⟨B, hB, hv, hw⟩ := (hAs_spec A hAs ℓ τ R).1 hp |>.2
          exact ⟨B, List.mem_append_right _ hB, hv, hw⟩
      borrow_ty := fun A hA ℓ τ R hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hwf.borrow_ty A hΩ ℓ τ R hp
        · exact False.elim ((hAs_spec A hAs ℓ τ R).2 hp)
      borrow_loan := fun A hA ℓ τ R hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hkeep_lm (hwf.borrow_loan A hΩ ℓ τ R hp)
        · exact False.elim ((hAs_spec A hAs ℓ τ R).2 hp)
    }

/-! ## 4. `State.PendingProjSlotWF` for `InitSymDag` & `InstSigDag` -/

private def AbsProj.pipeLoanDisjDag (p q : AbsProj) : Prop :=
  ∀ ℓ : Loan, p.containsLoan ℓ = Bool.true → q.containsLoan ℓ = Bool.false

private theorem filterMap_nodup_of_pairwise_pipeLoanDisjDag {α : Type _}
    (f : AbsProj → Option α)
    (hf : ∀ {p q a b}, f p = some a → f q = some b → a = b →
      ∃ ℓ, p.containsLoan ℓ = Bool.true ∧ q.containsLoan ℓ = Bool.true)
    {ps : List AbsProj} (hpw : ps.Pairwise AbsProj.pipeLoanDisjDag) :
    (ps.filterMap f).Nodup := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.filterMap_cons]
    cases hfp : f p with
    | none => exact ih hpw.2
    | some a =>
      refine List.nodup_cons.mpr ⟨fun ha => ?_, ih hpw.2⟩
      obtain ⟨q, hq, hfq⟩ := List.mem_filterMap.mp ha
      obtain ⟨ℓ, hpl, hql⟩ := hf hfp hfq rfl
      have hfalse := hpw.1 q hq ℓ hpl
      rw [hql] at hfalse; cases hfalse

private theorem pendingProjLoans_regions_sublist_of_pairwiseDag {ρ : RegionVar} {ps : List AbsProj}
    (hpw : ps.Pairwise AbsProj.pipeLoanDisjDag)
    (hreg : ∀ p ∈ ps, ∀ ℓ τ R, p = AbsProj.pendingProjLoans ℓ τ R → R = [ρ]) (ℓ : Loan) :
    ((ps.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Sublist [ρ] := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.filter_cons]
    cases hcond : (p.isPendingProjLoans && p.containsLoan ℓ)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hpw.2 (fun q hq => hreg q (List.mem_cons_of_mem _ hq))
    · simp only [↓reduceIte, Bool.and_eq_true] at hcond ⊢
      have hnil : ps.filter (fun q => q.isPendingProjLoans && q.containsLoan ℓ) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        simp [hpw.1 q hq ℓ hcond.2]
      rw [List.flatMap_cons, hnil, List.flatMap_nil, List.append_nil]
      cases hp : p with
      | pendingProjLoans ℓ₀ τ₀ R₀ =>
        have hR : R₀ = [ρ] := hreg p List.mem_cons_self ℓ₀ τ₀ R₀ hp
        subst hR; simp [AbsProj.regions]
      | _ => simp [hp, AbsProj.isPendingProjLoans] at hcond

private theorem pendingProjLoansSlotData?_nodup_of_pairwiseDag {ps : List AbsProj}
    (hpw : ps.Pairwise AbsProj.pipeLoanDisjDag) :
    (ps.filterMap AbsProj.pendingProjLoansSlotData?).Nodup :=
  filterMap_nodup_of_pairwise_pipeLoanDisjDag AbsProj.pendingProjLoansSlotData? (fun {p q a b} hp hq hab => by
    cases p <;> simp only [AbsProj.pendingProjLoansSlotData?] at hp <;> try cases hp
    cases q <;> simp only [AbsProj.pendingProjLoansSlotData?] at hq <;> try cases hq
    rename_i ℓ₁ τ₁ R₁ ℓ₂ τ₂ R₂
    cases h₁ : giveBackDataTy? R₁ τ₁ <;> simp [h₁] at hp
    cases h₂ : giveBackDataTy? R₂ τ₂ <;> simp [h₂] at hq
    cases hp; cases hq; cases hab
    exact ⟨ℓ₁, by simp [AbsProj.containsLoan], by simp [AbsProj.containsLoan]⟩) hpw

private theorem pendingProjBorrowsSlotData?_nodup_of_pairwiseDag {ps : List AbsProj}
    (hpw : ps.Pairwise AbsProj.pipeLoanDisjDag) :
    (ps.filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup :=
  filterMap_nodup_of_pairwise_pipeLoanDisjDag AbsProj.pendingProjBorrowsSlotData? (fun {p q a b} hp hq hab => by
    cases p <;> simp only [AbsProj.pendingProjBorrowsSlotData?] at hp <;> try cases hp
    cases q <;> simp only [AbsProj.pendingProjBorrowsSlotData?] at hq <;> try cases hq
    rename_i ℓ₁ τ₁ R₁ ℓ₂ τ₂ R₂
    cases h₁ : giveBackDataTy? R₁ τ₁ <;> simp [h₁] at hp
    cases h₂ : giveBackDataTy? R₂ τ₂ <;> simp [h₂] at hq
    cases hp; cases hq; cases hab
    exact ⟨ℓ₁, by simp [AbsProj.containsLoan], by simp [AbsProj.containsLoan]⟩) hpw

private theorem InitExternDag.pipe_slot_spec {Ω : State} {τ : Ty}
    {A_main : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : InitExternDag Ω τ A_main P) (ρ : RegionVar) :
    (∀ p ∈ P ρ, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [ρ] ∧ τ_in.noRefInRef = Bool.true) ∧
    (P ρ).Pairwise AbsProj.pipeLoanDisjDag := by
  induction h with
  | symbolic _ | shared _ _ | sharedOpaque _ _ _ _ _ | «mut» _ _ | symProj _ _ _ _ _ => simp
  | sharedUnfold _ _ _ _ _ ih => exact ih
  | pair _ _ hdisjLoan _ ih₀ ih₁ =>
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨ih₀.2, ih₁.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ih₀.1 p hp₀
      · exact ih₁.1 p hp₁
    · exact Bool.eq_false_iff.mpr fun hql =>
        (hdisjLoan ℓ (.inr ⟨ρ, p, hp, hpl⟩)).2 ⟨ρ, q, hq, hql⟩
  | @refMutNested ρ' τ_in ℓ_ext _ _ _ _ _ _ hnoRef =>
    dsimp only; split
    · refine ⟨fun p hp => ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton.mp hp]
      exact ⟨ℓ_ext, τ_in, rfl, hnoRef⟩
    · simp

private theorem InitExternDagList.pipe_slot_spec {Ω : State} {τs : List Ty}
    {A_main : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : InitExternDagList Ω τs A_main P) (ρ : RegionVar) :
    (∀ p ∈ P ρ, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [ρ] ∧ τ_in.noRefInRef = Bool.true) ∧
    (P ρ).Pairwise AbsProj.pipeLoanDisjDag := by
  induction h with
  | nil => simp
  | cons hh _ hdisjLoan _ ih =>
    have h0 := hh.pipe_slot_spec ρ
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨h0.2, ih.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact h0.1 p hp₀
      · exact ih.1 p hp₁
    · exact Bool.eq_false_iff.mpr fun hql =>
        (hdisjLoan ℓ (.inr ⟨ρ, p, hp, hpl⟩)).2 ⟨ρ, q, hq, hql⟩

private theorem ProjOutputDag.pipe_slot_spec {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputDag Ω τ v A_main P) (ρ : RegionVar) :
    (∀ p ∈ P ρ, p.isPendingProjBorrows = Bool.true) ∧
    (P ρ).Pairwise AbsProj.pipeLoanDisjDag := by
  induction h with
  | symbolic _ _ | shared _ _ _ _ _ | «mut» _ _ _ | symProj _ _ _ _ _ => simp
  | sharedUnfold _ _ _ _ _ ih => exact ih
  | pair _ _ hdisj ih₀ ih₁ =>
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨ih₀.2, ih₁.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ih₀.1 p hp₀
      · exact ih₁.1 p hp₁
    · exact Bool.eq_false_iff.mpr fun hql =>
        (hdisj.2 ℓ (.inr (.inr ⟨ρ, p, hp, hpl⟩))).2.2 ⟨ρ, q, hq, hql⟩
  | refMutNested _ _ _ _ _ _ =>
    dsimp only; split
    · refine ⟨fun p hp => by rw [List.mem_singleton.mp hp]; rfl, List.pairwise_singleton _ _⟩
    · simp

private theorem ProjOutputDagList.pipe_slot_spec {Ω : State} {τs : List Ty} {vs : List Val}
    {A_main : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputDagList Ω τs vs A_main P) (ρ : RegionVar) :
    (∀ p ∈ P ρ, p.isPendingProjBorrows = Bool.true) ∧
    (P ρ).Pairwise AbsProj.pipeLoanDisjDag := by
  induction h with
  | nil => simp
  | cons hh _ hdisj ih =>
    have h0 := hh.pipe_slot_spec ρ
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨h0.2, ih.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact h0.1 p hp₀
      · exact ih.1 p hp₁
    · exact Bool.eq_false_iff.mpr fun hql =>
        (hdisj.2 ℓ (.inr (.inr ⟨ρ, p, hp, hpl⟩))).2.2 ⟨ρ, q, hq, hql⟩

private theorem ProjInputDag.pipe_slot_spec {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω ρ allowAny v τ dirVals nestVals projs pipe)
    (huniq : ∀ ℓ, v.countBorrowMut ℓ ≤ 1) (hnoRef : τ.noRefInRef = Bool.true) :
    (∀ p ∈ pipe, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [ρ] ∧
      τ_in.noRefInRef = Bool.true ∧ v.containsBorrowMut ℓ = Bool.true) ∧
    pipe.Pairwise AbsProj.pipeLoanDisjDag := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _
  | symProj _ _ _ _ _ | symProjInner _ _ _ _ => simp
  | sharedNested _ hunf _ _ hinner =>
    rw [List.eq_nil_iff_forall_not_mem.mpr (hinner.pipe_empty_of_canUnfoldShared hunf)]
    simp
  | @pair _ v₀ v₁ τ₀ τ₁ _ _ _ _ _ _ _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef
    have hu₀ : ∀ ℓ, v₀.countBorrowMut ℓ ≤ 1 := fun ℓ => by
      have := huniq ℓ; simp only [Val.countBorrowMut] at this; omega
    have hu₁ : ∀ ℓ, v₁.countBorrowMut ℓ ≤ 1 := fun ℓ => by
      have := huniq ℓ; simp only [Val.countBorrowMut] at this; omega
    have h0 := ih₀ hu₀ hnoRef.1
    have h1 := ih₁ hu₁ hnoRef.2
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨h0.2, h1.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · obtain ⟨ℓ, τ_in, rfl, hnr, hbm⟩ := h0.1 p hp₀
        exact ⟨ℓ, τ_in, rfl, hnr, by simp [Val.containsBorrowMut, hbm]⟩
      · obtain ⟨ℓ, τ_in, rfl, hnr, hbm⟩ := h1.1 p hp₁
        exact ⟨ℓ, τ_in, rfl, hnr, by simp [Val.containsBorrowMut, hbm]⟩
    · obtain ⟨ℓp, τp, hp_eq, _, hbm0⟩ := h0.1 p hp
      obtain ⟨ℓq, τq, hq_eq, _, hbm1⟩ := h1.1 q hq
      rw [hp_eq] at hpl; rw [hq_eq]
      simp only [AbsProj.containsLoan, beq_iff_eq] at hpl ⊢
      exact beq_false_of_ne fun heq => by
        have hpeq : ℓq = ℓp := heq.symm.trans hpl
        rw [hpeq] at hbm1
        have hc0 := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbm0
        have hc1 := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbm1
        have htot := huniq ℓp
        simp only [Val.countBorrowMut] at htot; omega
  | sumLeft _ _ _ ih =>
    simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef
    simpa [Val.countBorrowMut, Val.containsBorrowMut] using ih huniq hnoRef.1
  | sumRight _ _ _ ih =>
    simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef
    simpa [Val.countBorrowMut, Val.containsBorrowMut] using ih huniq hnoRef.2
  | @mutNested _ ℓ v_in ρ' τ_in _ _ _ _ _ _ _ _ =>
    simp only [Ty.noRefInRef] at hnoRef
    split
    · refine ⟨fun p hp => ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton.mp hp]
      exact ⟨ℓ, τ_in, rfl, hnoRef, by simp [Val.containsBorrowMut]⟩
    · simp

private theorem listSumCnt_elem_le_dag (f : Val → Nat) (w : Val) (vs : List Val)
    (hw : w ∈ vs) : f w ≤ listSumCnt f vs := by
  induction vs with
  | nil => cases hw
  | cons x xs ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hw with rfl | hxs
    · omega
    · have := ih hxs; simp only [listSumCnt] at this; omega

private theorem ProjInputsDag.pipe_slot_spec {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty}
    {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsDag Ω ρ vs τs dirVals nestVals projs pipe)
    (huniq : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) vs ≤ 1)
    (hnoRef : ∀ τ ∈ τs, τ.noRefInRef = Bool.true) :
    (∀ p ∈ pipe, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [ρ] ∧
      τ_in.noRefInRef = Bool.true ∧ ∃ v ∈ vs, v.containsBorrowMut ℓ = Bool.true) ∧
    pipe.Pairwise AbsProj.pipeLoanDisjDag := by
  induction h with
  | nil => simp
  | @cons v vs τ τs _ _ _ _ _ _ _ _ hhd _ ih =>
    have hu_hd : ∀ ℓ, v.countBorrowMut ℓ ≤ 1 := fun ℓ => by
      have := huniq ℓ; simp only [listSumCnt, List.map_cons, List.sum_cons] at this; omega
    have hu_tl : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) vs ≤ 1 := fun ℓ => by
      have := huniq ℓ; simp only [listSumCnt, List.map_cons, List.sum_cons] at this ⊢; omega
    have h0 := hhd.pipe_slot_spec hu_hd (hnoRef τ List.mem_cons_self)
    have h1 := ih hu_tl (fun τ' hτ' => hnoRef τ' (List.mem_cons_of_mem _ hτ'))
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨h0.2, h1.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · obtain ⟨ℓ, τ_in, rfl, hnr, hbm⟩ := h0.1 p hp₀
        exact ⟨ℓ, τ_in, rfl, hnr, v, List.mem_cons_self, hbm⟩
      · obtain ⟨ℓ, τ_in, rfl, hnr, w, hw, hbm⟩ := h1.1 p hp₁
        exact ⟨ℓ, τ_in, rfl, hnr, w, List.mem_cons_of_mem _ hw, hbm⟩
    · obtain ⟨ℓp, τp, hp_eq, _, hbm0⟩ := h0.1 p hp
      obtain ⟨ℓq, τq, hq_eq, _, w, hw, hbm1⟩ := h1.1 q hq
      rw [hp_eq] at hpl; rw [hq_eq]
      simp only [AbsProj.containsLoan, beq_iff_eq] at hpl ⊢
      exact beq_false_of_ne fun heq => by
        have hpeq : ℓq = ℓp := heq.symm.trans hpl
        rw [hpeq] at hbm1
        have hc0 := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbm0
        have hc1 := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbm1
        have hws := listSumCnt_elem_le_dag (Val.countBorrowMut ℓp) w vs hw
        simp only [listSumCnt] at hws
        have htot := huniq ℓp
        simp only [listSumCnt, List.map_cons, List.sum_cons] at htot; omega

private theorem buildDagAbsList_pendingProjSlot_props
    (regions nestedInner : List RegionVar) (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar) (outlives : List (RegionVar × RegionVar))
    (pipeVals : RegionVar → List Val)
    (P_L P_R : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val)
    (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool := Bool.false)
    (hmain_np : ∀ ρ ∈ regions, ∀ p ∈ mainProjs ρ, p.isPending = Bool.false)
    (hPL_spec : ∀ ρ ∈ regions,
      (∀ p ∈ P_L ρ, ∃ ℓ τ, p = AbsProj.pendingProjLoans ℓ τ [ρ] ∧ τ.noRefInRef = Bool.true) ∧
      (P_L ρ).Pairwise AbsProj.pipeLoanDisjDag)
    (hPR_spec : ∀ ρ ∈ regions,
      (∀ p ∈ P_R ρ, p.isPendingProjBorrows = Bool.true) ∧
      (P_R ρ).Pairwise AbsProj.pipeLoanDisjDag) :
    let As := buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives pipeVals
      (fun ρ => P_L ρ ++ P_R ρ) mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    (∀ A ∈ As, A.pendingProjLoansData.Nodup) ∧
    (∀ A ∈ As, A.pendingProjBorrowsData.Nodup) ∧
    (∀ ℓ, (As.flatMap fun A =>
      (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Sublist regions) ∧
    (∀ ℓ, (∀ ρ ∈ regions, ∀ p ∈ P_L ρ, p.containsLoan ℓ = Bool.false) →
      (As.flatMap fun A =>
        (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = []) ∧
    (∀ A ∈ As, ∀ ℓ τ R, AbsProj.pendingProjLoans ℓ τ R ∈ A.projs → τ.noRefInRef = Bool.true) := by
  intro As
  have aux_np_loans : ∀ ps : List AbsProj, (∀ p ∈ ps, p.isPending = Bool.false) →
      ps.filterMap AbsProj.pendingProjLoansSlotData? = [] := fun ps hnp => by
    rw [List.filterMap_eq_nil_iff]
    intro p hp; have h := hnp p hp
    cases p <;> simp only [AbsProj.isPending] at h <;>
      first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjLoansSlotData?]
  have aux_np_borrows : ∀ ps : List AbsProj, (∀ p ∈ ps, p.isPending = Bool.false) →
      ps.filterMap AbsProj.pendingProjBorrowsSlotData? = [] := fun ps hnp => by
    rw [List.filterMap_eq_nil_iff]
    intro p hp; have h := hnp p hp
    cases p <;> simp only [AbsProj.isPending] at h <;>
      first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjBorrowsSlotData?]
  have aux_bor_loans : ∀ ps : List AbsProj, (∀ p ∈ ps, p.isPendingProjBorrows = Bool.true) →
      ps.filterMap AbsProj.pendingProjLoansSlotData? = [] := fun ps hpb => by
    rw [List.filterMap_eq_nil_iff]
    intro p hp; have h := hpb p hp
    cases p <;> simp_all [AbsProj.isPendingProjBorrows, AbsProj.pendingProjLoansSlotData?]
  have aux_loan_borrows : ∀ {ρ} {ps : List AbsProj},
      (∀ p ∈ ps, ∃ ℓ τ, p = AbsProj.pendingProjLoans ℓ τ [ρ] ∧ τ.noRefInRef = Bool.true) →
      ps.filterMap AbsProj.pendingProjBorrowsSlotData? = [] := fun hpl => by
    rw [List.filterMap_eq_nil_iff]
    intro p hp; obtain ⟨ℓ, τ, rfl, _⟩ := hpl p hp; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases buildDagAbsList_mem_cases hA with ⟨ρ, hρ, _, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · simp only [RegionAbs.pendingProjLoansData, List.filterMap_append,
        aux_bor_loans _ (hPR_spec ρ hρ).1, List.append_nil]
      exact pendingProjLoansSlotData?_nodup_of_pairwiseDag (hPL_spec ρ hρ).2
    · simp only [RegionAbs.pendingProjLoansData, aux_np_loans _ (hmain_np ρ hρ)]
      exact .nil
  · intro A hA
    rcases buildDagAbsList_mem_cases hA with ⟨ρ, hρ, _, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · simp only [RegionAbs.pendingProjBorrowsData, List.filterMap_append,
        aux_loan_borrows (hPL_spec ρ hρ).1, List.nil_append]
      exact pendingProjBorrowsSlotData?_nodup_of_pairwiseDag (hPR_spec ρ hρ).2
    · simp only [RegionAbs.pendingProjBorrowsData, aux_np_borrows _ (hmain_np ρ hρ)]
      exact .nil
  · intro ℓ
    have hsub : (As.flatMap fun A =>
        (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Sublist
        (regions.flatMap fun ρ => [ρ]) := by
      dsimp only [As, buildDagAbsList]
      rw [List.flatMap_assoc]
      have hsub_fm : ∀ {α β : Type} (f g : α → List β) (l : List α),
          (∀ x ∈ l, (f x).Sublist (g x)) → (l.flatMap f).Sublist (l.flatMap g) := by
        intro α β f g l hf; induction l with
        | nil => exact .slnil
        | cons x xs ih =>
          exact (hf x List.mem_cons_self).append
            (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))
      refine hsub_fm _ _ regions fun ρ hρ => ?_
      have hnil_main : ((mainProjs ρ).filter fun p => p.isPendingProjLoans && p.containsLoan ℓ) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp; have h := hmain_np ρ hρ p hp
        cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
      split
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hnil_main]
        have hnil_pr : ((P_R ρ).filter fun p => p.isPendingProjLoans && p.containsLoan ℓ) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp; have h := (hPR_spec ρ hρ).1 p hp
          cases p <;> simp_all [AbsProj.isPendingProjBorrows, AbsProj.isPendingProjLoans]
        rw [List.filter_append, hnil_pr, List.append_nil]
        exact pendingProjLoans_regions_sublist_of_pairwiseDag (hPL_spec ρ hρ).2
          (fun p hp ℓ₀ τ₀ R₀ hpe => by
            obtain ⟨_, _, rfl, _⟩ := (hPL_spec ρ hρ).1 p hp; cases hpe; rfl) ℓ
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hnil_main]
        exact List.nil_sublist _
    simpa [List.flatMap_singleton'] using hsub
  · intro ℓ hno
    rw [List.flatMap_eq_nil_iff]
    intro A hA
    rw [List.flatMap_eq_nil_iff]
    intro p hp
    simp only [List.mem_filter, Bool.and_eq_true] at hp
    rcases buildDagAbsList_mem_cases hA with ⟨ρ, hρ, _, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · rcases List.mem_append.mp hp.1 with hpL | hpR
      · have hfalse := hno ρ hρ p hpL; rw [hp.2.2] at hfalse; cases hfalse
      · have hb := (hPR_spec ρ hρ).1 p hpR
        cases p <;> simp_all [AbsProj.isPendingProjBorrows, AbsProj.isPendingProjLoans]
    · have hnp := hmain_np ρ hρ p hp.1
      cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
  · intro A hA ℓ τ R hp
    rcases buildDagAbsList_mem_cases hA with ⟨ρ, hρ, _, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · rcases List.mem_append.mp hp with hpL | hpR
      · obtain ⟨ℓ', τ', heq, hnr⟩ := (hPL_spec ρ hρ).1 _ hpL
        cases heq; exact hnr
      · have hb := (hPR_spec ρ hρ).1 _ hpR
        simp [AbsProj.isPendingProjBorrows] at hb
    · have := hmain_np ρ hρ _ hp
      simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this

theorem InitSymDag.pendingProjSlotWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSymDag fd absIds A_ext paramVals Ω₀) :
    Ω₀.PendingProjSlotWF := by
  cases hinit with
  | @mk pipeIds A_out_params P_ext P_out_params _ A_in staticId _ _ _ _ _ hext hparams
      _ _ hA_in _ hndReg _ _ _ _ =>
    have hprops := buildDagAbsList_pendingProjSlot_props fd.regions fd.nestedInnerRegionsDag
      absIds pipeIds fd.outerRegionsOfInnerDag fd.outlives (fun _ => []) P_ext P_out_params
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
      (fun ρ _ p hp => by
        rcases List.mem_append.mp hp with h₁ | h₂
        · exact hext.main_no_pending ρ p h₁
        · exact hparams.main_no_pending ρ p h₂)
      (fun ρ _ => hext.pipe_slot_spec ρ)
      (fun ρ _ => hparams.pipe_slot_spec ρ)
    exact {
      inSlotNodup := fun A hA => by
        rw [FunDecl.initSymState_abs, hA_in] at hA
        rcases List.mem_append.mp hA with hfin | hstat
        · exact hprops.1 A hfin
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; simp
      outSlotNodup := fun A hA => by
        rw [FunDecl.initSymState_abs, hA_in] at hA
        rcases List.mem_append.mp hA with hfin | hstat
        · exact hprops.2.1 A hfin
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; simp
      pendRegionsNodup := fun ℓ => by
        rw [FunDecl.initSymState_abs, hA_in, List.flatMap_append]
        have hst_nil : ((mkStaticOutAbs staticId (A_out_params staticRegion).1).flatMap fun A =>
            (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro A hA; obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA; rfl
        rw [hst_nil, List.append_nil]
        exact (hprops.2.2.1 ℓ).nodup hndReg
      loanNoRefInRef := fun A hA ℓ τ R hp => by
        rw [FunDecl.initSymState_abs, hA_in] at hA
        rcases List.mem_append.mp hA with hfin | hstat
        · exact hprops.2.2.2.2 A hfin ℓ τ R hp
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
    }

theorem InstSigDag.preserves_pendingProjSlotWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out)
    (hwf_pp : Ω.PendingProjWF) (hwf : Ω.PendingProjSlotWF)
    (hparams_noRef : ∀ τ ∈ paramTys, τ.noRefInRef = Bool.true)
    (harg_uniqBor : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) argVals ≤ 1)
    (harg_notInAbs : ∀ ℓ, (∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true) →
      ∀ B ∈ Ω.abs, B.containsBorrowMut ℓ = Bool.false) :
    (Ω.pushAbsList As).PendingProjSlotWF := by
  cases hinst with
  | @mk A_in A_out _ _ P_in P_out absIds pipeIds _ _ _ hndReg _ _ _ _ _ hin _ hout
      _ _ _ _ _ _ pipeChildTys outerEdgeTys outlEdgeTys noPureShr staticId _ _ _ _ _ =>
    have hprops := buildDagAbsList_pendingProjSlot_props regions
      (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
      (outerRegionsOfInnerDagTys paramTys retTy) outlives
      (fun _ => []) P_in P_out
      (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
      pipeChildTys outerEdgeTys outlEdgeTys noPureShr
      (fun ρ hρ p hp => by
        rcases List.mem_append.mp hp with h₁ | h₂
        · exact (hin ρ hρ).main_no_pending p h₁
        · exact hout.main_no_pending ρ p h₂)
      (fun ρ hρ =>
        let h := (hin ρ hρ).pipe_slot_spec harg_uniqBor hparams_noRef
        ⟨fun p hp => let ⟨ℓ, τ_in, heq, hnr, _⟩ := h.1 p hp; ⟨ℓ, τ_in, heq, hnr⟩, h.2⟩)
      (fun ρ _ => hout.pipe_slot_spec ρ)
    have hst_nil : ∀ ℓ, ((mkStaticOutAbs staticId (A_out staticRegion).1).flatMap fun A =>
        (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
      intro ℓ; rw [List.flatMap_eq_nil_iff]; intro A hA; obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA; rfl
    exact {
      inSlotNodup := fun A hA => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hwf.inSlotNodup A hΩ
        · rcases List.mem_append.mp hAs with hfin | hstat
          · exact hprops.1 A hfin
          · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; simp
      outSlotNodup := fun A hA => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hwf.outSlotNodup A hΩ
        · rcases List.mem_append.mp hAs with hfin | hstat
          · exact hprops.2.1 A hfin
          · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; simp
      pendRegionsNodup := fun ℓ => by
        simp only [State.pushAbsList, List.flatMap_append, hst_nil ℓ, List.append_nil]
        by_cases harg : ∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true
        · have hnoΩ : (Ω.abs.flatMap fun A =>
              (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro A hA
            rw [List.flatMap_eq_nil_iff]
            intro p hp
            simp only [List.mem_filter, Bool.and_eq_true] at hp
            cases hp0 : p with
            | pendingProjLoans ℓ₀ τ₀ R₀ =>
              simp only [hp0, AbsProj.containsLoan, beq_iff_eq] at hp
              subst hp0; cases hp.2.2
              obtain ⟨B, hB, hbm, _⟩ := hwf_pp.loan_borrow A hA ℓ τ₀ R₀ hp.1
              have hnot := harg_notInAbs ℓ harg B hB
              have htrue : B.containsBorrowMut ℓ = Bool.true :=
                List.any_eq_true.mpr ⟨_, hbm, by simp [Val.containsBorrowMut]⟩
              rw [htrue] at hnot; cases hnot
            | _ => simp [hp0, AbsProj.isPendingProjLoans] at hp
          rw [hnoΩ, List.nil_append]
          exact (hprops.2.2.1 ℓ).nodup hndReg
        · have hnoAs : ∀ ρ ∈ regions, ∀ p ∈ P_in ρ, p.containsLoan ℓ = Bool.false := fun ρ hρ p hp => by
            obtain ⟨ℓ', _, rfl, _, w, hw, hbm⟩ := ((hin ρ hρ).pipe_slot_spec harg_uniqBor hparams_noRef).1 p hp
            simp only [AbsProj.containsLoan]
            exact beq_false_of_ne fun he => harg ⟨w, hw, he ▸ hbm⟩
          rw [hprops.2.2.2.1 ℓ hnoAs, List.append_nil]
          exact hwf.pendRegionsNodup ℓ
      loanNoRefInRef := fun A hA ℓ τ R hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hwf.loanNoRefInRef A hΩ ℓ τ R hp
        · rcases List.mem_append.mp hAs with hfin | hstat
          · exact hprops.2.2.2.2 A hfin ℓ τ R hp
          · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hstat; cases hp
    }

theorem InstSigDagPanic.preserves_pendingProjSlotWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs}
    (hinst : InstSigDagPanic Ω regions paramTys argVals retTy outlives As)
    (hwf_pp : Ω.PendingProjWF) (hwf : Ω.PendingProjSlotWF)
    (hparams_noRef : ∀ τ ∈ paramTys, τ.noRefInRef = Bool.true)
    (harg_uniqBor : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) argVals ≤ 1)
    (harg_notInAbs : ∀ ℓ, (∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true) →
      ∀ B ∈ Ω.abs, B.containsBorrowMut ℓ = Bool.false) :
    (Ω.pushAbsList As).PendingProjSlotWF := by
  cases hinst with
  | @mk A_in _ _ P_in absIds pipeIds _ _ hndReg _ _ _ _ _ hin _ _ _ _ _
      pipeChildTys outlEdgeTys noPureShr _ _ _ =>
    have hprops := buildDagAbsList_pendingProjSlot_props regions
      (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
      (outerRegionsOfInnerDagTys paramTys retTy) outlives
      (fun _ => []) P_in (fun _ => [])
      (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
      pipeChildTys (fun _ _ => []) outlEdgeTys (noPureShr := noPureShr)
      (fun ρ hρ p hp => (hin ρ hρ).main_no_pending p hp)
      (fun ρ hρ =>
        let h := (hin ρ hρ).pipe_slot_spec harg_uniqBor hparams_noRef
        ⟨fun p hp => let ⟨ℓ, τ_in, heq, hnr, _⟩ := h.1 p hp; ⟨ℓ, τ_in, heq, hnr⟩, h.2⟩)
      (fun _ _ => ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩)
    have hP_eq : (fun ρ => P_in ρ ++ ([] : List AbsProj)) = P_in := by
      funext ρ; exact List.append_nil _
    dsimp only at hprops
    rw [hP_eq] at hprops
    exact {
      inSlotNodup := fun A hA => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hwf.inSlotNodup A hΩ
        · exact hprops.1 A hAs
      outSlotNodup := fun A hA => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hwf.outSlotNodup A hΩ
        · exact hprops.2.1 A hAs
      pendRegionsNodup := fun ℓ => by
        simp only [State.pushAbsList, List.flatMap_append]
        by_cases harg : ∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true
        · have hnoΩ : (Ω.abs.flatMap fun A =>
              (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro A hA
            rw [List.flatMap_eq_nil_iff]
            intro p hp
            simp only [List.mem_filter, Bool.and_eq_true] at hp
            cases hp0 : p with
            | pendingProjLoans ℓ₀ τ₀ R₀ =>
              simp only [hp0, AbsProj.containsLoan, beq_iff_eq] at hp
              subst hp0; cases hp.2.2
              obtain ⟨B, hB, hbm, _⟩ := hwf_pp.loan_borrow A hA ℓ τ₀ R₀ hp.1
              have hnot := harg_notInAbs ℓ harg B hB
              have htrue : B.containsBorrowMut ℓ = Bool.true :=
                List.any_eq_true.mpr ⟨_, hbm, by simp [Val.containsBorrowMut]⟩
              rw [htrue] at hnot; cases hnot
            | _ => simp [hp0, AbsProj.isPendingProjLoans] at hp
          rw [hnoΩ, List.nil_append]
          exact (hprops.2.2.1 ℓ).nodup hndReg
        · have hnoAs : ∀ ρ ∈ regions, ∀ p ∈ P_in ρ, p.containsLoan ℓ = Bool.false := fun ρ hρ p hp => by
            obtain ⟨ℓ', _, rfl, _, w, hw, hbm⟩ := ((hin ρ hρ).pipe_slot_spec harg_uniqBor hparams_noRef).1 p hp
            simp only [AbsProj.containsLoan]
            exact beq_false_of_ne fun he => harg ⟨w, hw, he ▸ hbm⟩
          rw [hprops.2.2.2.1 ℓ hnoAs, List.append_nil]
          exact hwf.pendRegionsNodup ℓ
      loanNoRefInRef := fun A hA ℓ τ R hp => by
        rcases List.mem_append.mp hA with hΩ | hAs
        · exact hwf.loanNoRefInRef A hΩ ℓ τ R hp
        · exact hprops.2.2.2.2 A hAs ℓ τ R hp
    }

/-! ## 5. `State.PendingProjWF` Across `ReorgITreeM` DAG Rules -/

private theorem State.update_preserves_borrowMut_ignored_dag {Ω Ω' : State} {h : Hole} {u w : Val}
    {ℓ' : Loan} {τ' : Ty}
    (huniq : h.UniqueAbsIn Ω) (hlook : Ω.lookup h = some u)
    (hne₁ : u ≠ .borrowMut ℓ' (.ignored τ')) (hne₂ : u ≠ .ignored τ')
    (hupd : Ω.update h w = some Ω')
    {B : RegionAbs} (hB : B ∈ Ω.abs) (hbm : Val.borrowMut ℓ' (.ignored τ') ∈ B.vals) :
    ∃ B' ∈ Ω'.abs, B'.absId = B.absId ∧ B'.waitsOn = B.waitsOn ∧
      Val.borrowMut ℓ' (.ignored τ') ∈ B'.vals := by
  induction h generalizing Ω Ω' u w with
  | id id₀ =>
    cases hupd
    exact ⟨B, hB, rfl, rfl, hbm⟩
  | abs absId idx =>
    dsimp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => rw [hfind] at hupd; cases hupd
    | some A =>
      rw [hfind] at hupd
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd
        cases hupd
        refine ⟨if B.absId == absId then { B with vals := A.vals.set idx w } else B,
          List.mem_map.mpr ⟨B, hB, rfl⟩, by split <;> rfl, by split <;> rfl, ?_⟩
        by_cases he : (B.absId == absId) = Bool.true
        · simp only [he, ↓reduceIte]
          have hBA : B = A := eq_of_find?_of_countP_le_one hfind huniq hB he
          subst hBA
          obtain ⟨j, hj, hval⟩ := List.getElem_of_mem hbm
          have hlookup_u : B.vals[idx] = u := by
            simp only [State.lookup, hfind] at hlook
            simpa [hlt] using hlook
          have hne_idx : j ≠ idx := fun hji => by subst hji; exact hne₁ (hlookup_u.symm.trans hval)
          have hj' : j < (B.vals.set idx w).length := by simpa using hj
          rw [← hval, ← List.getElem_set_ne (Ne.symm hne_idx)]
          exact List.getElem_mem hj'
        · simp [Bool.eq_false_iff.mpr he, hbm]
      · simp only [hlt, ↓reduceIte] at hupd; cases hupd
  | step h' δ ih =>
    have huniq' : h'.UniqueAbsIn Ω := by cases h' <;> exact huniq
    cases δ <;> dsimp only [State.lookup] at hlook <;> dsimp only [State.update] at hupd <;>
    (cases hl' : Ω.lookup h' with
     | none => rw [hl'] at hlook; cases hlook
     | some v =>
       rw [hl'] at hlook hupd
       cases v <;> simp only at hlook hupd <;> try cases hlook
       exact ih huniq' hl' (by
         solve
         | intro h; cases h
         | intro h; cases h; exact hne₂ rfl) (by intro h; cases h) hupd hB)

private theorem State.update_preserves_containsLoanMut_of_ne_dag {Ω Ω' : State} {h : Hole}
    {u w : Val} {ℓ' : Loan} (huniq : h.UniqueAbsIn Ω) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (hle : u.treeSum (fLoanMut ℓ') ≤ w.treeSum (fLoanMut ℓ'))
    (hlm : Ω.containsLoanMut ℓ') : Ω'.containsLoanMut ℓ' := by
  rw [State.containsLoanMut_iff_anyValTree] at hlm ⊢
  exact State.AnyValTree.to_update_le hlook hupd huniq hle hlm

private theorem State.update_preserves_abs_projs_dag {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    ∀ B' ∈ Ω'.abs, ∃ B ∈ Ω.abs, B.absId = B'.absId ∧ B.waitsOn = B'.waitsOn ∧ B.projs = B'.projs := by
  induction h generalizing Ω Ω' w with
  | id => cases hupd; exact fun B hB => ⟨B, hB, rfl, rfl, rfl⟩
  | abs absId idx =>
    dsimp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => rw [hfind] at hupd; cases hupd
    | some A =>
      rw [hfind] at hupd
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd
        subst hupd
        intro B' hB'
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        exact ⟨B, hB, by split <;> rfl, by split <;> rfl, by split <;> rfl⟩
      · simp only [hlt, ↓reduceIte] at hupd; cases hupd
  | step h' δ ih =>
    cases δ <;>
    (cases hl : Ω.lookup h' with
     | none => simp [State.update, hl] at hupd
     | some v =>
       cases v <;> simp [State.update, hl] at hupd
       exact ih hupd)

private theorem AbsProj.expandSymRefMutNested_pendingProjLoans_iff
    {σ σ₀ : SymId} {r : RegionVar} {p : AbsProj} {ℓ' : Loan} {τ' : Ty} {R' : List RegionVar} :
    AbsProj.pendingProjLoans ℓ' τ' R' ∈ p.expandSymRefMutNested σ σ₀ r ↔
      p = AbsProj.pendingProjLoans ℓ' τ' R' := by
  cases p with
  | projLoans σ_p τ_p R_p =>
    cases τ_p with
    | refMut r_p τ₀_p =>
      dsimp only [AbsProj.expandSymRefMutNested]
      split
      · split
        · simp
        · split <;> simp
      · simp
    | _ => simp [AbsProj.expandSymRefMutNested]
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    simp [AbsProj.expandSymRefMutNested, eq_comm]

private theorem AbsProj.expandSymRefMutNested_pendingProjBorrows_iff
    {σ σ₀ : SymId} {r : RegionVar} {p : AbsProj} {ℓ' : Loan} {τ' : Ty} {R' : List RegionVar} :
    AbsProj.pendingProjBorrows ℓ' τ' R' ∈ p.expandSymRefMutNested σ σ₀ r ↔
      p = AbsProj.pendingProjBorrows ℓ' τ' R' := by
  cases p with
  | projLoans σ_p τ_p R_p =>
    cases τ_p with
    | refMut r_p τ₀_p =>
      dsimp only [AbsProj.expandSymRefMutNested]
      split
      · split
        · simp
        · split <;> simp
      · simp
    | _ => simp [AbsProj.expandSymRefMutNested]
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    simp [AbsProj.expandSymRefMutNested, eq_comm]

theorem ReorgITreeM.expandSymRefMutNested_preserves_pendingProjWF
    {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h (.borrowMut ℓ (.symB σ₀ τ₀)) = some Ω₁)
    (hwf : Ω.PendingProjWF) :
    (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀).PendingProjWF := by
  have habs₁ : Ω₁.abs = Ω.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd
  have huniq : h.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotAbs
  have hwf₁ : Ω₁.PendingProjWF := {
    loan_ty := fun A hA => hwf.loan_ty A (habs₁ ▸ hA)
    loan_borrow := fun A hA ℓ' τ' R' hp => by
      obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow A (habs₁ ▸ hA) ℓ' τ' R' hp
      exact ⟨B, habs₁ ▸ hB, hbm, hBw⟩
    borrow_ty := fun A hA => hwf.borrow_ty A (habs₁ ▸ hA)
    borrow_loan := fun A hA ℓ' τ' R' hp =>
      State.update_preserves_containsLoanMut_of_ne_dag huniq hlook hupd
        (by simp [Val.treeSum, fLoanMut]) (hwf.borrow_loan A (habs₁ ▸ hA) ℓ' τ' R' hp)
  }
  exact {
    loan_ty := fun C hC ℓ' τ' R' hp => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
      have hp' : AbsProj.pendingProjLoans ℓ' τ' R' ∈ A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) := by
        split at hp <;> exact hp
      obtain ⟨p, hp_mem, hpin⟩ := List.mem_flatMap.mp hp'
      rw [AbsProj.expandSymRefMutNested_pendingProjLoans_iff] at hpin
      subst hpin
      exact hwf₁.loan_ty A hA ℓ' τ' R' hp_mem
    loan_borrow := fun C hC ℓ' τ' R' hp => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
      have hp' : AbsProj.pendingProjLoans ℓ' τ' R' ∈ A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) := by
        split at hp <;> exact hp
      obtain ⟨p, hp_mem, hpin⟩ := List.mem_flatMap.mp hp'
      rw [AbsProj.expandSymRefMutNested_pendingProjLoans_iff] at hpin
      subst hpin
      obtain ⟨B, hB, hbm, hBw⟩ := hwf₁.loan_borrow A hA ℓ' τ' R' hp_mem
      refine ⟨if B.absId == ownerId then
          { B with vals := B.vals ++ [.loanMut ℓ τ₀], projs := B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }
        else { B with projs := B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) },
        List.mem_map.mpr ⟨B, hB, rfl⟩, ?_, ?_⟩
      · split
        · exact List.mem_append_left _ hbm
        · exact hbm
      · have hBid : (if (B.absId == ownerId) = true then
            { B with vals := B.vals ++ [Val.loanMut ℓ τ₀], projs := B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }
          else { B with projs := B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }).absId = B.absId := by
          split <;> rfl
        have hAw : (if (A.absId == ownerId) = true then
            { A with vals := A.vals ++ [Val.loanMut ℓ τ₀], projs := A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }
          else { A with projs := A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }).waitsOn = A.waitsOn := by
          split <;> rfl
        rw [hBid, hAw]; exact hBw
    borrow_ty := fun C hC ℓ' τ' R' hp => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
      have hp' : AbsProj.pendingProjBorrows ℓ' τ' R' ∈ A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) := by
        split at hp <;> exact hp
      obtain ⟨p, hp_mem, hpin⟩ := List.mem_flatMap.mp hp'
      rw [AbsProj.expandSymRefMutNested_pendingProjBorrows_iff] at hpin
      subst hpin
      exact hwf₁.borrow_ty A hA ℓ' τ' R' hp_mem
    borrow_loan := fun C hC ℓ' τ' R' hp => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
      have hp' : AbsProj.pendingProjBorrows ℓ' τ' R' ∈ A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) := by
        split at hp <;> exact hp
      obtain ⟨p, hp_mem, hpin⟩ := List.mem_flatMap.mp hp'
      rw [AbsProj.expandSymRefMutNested_pendingProjBorrows_iff] at hpin
      subst hpin
      rcases hwf₁.borrow_loan A hA ℓ' τ' R' hp_mem with ⟨id, v, hid, hv⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hid, hv⟩
      · refine .inr ⟨if B.absId == ownerId then
            { B with vals := B.vals ++ [.loanMut ℓ τ₀], projs := B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }
          else { B with projs := B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) },
          List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
        simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc ⊢
        obtain ⟨z, hz, hzc⟩ := hc
        refine ⟨z, ?_, hzc⟩
        split
        · exact List.mem_append_left _ hz
        · exact hz
  }

private theorem splitPendingByTyDag_projs_pendingBorrows_spec (R_sub R_all : List RegionVar) :
    ∀ {v : Val} {τ : Ty}, SplitPendingArgOKDag R_all v τ = Bool.true →
    ∀ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTyDag R_sub v τ).2.2 →
      τ'.hasBorrows = Bool.true ∧ τ'.nestedMutShapeOk = Bool.true ∧
      v.containsLoanMut ℓ' = Bool.true := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | symB _ _ =>
    intro τ _ ℓ' τ' R' hp
    cases τ <;> simp [splitPendingByTyDag] at hp <;>
      first | cases hp | (split at hp <;> simp at hp)
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro τ hok
    cases τ <;> simp [SplitPendingArgOKDag] at hok
  | loanMut ℓ_m τ_m =>
    intro τ hok ℓ' τ' R' hp
    cases τ with
    | refMut ρ' τ_r =>
      simp only [splitPendingByTyDag] at hp
      split at hp
      · simp only [List.mem_singleton, AbsProj.pendingProjBorrows.injEq] at hp
        rcases hp with ⟨rfl, rfl, rfl⟩
        simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hok
        rcases hok with ⟨heq, hrest⟩
        subst heq
        simp only [Ty.hasBorrows, Bool.true_beq, Bool.false_or, Bool.and_eq_true] at hrest
        exact ⟨rfl, hrest.2, by simp [Val.containsLoanMut]⟩
      · cases hp
    | _ => simp [splitPendingByTyDag] at hp
  | left w _ ih =>
    intro τ hok ℓ' τ' R' hp
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hok
      exact ih hok.2 ℓ' τ' R' hp
    | _ => simp [splitPendingByTyDag] at hp
  | right w _ ih =>
    intro τ hok ℓ' τ' R' hp
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hok
      exact ih hok.2 ℓ' τ' R' hp
    | _ => simp [splitPendingByTyDag] at hp
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ hok ℓ' τ' R' hp
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hok
      simp only [splitPendingByTyDag, List.mem_append] at hp
      rcases hp with h₀ | h₁
      · obtain ⟨hb, hs, hc⟩ := ih₀ hok.1 ℓ' τ' R' h₀
        exact ⟨hb, hs, by simp [Val.containsLoanMut, hc]⟩
      · obtain ⟨hb, hs, hc⟩ := ih₁ hok.2 ℓ' τ' R' h₁
        exact ⟨hb, hs, by simp [Val.containsLoanMut, hc]⟩
    | _ => simp [splitPendingByTyDag] at hp
  | borrowMut ℓ_b w ih =>
    intro τ hok ℓ' τ' R' hp
    cases τ with
    | refMut ρ' τ_b =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hok
      dsimp only [splitPendingByTyDag] at hp
      split at hp
      · simpa [Val.containsLoanMut] using ih hok.2 ℓ' τ' R' hp
      · simpa [Val.containsLoanMut] using ih hok.2 ℓ' τ' R' hp
    | _ => simp [splitPendingByTyDag] at hp

private theorem splitPendingByTyDag_fst_treeSum_fLoanMut_ge (R : List RegionVar)
    (v : Val) (τ : Ty) (ℓ' : Loan) :
    v.treeSum (fLoanMut ℓ') ≤ (splitPendingByTyDag R v τ).1.treeSum (fLoanMut ℓ') := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ | symB _ _ =>
    simp [Val.treeSum, fLoanMut]
  | loanMut _ _ =>
    cases τ <;> simp [splitPendingByTyDag] <;> split <;> simp [Val.treeSum, fLoanMut]
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTyDag]
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => simpa [splitPendingByTyDag, Val.treeSum, fLoanMut] using ih τ₀
    | _ => simp [splitPendingByTyDag]
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ => simpa [splitPendingByTyDag, Val.treeSum, fLoanMut] using ih τ₁
    | _ => simp [splitPendingByTyDag]
  | borrowMut _ w ih =>
    cases τ with
    | refMut _ τ' =>
      dsimp only [splitPendingByTyDag]
      split
      · simpa [Val.treeSum, fLoanMut] using ih τ'
      · simpa [Val.treeSum, fLoanMut] using ih τ'
    | _ => simp [splitPendingByTyDag]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTyDag, Val.treeSum]
      exact Nat.add_le_add (ih₀ τ₀) (ih₁ τ₁)
    | _ => simp [splitPendingByTyDag]

private theorem splitPendingByTyDag_projs_no_pendingLoans_dag (R : List RegionVar) (v : Val) (τ : Ty) :
    ∀ p ∈ (splitPendingByTyDag R v τ).2.2, p.isPendingProjLoans = Bool.false := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro p hp; cases τ <;> simp [splitPendingByTyDag] at hp
  | borrowShr _ _ =>
    intro p hp; cases τ <;> dsimp only [splitPendingByTyDag] at hp <;>
      first | cases hp | (split at hp <;> cases hp)
  | symB _ _ =>
    intro p hp; cases τ <;> dsimp only [splitPendingByTyDag] at hp <;>
      split at hp <;> simp at hp <;> subst hp <;> rfl
  | loanMut _ _ =>
    intro p hp
    cases τ with
    | refMut _ _ =>
      dsimp only [splitPendingByTyDag] at hp; split at hp
      · simp only [List.mem_singleton] at hp; subst hp; rfl
      · cases hp
    | _ => simp [splitPendingByTyDag] at hp
  | left _ _ ih =>
    intro p hp; cases τ with
    | sum τ₀ _ => exact ih τ₀ p hp
    | _ => simp [splitPendingByTyDag] at hp
  | right _ _ ih =>
    intro p hp; cases τ with
    | sum _ τ₁ => exact ih τ₁ p hp
    | _ => simp [splitPendingByTyDag] at hp
  | borrowMut _ w ih =>
    intro p hp; cases τ with
    | refMut _ τ' =>
      dsimp only [splitPendingByTyDag] at hp
      split at hp <;> exact ih τ' p hp
    | _ => simp [splitPendingByTyDag] at hp
  | pair _ _ ih₀ ih₁ =>
    intro p hp; cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTyDag, List.mem_append] at hp
      rcases hp with h₀ | h₁
      · exact ih₀ τ₀ p h₀
      · exact ih₁ τ₁ p h₁
    | _ => simp [splitPendingByTyDag] at hp

theorem ReorgITreeM.splitPendingMutBorrowMulti_preserves_pendingProjWF
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {targets : List SplitPendingTarget}
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧
      Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
      (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (hsplitOK : SplitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in = Bool.true)
    (hnoOtherPend : ∀ B ∈ Ω₂.abs,
      ∀ p ∈ (match targets.find? (fun t => t.pipeId == B.absId) with
        | some t => t.pre_p ++ t.suf_p
        | Option.none => B.projs),
        ¬ (p.isPendingProjBorrows = Bool.true ∧
          (p.containsLoan ℓ = Bool.true ∨
            ∃ t ∈ targets, ∃ ℓ' τ' R',
              AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2 ∧
              p.containsLoan ℓ' = Bool.true)))
    (hwf : Ω.PendingProjWF) :
    (updateAbsListMulti Ω₂ targets v_gb τ_in).PendingProjWF := by
  let R_all := targets.flatMap SplitPendingTarget.R_reg
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
  have habs₁ : Ω₁.abs = Ω.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd₁
  have hprojs₁₂ := State.update_preserves_abs_projs_dag hupd₂
  have hmem_upd_or_new : ∀ {C' : RegionAbs} {p : AbsProj},
      C' ∈ (updateAbsListMulti Ω₂ targets v_gb τ_in).abs →
      p ∈ C'.projs →
      (∃ C₂ ∈ Ω₂.abs, C₂.absId = C'.absId ∧ C₂.waitsOn = C'.waitsOn ∧ p ∈ C₂.projs ∧
        match targets.find? (fun t => t.pipeId == C₂.absId) with
        | some t => p ∈ t.pre_p ++ t.suf_p
        | Option.none => True) ∨
      (∃ t ∈ targets, p ∈ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2) := by
    intro C' p hC' hp
    obtain ⟨C₂, hC₂, rfl⟩ := List.mem_map.mp hC'
    cases hf : targets.find? (fun t => t.pipeId == C₂.absId) with
    | none =>
      simp only [hf] at hp
      exact .inl ⟨C₂, hC₂, rfl, rfl, hp, by simp [hf]⟩
    | some t =>
      have ht_mem := List.mem_of_find?_eq_some hf
      have heq_id : (t.pipeId == C₂.absId) = Bool.true :=
        @List.find?_some _ (fun t' => t'.pipeId == C₂.absId) t targets hf
      obtain ⟨A_pipe, hfind, huniq, hprojs, _⟩ := hpipes t ht_mem
      have hCA := eq_of_find?_of_countP_le_one hfind huniq hC₂ (beq_iff_eq.mpr (beq_iff_eq.mp heq_id).symm)
      subst hCA
      simp only [hf] at hp
      rcases List.mem_append.mp hp with hps | hnew
      · refine .inl ⟨C₂, hC₂, rfl, rfl, ?_, by simp [hf, hps]⟩
        rw [hprojs]
        rcases List.mem_append.mp hps with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · exact List.mem_append_right _ h2
      · exact .inr ⟨t, ht_mem, hnew⟩
  have hmem_loan : ∀ {C' : RegionAbs} {p : AbsProj},
      C' ∈ (updateAbsListMulti Ω₂ targets v_gb τ_in).abs →
      p ∈ C'.projs → p.isPendingProjLoans = Bool.true →
      ∃ C₂ ∈ Ω₂.abs, C₂.absId = C'.absId ∧ C₂.waitsOn = C'.waitsOn ∧ p ∈ C₂.projs := by
    intro C' p hC' hp hpl
    rcases hmem_upd_or_new hC' hp with ⟨C₂, hC₂, hid, hw, hp₂, _⟩ | ⟨t, _, hnew⟩
    · exact ⟨C₂, hC₂, hid, hw, hp₂⟩
    · rw [splitPendingByTyDag_projs_no_pendingLoans_dag t.R_reg v_gb τ_in p hnew] at hpl
      cases hpl
  have hlm_res : ∀ {ℓ' : Loan}, Ω₂.containsLoanMut ℓ' →
      (updateAbsListMulti Ω₂ targets v_gb τ_in).containsLoanMut ℓ' := by
    rintro ℓ' (⟨id, v, hid, hv⟩ | ⟨B, hB, hc⟩)
    · exact .inl ⟨id, v, hid, hv⟩
    · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      cases hf : targets.find? (fun t => t.pipeId == B.absId) with
      | none => exact hc
      | some t =>
        dsimp only
        simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc ⊢
        obtain ⟨z, hz, hzc⟩ := hc
        exact ⟨z, List.mem_append_left _ hz, hzc⟩
  exact {
    loan_ty := fun C' hC' ℓ' τ' R' hp => by
      obtain ⟨C₂, hC₂, _, _, hp₂⟩ := hmem_loan hC' hp rfl
      obtain ⟨C₀, hC₀, _, _, hp₀⟩ := hprojs₁₂ C₂ hC₂
      exact hwf.loan_ty C₀ (habs₁ ▸ hC₀) ℓ' τ' R' (hp₀ ▸ hp₂)
    loan_borrow := fun C' hC' ℓ' τ' R' hp => by
      obtain ⟨C₂, hC₂, _, hwaits₂, hp₂⟩ := hmem_loan hC' hp rfl
      obtain ⟨C₀, hC₀, _, hwaits₀, hp₀⟩ := hprojs₁₂ C₂ hC₂
      obtain ⟨B₀, hB₀, hbm₀, hBwaits⟩ := hwf.loan_borrow C₀ (habs₁ ▸ hC₀) ℓ' τ' R' (hp₀ ▸ hp₂)
      obtain ⟨B₂, hB₂, hid₂, _, hbm₂⟩ := State.update_preserves_borrowMut_ignored_dag huniq₁ hlook₁
        (by intro h; cases h) (by intro h; cases h) hupd₂ (habs₁ ▸ hB₀) hbm₀
      refine ⟨_, List.mem_map.mpr ⟨B₂, hB₂, rfl⟩, ?_, ?_⟩
      · cases targets.find? (fun t => t.pipeId == B₂.absId) with
        | none => exact hbm₂
        | some t => exact List.mem_append_left _ hbm₂
      · cases targets.find? (fun t => t.pipeId == B₂.absId) <;> simpa [hid₂, hwaits₂, hwaits₀] using hBwaits
    borrow_ty := fun C' hC' ℓ' τ' R' hp => by
      rcases hmem_upd_or_new hC' hp with ⟨C₂, hC₂, _, _, hp₂, _⟩ | ⟨t, _, hnew⟩
      · obtain ⟨C₀, hC₀, _, _, hp₀⟩ := hprojs₁₂ C₂ hC₂
        exact hwf.borrow_ty C₀ (habs₁ ▸ hC₀) ℓ' τ' R' (hp₀ ▸ hp₂)
      · obtain ⟨hb, hs, _⟩ := splitPendingByTyDag_projs_pendingBorrows_spec t.R_reg R_all hsplitOK ℓ' τ' R' hnew
        exact ⟨hb, hs⟩
    borrow_loan := fun C' hC' ℓ' τ' R' hp => by
      rcases hmem_upd_or_new hC' hp with ⟨C₂, hC₂, _, _, hp₂, hcond⟩ | ⟨t, _, hnew⟩
      · have hne : ℓ' ≠ ℓ := by
          rintro rfl
          have hnop := hnoOtherPend C₂ hC₂ (.pendingProjBorrows ℓ' τ' R')
          cases hf : targets.find? (fun t => t.pipeId == C₂.absId) with
          | none =>
            simp only [hf] at hnop
            exact hnop hp₂ ⟨rfl, .inl (beq_self_eq_true ℓ')⟩
          | some t =>
            simp only [hf] at hcond hnop
            exact hnop hcond ⟨rfl, .inl (beq_self_eq_true ℓ')⟩
        have hlm₂ : Ω₂.containsLoanMut ℓ' := by
          by_cases hzero : v_gb.treeSum (fLoanMut ℓ') = 0
          · obtain ⟨C₀, hC₀, _, _, hp₀⟩ := hprojs₁₂ C₂ hC₂
            have hlm₀ := hwf.borrow_loan C₀ (habs₁ ▸ hC₀) ℓ' τ' R' (hp₀ ▸ hp₂)
            have hlm₁ := State.update_preserves_containsLoanMut_of_ne_dag huniq_bor hbor hupd₁
              (by
                have hzero' : (Val.borrowMut ℓ v_gb).treeSum (fLoanMut ℓ') = 0 := by
                  dsimp only [Val.treeSum]; rw [hzero]; rfl
                rw [hzero']; exact Nat.zero_le _) hlm₀
            exact State.update_preserves_containsLoanMut_of_ne_dag huniq₁ hlook₁ hupd₂
              (by
                have hzero' : (Val.loanMut ℓ τ_in).treeSum (fLoanMut ℓ') = 0 := by
                  simp [Val.treeSum, fLoanMut]; exact hne
                rw [hzero']; exact Nat.zero_le _) hlm₁
          · have hge := splitPendingByTyDag_fst_treeSum_fLoanMut_ge R_all v_gb τ_in ℓ'
            have hany := State.AnyValTree.of_lookup (State.lookup_of_update hupd₂)
              (Nat.le_trans (Nat.pos_of_ne_zero hzero) hge)
            exact (State.containsLoanMut_iff_anyValTree Ω₂ ℓ').mpr hany
        exact hlm_res hlm₂
      · obtain ⟨_, _, hcm⟩ := splitPendingByTyDag_projs_pendingBorrows_spec t.R_reg R_all hsplitOK ℓ' τ' R' hnew
        have hpos := (Val.containsLoanMut_iff_treeSum_pos ℓ' v_gb).mp hcm
        have hge := splitPendingByTyDag_fst_treeSum_fLoanMut_ge R_all v_gb τ_in ℓ'
        have hany := State.AnyValTree.of_lookup (State.lookup_of_update hupd₂) (Nat.le_trans hpos hge)
        exact hlm_res ((State.containsLoanMut_iff_anyValTree Ω₂ ℓ').mpr hany)
  }

end LeanDev.LLBCSharp
