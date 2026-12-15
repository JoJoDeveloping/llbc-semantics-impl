import LeanDev.LLBCSharp.IrisWP.StmtSoundDagFinal

/-!
# Stage 2b General-DAG Unwind-Edge Call Soundness (`StmtSoundDagCallPanic`)

Companion module to `StmtSoundDagFinal` proving `CallDagWithPanicSoundProp`
(`stmt_callSymbolicDagWithPanic_sound`) for 2-branch unwind-edge general-DAG calls
(`SymEvalStmtITree.callSymbolicDagWithPanic` / `applyCallSymbolicDagWithPanicITree`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Branch-2 Bridge & Unwind-Edge Post-Call Installer -/

section DagPanicPostInstall

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem collectNestedOuterRegionsDag_eq_of_projOutputDag (ρ : RegionVar) :
    ∀ {Ω : State} {τ : Ty} {v_o : Val} {A_o : RegionVar → List Val × List AbsProj}
      {P_o : RegionVar → List AbsProj},
      τ.noNestedMutInSum = Bool.true →
      ProjOutputDag Ω τ v_o A_o P_o →
      τ.collectNestedOuterRegionsDag ρ = τ.collectNestedOuterRegions ρ
  | _, _, _, _, _, _, .symbolic hnb _ => by
    rw [collectNestedOuterRegionsDag_eq_nil_of_hasMutBorrows_false ρ (ty_hasMutBorrows_false_of_hasBorrows_false hnb),
      collectNestedOuterRegions_eq_nil_of_hasMutBorrows_false ρ (ty_hasMutBorrows_false_of_hasBorrows_false hnb)]
  | _, .pair _ _, _, _, _, hns, .pair h0 h1 _ => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hns
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions,
      collectNestedOuterRegionsDag_eq_of_projOutputDag ρ hns.1 h0,
      collectNestedOuterRegionsDag_eq_of_projOutputDag ρ hns.2 h1]
  | _, .ref _ _, _, _, _, _, .shared hflat _ _ _ _ => by
    dsimp only [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions]
    rw [collectNestedOuterRegionsDag_eq_nil_of_flatMut ρ hflat,
      collectNestedOuterRegions_eq_nil_of_flatMut ρ hflat]
  | _, .ref _ _, _, _, _, _, .sharedUnfold _ hunf _ _ _ => by
    have hnm := Ty.canUnfoldShared_hasMutBorrows_false hunf
    dsimp only [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions]
    rw [collectNestedOuterRegionsDag_eq_nil_of_hasMutBorrows_false ρ hnm,
      collectNestedOuterRegions_eq_nil_of_hasMutBorrows_false ρ hnm]
  | _, .refMut _ _, _, _, _, _, .mut hnb _ _ => by
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions, hnb,
      collectNestedOuterRegionsDag_eq_nil_of_hasMutBorrows_false ρ (ty_hasMutBorrows_false_of_hasBorrows_false hnb),
      collectNestedOuterRegions_eq_nil_of_hasMutBorrows_false ρ (ty_hasMutBorrows_false_of_hasBorrows_false hnb)]
  | _, .refMut _ _, _, _, _, hns, .refMutNested hbor hshape _ _ _ _ => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    have hflat := flatMut_of_noNestedMutInSum_of_not_hasNestedMut hns.2 hns.1 hshape
    dsimp only [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions]
    rw [collectNestedOuterRegionsDag_eq_nil_of_flatMut ρ hflat,
      collectNestedOuterRegions_eq_nil_of_flatMut ρ hflat, hbor, hflat, hshape]
  | _, _, _, _, _, _, .symProj _ hflat _ _ _ => by
    rw [collectNestedOuterRegionsDag_eq_nil_of_flatMut ρ hflat,
      collectNestedOuterRegions_eq_nil_of_flatMut ρ hflat]

theorem funSpecPostNested_panic_to_dag_branch {γt : LLBC.ThreadId} {E : CoPset} {prog : Prog}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {Ω_n : State} {v_out : Val}
    {A_out_ok : RegionVar → List Val × List AbsProj} {P_out_ok : RegionVar → List AbsProj}
    {arg_hvs : List DataVal}
    (hfl_f : i.fd.isStage1aFlatSig = Bool.false)
    (hout_ok : ProjOutputDag Ω_n i.fd.retTy v_out A_out_ok P_out_ok)
    (hlen_llbcs : i.fd.params.length = i.arg_llbcs.length)
    (hlen_hvs : arg_hvs.length = i.fd.params.length)
    (htm_args : List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2)
      (i.fd.params.map Prod.snd) (i.arg_llbcs.zip arg_hvs)) :
    funSpecPostNested (hlc := hlc) (GF := GF) γt E i (.eff .panic) ⊢
      let paramTys := i.fd.params.map Prod.snd
      let hasMut := i.fd.hasNonStaticMutSignature
      let nestedInnerDag := nestedInnerRegionsDagOf i.fd.regions paramTys i.fd.retTy
      let outerOfDag := outerRegionsOfInnerDagTys paramTys i.fd.retTy
      let outlChildren := outlivesChildrenFor i.fd.regions nestedInnerDag outerOfDag i.fd.outlives
      iprop(∃ (panicBacks : List (BackClosure Eff))
          (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
          (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
          (remAbs : RegionVar → List DataVal → IProp GF)
          (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
          (outlEdge : RegionVar → RegionVar → List DataVal → IProp GF)
          (remAbsShr : RegionVar → IProp GF)
          (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
          (outlEdgeShr : RegionVar → RegionVar → IProp GF),
        ⌜panicBacks.length = (if hasMut then i.fd.regions.length + nestedInnerDag.length else 0) ∧
          (∀ ℓ v shr hv₁ hv₂, resLoan ℓ v shr hv₁ ⊢ resLoan ℓ v shr hv₂) ∧
          (∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr) ∧
          (∀ ℓ v shr hv, resLoan ℓ v shr hv ⊢ resLoan ℓ v shr hv ∗ resLoan ℓ v shr hv)⌝ ∗
        (|={E}=> i.Ψ_itree (.inr (if hasMut then panicBacks else []))) ∗
        ([∗list] entry ∈ pairRegionsWithDagBacks i.fd.regions nestedInnerDag
            (if hasMut then panicBacks else
              i.fd.regions.flatMap fun r =>
                if nestedInnerDag.contains r then [unitBackITreeNested, unitBackITreeNested]
                else [unitBackITreeNested]),
          let r := entry.1
          let outlInEdges := (outlChildren r).map
            (fun rs => (rs, (i.fd.remEdgeSlotTysPanicFor rs r).length))
          let nestOutTargets := (nestedInnerDag.filter (fun ρ_in => (outerOfDag ρ_in).contains r)).map
            (fun ρ_in => (ρ_in, 0))
          let outlOutTargets := (i.fd.regions.filter (fun rl => (outlChildren rl).contains r)).map
            (fun rl => (rl, (i.fd.remEdgeSlotTysPanicFor r rl).length))
          if entry.2.1 then
            match entry.2.2 with
            | [b_pipe, b_main] =>
                let outerParents := ((outerOfDag r).filter (fun ρ' => i.fd.regions.contains ρ')).map
                  (fun ρ' => (ρ', 0))
                iprop(ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge
                  remAbsShr outerChildEdgeShr r
                  (llbcDagPendingLoansListAt r i.fd.params i.arg_llbcs)
                  outerParents
                  []
                  (i.fd.remSlotTysPanicFor r).length
                  b_pipe (!i.fd.emitBack && !hasMut) ∗
                ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
                  remAbsShr outerChildEdgeShr outlEdgeShr r Bool.true
                  [] [] []
                  (i.fd.remSlotTysPanicFor r).length
                  outlInEdges
                  (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  (((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((i.fd.params.zip i.arg_llbcs).flatMap fun q =>
                      llbcDagParamMutSlotsAt r q.1.2 q.2))
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
                    llbcDagAdtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets
                  [] (shrTokAt r i.shrArgs)
                  b_main (!i.fd.emitBack && !hasMut))
            | _ => iprop(False)
          else
            match entry.2.2 with
            | [b_main] =>
                ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
                  remAbsShr outerChildEdgeShr outlEdgeShr r Bool.false
                  [] [] []
                  0
                  outlInEdges
                  (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets
                  [] (shrTokAt r i.shrArgs)
                  b_main (!i.fd.emitBack && !hasMut)
            | _ => iprop(False))) := by
  by_cases hns2 : i.fd.isStage1bNested2Sig = Bool.true
  · have hns2' := hns2
    simp only [FunDecl.isStage1bNested2Sig, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hns2'
    rcases hns2' with ⟨⟨⟨hne_b, hout_nil⟩, hws2⟩, hni_eq⟩
    have hne_ni : nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy ≠ [] := by
      intro h; rw [h] at hne_b; cases hne_b
    have hout_fd : i.fd.outlives = [] := by simpa [List.isEmpty_iff] using hout_nil
    obtain ⟨_, _, hns_p, hns_r, hper, hret_erase⟩ := wellShapedNested2Sig_unfold_ne_p2 hne_ni hws2
    have hret_clean_mem : ∀ r ∈ nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy,
        ∀ τ ∈ i.fd.params.map Prod.snd, τ.noNestedMutUnderRegion r = Bool.true := by
      intro r hr τ hτ
      have hre := hret_erase
      simp only [retNestedChildMatchesErase, List.all_eq_true, Bool.and_eq_true] at hre
      exact (hre r hr).1.1.1.2 τ (by simpa using hτ)
    have htm_args_llbc : List.Forall₂ (fun τ q => TyMatchesLLBC τ q.1 q.2)
        (i.fd.params.map Prod.snd) (i.arg_llbcs.zip arg_hvs) := by
      have go : ∀ {τs : List Ty} {qs : List (LLBC.Val × DataVal)},
          (∀ τ ∈ τs, τ.noNestedMutInSum = Bool.true) →
          List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) τs qs →
          List.Forall₂ (fun τ q => TyMatchesLLBC τ q.1 q.2) τs qs := by
        intro τs qs hns hf; induction hf with
        | nil => exact .nil
        | cons hhd _ ih =>
          exact .cons (tyMatchesLLBCDag_to_llbc_of_noNestedMutInSum (hns _ (.head _)) hhd)
            (ih fun τ hτ => hns τ (.tail _ hτ))
      exact go hns_p htm_args
    have houter_eq : ∀ ρ,
        outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy ρ =
          outerRegionsOfInnerTys (i.fd.params.map Prod.snd) i.fd.retTy ρ := by
      intro ρ
      dsimp only [outerRegionsOfInnerDagTys, outerRegionsOfInnerTys,
        outerRegionsOfInnerDag, outerRegionsOfInner]
      have hret_c := collectNestedOuterRegionsDag_eq_of_projOutputDag ρ hns_r hout_ok
      have hpar_c :
          ((i.fd.params.map Prod.snd).map (fun τ => ("", τ))).flatMap
            (fun p => p.2.collectNestedOuterRegionsDag ρ) =
          ((i.fd.params.map Prod.snd).map (fun τ => ("", τ))).flatMap
            (fun p => p.2.collectNestedOuterRegions ρ) := by
        have go : ∀ {τs : List Ty} {qs : List (LLBC.Val × DataVal)},
            (∀ τ ∈ τs, τ.noNestedMutInSum = Bool.true) →
            List.Forall₂ (fun τ q => TyMatchesLLBC τ q.1 q.2) τs qs →
            (τs.map (fun τ => ("", τ))).flatMap (fun p => p.2.collectNestedOuterRegionsDag ρ) =
              (τs.map (fun τ => ("", τ))).flatMap (fun p => p.2.collectNestedOuterRegions ρ) := by
          intro τs qs hns hf; induction hf with
          | nil => rfl
          | cons hhd _ ih =>
            simp only [List.map_cons, List.flatMap_cons]
            rw [collectNestedOuterRegionsDag_eq_of_tyMatchesLLBC ρ (hns _ (.head _)) hhd,
              ih fun τ hτ => hns τ (.tail _ hτ)]
        exact go hns_p htm_args_llbc
      simp only [hret_c, hpar_c]
    have hdagExt_args : ∀ (r : RegionVar),
        llbcDagPendingLoansListAt r i.fd.params i.arg_llbcs =
          llbcNestedPendingLoansListAt r i.fd.params i.arg_llbcs ∧
        (i.fd.params.zip i.arg_llbcs).flatMap (fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) =
          (i.fd.params.zip i.arg_llbcs).flatMap (fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) ∧
        (i.fd.params.zip i.arg_llbcs).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) =
          (i.fd.params.zip i.arg_llbcs).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) := by
      intro r
      have go : ∀ {ps : List (Var × Ty)} {zs : List (LLBC.Val × DataVal)},
          List.Forall₂ (fun τ q => TyMatchesLLBC τ q.1 q.2) (ps.map Prod.snd) zs →
          llbcDagPendingLoansListAt r ps (zs.map Prod.fst) =
            llbcNestedPendingLoansListAt r ps (zs.map Prod.fst) ∧
          (ps.zip (zs.map Prod.fst)).flatMap (fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) =
            (ps.zip (zs.map Prod.fst)).flatMap (fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) ∧
          (ps.zip (zs.map Prod.fst)).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) =
            (ps.zip (zs.map Prod.fst)).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) := by
        intro ps zs hf; induction ps generalizing zs with
        | nil => cases hf; exact ⟨rfl, rfl, rfl⟩
        | cons hd tl ih =>
          cases zs with
          | nil => cases hf
          | cons q qs =>
            cases hf with
            | cons hhd htl =>
              obtain ⟨he1, he2, he3⟩ := dagExtractors_eq_nested_of_tyMatchesLLBC r hhd
              obtain ⟨ih1, ih2, ih3⟩ := ih htl
              exact ⟨by simp only [List.map_cons, llbcDagPendingLoansListAt, llbcNestedPendingLoansListAt, he1, ih1],
                by simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, he2, ih2],
                by simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, he3, ih3]⟩
      have hlen_eq : i.arg_llbcs.length = arg_hvs.length := by omega
      have hfst : (i.arg_llbcs.zip arg_hvs).map Prod.fst = i.arg_llbcs := by
        have hgo : ∀ (xs : List LLBC.Val) (ys : List DataVal), xs.length = ys.length →
            (xs.zip ys).map Prod.fst = xs := by
          intro xs ys hl; induction xs generalizing ys with
          | nil => rfl
          | cons x xs ih =>
            cases ys with
            | nil => cases hl
            | cons y ys => simp [ih ys (Nat.succ.inj hl)]
        exact hgo i.arg_llbcs arg_hvs hlen_eq
      have hres := go htm_args_llbc
      rwa [hfst] at hres
    dsimp only [funSpecPostNested]
    rw [hfl_f, hns2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨%panicBacks, %resBor, %resLoan, %remAbs, %outerChildEdge, %remAbsShr, %outerChildEdgeShr,
      ⟨%hback_len, %hresLoan_indep, %hresBor_dup, %hresLoan_dup⟩, HΨ, Hconc⟩
    iexists panicBacks, resBor, resLoan, remAbs, outerChildEdge, (fun _ _ _ => iprop(emp)),
      remAbsShr, outerChildEdgeShr, (fun _ _ => iprop(emp))
    have hni_eq' : nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy =
        nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy := by
      simpa [FunDecl.nestedInnerRegionsDag, FunDecl.nestedInnerRegions, nestedInnerRegionsDagOf,
        nestedInnerRegionsOf] using hni_eq
    isplitl []
    · ipureintro
      refine ⟨by rw [hni_eq']; exact hback_len, hresLoan_indep, hresBor_dup, hresLoan_dup⟩
    iframe HΨ
    have hpair_eq :
        pairRegionsWithDagBacks i.fd.regions
          (nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy)
          (if i.fd.hasNonStaticMutSignature then panicBacks
           else i.fd.regions.flatMap fun r =>
             if (nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).contains r
             then [unitBackITreeNested, unitBackITreeNested] else [unitBackITreeNested]) =
        pairRegionsWithNestedBacks i.fd.regions
          (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy)
          (if i.fd.hasNonStaticMutSignature then panicBacks
           else i.fd.regions.flatMap fun r =>
             if (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).contains r
             then [unitBackITreeNested, unitBackITreeNested] else [unitBackITreeNested]) := by
      rw [hni_eq', pairRegionsWithDagBacks_eq_nested]
    rw [hpair_eq]
    iapply (bigSepL_mem_conseq (GF := GF) _) $$ Hconc
    intro entry hentry
    have hflag : entry.2.1 = (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).contains entry.1 := by
      rw [← pairRegionsWithDagBacks_eq_nested] at hentry
      exact mem_pairRegionsWithDagBacks_flag _ _ _ hentry
    have houtl_nil : ∀ rl, outlivesChildrenFor i.fd.regions
        (nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy)
        (outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy) i.fd.outlives rl = [] := by
      intro rl; simp [hout_fd, outlivesChildrenFor]
    have houtlOut_nil : (i.fd.regions.filter fun rl =>
        (outlivesChildrenFor i.fd.regions
          (nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy)
          (outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy) i.fd.outlives rl).contains entry.1) = [] := by
      apply List.filter_eq_nil_iff.mpr; intro rl _; simp [houtl_nil rl]
    cases hfl_e : entry.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases entry.2.2 with
      | nil => exact .rfl
      | cons b_main tl =>
        cases tl with
        | cons _ _ => exact .rfl
        | nil =>
          simp only [houtl_nil entry.1, houtlOut_nil, List.map_nil]
          have hwi_eq : ((nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).filter
              (fun ρ_in => (outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy ρ_in).contains entry.1)) =
            ((nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).filter
              (fun ρ_in => (outerRegionsOfInnerTys (i.fd.params.map Prod.snd) i.fd.retTy ρ_in).contains entry.1)) := by
            rw [hni_eq']; exact List.filter_congr fun ρ_in _ => by rw [houter_eq ρ_in]
          rw [hwi_eq]
          let wi := (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).filter
            (fun ρ_in => (outerRegionsOfInnerTys (i.fd.params.map Prod.snd) i.fd.retTy ρ_in).contains entry.1)
          have hfst_wi : (wi.map fun ρ_in => (ρ_in, 0)).map Prod.fst = wi := by
            induction wi with
            | nil => rfl
            | cons x xs ih => simp only [List.map_cons, ih]
          have hsum_wi : ((wi.map fun ρ_in => (ρ_in, 0)).map Prod.snd).sum = 0 := by
            induction wi with
            | nil => rfl
            | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add, ih]
          exact ConcreteAbsInterpOuterNestedG_to_dag hfst_wi hsum_wi (fun _ => ⟨rfl, rfl⟩)
    · simp only [↓reduceIte]
      cases entry.2.2 with
      | nil => exact .rfl
      | cons b_pipe tl =>
        cases tl with
        | nil => exact .rfl
        | cons b_main tl2 =>
          cases tl2 with
          | cons _ _ => exact .rfl
          | nil =>
            have hr_ni : entry.1 ∈ nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy :=
              List.contains_iff_mem.mp (hflag ▸ hfl_e)
            have hno_nest_inner : ∀ ρ_in ∈ nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy,
                (outerRegionsOfInnerTys (i.fd.params.map Prod.snd) i.fd.retTy ρ_in).contains entry.1 = Bool.false := by
              intro ρ_in hρ_in
              cases hc : (outerRegionsOfInnerTys (i.fd.params.map Prod.snd) i.fd.retTy ρ_in).contains entry.1 with
              | false => rfl
              | true =>
                have hno := ((hper ρ_in hρ_in).1 entry.1 (List.contains_iff_mem.mp hc)).2
                rw [List.contains_iff_mem.mpr hr_ni] at hno; cases hno
            have hnestOut_nil : ((nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).filter
                (fun ρ_in => (outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy ρ_in).contains entry.1)) = [] := by
              rw [hni_eq']
              apply List.filter_eq_nil_iff.mpr
              intro ρ_in hρ_in; rw [houter_eq ρ_in, hno_nest_inner ρ_in hρ_in]; simp
            simp only [houtl_nil entry.1, houtlOut_nil, hnestOut_nil, List.map_nil]
            obtain ⟨he1, he2, he3⟩ := hdagExt_args entry.1
            rw [he1, he2, he3, houter_eq entry.1]
            exact BI.sep_mono ConcreteAbsInterpPipeG_to_dag
              (ConcreteAbsInterpMainNestedG_to_dag (fun _ h => nomatch h)
                (isNestedMutSlot_false_of_noNestedMutUnderRegion_borrowsList entry.1
                  (hret_clean_mem entry.1 hr_ni)))
  · have hns2_f : i.fd.isStage1bNested2Sig = Bool.false := Bool.eq_false_iff.mpr hns2
    dsimp only [funSpecPostNested]
    rw [hfl_f, hns2_f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrInputs_to_concreteDag_dp {γt : LLBC.ThreadId} {ctx' : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} {L : Loan → LLBC.Loan} {r : RegionVar} :
    ∀ {ps : List AbsProj} {slots : List (LLBC.Loan × Ty)},
      ps.length = slots.length →
      (∀ (p : AbsProj) (kp : LLBC.Loan × Ty), (p, kp) ∈ ps.zip slots →
        ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] ∧ kp = (L ℓ, τ) ∧ ctx'.resBor ℓ = resBor (L ℓ)) →
      absPendingProjShrInputs (GF := GF) γt ctx' ps ⊢
        concreteDagPendingProjShrInputs γt resBor r slots
  | [], [], _, _ => .rfl
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen
  | p :: ps, kp :: slots, hlen, hspec => by
    obtain ⟨ℓ, τ, rfl, rfl, hrb⟩ := hspec p kp List.mem_cons_self
    have ih := absPendingProjShrInputs_to_concreteDag_dp (γt := γt) (ctx' := ctx')
      (resBor := resBor) (L := L) (r := r) (ps := ps) (slots := slots)
      (Nat.succ.inj hlen) (fun q k hq => hspec q k (List.mem_cons_of_mem _ hq))
    dsimp only [absPendingProjShrInputs, concreteDagPendingProjShrInputs,
      pendingProjLoanShrAtom, mkConcreteDagResCtx]
    rw [hrb]
    exact BI.sep_mono .rfl ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_to_concreteDag_dp {γt : LLBC.ThreadId} {ctx' : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} {L : Loan → LLBC.Loan} {r : RegionVar} :
    ∀ {ps : List AbsProj} {slots : List (LLBC.Loan × Ty)} {hvs : List DataVal},
      ps.length = slots.length →
      (∀ (p : AbsProj) (kp : LLBC.Loan × Ty), (p, kp) ∈ ps.zip slots →
        ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] ∧ kp = (L ℓ, τ) ∧ ctx'.resBor ℓ = resBor (L ℓ)) →
      absPendingProjInputs (GF := GF) γt ctx' ps hvs ⊢
        concreteDagPendingProjInputs γt resBor r slots hvs
  | [], [], [], _, _ => .rfl
  | [], [], _ :: _, _, _ => .rfl
  | [], _ :: _, _, hlen, _ | _ :: _, [], _, hlen, _ => by simp at hlen
  | p :: ps, kp :: slots, hvs, hlen, hspec => by
    obtain ⟨ℓ, τ, rfl, rfl, hrb⟩ := hspec p kp List.mem_cons_self
    dsimp only [absPendingProjInputs, concreteDagPendingProjInputs]
    change (match giveBackDataTy? [r] τ with | some _ => _ | none => _) ⊢
      (match giveBackDataTy? [r] τ with | some _ => _ | none => _)
    cases hgb : giveBackDataTy? [r] τ with
    | none =>
      have ih := absPendingProjInputs_to_concreteDag_dp (γt := γt) (ctx' := ctx') (resBor := resBor)
        (L := L) (r := r) (ps := ps) (slots := slots) (hvs := hvs)
        (Nat.succ.inj hlen) (fun q k hq => hspec q k (List.mem_cons_of_mem _ hq))
      dsimp only [pendingProjLoanShrAtom, mkConcreteDagResCtx]
      rw [hrb]
      exact BI.sep_mono .rfl ih
    | some _ =>
      cases hvs with
      | nil => exact .rfl
      | cons hv hvs' =>
        have ih := absPendingProjInputs_to_concreteDag_dp (γt := γt) (ctx' := ctx') (resBor := resBor)
          (L := L) (r := r) (ps := ps) (slots := slots) (hvs := hvs')
          (Nat.succ.inj hlen) (fun q k hq => hspec q k (List.mem_cons_of_mem _ hq))
        dsimp only [pendingProjLoanAtom, mkConcreteDagResCtx]
        rw [hrb]
        exact BI.sep_mono .rfl ih

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem pendingProjLoans_length_eq_dag_dp {r : RegionVar} :
    ∀ {ps : List AbsProj} {slots : List (LLBC.Loan × Ty)},
      ps.length = slots.length →
      (∀ (p : AbsProj) (kp : LLBC.Loan × Ty), (p, kp) ∈ ps.zip slots →
        ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] ∧ kp.2 = τ) →
      (ps.filterMap AbsProj.pendingProjLoansSlotData?).length =
        (slots.filterMap fun p => giveBackDataTyDag? [r] p.2).length
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | p :: ps, kp :: slots, h, hsp => by
    obtain ⟨ℓ, τ, rfl, hτ⟩ := hsp p kp List.mem_cons_self
    have ih := pendingProjLoans_length_eq_dag_dp (r := r) (ps := ps) (slots := slots) (Nat.succ.inj h)
      fun q k hq => hsp q k (List.mem_cons_of_mem _ hq)
    simp only [List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
    rw [← hτ]
    have heq : giveBackDataTy? [r] kp.2 = giveBackDataTyDag? [r] kp.2 := rfl
    cases hgb : giveBackDataTyDag? [r] kp.2 with
    | none => simp [heq, hgb, ih]
    | some _ => simp [heq, hgb, ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_of_noPendingBorrows_dp {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, p.isPendingProjBorrows = Bool.false) →
      absPendingProjOutputs (GF := GF) γt M ctx inTable ps [] = iprop(emp)
  | [], _ => rfl
  | p :: ps, hp => by
    have h0 := hp p List.mem_cons_self
    cases p with
    | pendingProjBorrows _ _ _ => simp [AbsProj.isPendingProjBorrows] at h0
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
      dsimp only [absPendingProjOutputs]
      exact absPendingProjOutputs_of_noPendingBorrows_dp fun q hq => hp q (List.mem_cons_of_mem _ hq)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_of_noPendingBorrows_dp {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, p.isPendingProjBorrows = Bool.false) →
      absPendingProjShrOutputs (GF := GF) γt M ctx ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, hp => by
    have h0 := hp p List.mem_cons_self
    cases p with
    | pendingProjBorrows _ _ _ => simp [AbsProj.isPendingProjBorrows] at h0
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
      dsimp only [absPendingProjShrOutputs]
      exact absPendingProjShrOutputs_of_noPendingBorrows_dp fun q hq => hp q (List.mem_cons_of_mem _ hq)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjOutputs_of_isPending_dp {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.true) →
      absProjShrOutputs (GF := GF) γt S_sym ps = iprop(emp) ∧
      absProjMutOutputs (GF := GF) γt S_sym ps [] = iprop(emp)
  | [], _ => ⟨rfl, rfl⟩
  | p :: ps, hp => by
    have h0 := hp p List.mem_cons_self
    have ih := absProjOutputs_of_isPending_dp (γt := γt) (S_sym := S_sym)
      fun q hq => hp q (List.mem_cons_of_mem _ hq)
    cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
      absProjShrOutputs, absProjMutOutputs]

theorem dag_pipe_panic_entry_entails {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ_abs : SemEnv Eff}
    {ctx ctx' : NestedResCtx GF} {fracsReq' fracsOut' : AbsId → FracMap}
    {fd : FunDecl} {absIds pipeIds : List AbsId} {arg_llbcs : List LLBC.Val}
    {P_in : RegionVar → List AbsProj} {pipeChildTys : RegionVar → List DataTy} {noPureShr : Bool}
    {dirBorLoans nestEmpLoans : List Loan}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF} {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    (hctx'_eq : ctx' = callDagPanicCtxExt ctx resBor remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr L fd absIds pipeIds dirBorLoans nestEmpLoans)
    (_hndR : fd.regions.Nodup) (hlenA : absIds.length = fd.regions.length)
    (hfinds :
      (∀ r ∈ fd.regions, let aid_m := (lookupDagAbsId? (absIds.zip fd.regions) r).getD 0
        (pipeIds.zip fd.nestedInnerRegionsDag).find? (fun p => p.1 == aid_m) = none ∧
        (absIds.zip fd.regions).find? (fun p => p.1 == aid_m) = some (aid_m, r)) ∧
      (∀ r ∈ fd.nestedInnerRegionsDag, let aid_p := (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0
        (pipeIds.zip fd.nestedInnerRegionsDag).find? (fun p => p.1 == aid_p) = some (aid_p, r) ∧
        (absIds.zip fd.regions).find? (fun p => p.1 == aid_p) = none))
    (h_pend : ∀ r ∈ fd.regions,
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagPendingLoansAt r q.1.2 q.2) =
        (P_in r).filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
      (∀ p ∈ P_in r, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]))
    (hctx_pipe : ∀ r ∈ fd.regions, ∀ p ∈ P_in r, ∀ ℓ τ R, p = .pendingProjLoans ℓ τ R → ctx'.resBor ℓ = resBor (L ℓ))
    (_hnoPure_eq : ∀ r ∈ fd.regions, noPureShr = (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))
    (hpure_call : ∀ r ∈ fd.regions, ITree.Iris.pureShrM GF Eff = Bool.true →
      noPureShr = Bool.false → (!fd.emitBack && !fd.hasNonStaticMutSignature) = Bool.true)
    (hq_empty : ∀ r ∈ fd.nestedInnerRegionsDag,
      let A_p := dagPipePanicAbs fd absIds pipeIds P_in pipeChildTys noPureShr r
      fracsReq' A_p.absId = FracMap.empty ∧ fracsOut' A_p.absId = FracMap.empty)
    {r : RegionVar} (hr : r ∈ fd.regions) (hr_ns : r ≠ staticRegion)
    (hni : fd.nestedInnerRegionsDag.contains r = Bool.true) {bp : BackClosure Eff}
    (hback_p : ρ_abs.getBack (dagPipePanicAbs fd absIds pipeIds P_in pipeChildTys noPureShr r).absId = some bp) :
    let A_pipe := dagPipePanicAbs fd absIds pipeIds P_in pipeChildTys noPureShr r
    let outerParents := ((outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy r).filter
      (fun ρ' => fd.regions.contains ρ')).map (fun ρ' => (ρ', 0))
    ConcreteAbsInterpDagPipeG (GF := GF) γt E resBor resLoan remAbs outerChildEdge
      remAbsShr outerChildEdgeShr r (llbcDagPendingLoansListAt r fd.params arg_llbcs)
      outerParents [] (fd.remSlotTysPanicFor r).length bp (!fd.emitBack && !fd.hasNonStaticMutSignature) ⊢
      OwnAbsEntryNested γt E L S S_sym ρ_abs ctx' (fracsReq' A_pipe.absId) (fracsOut' A_pipe.absId)
        A_pipe [] [] [] [] := by
  intro A_pipe outerParents
  subst hctx'_eq
  let ctx' := callDagPanicCtxExt ctx resBor remAbs outerChildEdge outlEdge
    remAbsShr outerChildEdgeShr outlEdgeShr L fd absIds pipeIds dirBorLoans nestEmpLoans
  let mainPairs := absIds.zip fd.regions
  let pipePairs := pipeIds.zip fd.nestedInnerRegionsDag
  let id_main := (lookupDagAbsId? mainPairs r).getD 0
  let pendingLoansIn := llbcDagPendingLoansListAt r fd.params arg_llbcs
  have hr_ni : r ∈ fd.nestedInnerRegionsDag := List.contains_iff_mem.mp hni
  have hfp := hfinds.2 r hr_ni
  have ⟨hq_eq, hf_eq⟩ := hq_empty r hr_ni
  have hpend_r := h_pend r hr
  have hpend_eq : pendingLoansIn =
      (P_in r).filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) := by
    dsimp only [pendingLoansIn]
    rw [llbcDagPendingLoansListAt_eq_flatMap r fd.params arg_llbcs]
    exact hpend_r.1
  have hP_len : (P_in r).length = pendingLoansIn.length := by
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
      (p, kp) ∈ (P_in r).zip pendingLoansIn →
      ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] ∧ kp = (L ℓ, τ) ∧ ctx'.resBor ℓ = resBor (L ℓ) := by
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
    have hpk' := hpk
    rw [hpend_eq] at hpk'
    obtain ⟨ℓ, τ, rfl, rfl⟩ := haux (P_in r) hpend_r.2 p kp hpk'
    have hmem_p : AbsProj.pendingProjLoans ℓ τ [r] ∈ P_in r := (List.of_mem_zip hpk).1
    exact ⟨ℓ, τ, rfl, rfl, hctx_pipe r hr _ hmem_p ℓ τ [r] rfl⟩
  have hP_in_nobor : ∀ p ∈ A_pipe.projs, p.isPendingProjBorrows = Bool.false := by
    dsimp only [A_pipe, dagPipePanicAbs]; intro p hp; obtain ⟨ℓ, τ, rfl⟩ := hpend_r.2 p hp; rfl
  have hno_nonpend : ∀ p ∈ A_pipe.projs, p.isPending = Bool.true := by
    dsimp only [A_pipe, dagPipePanicAbs]; intro p hp; obtain ⟨ℓ, τ, rfl⟩ := hpend_r.2 p hp; rfl
  have hfa_parents_aux : ∀ (Ls : List RegionVar),
      (∀ ρ' ∈ Ls, ρ' ∈ (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy r).filter (fun ρ' => fd.regions.contains ρ')) →
      List.Forall₂ (fun p pid =>
        (ctx'.edgeChildTys pid A_pipe.absId).length = p.2 ∧
        ∀ xs, outerChildEdge p.1 r xs ⊣⊢ ctx'.remAbs pid A_pipe.absId xs)
        (Ls.map fun ρ' => (ρ', 0))
        (Ls.filterMap (lookupDagAbsId? mainPairs)) ∧
      List.Forall₂ (fun p pid => outerChildEdgeShr p.1 r ⊣⊢ ctx'.remAbsShr pid A_pipe.absId)
        (Ls.map fun ρ' => (ρ', 0))
        (Ls.filterMap (lookupDagAbsId? mainPairs)) := by
    intro Ls hL
    induction Ls with
    | nil => exact ⟨.nil, .nil⟩
    | cons ρ' rest ih =>
      have hρ'_mem := hL ρ' List.mem_cons_self
      have hρ'_reg : ρ' ∈ fd.regions := List.contains_iff_mem.mp (List.mem_filter.mp hρ'_mem).2
      obtain ⟨aid', hlk', _⟩ := lookupDagAbsId?_some_of_mem_dag hlenA hρ'_reg
      have hget : (lookupDagAbsId? mainPairs ρ').getD 0 = aid' := by dsimp only [mainPairs]; rw [hlk']; rfl
      have hfm_ρ' := hfinds.1 ρ' hρ'_reg
      dsimp only at hfm_ρ'
      rw [hget] at hfm_ρ'
      have iht := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, List.filterMap_cons, mainPairs, hlk']
      refine ⟨.cons ⟨?_, fun xs => ?_⟩ iht.1, .cons ?_ iht.2⟩
      · dsimp only [ctx', callDagPanicCtxExt, A_pipe, dagPipePanicAbs]
        rw [hfm_ρ'.1, hfm_ρ'.2, hfp.1]; rfl
      · dsimp only [ctx', callDagPanicCtxExt, A_pipe, dagPipePanicAbs]
        rw [hfm_ρ'.1, hfm_ρ'.2, hfp.1]; exact .rfl
      · dsimp only [ctx', callDagPanicCtxExt, A_pipe, dagPipePanicAbs]
        rw [hfm_ρ'.1, hfm_ρ'.2, hfp.1]; exact .rfl
  have ⟨hfa_parents, hfa_parents_shr⟩ :
      List.Forall₂ (fun p pid =>
        (ctx'.edgeChildTys pid A_pipe.absId).length = p.2 ∧
        ∀ xs, outerChildEdge p.1 r xs ⊣⊢ ctx'.remAbs pid A_pipe.absId xs) outerParents A_pipe.waitsOn ∧
      List.Forall₂ (fun p pid => outerChildEdgeShr p.1 r ⊣⊢ ctx'.remAbsShr pid A_pipe.absId)
        outerParents A_pipe.waitsOn := by
    have hwaits_p : A_pipe.waitsOn = ((outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy r).filter
        (fun ρ' => fd.regions.contains ρ')).filterMap (lookupDagAbsId? mainPairs) := rfl
    rw [hwaits_p]
    exact hfa_parents_aux _ fun _ h => h
  have hA_pipe_vals : A_pipe.vals = [] := rfl
  have hA_pipe_projs : A_pipe.projs = P_in r := rfl
  have hprojLoans_nil : A_pipe.projLoansData = [] := by
    dsimp only [RegionAbs.projLoansData]; rw [hA_pipe_projs, List.filterMap_eq_nil_iff]
    intro p hp; obtain ⟨_, _, rfl⟩ := hpend_r.2 p hp; rfl
  have hprojBorrows_nil : A_pipe.projBorrowsData = [] := by
    dsimp only [RegionAbs.projBorrowsData]; rw [hA_pipe_projs, List.filterMap_eq_nil_iff]
    intro p hp; obtain ⟨_, _, rfl⟩ := hpend_r.2 p hp; rfl
  have hloansMutI : A_pipe.loansMutI = [] := by simp [RegionAbs.loansMutI, hA_pipe_vals]
  have hnumLoans : A_pipe.numLoansMutI = 0 := by simp [RegionAbs.numLoansMutI, hloansMutI]
  have hnumIn : A_pipe.numInSlots = 0 := by
    rw [RegionAbs.numInSlots, RegionAbs.inSlotData_length, hnumLoans, hprojLoans_nil]; rfl
  have hborsMutI : A_pipe.borrowsMutI = [] := by simp [RegionAbs.borrowsMutI, hA_pipe_vals]
  have hnumBors : A_pipe.numBorrowsMutI = 0 := by simp [RegionAbs.numBorrowsMutI, hborsMutI]
  have hnumOut : A_pipe.numOutSlots = 0 := by
    rw [RegionAbs.numOutSlots, RegionAbs.outSlotData_length, hnumBors, hprojBorrows_nil]; rfl
  have hpendIn_len : A_pipe.pendingProjLoansData.length =
      (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
    dsimp only [RegionAbs.pendingProjLoansData]; rw [hA_pipe_projs]
    exact pendingProjLoans_length_eq_dag_dp hP_len fun p kp hz => by
      obtain ⟨ℓ, τ, hp, hkp, _⟩ := hP_spec p kp hz
      exact ⟨ℓ, τ, hp, by rw [hkp]⟩
  have hpendOut_nil : A_pipe.pendingProjBorrowsData = [] := by
    dsimp only [RegionAbs.pendingProjBorrowsData]; rw [hA_pipe_projs, List.filterMap_eq_nil_iff]
    intro p hp; obtain ⟨_, _, rfl⟩ := hpend_r.2 p hp; rfl
  have hchild_sum_aux : ∀ {ps : List (RegionVar × Nat)} {ws : List AbsId},
      List.Forall₂ (fun p pid =>
        (ctx'.edgeChildTys pid A_pipe.absId).length = p.2 ∧
        ∀ xs, outerChildEdge p.1 r xs ⊣⊢ ctx'.remAbs pid A_pipe.absId xs) ps ws →
      (ws.map fun pid => (ctx'.edgeChildTys pid A_pipe.absId).length).sum = (ps.map Prod.snd).sum := by
    intro ps ws hfa; induction hfa with
    | nil => rfl
    | cons h0 _ ih => simp [h0.1, ih]
  have hchild_sum : (A_pipe.waitsOn.map fun pid => (ctx'.edgeChildTys pid A_pipe.absId).length).sum =
      (outerParents.map Prod.snd).sum := hchild_sum_aux hfa_parents
  have hallIn_len : (A_pipe.allInSlotData ctx'.edgeChildTys).length =
      (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length + (outerParents.map Prod.snd).sum := by
    rw [RegionAbs.allInSlotData, List.length_append, List.length_append,
      RegionAbs.inSlotData_length, hnumLoans, hprojLoans_nil, List.length_nil, Nat.add_zero,
      Nat.zero_add, hpendIn_len]
    dsimp only [RegionAbs.childOutSlotData]
    rw [List.length_flatMap, List.map_map]
    congr 1
    simp only [Function.comp_def, List.length_mapIdx]
    rw [hchild_sum]
    simp only [outerParents, List.map_map, Function.comp_def]
  have hallOut_len : A_pipe.allOutSlotData.length = 0 := by
    rw [RegionAbs.allOutSlotData, List.length_append, RegionAbs.outSlotData_length,
      hnumBors, hprojBorrows_nil, hpendOut_nil]; rfl
  have hctx_cons_p : ctx'.consumers A_pipe.absId = [id_main] := by
    dsimp only [ctx', callDagPanicCtxExt, A_pipe, dagPipePanicAbs, id_main, mainPairs]; rw [hfp.1]
  have hctx_child_p : ctx'.edgeChildTys A_pipe.absId id_main = fd.remSlotTysPanicFor r := by
    dsimp only [ctx', callDagPanicCtxExt, A_pipe, dagPipePanicAbs, id_main, mainPairs]; rw [hfp.1]; simp
  have hctx_rem_p : ∀ v, ctx'.remAbs A_pipe.absId id_main v = remAbs r v := fun v => by
    dsimp only [ctx', callDagPanicCtxExt, A_pipe, dagPipePanicAbs, id_main, mainPairs]; rw [hfp.1]; simp
  have hctx_remShr_p : ctx'.remAbsShr A_pipe.absId id_main = remAbsShr r := by
    dsimp only [ctx', callDagPanicCtxExt, A_pipe, dagPipePanicAbs, id_main, mainPairs]; rw [hfp.1]; simp
  have hchild_pipe : ctx'.childTys A_pipe.absId = fd.remSlotTysPanicFor r := by
    dsimp only [NestedResCtx.childTys]
    rw [hctx_cons_p, List.flatMap_cons, List.flatMap_nil, List.append_nil, hctx_child_p]
  have ⟨hps_out_emp, hpm_out_emp⟩ :=
    absProjOutputs_of_isPending_dp (GF := GF) (γt := γt) (S_sym := S_sym) hno_nonpend
  have hA_ns : A_pipe.isStatic = Bool.false :=
    isStatic_false_of_regions_singleton_ne_call rfl hr_ns
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  simp only [hA_ns, Bool.false_eq_true, ↓reduceIte]
  iintro Hconc
  isplitl []
  · iapply (TriplesAddrAgree.of_empty (L := L) (S := S) fun _ _ _ h => by
      obtain ⟨_, hz, _⟩ := h; rw [hA_pipe_vals] at hz; cases hz)
  iexists bp, [], [], iprop(emp), iprop(emp), iprop(emp)
  isplitl []
  · ipureintro
    refine ⟨hback_p, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    intro ℓ hl; dsimp only [A_pipe] at hl; rw [hq_eq] at hl; cases hl
  isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []
  · ipureintro; intro ℓ
    dsimp only [A_pipe]; rw [hf_eq, FracMap.empty_apply]; simp only [Option.isSome_none]
    dsimp only [RegionAbs.containsTopBorrowShrRes]; rw [hA_pipe_vals]; rfl
  irevert Hconc; dsimp only [ConcreteAbsInterpDagPipeG]; iintro Hconc
  isplit
  · icases BI.and_elim_l $$ Hconc with Hpure
    iintro %hp %_ls_in _ _ _ _ _ Hpend_s Hch_s _
    have hnp_p : noPureShr = Bool.false := hp.2
    have hpure_ok : (!fd.emitBack && !fd.hasNonStaticMutSignature) = Bool.true :=
      hpure_call r hr hp.1 hnp_p
    have hpend_c : absPendingProjShrInputs (GF := GF) γt ctx' A_pipe.projs ⊢
        concreteDagPendingProjShrInputs γt resBor r pendingLoansIn := by
      rw [hA_pipe_projs]
      exact absPendingProjShrInputs_to_concreteDag_dp hP_len hP_spec
    have hch_c := concreteChildEdgesShrIn_iff_absChildOutShrInputs outerChildEdgeShr ctx' r A_pipe.absId hfa_parents_shr
    imod Hpure $$ %hpure_ok [Hpend_s] [Hch_s] with ⟨_Hpend_so, Hrem_so⟩
    · iapply hpend_c; iexact Hpend_s
    · iapply hch_c.mpr; iexact Hch_s
    imodintro; iexists []
    isplitl []; · ipureintro; refine ⟨.nil, fun ℓ hl => by dsimp only [A_pipe] at hl; rw [hf_eq] at hl; cases hl⟩
    isplitl []; · dsimp only [A_pipe]; rw [hf_eq]; iapply (shrTokBag_empty (GF := GF) γt L S [])
    isplitl []; · rw [hps_out_emp]; ipureintro; trivial
    isplitl []; · rw [absPendingProjShrOutputs_of_noPendingBorrows_dp hP_in_nobor]; ipureintro; trivial
    isplitl [Hrem_so]; · rw [hctx_cons_p]; dsimp only [absChildOutShrOutputs]; rw [hctx_remShr_p]; isplitl [Hrem_so]; (iexact Hrem_so); (ipureintro; trivial)
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial
  · icases BI.and_elim_r $$ Hconc with Hfun
    iintro %allIns %nestedIns %Φ_fail %Ψ %_ls_in ⟨%hlen_ins, _⟩
      Hwp Hmut _ Hpend Hch Hch_s _ _ _ _ _ _ _ _
    have hlen_ins' : allIns.length =
        (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length + (outerParents.map Prod.snd).sum := by
      rw [← hallIn_len]; exact hlen_ins
    have hdp_in_pend : (allIns.drop A_pipe.numInSlots).take A_pipe.pendingProjLoansData.length =
        allIns.take (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
      rw [hnumIn, List.drop_zero, hpendIn_len]
    have hdp_in_ch : allIns.drop (A_pipe.numInSlots + A_pipe.pendingProjLoansData.length) =
        allIns.drop (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
      rw [hnumIn, Nat.zero_add, hpendIn_len]
    have hloans_nil : regionAbsLoanMutTys A_pipe = [] := by simp [regionAbsLoanMutTys, hA_pipe_vals]
    have hn_eq : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A_pipe)
        (allIns.take A_pipe.numLoansMutI) nestedIns ⊢ ⌜nestedIns = []⌝ := by
      rw [hloans_nil, hnumLoans, List.take_zero]
      cases nestedIns with
      | nil => iintro _; ipureintro; rfl
      | cons _ _ => dsimp only [absMutLoanInputsNested]; iintro H; iexfalso; iexact H
    icases hn_eq $$ Hmut with %rfl
    have hpend_c : absPendingProjInputs (GF := GF) γt ctx' A_pipe.projs
        ((allIns.drop A_pipe.numInSlots).take A_pipe.pendingProjLoansData.length) ⊢
        concreteDagPendingProjInputs γt resBor r pendingLoansIn
          (allIns.take (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length) := by
      rw [hdp_in_pend, hA_pipe_projs]
      exact absPendingProjInputs_to_concreteDag_dp hP_len hP_spec
    have hch_c := concreteChildEdgesIn_iff_absChildOutInputs outerChildEdge ctx' r A_pipe.absId
      (hvs := allIns.drop (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length) hfa_parents
    have hch_sc := concreteChildEdgesShrIn_iff_absChildOutShrInputs outerChildEdgeShr ctx' r A_pipe.absId hfa_parents_shr
    imod Hfun $$ %allIns %Φ_fail %Ψ %hlen_ins' Hwp [Hpend] [Hch] [Hch_s] with
      ⟨%pipeOuts, %hlen_po, HΨ, _Hpend_o, Hrem_o, Hrem_so⟩
    · iapply hpend_c; iexact Hpend
    · irevert Hch; rw [hdp_in_ch]; iintro Hch; iapply hch_c.mpr; iexact Hch
    · iapply hch_sc.mpr; iexact Hch_s
    imodintro; iexists pipeOuts, []
    isplitl []
    · ipureintro; refine ⟨?_, .nil, fun ℓ hl => by dsimp only [A_pipe] at hl; rw [hf_eq] at hl; cases hl⟩
      rw [hlen_po, hallOut_len, hchild_pipe]; simp
    iframe HΨ
    have hbm_nil : regionAbsBorrowMutTys A_pipe = [] := by simp [regionAbsBorrowMutTys, hA_pipe_vals]
    have hnumBors' : A_pipe.numBorrowsMut = 0 := hnumBors
    isplitl []; · rw [hbm_nil, hnumBors', List.take_zero]; dsimp only [absMutBorrowOutputsNested]; ipureintro; trivial
    isplitl []; · rw [hnumOut, hnumBors', List.take_zero, List.drop_zero, hpm_out_emp]; ipureintro; trivial
    isplitl []; · rw [hallOut_len, hnumOut, List.take_zero, List.drop_zero, absPendingProjOutputs_of_noPendingBorrows_dp hP_in_nobor]; ipureintro; trivial
    isplitl []; · rw [hloans_nil]; have hnumLoans' : A_pipe.numLoansMut = 0 := hnumLoans; rw [hnumLoans', List.take_zero]; dsimp only [absNestedLoanResiduals]; ipureintro; trivial
    isplitl [Hrem_o]
    · rw [hctx_cons_p, hallOut_len, List.drop_zero]; dsimp only [absChildOutOutputs]
      have hlen_c : pipeOuts.length = (fd.remSlotTysPanicFor r).length := by simpa [List.filterMap_nil] using hlen_po
      rw [hctx_child_p, hctx_rem_p]; simp only [hlen_c, Nat.le_refl, ↓reduceIte, List.take_of_length_le, List.drop_eq_nil_of_le]
      isplitl [Hrem_o]
      · have hnil_fm : (List.filterMap (fun (p : LLBC.Loan × Ty) => giveBackDataTyDag? [r] p.2) []).length = 0 := rfl
        irevert Hrem_o; rw [hnil_fm, List.drop_zero]; iintro Hrem_o; iexact Hrem_o
      · dsimp only [absChildOutOutputs]; ipureintro; trivial
    isplitl [Hrem_so]; · rw [hctx_cons_p]; dsimp only [absChildOutShrOutputs]; rw [hctx_remShr_p]; isplitl [Hrem_so]; (iexact Hrem_so); (ipureintro; trivial)
    isplitl []; · dsimp only [A_pipe]; rw [hf_eq]; iapply (shrTokBag_empty (GF := GF) γt L S [])
    isplitl []; · rw [hps_out_emp]; ipureintro; trivial
    isplitl []; · dsimp only [extraOutsEval, List.foldr_nil]; ipureintro; trivial
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem dag_main_panic_edge_spec {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_in : RegionVar → List Val × List AbsProj} {outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool} {ctx ctx' : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF} {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {L : Loan → LLBC.Loan} {dirBorLoans nestEmpLoans : List Loan}
    (hctx'_eq : ctx' = callDagPanicCtxExt ctx resBor remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr L fd absIds pipeIds dirBorLoans nestEmpLoans)
    (hlenA : absIds.length = fd.regions.length) (hlenP : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hfinds :
      (∀ r ∈ fd.regions, let aid_m := (lookupDagAbsId? (absIds.zip fd.regions) r).getD 0
        (pipeIds.zip fd.nestedInnerRegionsDag).find? (fun p => p.1 == aid_m) = none ∧
        (absIds.zip fd.regions).find? (fun p => p.1 == aid_m) = some (aid_m, r)) ∧
      (∀ r ∈ fd.nestedInnerRegionsDag, let aid_p := (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0
        (pipeIds.zip fd.nestedInnerRegionsDag).find? (fun p => p.1 == aid_p) = some (aid_p, r) ∧
        (absIds.zip fd.regions).find? (fun p => p.1 == aid_p) = none))
    (houtl_eq : ∀ ρ ∈ fd.regions, ∀ r_long ∈ fd.regions,
      ρ ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives r_long →
      outlEdgeTys ρ r_long = fd.remEdgeSlotTysPanicFor ρ r_long)
    {r : RegionVar} (hr : r ∈ fd.regions) :
    let nestedInner := fd.nestedInnerRegionsDag
    let outerOf := outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy
    let outlChildren := outlivesChildrenFor fd.regions nestedInner outerOf fd.outlives
    let isInner := nestedInner.contains r
    let mainPairs := absIds.zip fd.regions
    let pipePairs := pipeIds.zip nestedInner
    let id_pipe := (lookupDagAbsId? pipePairs r).getD 0
    let A_main := dagMainPanicAbs fd absIds pipeIds A_in outlEdgeTys noPureShr r
    let outlInEdges := (outlChildren r).map (fun rs => (rs, (fd.remEdgeSlotTysPanicFor rs r).length))
    let outlInIds := (outlChildren r).filterMap (lookupDagAbsId? mainPairs)
    let nestOutTargets := (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)).map (fun ρ_in => (ρ_in, 0))
    let nestOutIds := (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)).filterMap (lookupDagAbsId? pipePairs)
    let outlOutTargets := (fd.regions.filter (fun rl => (outlChildren rl).contains r)).map
      (fun rl => (rl, (fd.remEdgeSlotTysPanicFor r rl).length))
    let outlOutIds := (fd.regions.filter (fun rl => (outlChildren rl).contains r)).filterMap (lookupDagAbsId? mainPairs)
    (A_main.waitsOn = (if isInner then [id_pipe] else []) ++ outlInIds) ∧
    (isInner = Bool.true →
      (ctx'.edgeChildTys id_pipe A_main.absId).length = (if isInner then (fd.remSlotTysPanicFor r).length else 0) ∧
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
  intro nestedInner outerOf outlChildren isInner mainPairs pipePairs id_pipe A_main
    outlInEdges outlInIds nestOutTargets nestOutIds outlOutTargets outlOutIds
  let id_main := (lookupDagAbsId? mainPairs r).getD 0
  have hA_main_id : A_main.absId = id_main := rfl
  have hA_main_waits : A_main.waitsOn = if isInner then id_pipe :: outlInIds else outlInIds := rfl
  have hchild_m : A_main.childOutTys = fd.outerChildDataTysDagPanicAt r := by
    dsimp only [A_main, dagMainPanicAbs]
    exact dag_A_main_panic_childOutTys_eq (mainVals := fun ρ => (A_in ρ).1) (mainProjs := fun ρ => (A_in ρ).2)
      (noPureShr := noPureShr) rfl rfl hlenA houtl_eq hr
  obtain ⟨hf_m, hf_p⟩ := hfinds
  have hfm_r := hf_m r hr
  have hwaits : A_main.waitsOn = (if isInner then [id_pipe] else []) ++ outlInIds := by
    rw [hA_main_waits]; cases isInner <;> rfl
  have hpipe_edge : isInner = Bool.true →
      (ctx'.edgeChildTys id_pipe A_main.absId).length = (if isInner then (fd.remSlotTysPanicFor r).length else 0) ∧
      (∀ xs, remAbs r xs ⊣⊢ ctx'.remAbs id_pipe A_main.absId xs) ∧
      (remAbsShr r ⊣⊢ ctx'.remAbsShr id_pipe A_main.absId) := by
    intro his
    have hr_ni : r ∈ nestedInner := List.contains_iff_mem.mp his
    have hfp := hf_p r hr_ni
    have hcid : ((id_main == (lookupDagAbsId? mainPairs r).getD 0)) = Bool.true := beq_self_eq_true _
    rw [hA_main_id, hctx'_eq]
    refine ⟨?_, fun xs => ?_, ?_⟩
    · dsimp only [callDagPanicCtxExt]
      change (match pipePairs.find? (fun (p : AbsId × RegionVar) => p.1 == id_pipe) with
        | some (_, r') => if id_main == (lookupDagAbsId? mainPairs r').getD 0 then fd.remSlotTysPanicFor r' else []
        | none => _).length = _
      rw [hfp.1]; simp only [hcid, his, ↓reduceIte]
    · dsimp only [callDagPanicCtxExt]
      change remAbs r xs ⊣⊢ match pipePairs.find? (fun (p : AbsId × RegionVar) => p.1 == id_pipe) with
        | some (_, r') => if id_main == (lookupDagAbsId? mainPairs r').getD 0 then remAbs r' xs else iprop(emp)
        | none => _
      rw [hfp.1]; simp only [hcid, ↓reduceIte]; exact .rfl
    · dsimp only [callDagPanicCtxExt]
      change remAbsShr r ⊣⊢ match pipePairs.find? (fun (p : AbsId × RegionVar) => p.1 == id_pipe) with
        | some (_, r') => if id_main == (lookupDagAbsId? mainPairs r').getD 0 then remAbsShr r' else iprop(emp)
        | none => _
      rw [hfp.1]; simp only [hcid, ↓reduceIte]; exact .rfl
  have houtl_in_aux : ∀ (Ls : List RegionVar),
      (∀ rs ∈ Ls, rs ∈ outlChildren r) →
      List.Forall₂ (fun p pid =>
        (ctx'.edgeChildTys pid A_main.absId).length = p.2 ∧
        ∀ xs, outlEdge p.1 r xs ⊣⊢ ctx'.remAbs pid A_main.absId xs)
        (Ls.map fun rs => (rs, (fd.remEdgeSlotTysPanicFor rs r).length))
        (Ls.filterMap (lookupDagAbsId? mainPairs)) ∧
      List.Forall₂ (fun p pid =>
        outlEdgeShr p.1 r ⊣⊢ ctx'.remAbsShr pid A_main.absId)
        (Ls.map fun rs => (rs, (fd.remEdgeSlotTysPanicFor rs r).length))
        (Ls.filterMap (lookupDagAbsId? mainPairs)) := by
    intro Ls hL
    induction Ls with
    | nil => exact ⟨.nil, .nil⟩
    | cons rs Ls ih =>
      have hrs_outl := hL rs List.mem_cons_self
      have hrs_reg : rs ∈ fd.regions := outlivesChildrenFor_mem_regions hrs_outl
      obtain ⟨id_rs, hlk_rs, _⟩ := lookupDagAbsId?_some_of_mem_dag hlenA hrs_reg
      have hget : (lookupDagAbsId? mainPairs rs).getD 0 = id_rs := by
        dsimp only [mainPairs]; rw [hlk_rs]; rfl
      have hfm_rs := hf_m rs hrs_reg
      rw [hget] at hfm_rs
      have hc_rs : (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
          (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives r).contains rs = Bool.true :=
        List.contains_iff_mem.mpr hrs_outl
      have iht := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hlk_mp : lookupDagAbsId? mainPairs rs = some id_rs := hlk_rs
      simp only [List.map_cons, List.filterMap_cons, hlk_mp]
      refine ⟨.cons ⟨?_, fun xs => ?_⟩ iht.1, .cons ?_ iht.2⟩
      · rw [hA_main_id, hctx'_eq]; dsimp only [callDagPanicCtxExt, id_main, mainPairs, pipePairs]
        rw [hfm_rs.1, hfm_rs.2, hfm_r.1, hfm_r.2]; simp only [hc_rs, ↓reduceIte]
      · rw [hA_main_id, hctx'_eq]; dsimp only [callDagPanicCtxExt, id_main, mainPairs, pipePairs]
        rw [hfm_rs.1, hfm_rs.2, hfm_r.1, hfm_r.2]; exact .rfl
      · rw [hA_main_id, hctx'_eq]; dsimp only [callDagPanicCtxExt, id_main, mainPairs, pipePairs]
        rw [hfm_rs.1, hfm_rs.2, hfm_r.1, hfm_r.2]; exact .rfl
  have houtl_in := houtl_in_aux _ fun _ h => h
  have hcons_eq : ctx'.consumers A_main.absId = nestOutIds ++ outlOutIds := by
    rw [hA_main_id, hctx'_eq]
    dsimp only [callDagPanicCtxExt, id_main, nestOutIds, outlOutIds, mainPairs, pipePairs,
      nestedInner, outerOf, outlChildren]
    rw [hfm_r.1, hfm_r.2]
  have hnest_out_aux : ∀ (Ls : List RegionVar),
      (∀ ρ_in ∈ Ls, ρ_in ∈ nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)) →
      List.Forall₂ (fun t cid =>
        (ctx'.edgeChildTys A_main.absId cid).length = t.2 ∧
        ∀ xs, outerChildEdge r t.1 xs ⊣⊢ ctx'.remAbs A_main.absId cid xs)
        (Ls.map fun ρ_in => (ρ_in, 0))
        (Ls.filterMap (lookupDagAbsId? pipePairs)) ∧
      List.Forall₂ (fun t cid =>
        outerChildEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A_main.absId cid)
        (Ls.map fun ρ_in => (ρ_in, 0))
        (Ls.filterMap (lookupDagAbsId? pipePairs)) := by
    intro Ls hL
    induction Ls with
    | nil => exact ⟨.nil, .nil⟩
    | cons ρ_in Ls ih =>
      have hm := List.mem_filter.mp (hL ρ_in List.mem_cons_self)
      obtain ⟨id_in, hlk_in, _⟩ := lookupDagAbsId?_some_of_mem_dag hlenP hm.1
      have hget : (lookupDagAbsId? pipePairs ρ_in).getD 0 = id_in := by
        dsimp only [pipePairs]; rw [hlk_in]; rfl
      have hfp_in := hf_p ρ_in hm.1
      rw [hget] at hfp_in
      have iht := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hlk_pp : lookupDagAbsId? pipePairs ρ_in = some id_in := hlk_in
      simp only [List.map_cons, List.filterMap_cons, hlk_pp]
      refine ⟨.cons ⟨?_, fun xs => ?_⟩ iht.1, .cons ?_ iht.2⟩
      · rw [hA_main_id, hctx'_eq]; dsimp only [callDagPanicCtxExt, id_main, mainPairs, pipePairs, nestedInner]
        rw [hfm_r.1, hfm_r.2, hfp_in.1]; rfl
      · rw [hA_main_id, hctx'_eq]; dsimp only [callDagPanicCtxExt, id_main, mainPairs, pipePairs, nestedInner]
        rw [hfm_r.1, hfm_r.2, hfp_in.1]; exact .rfl
      · rw [hA_main_id, hctx'_eq]; dsimp only [callDagPanicCtxExt, id_main, mainPairs, pipePairs, nestedInner]
        rw [hfm_r.1, hfm_r.2, hfp_in.1]; exact .rfl
  have hnest_out := hnest_out_aux _ fun _ h => h
  have houtl_out_aux : ∀ (Ls : List RegionVar),
      (∀ rl ∈ Ls, rl ∈ fd.regions.filter (fun rl => (outlChildren rl).contains r)) →
      List.Forall₂ (fun t cid =>
        (ctx'.edgeChildTys A_main.absId cid).length = t.2 ∧
        ∀ xs, outlEdge r t.1 xs ⊣⊢ ctx'.remAbs A_main.absId cid xs)
        (Ls.map fun rl => (rl, (fd.remEdgeSlotTysPanicFor r rl).length))
        (Ls.filterMap (lookupDagAbsId? mainPairs)) ∧
      List.Forall₂ (fun t cid =>
        outlEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A_main.absId cid)
        (Ls.map fun rl => (rl, (fd.remEdgeSlotTysPanicFor r rl).length))
        (Ls.filterMap (lookupDagAbsId? mainPairs)) := by
    intro Ls hL
    induction Ls with
    | nil => exact ⟨.nil, .nil⟩
    | cons rl Ls ih =>
      have hm := List.mem_filter.mp (hL rl List.mem_cons_self)
      obtain ⟨id_rl, hlk_rl, _⟩ := lookupDagAbsId?_some_of_mem_dag hlenA hm.1
      have hget : (lookupDagAbsId? mainPairs rl).getD 0 = id_rl := by
        dsimp only [mainPairs]; rw [hlk_rl]; rfl
      have hfm_rl := hf_m rl hm.1
      rw [hget] at hfm_rl
      have iht := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hlk_mp : lookupDagAbsId? mainPairs rl = some id_rl := hlk_rl
      have hc_outl : (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
          (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives rl).contains r = Bool.true := hm.2
      simp only [List.map_cons, List.filterMap_cons, hlk_mp]
      refine ⟨.cons ⟨?_, fun xs => ?_⟩ iht.1, .cons ?_ iht.2⟩
      · rw [hA_main_id, hctx'_eq]; dsimp only [callDagPanicCtxExt, id_main, mainPairs, pipePairs]
        rw [hfm_r.1, hfm_r.2, hfm_rl.1, hfm_rl.2]; simp only [hc_outl, ↓reduceIte]
      · rw [hA_main_id, hctx'_eq]; dsimp only [callDagPanicCtxExt, id_main, mainPairs, pipePairs]
        rw [hfm_r.1, hfm_r.2, hfm_rl.1, hfm_rl.2]; exact .rfl
      · rw [hA_main_id, hctx'_eq]; dsimp only [callDagPanicCtxExt, id_main, mainPairs, pipePairs]
        rw [hfm_r.1, hfm_r.2, hfm_rl.1, hfm_rl.2]; exact .rfl
  have houtl_out := houtl_out_aux _ fun _ h => h
  have hnest_sum_zero : (nestOutTargets.map Prod.snd).sum = 0 := by
    dsimp only [nestOutTargets]
    induction (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)) with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add, ih]
  have hchild_len : A_main.childOutTys.length =
      (nestOutTargets.map Prod.snd).sum + (outlOutTargets.map Prod.snd).sum := by
    rw [hchild_m, hnest_sum_zero, Nat.zero_add]
    dsimp only [FunDecl.outerChildDataTysDagPanicAt, outlOutTargets, outlChildren, nestedInner]
    have ho : outerOf = fd.outerRegionsOfInnerDag := funext (outerRegionsOfInnerDagTys_eq_fd_dp fd)
    rw [ho, List.length_flatMap, List.map_map]; rfl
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
    change ((ctx'.consumers A_main.absId).flatMap (ctx'.edgeChildTys A_main.absId)).length = A_main.childOutTys.length
    rw [hcons_eq, List.flatMap_append, List.length_append, hsum_fa hnest_out.1, hsum_fa houtl_out.1, ← hchild_len]
  exact ⟨hwaits, hpipe_edge, houtl_in.1, houtl_in.2, hcons_eq, hnest_out.1, houtl_out.1,
    hnest_out.2, houtl_out.2, hchild_len, hchildTys_ctx⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private def DagRegAllSpec (L : Loan → LLBC.Loan) (Ω_n : State) (fd : FunDecl)
    (argVals : List Val) (arg_llbcs : List LLBC.Val) : Prop :=
  ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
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
      ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem dag_main_panic_slot_spec {L : Loan → LLBC.Loan} {ctx' : NestedResCtx GF}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {A_in : RegionVar → List Val × List AbsProj} {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in : RegionVar → List AbsProj}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    (hlen_llbcs : fd.params.length = arg_llbcs.length) (hlen_hvs : arg_hvs.length = fd.params.length)
    (htm_args : List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) (fd.params.map Prod.snd) (arg_llbcs.zip arg_hvs))
    (h_reg_all : DagRegAllSpec L Ω_n fd argVals arg_llbcs)
    (hin_dag : ∀ r ∈ fd.regions, ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) (A_in_dir r) (A_in_nest r) (A_in r).2 (P_in r))
    (hA_in_vals : ∀ r ∈ fd.regions, (A_in r).1 = A_in_dir r ++ A_in_nest r)
    (hctx_resBor_dir : ∀ r ∈ fd.regions, ∀ sl ∈ (A_in_dir r).flatMap activeBorrowMutTys,
      isNestedMutSlot sl.2 = Bool.true → ctx'.resBor sl.1 = resBor (L sl.1))
    {r : RegionVar} (hr : r ∈ fd.regions) {A_main : RegionAbs}
    (hA_main_vals : A_main.vals = (A_in r).1) (hA_main_projs : A_main.projs = (A_in r).2)
    {id_pipe : AbsId} {outlInEdges : List (RegionVar × Nat)} {outlInIds : List AbsId}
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
    (∀ a ∈ regionAbsLoanMutTys A_main,
      isNestedMutSlot a.2 = Bool.true → ctx'.resLoan a.1 = resLoan (L a.1)) ∧
    (regionAbsBorrowMutTys A_main =
      (A_in_dir r).flatMap activeBorrowMutTys ++ (A_in_nest r).flatMap activeBorrowMutTys) ∧
    (A_main.numLoansMutI = ([] : List (LLBC.Loan × Ty)).length) ∧
    (A_main.projLoansData.length = ([] : List (Ty × LLBC.Val)).length) ∧
    (A_main.numInSlots = ([] : List (LLBC.Loan × Ty)).length + ([] : List (Ty × LLBC.Val)).length) ∧
    ((A_main.allInSlotData ctx'.edgeChildTys).length =
      (([] : List (LLBC.Loan × Ty)).length + ([] : List (Ty × LLBC.Val)).length) +
      ((if isInner then (if isInner then (fd.remSlotTysPanicFor r).length else 0) else 0) +
        (outlInEdges.map Prod.snd).sum)) ∧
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
    List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
      borrowsOut ((A_in_dir r).flatMap activeBorrowMutTys) ∧
    (∀ sl ∈ (A_in_dir r).flatMap activeBorrowMutTys,
      isNestedMutSlot sl.2 = Bool.true → ctx'.resBor sl.1 = resBor (L sl.1)) := by
  intro isInner borrowsOut projMutOut_dir projMutOut srcSlotTys
  have hpin_r := hin_dag r hr
  have hreg_r := h_reg_all r hr _ _ _ _ hpin_r
  have hclean_in := projInputsDag_vals_clean hpin_r
  have hsrcSlotTys : srcSlotTys = borrowsOut.map (fun kp => eraseTyData kp.2) ++
      projMutOut.map (fun q => giveBackDataTy [r] q.1) := by
    have hpm_eq : projMutOut = projMutOut_dir ++
        (if fd.nestedInnerRegionsDag.contains r then
          (fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2 else []) := by
      dsimp only [projMutOut, projMutOut_dir, isInner]
      by_cases hc : fd.nestedInnerRegionsDag.contains r = Bool.true
      · simp only [hc, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact dag_mainOutDataTysDagAt_eq_srcSlotTys hlen_llbcs hlen_hvs htm_args hr hpm_eq
  have hno_pend_all : ∀ p ∈ A_main.projs, p.isPending = Bool.false := fun p hp => by
    rw [hA_main_projs] at hp; obtain ⟨_, _, rfl⟩ := projInputsDag_projs_projBorrows hpin_r p hp; rfl
  have hloans_nil : regionAbsLoanMutTys A_main = [] := by
    dsimp only [regionAbsLoanMutTys]
    rw [hA_main_vals, hA_in_vals r hr]
    exact List.flatMap_eq_nil_iff.mpr fun w hw =>
      activeLoanMutTys_eq_nil_of_containsLoanMut_false w (hclean_in w hw).2.1
  have hbms_eq : regionAbsBorrowMutTys A_main =
      (A_in_dir r).flatMap activeBorrowMutTys ++ (A_in_nest r).flatMap activeBorrowMutTys := by
    dsimp only [regionAbsBorrowMutTys]
    rw [hA_main_vals, hA_in_vals r hr, List.flatMap_append]
  have hlen_loans : A_main.numLoansMutI = 0 := by
    have hval_len : ∀ v : Val, v.activeLoansMutI.length = (activeLoanMutTys v).length := fun v => by
      induction v <;> simp [activeLoanMutTys, Val.activeLoansMutI, *]
    have hlen_lmi : A_main.numLoansMutI = (regionAbsLoanMutTys A_main).length := by
      simp only [RegionAbs.numLoansMutI, RegionAbs.loansMutI, regionAbsLoanMutTys, List.length_flatMap]
      congr 1; exact List.map_congr_left fun v _ => hval_len v
    rw [hlen_lmi, hloans_nil]; rfl
  have hlen_projLoans : A_main.projLoansData.length = 0 := by
    dsimp only [RegionAbs.projLoansData]
    rw [hA_main_projs, List.length_eq_zero_iff, List.filterMap_eq_nil_iff]
    intro p hp; obtain ⟨_, _, rfl⟩ := projInputsDag_projs_projBorrows hpin_r p hp; rfl
  have hlen_inSlots : A_main.numInSlots = 0 := by
    rw [RegionAbs.numInSlots_eq]
    change A_main.numLoansMutI + A_main.projLoansData.length = 0
    rw [hlen_loans, hlen_projLoans]
  have hpend_in_nil : A_main.pendingProjLoansData = [] := by
    dsimp only [RegionAbs.pendingProjLoansData]; rw [hA_main_projs]
    exact List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨_, _, rfl⟩ := projInputsDag_projs_projBorrows hpin_r p hp; rfl
  have hpend_out_nil : A_main.pendingProjBorrowsData = [] := by
    dsimp only [RegionAbs.pendingProjBorrowsData]; rw [hA_main_projs]
    exact List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨_, _, rfl⟩ := projInputsDag_projs_projBorrows hpin_r p hp; rfl
  have hlen_allIn : (A_main.allInSlotData ctx'.edgeChildTys).length =
      (0 + 0) +
      ((if isInner then (if isInner then (fd.remSlotTysPanicFor r).length else 0) else 0) +
        (outlInEdges.map Prod.snd).sum) := by
    rw [RegionAbs.allInSlotData, List.length_append, List.length_append,
      RegionAbs.inSlotData_length, hlen_loans, hlen_projLoans, hpend_in_nil, List.length_nil, Nat.add_zero]
    congr 1
    dsimp only [RegionAbs.childOutSlotData]
    rw [List.length_flatMap, hwaits]
    have hsum_outl : (outlInIds.map fun pid => (ctx'.edgeChildTys pid A_main.absId).length).sum =
        (outlInEdges.map Prod.snd).sum := by
      clear hwaits
      induction hfa_outlIn with
      | nil => rfl
      | cons h0 _ ih => simp only [List.map_cons, List.sum_cons, h0, ih]
    by_cases his : isInner = Bool.true
    · have his' : fd.nestedInnerRegionsDag.contains r = Bool.true := his
      have hpl := hpipe_len his'
      simp only [his, his', ↓reduceIte, List.singleton_append, List.map_cons, List.sum_cons,
        List.length_mapIdx] at hpl ⊢
      rw [hpl, hsum_outl]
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
      congr 1; exact List.map_congr_left fun v _ => hval_len v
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
    have hbm_map : (A_main.borrowsMutData.map fun x => (SlotKey.loan x.1, x.2)).map Prod.snd =
        (regionAbsBorrowMutTys A_main).map (fun p => eraseTyData p.2) := by
      rw [List.map_map]
      simp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys, List.map_flatMap]
      congr 1; funext v; exact hval_map v
    rw [List.map_append, hbm_map, hbms_eq, List.map_append]
    have hdir_map : ((A_in_dir r).flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) =
        borrowsOut.map (fun kp => eraseTyData kp.2) := by
      have hgo : ∀ {bs : List (LLBC.Loan × Ty)} {sls : List (Loan × Ty)},
          List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2) bs sls →
          sls.map (fun p => eraseTyData p.2) = bs.map (fun kp => eraseTyData kp.2) := by
        intro bs sls hfa; induction hfa with
        | nil => rfl
        | cons h0 _ ih => simp only [List.map_cons, h0.2, ih]
      exact hgo hreg_r.1
    rw [hdir_map, List.append_assoc]; rfl
  have hlen_allOut : A_main.allOutSlotData.length =
      borrowsOut.length + ((A_in_nest r).flatMap activeBorrowMutTys).length +
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).length := by
    rw [← List.length_map (f := Prod.snd), hallOut_tys]
    simp only [List.length_append, List.length_map]; omega
  have hlen_outSlots : A_main.numOutSlots =
      borrowsOut.length + ((A_in_nest r).flatMap activeBorrowMutTys).length +
        (A_main.projs.filterMap AbsProj.projBorrowsSlotData?).length := by
    dsimp only [RegionAbs.numOutSlots, RegionAbs.projBorrowsData]
    rw [RegionAbs.outSlotData_length, hlen_bms]; rfl
  exact ⟨hsrcSlotTys, hno_pend_all, (by rw [hloans_nil]; exact .nil),
    (fun a ha => by rw [hloans_nil] at ha; cases ha), hbms_eq, hlen_loans, hlen_projLoans,
    hlen_inSlots, hlen_allIn, hlen_bms_dir, hlen_bms, hallOut_tys, hlen_allOut, hlen_outSlots,
    hreg_r.1, hctx_resBor_dir r hr⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem dag_main_panic_projMut_spec {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S_sym : SymCtx} {ctx' : NestedResCtx GF} {Ω_n : State} {fd : FunDecl}
    {argVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {A_in : RegionVar → List Val × List AbsProj} {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in : RegionVar → List AbsProj}
    (hdag : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true)
    (htm_args : List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) (fd.params.map Prod.snd) (arg_llbcs.zip arg_hvs))
    (h_reg_all : DagRegAllSpec L Ω_n fd argVals arg_llbcs)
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
    (hctx_resBor_nest : ∀ r ∈ fd.regions, ∀ sl ∈ (A_in_nest r).flatMap activeBorrowMutTys,
      isNestedMutSlot sl.2 = Bool.true → ∀ v shr, (emp : IProp GF) ⊢ ctx'.resBor sl.1 v shr)
    {r : RegionVar} (hr : r ∈ fd.regions)
    {A_main : RegionAbs} (hA_main_projs : A_main.projs = (A_in r).2) :
    let isInner := fd.nestedInnerRegionsDag.contains r
    let projMutOut_dir := (fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2
    let projMutOut_nestConc := if isInner then
      (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2 else []
    let projMutOut_nestSym := if isInner then
      (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2 else []
    let projMutOut := if isInner then
      projMutOut_dir ++ ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2)
      else projMutOut_dir
    (projMutOut = projMutOut_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym)) ∧
    (projMutOut_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = []) ∧
    TyFlattenTargetMatchDagList r (projMutOut_nestConc.map Prod.fst)
      (((A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
    TyFlattenTargetMatchDagList r ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst)
      ((A_main.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) ∧
    ((∀ hvs, hvs.length = projMutOut_nestConc.length →
      concreteProjMut (GF := GF) γt r projMutOut_nestConc hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt L ctx'
          ((A_in_nest r).flatMap activeBorrowMutTys)
          (flattenDataValsToTys (projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1)
            (((A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)) ∧
     (∀ hvs, hvs.length = ([] : List (Ty × LLBC.Val)).length →
      absProjMutInputs (GF := GF) γt S_sym A_main.projs hvs ⊢ concreteProjMut γt r [] hvs) ∧
     (∀ hvs, hvs.length = (projMutOut_dir ++ projMutOut_nestSym).length →
      concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
        absProjMutOutputs γt S_sym A_main.projs
          (flattenDataValsToTys ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
            ((A_main.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))) := by
  intro isInner projMutOut_dir projMutOut_nestConc projMutOut_nestSym projMutOut
  have hpin_r := hin_dag r hr
  have hreg_r := h_reg_all r hr _ _ _ _ hpin_r
  have hni_false_nest : isInner = Bool.false →
      A_in_nest r = [] ∧ projMutOut_nestConc = [] ∧ projMutOut_nestSym = [] := by
    intro hnf
    have hni_nm : r ∉ fd.nestedInnerRegionsDag := fun hm => by
      have hc : isInner = Bool.true := List.contains_iff_mem.mpr hm
      rw [hc] at hnf; cases hnf
    exact ⟨(projInputsDag_nest_pipe_empty_of_not_inner hr hni_nm hpin_r).1,
      by dsimp only [projMutOut_nestConc]; simp [hnf],
      by dsimp only [projMutOut_nestSym]; simp [hnf]⟩
  have hpm_out_eq : projMutOut = projMutOut_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym) := by
    by_cases his : isInner = Bool.true
    · simp only [projMutOut, projMutOut_nestConc, projMutOut_nestSym, projMutOut_dir, his, ↓reduceIte,
        hreg_r.2.2.2.1]
    · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr his
      simp only [projMutOut, projMutOut_nestConc, projMutOut_nestSym, projMutOut_dir, hnf,
        Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have hws := wellShapedDagSig_unfold_ne hdag hwsDag
  have hfa_len := htm_args.length_eq
  simp only [List.length_map, List.length_zip] at hfa_len
  have hno_mix_in : projMutOut_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = [] := by
    by_cases his : isInner = Bool.true
    · have hr_ni : r ∈ fd.nestedInnerRegionsDag := List.contains_iff_mem.mp his
      rcases (hws.2.2.2.2.2.1 r hr_ni).2.2.2.1 with hnest_nil | hmay_f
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
        have hnc : projMutOut_nestConc = [] := by dsimp only [projMutOut_nestConc]; simp [his, hnat.1]
        have hns : projMutOut_nestSym = [] := by dsimp only [projMutOut_nestSym]; simp [his, hnat.2]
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
  have hm_conc_dag : TyFlattenTargetMatchDagList r (projMutOut_nestConc.map Prod.fst)
      (((A_in_nest r).flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) := by
    by_cases his : isInner = Bool.true
    · have hnc : projMutOut_nestConc = (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2 := by
        dsimp only [projMutOut_nestConc]; simp [his]
      rw [hnc]; exact hreg_r.2.2.2.2.1
    · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr his
      obtain ⟨hnp, hc, _⟩ := hni_false_nest hnf
      rw [hnp, hc]; exact .nil
  have hm_sym_dag : TyFlattenTargetMatchDagList r ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst)
      ((A_main.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) := by
    rw [hA_main_projs]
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
      rw [hns, List.append_nil]; exact hsym_orig
  refine ⟨hpm_out_eq, hno_mix_in, hm_conc_dag, hm_sym_dag, ?_, ?_, ?_⟩
  · intro hvs hlen
    by_cases his : isInner = Bool.true
    · have hnc : projMutOut_nestConc = (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2 := by
        dsimp only [projMutOut_nestConc]; simp [his]
      rw [hnc] at hlen ⊢
      exact h_concMut r hr _ _ _ _ hpin_r ctx' (hctx_resBor_nest r hr) hvs hlen
    · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr his
      obtain ⟨hnp, _, _⟩ := hni_false_nest hnf
      dsimp only [projMutOut_nestConc] at hlen ⊢
      simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
      cases hvs with
      | nil =>
        rw [hnp]
        simp only [List.flatMap_nil, List.map_nil, flattenDataValsToTys, absMutBorrowOutputsNested, concreteProjMut]
        iintro _; ipureintro; trivial
      | cons _ _ => cases hlen
  · intro hvs hlen
    cases hvs with
    | nil => dsimp only [concreteProjMut]; iintro _; ipureintro; trivial
    | cons _ _ => cases hlen
  · intro hvs hlen
    rw [hA_main_projs]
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
      have hns : projMutOut_nestSym = (fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2 := by
        dsimp only [projMutOut_nestSym]; simp [his, hnest_at.2]
      rw [hns] at hlen ⊢
      exact h_projMut r hr _ _ _ _ hpin_r hvs hlen

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem dag_main_panic_shr_spec
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {Ω_n : State} {fd : FunDecl}
    {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {A_in : RegionVar → List Val × List AbsProj}
    {A_in_dir A_in_nest : RegionVar → List Val}
    {P_in : RegionVar → List AbsProj}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hperm : (allShrs.filter (·.1 != staticRegion)).Perm
      (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_ok : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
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
    {r : RegionVar} (hr : r ∈ fd.regions) (hr_ns : r ≠ staticRegion)
    {A_main : RegionAbs}
    (hA_main_vals : A_main.vals = (A_in r).1)
    (hA_main_projs : A_main.projs = (A_in r).2) :
    let isInner := fd.nestedInnerRegionsDag.contains r
    let projShrOut := if isInner then
      (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2
      else (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2
    let inShrs_r := inShrs.filter fun x => x.1 == r
    let shrs_r : List (RegionVar × Loan × PosFrac × LLBC.Val) := []
    let tok_args := shrTokAt r allShrs
    let tok_inShrs := inShrs_r.map fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)
    let tok_symOut := shrTokAt r symShrs
    (absProjShrInputs (GF := GF) γt S_sym A_main.projs ⊢
      rawShrTokBag γt [] ∗ concreteProjShr γt r []) ∧
    (rawShrTokBag (GF := GF) γt tok_symOut ∗ concreteProjShr γt r projShrOut ⊢
      absProjShrOutputs γt S_sym A_main.projs) ∧
    (∀ ℓ, ((shrFoldNested shrs_r) ℓ).isSome = Bool.true → A_main.containsLoanShr ℓ = Bool.true) ∧
    (∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = A_main.containsTopBorrowShrRes ℓ) ∧
    ([] : List (LLBC.Loan × ShrFrac × LLBC.Val)).Perm ([] ++ []) ∧
    tok_args.Perm (tok_inShrs ++ tok_symOut) ∧
    (shrs_r.map (fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = []) ∧
    (inShrs_r.map (fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_inShrs) ∧
    (∀ x ∈ shrs_r, ∃ hv, S x.2.1 = some (x.2.2.2, hv)) ∧
    (∀ x ∈ inShrs_r, ∃ hv, S x.2.1 = some (x.2.2.2, hv)) := by
  intro isInner projShrOut inShrs_r shrs_r tok_args tok_inShrs tok_symOut
  have hpin_r := hin_dag r hr
  have hclean_in := projInputsDag_vals_clean hpin_r
  have hno_pl_in : ∀ p ∈ A_main.projs, p.isProjLoans = Bool.false := fun p hp => by
    rw [hA_main_projs] at hp; obtain ⟨_, _, rfl⟩ := projInputsDag_projs_projBorrows hpin_r p hp; rfl
  have hps_in' : absProjShrInputs (GF := GF) γt S_sym A_main.projs ⊢
      rawShrTokBag γt [] ∗ concreteProjShr γt r [] := by
    rw [absProjShrInputs_of_noProjLoans hno_pl_in]
    dsimp only [rawShrTokBag, concreteProjShr]
    iintro _; isplitl []; (ipureintro; trivial); (ipureintro; trivial)
  have hps_out' : rawShrTokBag (GF := GF) γt tok_symOut ∗ concreteProjShr γt r projShrOut ⊢
      absProjShrOutputs γt S_sym A_main.projs := by
    rw [hA_main_projs]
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
  have hfout_dom : ∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = A_main.containsTopBorrowShrRes ℓ := by
    intro ℓ
    have hdom := h_inShr_dom r hr _ _ _ _ hpin_r ℓ
    have htop : A_main.containsTopBorrowShrRes ℓ =
        ((A_in_dir r ++ A_in_nest r).any (Val.containsBorrowShrRes ℓ)) := by
      dsimp only [RegionAbs.containsTopBorrowShrRes]
      rw [hA_main_vals, hA_in_vals r hr]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨w, hw, hwt⟩
        exact ⟨w, hw, Val.containsBorrowShrRes_of_containsTopBorrowShrRes hwt⟩
      · rintro ⟨w, hw, hwb⟩
        refine ⟨w, hw, ?_⟩
        have hno_ls : ∀ ℓ', Val.containsLoanShr ℓ' w = Bool.false := fun ℓ' =>
          containsLoanShr_false_of_findSharedLoan?_none_dag w ((hclean_in w hw).1 ℓ')
        rwa [Val.containsTopBorrowShrRes_eq_containsBorrowShrRes_of_no_loanShr hno_ls]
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
  have hall_shrs_perm : tok_args.Perm (tok_inShrs ++ tok_symOut) := by
    have hp := (hperm.filter fun x => x.1 == r).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)
    dsimp only [tok_args, tok_inShrs, inShrs_r, tok_symOut]
    rw [← shrTokAt_filter_nonStatic_eq hr_ns allShrs]
    dsimp only [shrTokAt]
    refine hp.trans ?_
    rw [List.filter_append, List.map_append, List.filter_map, List.map_map]
    simp only [Function.comp_def]
    exact .rfl
  exact ⟨hps_in', hps_out',
    (fun ℓ hls => by simp [shrs_r, shrFoldNested, FracMap.empty] at hls),
    hfout_dom, List.Perm.refl [], hall_shrs_perm, rfl, rfl,
    (fun _ hx => by dsimp only [shrs_r] at hx; cases hx),
    (fun x hx => (hin_ok x (List.mem_filter.mp hx).1).2.2)⟩

theorem branchPostNested_mono_cons {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {r₀ : Outcome} {Ω₀ : State} {S : List (Outcome × State)}
    {k₀ : ContITree Eff R} {K : List (ContITree Eff R)}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF} {w : PL.Iris.RtVal} :
    BranchPostNested (GF := GF) CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ w ⊢
      BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext ((r₀, Ω₀) :: S) (k₀ :: K) Φ_fail Ψ w := by
  unfold BranchPostNested
  iintro (Hab | ⟨%i, %hi, %hk, %ρ', %ctx', ⟨%hw, %hwf, %hctx⟩, Hfr, Hwp⟩)
  · ileft; iexact Hab
  · iright
    iexists i + 1, (Nat.succ_lt_succ hi), (Nat.succ_lt_succ hk), ρ', ctx'
    dsimp only [List.getElem_cons_succ]
    isplitl []; · ipureintro; exact ⟨hw, hwf, hctx⟩
    · iframe Hfr Hwp

end DagPanicPostInstall

/-! ## Section 4: Top-Level Stage 2b Unwind-Edge Call Soundness (`stmt_callSymbolicDagWithPanic_sound`) -/

section StmtCallSymbolicDagWithPanicSound

theorem stmt_callSymbolicDagWithPanic_sound {hlc : HasLC} (GF : BundledGFunctors)
    [LLBC.Iris.LLBCGS hlc GF] (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (prog : Prog)
    (hprog_wf : ∀ (fn : FunName) (fd : FunDecl), prog.findFun? fn = some fd →
      (∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) ∧
      (fd.nestedInnerRegionsDag ≠ [] → ∀ τ ∈ fd.params.map Prod.snd, τ.noRefInRef = Bool.true)) :
    CallDagWithPanicSoundProp GF Eff UniversalNestedCtxWF prog := by
  intro R γt st E fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω₀ Ω_n Ω_abs Ω'
    dest fnName args onUnwind fd argVals As_ok As_panic v_out v_p h u S_unw K_unw k_ok k_unw
    hsub hnd_prog henv hfn hargs hinst_ok habs hres hlook hoverwrite hupd hfresh
    hsize_p hsize_v henvTys hret_regs heq_out heq_p heq_bor hchild_ok hedge_ok hnoPure_ok
    hinst_panic _hchild_panic hedge_panic hnoPure_panic _hsym_unw Hgoal_unw
  have hndR : fd.regions.Nodup := hnd_prog fnName fd hfn
  have hpure_ok : ∀ A ∈ As_ok, A.isStatic = Bool.false → ITree.Iris.pureShrM GF Eff = Bool.true →
      A.noPureShr = Bool.false → (!fd.emitBack && !fd.hasNonStaticMutSignature) = Bool.true :=
    fun A hA hns _ hnp => by
      have h1 := hnoPure_ok A hA
      simp only [hns, Bool.false_eq_true, ↓reduceIte, hnp] at h1
      have ⟨hmut, h2⟩ := Bool.or_eq_false_iff.mp h1.symm
      rw [Bool.not_eq_false'] at h2
      rw [FunDecl.isPureShrCallee_eq, Bool.and_eq_true] at h2
      simp [h2.2, hmut]
  have hpure_panic : ∀ A ∈ As_panic, ITree.Iris.pureShrM GF Eff = Bool.true →
      A.noPureShr = Bool.false → (!fd.emitBack && !fd.hasNonStaticMutSignature) = Bool.true :=
    fun A hA _ hnp => by
      have h1 := hnoPure_panic A hA
      rw [hnp] at h1
      have ⟨hmut, h2⟩ := Bool.or_eq_false_iff.mp h1.symm
      rw [Bool.not_eq_false'] at h2
      rw [FunDecl.isPureShrCallee_eq, Bool.and_eq_true] at h2
      simp [h2.2, hmut]
  dsimp only [StmtGoalNested]
  iintro #HfnSpecs %ρ₀ %ctx %Φ_fail %Ψ ⟨%hwf₀, %hctx₀⟩ Hst Hwp
  icases (OwnStateNestedBaseFrameAt.extract_semWF (GF := GF) (Eff := Eff) hwf₀) $$ Hst with
    ⟨%hsemWF₀, Hst⟩
  dsimp only [OwnStateNestedBaseFrameAt]
  icases Hst with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut,
    %f_pool, %ls_pool, %hpin₀, Hst⟩
  icases OwnStateNested.keep_pure_dom $$ Hst with ⟨Hst, %hL_ext_dom, _⟩
  ihave Hinterm := OwnStateNested.to_interm $$ Hst
  obtain ⟨ρ_args, heval_env⟩ := EvalArgs.exists_envI (S₀ := { Ω := Ω₀, ρ := ρ₀ }) hargs hsemWF₀
  have hev_props := evalArgsEnvI_props_nl heval_env
  have hstep_n : EnvStepRel Ω₀ Ω_n := hev_props.1
  have habs_n : Ω_n.abs = Ω₀.abs := hev_props.2.1
  have hu_fresh_n : Ω_n (.unnamed u) = none := env_unnamed_none_of_call_upd_dag habs hres hlook hupd hfresh
  icases (callSymbolic_peek_dest_nl henv hstep_n habs hres hlook hoverwrite) $$ Hinterm with
    ⟨Hinterm, %hpeek_raw⟩
  have hpeek : ∃ dv_p : DataVal,
      v_p.isBot = Bool.false →
        translatePlaceITree Ω₀ dest ρ₀ = LeanDev.ITree.ITree.ret dv_p ∧
        ∃ hv_r, ρ₀.getVar (.prog dest.rootVar) = some hv_r ∧
          dataValLookup? hv_r (holeToValHole h) = some dv_p := by
    by_cases hnb : v_p.isBot = Bool.false
    · obtain ⟨dv_p, htr, hv_r, hget, hlu⟩ := hpeek_raw hnb
      exact ⟨dv_p, fun _ => ⟨htr, hv_r, hget, hlu⟩⟩
    · exact ⟨.unit, fun hcon => False.elim (hnb hcon)⟩
  obtain ⟨dv_p, hpeek_dest⟩ := hpeek
  let ρ_anon : SemEnv Eff := if v_p.isBot then ρ₀ else ρ₀.setVar (.anon u) dv_p
  dsimp only [ofSymbolicStmt]
  iapply (lwp_call_cps_onUnwind_or_abort_nl (γt := γt) (s := st) (E := E)
    (env := env) (dest := ofSymbolicPlace dest) (fnName := fnName)
    (args := args.map ofSymbolicOperand) (onUnwind := ofSymbolicStmt onUnwind)
    (Φ := BranchPostNested UniversalNestedCtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
      ((Outcome.unit, Ω'.set (.unnamed u) v_p) :: S_unw) (k_ok :: K_unw) Φ_fail Ψ))
  rw [List.map_map,
    ← List.nil_append (args.map (LLBC.Iris.toRuntimeOperand env ∘ ofSymbolicOperand)),
    ← show PL.Iris.EctxItem.valExprs [] = [] from rfl]
  iapply lwp_call_eval_args
  iapply (evalArgs_lwp_nested_sound (hlc := hlc) (GF := GF) (Eff := Eff)
    (γt := γt) (s := st) (E := E) (env := env) (bMap := bMap) (fnName := fnName)
    (Ω_tr := Ω₀) (ρ_tr := ρ₀) (S_cur := { Ω := Ω₀, ρ := ρ₀ })
    (S_fin := { Ω := Ω_n, ρ := ρ_args })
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
    rw [wpWithFail_applyCallSymbolicDagWithPanicITree_none _ E Φ_fail fnEnv Ω₀ dest fnName args fd
      As_ok As_panic v_out v_p u k_ok k_unw ρ₀ hargs_itree hfn_sem Ψ]
    iintro Hwp; imod Hwp; iexfalso; iexact Hwp
  | some f_sem =>
    irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [wpWithFail_applyCallSymbolicDagWithPanicITree _ E Φ_fail fnEnv Ω₀ dest fnName args fd
      As_ok As_panic v_out v_p u k_ok k_unw ρ₀ dv_p (fun hnb => (hpeek_dest hnb).1) hargs_itree hfn_sem Ψ]
    iintro Hwp; imod Hwp
    obtain ⟨hall_n, huniq_n, _, _⟩ := hargs.preserves_loanShr hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr hwf₀.loanShrClean
    have hρ_anon_prog : ∀ x, ρ_anon.getVar (.prog x) = ρ₀.getVar (.prog x) := fun x => by
      dsimp only [ρ_anon]; split <;> simp [SemEnv.getVar, SemEnv.setVar]
    have hρ_anon_sym : ∀ σ, ρ_anon.getVar (.sym σ) = ρ₀.getVar (.sym σ) := fun σ => by
      dsimp only [ρ_anon]; split <;> simp [SemEnv.getVar, SemEnv.setVar]
    have hρ_anon_anon : ∀ u', u' ≠ u → ρ_anon.getVar (.anon u') = ρ₀.getVar (.anon u') := fun u' hne => by
      dsimp only [ρ_anon]; split; (rfl); (simp [SemEnv.getVar, SemEnv.setVar, hne])
    have hρ_anon_back : ∀ a, ρ_anon.getBack a = ρ₀.getBack a := fun a => by
      dsimp only [ρ_anon]; split <;> simp [SemEnv.getBack, SemEnv.setVar]
    have hρ_anon_peek : v_p.isBot = Bool.false → ρ_anon.getVar (.anon u) = some dv_p ∧
        ∃ hv_r, ρ_anon.getVar (.prog dest.rootVar) = some hv_r ∧ dataValLookup? hv_r (holeToValHole h) = some dv_p := by
      intro hnb; obtain ⟨_, hv_r, hget, hlu⟩ := hpeek_dest hnb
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
    let Ψ_unw : List (BackClosure Eff) → IProp GF := fun panicBacks =>
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (if fd.hasNonStaticMutSignature then
          match bindCallPanicBacksDagFor fd As_panic panicBacks ρ₀ with
          | some ρ_p => k_unw ρ_p | none => LeanDev.ITree.ITree.ub
        else k_unw (bindDefaultCallBacks As_panic ρ₀)) Ψ
    let Ψ_itree : FnOutcome Eff → IProp GF := fun
      | .inl (hv_ret, okBacks) =>
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (runCallDagOkBranch Ω₀ dest fd As_ok v_out hv_ret okBacks k_ok ρ_anon) Ψ
      | .inr panicBacks => Ψ_unw panicBacks
    ihave Hpre_upd :=
      call_dag_pre_extract (γt := γt) (E := E) (prog := prog) (fnEnv := fnEnv)
        (L := L) (S := S) (S_sym := S_sym) (uMap := uMap) (bMap := bMap) (ctx := ctx)
        (fracsEnv' := fracsEnv') (loanFracsEnv := loanFracsEnv) (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut)
        (f_pool' := f_pool') (qTargets := qTargets) (ls_pool := ls_pool) (inSymBs := [] ++ argVals.flatMap valAllSymBs)
        (L_ext := L_ext) (S_ext := S_ext) (Ω₀ := Ω₀) (Ω_n := Ω_n) (ρ_anon := ρ_anon) (Φ_fail := Φ_fail) (Ψ_itree := Ψ_itree)
        (hfn := hfn) hwf₀.wf hwf₀.pendingProjWF hargs hall_n huniq_n hinst_ok hfn_sem hl5 hl1 hl2 hl3 hl4 $$ [Hlist Hinterm_anon Hwp]
    · dsimp only [LeanDev.ITree.Iris.wpMWithFail]; iframe Hlist Hinterm_anon Hwp
    imod Hpre_upd with
      ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool'', %hlen_pls,
        ⟨%hlen_llbcs, %hlen_hvs, %htm_args, %hperm, %hin_ok, %hsym_ok, %hin_projs_spine, %h_inShr_dom,
          %h_inBor_wf, %h_dir_nest_disj, %h_reg_all, %h_concMut, %h_projMut, %h_projShr⟩, Hpre, Hinterm_fin⟩
    irevert Hinterm_fin; rw [List.nil_append]; iintro Hinterm_fin
    let idx : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog :=
      { fnName := fnName, fd := fd, hfd := hfn, arg_pls := arg_pls, arg_llbcs := arg_llbcs,
        arg_hvs := arg_hvs, shrArgs := allShrs, hlen_pls := hlen_pls, Φ_fail := Φ_fail, Ψ_itree := Ψ_itree }
    rw [show ([] ++ arg_pls) = idx.arg_pls from rfl]
    irevert HfnSpecs; dsimp only [ProgFnSpecsNested, LLBC.Iris.LAllFnSpecs]; iintro #HfnSpecs_unp
    ihave Hcall := HfnSpecs_unp $$ %idx Hpre
    irevert Hcall; dsimp only [funSpecFnNested, funSpecArgsNested]; iintro Hcall
    iapply LLBC.Iris.lwp_wand $$ Hcall
    · iintro %w_call Hpost; cases w_call with
      | val vs_ret =>
        imodintro; ileft; iexists vs_ret; isplitl []; · ipureintro; rfl
        iapply (LLBC.Iris.lwp_mono
          (branchPostSingleNested_to_BranchPostNested_cons (CtxWF := UniversalNestedCtxWF) (γt := γt) (E := E)
            (bMap := bMap) (qTargets := qTargets) (L_ext := L_ext) (S_ext := S_ext) (S_sym_ext := S_sym_ext)
            (Ω' := Ω'.set (.unnamed u) v_p) (k := k_ok) (S_tail := S_unw) (K_tail := K_unw) (Φ_fail := Φ_fail) (Ψ := Ψ)))
        iapply (@dag_call_post_hook hlc GF _ Eff _ prog R γt st E env bMap qTargets L_ext S_ext S_sym_ext
          L S S_sym uMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut f_pool'' ls_pool Ω₀ Ω_n Ω_abs Ω' ρ₀ ρ_anon
          dest fnName args fd argVals As_ok v_out v_p h u k_ok arg_pls arg_llbcs arg_hvs vs_ret dv_p
          envInShrs poolInShrs symShrs allShrs Φ_fail Ψ Ψ_unw hfn hlen_pls hsub hnd_prog hctx₀ hwf₀ henv hstep_n hL_ext_dom hpin₀
          habs_n hndR (fun τ hτ => let ⟨p, hp, hpeq⟩ := List.mem_map.mp hτ; hpeq ▸ (hprog_wf fnName fd hfn).1 p hp)
          hret_regs (hprog_wf fnName fd hfn).2 hpure_ok hargs hinst_ok habs hres hlook hoverwrite hupd hfresh
          hsize_p hsize_v henvTys heq_out heq_p heq_bor hchild_ok hedge_ok hnoPure_ok
          hρ_anon_peek hρ_anon_prog hρ_anon_sym hρ_anon_anon hρ_anon_back
          hlen_llbcs hlen_hvs htm_args hperm hin_ok hsym_ok hin_projs_spine h_inShr_dom h_inBor_wf
          h_dir_nest_disj h_reg_all h_concMut h_projMut h_projShr) $$ Hinterm_fin Hpost
      | eff e =>
        cases e with
        | abort =>
          irevert Hpost; dsimp only [funSpecPostNested, idx]; iintro Hpost; imod Hpost; imodintro
          iright; iright; isplitl []; (ipureintro; rfl); unfold BranchPostNested; ileft; isplitl []; (ipureintro; rfl); iexact Hpost
        | panic =>
          let paramTys := fd.params.map Prod.snd
          let inShrs := envInShrs ++ poolInShrs
          let nestedInner := fd.nestedInnerRegionsDag
          let outerOf := outerRegionsOfInnerDagTys paramTys fd.retTy
          let outlChildren := outlivesChildrenFor fd.regions nestedInner outerOf fd.outlives
          have hfl_f : fd.isStage1aFlatSig = Bool.false := isStage1aFlatSig_false_of_instSigDag hinst_ok
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, hout_ok, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
            instSigDag_unpack hinst_ok
          obtain ⟨A_in, A_in_dir, A_in_nest, P_in, absIds, pipeIds, pipeChildTys, outlEdgeTys, noPureShr,
            hdag, _, _, hlenA, hlenP, hnd_ids, hfresh_ids, htyped, hin_dag, hA_in_vals,
            _, _, hwsDag, _, hnoStaticReg, hparamShape, hretShape, hAs_p_eq⟩ :=
            instSigDagPanic_unpack hinst_panic
          have hsub_ni : ∀ r ∈ nestedInner, r ∈ fd.regions := fun r hr => (List.mem_filter.mp hr).1
          have hndNI : nestedInner.Nodup := list_nodup_filter _ hndR
          have hnd_bms : ∀ ℓ, (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1 := fun ℓ => by
            rcases (EvalArgs.borrowMut_inv_cw_nl hwf₀.wf hargs ℓ).1 with ⟨_, hle⟩ | ⟨_, hz⟩ <;> omega
          have hwaits_n := EvalArgs.preserves_waitsOnWF_nl hargs hwf₀.waitsOnWF
          have ⟨hΩ_p, hu_p, hclean_p, hebor_p, hsbor_p, hproj_p, hwaits_p, hpend_p, hslot_p,
              habs_nr_p, hstatic_p, hpin_p⟩ :=
            callSymbolicDagPanic_wf_and_pin hwf₀ hpin₀ hargs hinst_ok hinst_panic
              (fun τ hτ => let ⟨p, hp, hpeq⟩ := List.mem_map.mp hτ; hpeq ▸ (hprog_wf fnName fd hfn).1 p hp)
              hret_regs (hprog_wf fnName fd hfn).2
              habs hres hlook hupd hfresh
          have hAs_p_nd : (As_panic.map RegionAbs.absId).Nodup := InstSigDagPanic.abs_nodup hinst_panic
          have hAs_p_fresh : ∀ A ∈ As_panic, A.absId ∉ Ω_n.abs.map RegionAbs.absId := fun A hA hm => by
            obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
            exact InstSigDagPanic.freshAbs hinst_panic A hA ⟨B, hB, hBid⟩
          have ⟨_, hAs_p_mem_ids⟩ := buildDagAbsList_nodup_absId fd.regions nestedInner absIds pipeIds
            outerOf fd.outlives (fun _ => []) P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
            pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr
            hndR hsub_ni hndNI hlenA hlenP hnd_ids
          have hwaits_mem_ids : ∀ C ∈ As_panic, ∀ w ∈ C.waitsOn, w ∈ absIds ++ pipeIds := by
            have hmain_fm : ∀ {xs : List RegionVar} {w : AbsId},
                w ∈ xs.filterMap (lookupDagAbsId? (absIds.zip fd.regions)) → w ∈ absIds ++ pipeIds := fun hm => by
              obtain ⟨ρ', _, hfm⟩ := List.mem_filterMap.mp hm
              cases hlk0 : lookupDagAbsId? (absIds.zip fd.regions) ρ' with
              | none => simp [hlk0] at hfm
              | some id' =>
                simp only [hlk0, Option.some.injEq] at hfm; rw [← hfm]
                obtain ⟨k, _, _, hk2⟩ := (lookupDagAbsId?_some_iff hlenA hndR).mp hlk0
                exact List.mem_append_left _ (hk2 ▸ List.getElem_mem (by omega))
            intro C hC w hmem_c; rw [hAs_p_eq] at hC
            rcases buildDagAbsList_mem_cases hC with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
            · exact hmain_fm hmem_c
            · dsimp only at hmem_c; split at hmem_c
              · exact (List.mem_cons.mp hmem_c).elim
                  (fun h_eq => h_eq ▸ List.mem_append_right _
                    (lookupDagAbsId?_getD_mem hlenP hndNI (List.contains_iff_mem.mp (by assumption))))
                  hmain_fm
              · exact hmain_fm hmem_c
          have hAs_no_wait_old : ∀ A ∈ Ω_n.abs, ∀ C ∈ As_panic, C.waitsOn.contains A.absId = Bool.false := by
            intro A hA C hC
            cases hc : C.waitsOn.contains A.absId with
            | false => rfl
            | true =>
              exact False.elim
                (hfresh_ids A.absId (hwaits_mem_ids C hC A.absId (List.contains_iff_mem.mp hc)) ⟨A, hA, rfl⟩)
          have hfinds := dag_mainPairs_find?_helpers hndR hsub_ni hndNI hlenA hlenP hnd_ids
          have hedge_panic' :
              (buildDagAbsList fd.regions nestedInner absIds pipeIds outerOf fd.outlives
                (fun _ => []) P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
                pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr).map
                (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDagPanic := by
            dsimp only [nestedInner, FunDecl.nestedInnerRegionsDag]
            rw [← hAs_p_eq]; exact hedge_panic
          have ⟨hpipe_eq, houtl_eq⟩ := buildDagAbsList_edgeOutTys_eq_of_hedge_panic hlenA hlenP hedge_panic'
          let pipeAbs := dagPipePanicAbs fd absIds pipeIds P_in pipeChildTys noPureShr
          let mainAbs := dagMainPanicAbs fd absIds pipeIds A_in outlEdgeTys noPureShr
          have hmem_m_all : ∀ {r}, r ∈ fd.regions → mainAbs r ∈ As_panic := fun hr => by
            rw [hAs_p_eq]
            exact buildDagAbsList_mem_main (regions := fd.regions) (nestedInner := nestedInner)
              (absIds := absIds) (pipeIds := pipeIds) (outerOf := outerOf) (outlives := fd.outlives)
              (pipeVals := fun _ => []) (pipeProjs := P_in)
              (mainVals := fun ρ => (A_in ρ).1) (mainProjs := fun ρ => (A_in ρ).2)
              (pipeChildTys := pipeChildTys) (outerEdgeTys := fun _ _ => [])
              (outlivesEdgeTys := outlEdgeTys) (noPureShr := noPureShr) hr
          have hnoPure_eq : ∀ r ∈ fd.regions, noPureShr = (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) :=
            fun r hr => by simpa [mainAbs, dagMainPanicAbs] using hnoPure_panic (mainAbs r) (hmem_m_all hr)
          icases (funSpecPostNested_panic_to_dag_branch (i := idx) hfl_f hout_ok hlen_llbcs hlen_hvs htm_args)
            $$ Hpost with
            ⟨%panicBacks, %resBor, %resLoan, %remAbs, %outerChildEdge, %outlEdge,
              %remAbsShr, %outerChildEdgeShr, %outlEdgeShr,
              ⟨%hback_len, _hresLoan_indep, %hresBor_dup, _hresLoan_dup⟩, HΨ_it, Hbacks_list⟩
          imod HΨ_it
          let dirBorLoans : List Loan :=
            (fd.regions.flatMap fun r => ((A_in_dir r).flatMap activeBorrowMutTys).map Prod.fst) ++
            (fd.regions.flatMap fun r => (P_in r).filterMap fun p =>
              match p with | .pendingProjLoans ℓ _ _ => some ℓ | _ => none)
          let nestEmpLoans : List Loan :=
            fd.regions.flatMap fun r => ((A_in_nest r).flatMap activeBorrowMutTys).map Prod.fst
          let ctx' : NestedResCtx GF := callDagPanicCtxExt ctx resBor remAbs outerChildEdge outlEdge
            remAbsShr outerChildEdgeShr outlEdgeShr L fd absIds pipeIds dirBorLoans nestEmpLoans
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
          have hinBor_pos : ∀ ℓ ∈ dirBorLoans ++ nestEmpLoans,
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
          have hCtxWF' : UniversalNestedCtxWF ctx' :=
            universalNestedCtxWF_callDagPanicCtxExt hctx₀ remAbs outerChildEdge outlEdge
              remAbsShr outerChildEdgeShr outlEdgeShr L fd absIds pipeIds
              dirBorLoans nestEmpLoans hresBor_dup
          have hctx_old := dag_panic_ctx_old (ctx := ctx) (resBor := resBor)
            (remAbs := remAbs) (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
            (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
            (L := L) (fd := fd) (absIds := absIds) (pipeIds := pipeIds)
            (dirBorLoans := dirBorLoans) (nestEmpLoans := nestEmpLoans)
            hwf₀.wf hwf₀.waitsOnWF hwf₀.pendingProjWF hargs hfresh_ids hinBor_pos
          have hdag_As : ∀ B ∈ As_panic,
              (ctx'.consumers B.absId).Nodup ∧
              (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As_panic, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
              (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
              ctx'.consumers B.absId = B.consumers := by
            have hd := dag_panic_hdag_As (ctx := ctx) (resBor := resBor)
              (remAbs := remAbs) (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
              (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
              (L := L) (dirBorLoans := dirBorLoans) (nestEmpLoans := nestEmpLoans)
              hndR hsub_ni hndNI hlenA hlenP hnd_ids hfinds hedge_panic'
            simpa [hAs_p_eq, nestedInner, FunDecl.nestedInnerRegionsDag, outerOf, paramTys] using hd
          have hctx_resBor_dir : ∀ r ∈ fd.regions, ∀ sl ∈ (A_in_dir r).flatMap activeBorrowMutTys,
              isNestedMutSlot sl.2 = Bool.true → ctx'.resBor sl.1 = resBor (L sl.1) := fun r hr sl hsl _ => by
            have hm_dir : sl.1 ∈ dirBorLoans := List.mem_append_left _
              (List.mem_flatMap.mpr ⟨r, hr, List.mem_map_of_mem hsl⟩)
            dsimp only [ctx', callDagPanicCtxExt]
            simp only [List.contains_iff_mem.mpr hm_dir, ↓reduceIte]
          have hctx_pipe : ∀ r ∈ fd.regions, ∀ p ∈ P_in r, ∀ ℓ τ R,
              p = .pendingProjLoans ℓ τ R → ctx'.resBor ℓ = resBor (L ℓ) := fun r hr p hp ℓ τ R hpeq => by
            have hm_dir : ℓ ∈ dirBorLoans := List.mem_append_right _
              (List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr ⟨p, hp, by simp [hpeq]⟩⟩)
            dsimp only [ctx', callDagPanicCtxExt]
            simp only [List.contains_iff_mem.mpr hm_dir, ↓reduceIte]
          have hctx_resBor_nest : ∀ r ∈ fd.regions, ∀ sl ∈ (A_in_nest r).flatMap activeBorrowMutTys,
              isNestedMutSlot sl.2 = Bool.true → ∀ v shr, (emp : IProp GF) ⊢ ctx'.resBor sl.1 v shr :=
            fun r hr sl hsl _ _ _ => by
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
              have hm_nest : sl.1 ∈ nestEmpLoans := List.mem_flatMap.mpr ⟨r, hr, List.mem_map_of_mem hsl⟩
              have hc_dir : dirBorLoans.contains sl.1 = Bool.false := Bool.eq_false_iff.mpr fun hc =>
                hnot_dir (List.contains_iff_mem.mp hc)
              dsimp only [ctx', callDagPanicCtxExt]
              rw [hc_dir, List.contains_iff_mem.mpr hm_nest]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact .rfl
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
          have hq_pipe : ∀ r ∈ nestedInner,
              fracsReq' (pipeAbs r).absId = FracMap.empty ∧ fracsOut' (pipeAbs r).absId = FracMap.empty := fun r hr => by
            have hmem_p : pipeAbs r ∈ As_panic := by
              rw [hAs_p_eq]
              exact buildDagAbsList_mem_pipe (regions := fd.regions) (nestedInner := nestedInner)
                (absIds := absIds) (pipeIds := pipeIds) (outerOf := outerOf) (outlives := fd.outlives)
                (pipeVals := fun _ => []) (pipeProjs := P_in) (mainVals := fun ρ => (A_in ρ).1) (mainProjs := fun ρ => (A_in ρ).2)
                (pipeChildTys := pipeChildTys) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := outlEdgeTys) (noPureShr := noPureShr) (hsub_ni r hr) hr
            have hfp := (hfinds.2 r hr).1
            have hm_id : (pipeAbs r).absId ∈ As_panic.map RegionAbs.absId := List.mem_map_of_mem hmem_p
            dsimp only [fracsReq', fracsOut']; simp only [hm_id, ↓reduceIte]
            exact ⟨trivial, by dsimp only [pipeAbs, dagPipePanicAbs]; rw [hfp]⟩
          have hq_main : ∀ r ∈ fd.regions, fracsReq' (mainAbs r).absId = FracMap.empty ∧
              fracsOut' (mainAbs r).absId = shrFoldNested (inShrs.filter fun x => x.1 == r) := fun r hr => by
            have hmem_m := hmem_m_all hr; have hfm := hfinds.1 r hr
            have hm_id : (mainAbs r).absId ∈ As_panic.map RegionAbs.absId := List.mem_map_of_mem hmem_m
            dsimp only [fracsReq', fracsOut']; simp only [hm_id, ↓reduceIte]
            exact ⟨trivial, by dsimp only [mainAbs, dagMainPanicAbs]; rw [hfm.1, hfm.2]⟩
          have hreq_new : ∀ A ∈ As_panic, ∀ ℓ, optQpLe (fracsReq' A.absId ℓ)
              (shrFoldNested (([] : List RetShrLeafDag).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ) := fun A hA _ => by
            dsimp only [fracsReq']; simp only [List.mem_map_of_mem hA, ↓reduceIte]; exact optQpLe_none _
          have hfold_As : foldAbsFrac As_panic fracsOut' = shrFoldNested inShrs := by
            rw [hAs_p_eq]; exact foldAbsFrac_buildDagAbsList_eq hndR hlenA hlenP hndNI hnd_ids
              (fun x hx => (hin_ok x hx).1) (fun r hr => (hq_pipe r hr).2) (fun r hr => (hq_main r hr).2)
          have hval_split_perm : (valAllSymBs ((Val.lit .unit).expandShrLoans As_panic)).Perm
              (valAllSymBs (.lit .unit) ++ As_panic.flatMap (fun A => A.vals.flatMap valAllSymBs)) := by
            have hpeq := perm_buildDagAbsList_main_vals_symBs
              (regions := fd.regions) (nestedInner := nestedInner) (absIds := absIds) (pipeIds := pipeIds)
              (outerOf := outerOf) (outlives := fd.outlives) (pipeProjs := P_in)
              (mainProjs := fun ρ => (A_in ρ).2) (A_in := A_in) (A_out := fun _ => ([], []))
              (pipeChildTys := pipeChildTys) (outerEdgeTys := fun _ _ => []) (outlEdgeTys := outlEdgeTys) (noPureShr := noPureShr)
              (fun r hr w hw => (projInputsDag_vals_clean (hin_dag r hr) w (hA_in_vals r hr ▸ hw)).2.2.1)
            have hAs_symBs_nil : As_panic.flatMap (fun A => A.vals.flatMap valAllSymBs) = [] := by
              rw [hAs_p_eq]; simp only [List.append_nil] at hpeq; exact hpeq.trans (List.flatMap_eq_nil_iff.mpr fun _ _ => rfl)
            rw [hAs_symBs_nil]; exact List.Perm.refl []
          have hAs_projs_some : ∀ A ∈ As_panic, ∀ p ∈ A.projs, p.isPending = Bool.false →
              ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
            intro A hA p hp hnp; rw [hAs_p_eq] at hA
            rcases buildDagAbsList_mem_cases hA with ⟨r, hr, _, rfl⟩ | ⟨r, hr, rfl⟩
            · obtain ⟨ℓ, τ_in, hpeq⟩ := (h_reg_all r hr _ _ _ _ (hin_dag r hr)).2.2.1 p hp; subst hpeq; cases hnp
            · exact hin_projs_spine r _ _ _ _ (hin_dag r hr) p hp hnp
          have hAs_no_ls : ∀ A ∈ As_panic, ∀ ℓ, A.containsLoanShr ℓ = Bool.false := by
            intro A hA ℓ; rw [hAs_p_eq] at hA
            rcases buildDagAbsList_mem_cases hA with ⟨_, _, _, rfl⟩ | ⟨r, hr, rfl⟩
            · rfl
            · simp only [RegionAbs.containsLoanShr, List.any_eq_false]; intro w hw
              rw [containsLoanShr_false_of_findSharedLoan?_none_dag w ((projInputsDag_vals_clean (hin_dag r hr) w (hA_in_vals r hr ▸ hw)).1 ℓ)]; simp
          have hAs_ls_iff : ∀ ℓ, (∃ A ∈ As_panic, A.containsLoanShr ℓ = Bool.true) ↔
              ℓ ∈ ([] : List RetShrLeafDag).map RetShrLeafDag.ℓ_out :=
            fun ℓ => ⟨fun ⟨A, hA, hc⟩ => (by rw [hAs_no_ls A hA ℓ] at hc; cases hc), fun h => nomatch h⟩
          have hL_ext_not_As : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ∀ A ∈ As_panic, A.containsLoanMut ℓ = Bool.false := by
            intro ℓ _ _ A hA; rw [hAs_p_eq] at hA
            rcases buildDagAbsList_mem_cases hA with ⟨_, _, _, rfl⟩ | ⟨r, hr, rfl⟩
            · rfl
            · simp only [RegionAbs.containsLoanMut, List.any_eq_false]; intro w hw
              simp [(projInputsDag_vals_clean (hin_dag r hr) w (hA_in_vals r hr ▸ hw)).2.1 ℓ]
          have hfsl_not : ∀ ℓ, ℓ ∉ ([] : List RetShrLeafDag).map RetShrLeafDag.ℓ_out →
              (Ω_n.pushAbsList As_panic).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ := by
            intro ℓ _
            have hfind_nil : ∀ (As_l : List RegionAbs),
                (∀ B ∈ As_l, ∀ w ∈ B.vals, w.findSharedLoan? ℓ = none) →
                As_l.findSome? (fun B => B.vals.findSome? (Val.findSharedLoan? ℓ)) = none := by
              intro As_l hB; induction As_l with
              | nil => rfl
              | cons B As_l ih =>
                have hv_nil : B.vals.findSome? (Val.findSharedLoan? ℓ) = none :=
                  List.findSome?_eq_none_iff.mpr fun w hw => hB B (.head _) w hw
                simp [hv_nil, ih fun C hC => hB C (.tail _ hC)]
            have hAs_fsl : As_panic.findSome? (fun B => B.vals.findSome? (Val.findSharedLoan? ℓ)) = none :=
              hfind_nil As_panic fun B hB w hw => by
                rw [hAs_p_eq] at hB
                rcases buildDagAbsList_mem_cases hB with ⟨_, _, _, rfl⟩ | ⟨r, hr, rfl⟩
                · cases hw
                · exact (projInputsDag_vals_clean (hin_dag r hr) w (hA_in_vals r hr ▸ hw)).1 ℓ
            dsimp only [State.findSharedLoanVal?, State.pushAbsList]
            cases Ω_n.env.toList.findSome? (fun p => p.2.findSharedLoan? ℓ) with
            | some v => rfl
            | none => simp [List.findSome?_append, hAs_fsl]
          have hL_ext_dom_p : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
              (Ω_n.pushAbsList As_panic).containsLoan ℓ := by
            intro ℓ ℓ_pl hLe
            have hor : ∀ {Ω_a Ω_b : State} {ops : List Operand} {vs : List Val},
                EvalArgs .llbcSharp Ω_a ops vs Ω_b → Ω_a.containsLoan ℓ →
                  Ω_b.containsLoan ℓ ∨ ∃ v ∈ vs, v.containsLoan ℓ = Bool.true := by
              intro _ _ _ _ ha hc₀; induction ha with
              | nil _ => exact .inl hc₀
              | cons hop _ ih =>
                exact (evalOp_containsLoan_sub_dag hop hc₀).elim
                  (fun h₁ => (ih h₁).imp id fun ⟨v', hm', hc⟩ => ⟨v', .tail _ hm', hc⟩)
                  (fun hv => .inr ⟨_, .head _, hv⟩)
            have hpush_sub : Ω_n.containsLoan ℓ → (Ω_n.pushAbsList As_panic).containsLoan ℓ := by
              rintro (⟨id, w, hw, hwc⟩ | ⟨A, hA, hAc⟩)
              · exact .inl ⟨id, w, hw, hwc⟩
              · exact .inr ⟨A, List.mem_append_left _ hA, hAc⟩
            rcases hor hargs (hL_ext_dom ℓ ℓ_pl hLe) with hΩc | ⟨v, hv, hvc⟩
            · exact hpush_sub hΩc
            · rcases wellTypedArgsDag_projInputs_containsLoan htyped hv hvc with hΩc | ⟨r, hr, hfn_r⟩
              · exact hpush_sub hΩc
              · obtain ⟨w, hw, hwc⟩ := hfn_r _ _ _ _ (hin_dag r hr)
                refine .inr ⟨mainAbs r, List.mem_append_right _ (hmem_m_all hr), ?_⟩
                simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
                exact .inl ⟨w, show w ∈ (A_in r).1 from (hA_in_vals r hr).symm ▸ hw, hwc⟩
          let pipePred : RegionVar → BackClosure Eff → IProp GF := fun r bp =>
            let outerParents := ((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
              (fun ρ' => (ρ', 0))
            ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge
              remAbsShr outerChildEdgeShr r
              (llbcDagPendingLoansListAt r fd.params arg_llbcs)
              outerParents [] (fd.remSlotTysPanicFor r).length
              bp (!fd.emitBack && !fd.hasNonStaticMutSignature)
          let mainPred : RegionVar → Bool → BackClosure Eff → IProp GF := fun r isInner bm =>
            let outlInEdges := (outlChildren r).map
              (fun rs => (rs, (fd.remEdgeSlotTysPanicFor rs r).length))
            let nestOutTargets := (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)).map
              (fun ρ_in => (ρ_in, 0))
            let outlOutTargets := (fd.regions.filter (fun rl => (outlChildren rl).contains r)).map
              (fun rl => (rl, (fd.remEdgeSlotTysPanicFor r rl).length))
            ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
              remAbsShr outerChildEdgeShr outlEdgeShr r isInner
              [] [] []
              (if isInner then (fd.remSlotTysPanicFor r).length else 0)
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
              [] (shrTokAt r allShrs)
              bm (!fd.emitBack && !fd.hasNonStaticMutSignature)
          have hpipe_ent : ∀ (ρ_p : SemEnv Eff) (r : RegionVar), r ∈ fd.regions →
              nestedInner.contains r = Bool.true → ∀ (bp : BackClosure Eff),
              ρ_p.getBack (pipeAbs r).absId = some bp →
              pipePred r bp ⊢ OwnAbsEntryNested γt E L S S_sym ρ_p ctx'
                (fracsReq' (pipeAbs r).absId) (fracsOut' (pipeAbs r).absId) (pipeAbs r) := by
            intro ρ_p r hr hni bp hback_p
            exact dag_pipe_panic_entry_entails (GF := GF) (Eff := Eff) (γt := γt) (E := E)
              (L := L) (S := S) (S_sym := S_sym) (ρ_abs := ρ_p) (ctx := ctx) (ctx' := ctx')
              (fracsReq' := fracsReq') (fracsOut' := fracsOut') (fd := fd)
              (absIds := absIds) (pipeIds := pipeIds) (arg_llbcs := arg_llbcs)
              (P_in := P_in) (pipeChildTys := pipeChildTys) (noPureShr := noPureShr)
              (dirBorLoans := dirBorLoans) (nestEmpLoans := nestEmpLoans)
              (resBor := resBor) (resLoan := resLoan) (remAbs := remAbs)
              (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
              (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
              rfl hndR hlenA hfinds
              (fun ρ hρ => ⟨(h_reg_all ρ hρ _ _ _ _ (hin_dag ρ hρ)).2.1,
                (h_reg_all ρ hρ _ _ _ _ (hin_dag ρ hρ)).2.2.1⟩)
              hctx_pipe hnoPure_eq
              (fun ρ hρ hp1 hp2 => hpure_panic (mainAbs ρ) (hmem_m_all hρ) hp1 hp2)
              hq_pipe hr (ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr) hni hback_p
          have hmain_ent : ∀ (ρ_p : SemEnv Eff) (r : RegionVar), r ∈ fd.regions → ∀ (bm : BackClosure Eff),
              ρ_p.getBack (mainAbs r).absId = some
                (let srcTys := fd.mainOutDataTysDagPanicAt r
                 let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
                 if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm) →
              mainPred r (nestedInner.contains r) bm ⊢ OwnAbsEntryNested γt E L S S_sym ρ_p ctx'
                (fracsReq' (mainAbs r).absId) (fracsOut' (mainAbs r).absId) (mainAbs r) := by
            intro ρ_p r hr bm hback_m
            have hr_ns : r ≠ staticRegion := ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr
            have hns_m : (mainAbs r).isStatic = Bool.false :=
              isStatic_false_of_regions_singleton_ne_call rfl hr_ns
            have hEdges := dag_main_panic_edge_spec (GF := GF) (fd := fd) (absIds := absIds) (pipeIds := pipeIds)
              (A_in := A_in) (outlEdgeTys := outlEdgeTys) (noPureShr := noPureShr)
              (ctx := ctx) (ctx' := ctx') (resBor := resBor) (remAbs := remAbs)
              (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
              (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
              (L := L) (dirBorLoans := dirBorLoans) (nestEmpLoans := nestEmpLoans)
              rfl hlenA hlenP hfinds houtl_eq hr
            have hSlots := dag_main_panic_slot_spec (GF := GF) (L := L) (ctx' := ctx') (Ω_n := Ω_n) (fd := fd)
              (argVals := argVals) (arg_llbcs := arg_llbcs) (arg_hvs := arg_hvs)
              (A_in := A_in) (A_in_dir := A_in_dir) (A_in_nest := A_in_nest) (P_in := P_in)
              (resBor := resBor) (resLoan := resLoan)
              hlen_llbcs hlen_hvs htm_args h_reg_all hin_dag hA_in_vals hctx_resBor_dir hr
              (A_main := mainAbs r) rfl rfl hEdges.1 (fun hi => (hEdges.2.1 hi).1) (hEdges.2.2.1.imp fun h => h.1)
            have hMut_all := dag_main_panic_projMut_spec (GF := GF) (γt := γt) (L := L) (S_sym := S_sym)
              (ctx' := ctx') (Ω_n := Ω_n) (fd := fd) (argVals := argVals) (arg_llbcs := arg_llbcs) (arg_hvs := arg_hvs)
              (A_in := A_in) (A_in_dir := A_in_dir) (A_in_nest := A_in_nest) (P_in := P_in)
              hdag hwsDag htm_args h_reg_all h_concMut h_projMut hin_dag hctx_resBor_nest hr
              (A_main := mainAbs r) rfl
            have hShrH := dag_main_panic_shr_spec (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
              (Ω_n := Ω_n) (fd := fd) (argVals := argVals) (arg_llbcs := arg_llbcs)
              (A_in := A_in) (A_in_dir := A_in_dir) (A_in_nest := A_in_nest) (P_in := P_in)
              (inShrs := inShrs) (symShrs := symShrs) (allShrs := allShrs)
              hperm hin_ok h_inShr_dom h_projShr hin_dag hA_in_vals hr hr_ns (A_main := mainAbs r) rfl rfl
            have hno_triples : ∀ w ∈ (mainAbs r).vals, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ :=
              fun w hw ℓs p ℓ =>
                valShrTriples_false_of_no_findSharedLoan?
                  ((projInputsDag_vals_clean (hin_dag r hr) w (hA_in_vals r hr ▸ hw)).1) ℓs p ℓ
            have hchild_m : (mainAbs r).childOutTys = fd.outerChildDataTysDagPanicAt r :=
              dag_A_main_panic_childOutTys_eq
                (mainVals := fun ρ => (A_in ρ).1) (mainProjs := fun ρ => (A_in ρ).2)
                (noPureShr := noPureShr) rfl rfl hlenA houtl_eq hr
            have hback_m' : ρ_p.getBack (mainAbs r).absId = some
                (let srcTys := (fd.backOutDataTysAt r ++
                  (if nestedInner.contains r then
                    (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r) else [])) ++ (mainAbs r).childOutTys
                 let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
                 if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm) := by
              simpa [FunDecl.mainOutDataTysDagPanicAt, nestedInner, FunDecl.nestedInnerRegionsDag, hchild_m] using hback_m
            have hres := dag_main_of_specs (Eff := Eff) (E := E) hns_m
              (fun hp1 hp2 => hpure_panic (mainAbs r) (hmem_m_all hr) hp1 hp2)
              hback_m' hno_triples (hq_main r hr).1 (hq_main r hr).2 hEdges hSlots
              hMut_all.1 hMut_all.2.1 hMut_all.2.2.1 hMut_all.2.2.2.1 hMut_all.2.2.2.2 hShrH
            dsimp only [mainPred]
            cases hni : nestedInner.contains r
            · have hni' : fd.nestedInnerRegionsDag.contains r = Bool.false := hni
              rw [hni'] at hres
              dsimp only [ConcreteAbsInterpDagMainG] at hres ⊢
              exact hres
            · have hni' : fd.nestedInnerRegionsDag.contains r = Bool.true := hni
              rw [hni'] at hres
              exact hres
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
          have hAs_flat_eq : As_panic = fd.regions.flatMap (fun r =>
              if nestedInner.contains r = Bool.true then [pipeAbs r, mainAbs r] else [mainAbs r]) := by
            rw [hAs_p_eq]
            dsimp only [buildDagAbsList, pipeAbs, mainAbs, dagPipePanicAbs, dagMainPanicAbs,
              nestedInner, FunDecl.nestedInnerRegionsDag, outerOf, paramTys]
            refine congrArg (fun f => List.flatMap f fd.regions) (funext fun r => ?_)
            by_cases hc : (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy).contains r = Bool.true
            · simp only [hc, ↓reduceIte]
            · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
          have heds : (edgesExtraOuts (GF := GF) [] = fun _ => []) ∧
              (edgesExtraIns (GF := GF) [] = fun _ => []) ∧
              (edgesExtraShrOuts (GF := GF) [] = fun _ => []) ∧
              (edgesExtraShrIns (GF := GF) [] = fun _ => []) :=
            ⟨funext edgesExtraOuts_nil, funext edgesExtraIns_nil,
              funext edgesExtraShrOuts_nil, funext edgesExtraShrIns_nil⟩
          have hfinish : ∀ (ρ_p : SemEnv Eff),
              (∀ vk, ρ_p.getVar vk = ρ₀.getVar vk) →
              (∀ A ∈ Ω_n.abs, ρ_p.getBack A.absId = ρ₀.getBack A.absId) →
              □ ProgFnSpecsNested γt st E prog fnEnv ∗
              OwnAbsListNested γt E L S S_sym ρ_p ctx' fracsReq' fracsOut' As_panic
                (edgesExtraOuts []) (edgesExtraIns []) (edgesExtraShrOuts []) (edgesExtraShrIns []) ∗
              LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_unw ρ_p) Ψ ∗
              OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
                f_pool'' (shrFoldNested inShrs) qTargets ls_pool (argVals.flatMap valAllSymBs) L_ext S_ext Ω_n ρ_anon ⊢
              |={E}=>
                ((∃ v, ⌜PL.Iris.RtVal.eff .panic = .val v⌝ ∗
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
                    ((Outcome.unit, Ω'.set (.unnamed u) v_p) :: S_unw) (k_ok :: K_unw) Φ_fail Ψ (.eff .abort))) := by
            intro ρ_p hρ_p_var hρ_p_back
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
              · rw [hAs_p_eq] at hA_new
                rcases buildDagAbsList_mem_cases hA_new with ⟨_, _, _, rfl⟩ | ⟨r, hr, rfl⟩
                · cases hw
                · rw [(projInputsDag_vals_clean (hin_dag r hr) w (hA_in_vals r hr ▸ hw)).2.2.2 σ τ] at hc
                  cases hc
            iintro ⟨#Hfn_sp, Habs_p, Hwp_unw, Hint_fin⟩
            ihave Hpushed := OwnIntermNested.pushAbsList_dag (GF := GF) (Eff := Eff)
              (L := L) (L' := L) (S := S) (S' := S) (S_sym := S_sym) (S_sym' := S_sym)
              (ctx := ctx) (ctx' := ctx') (ρ_n := ρ_anon) (ρ_abs := ρ_p)
              (As := As_panic) (v_out := .lit .unit)
              (shrs := []) (syms := []) (symBs := []) (newEdges := [])
              hsym_eq hid_eq hback_eq
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
              hctx_old hdag_As hwaits_n hAs_no_wait_old
              (fun _ h => nomatch h) (fun _ h => nomatch h)
              hAs_p_nd hAs_p_fresh List.nodup_nil (fun _ h => nomatch h)
              (List.Perm.refl []) hval_split_perm hAs_projs_some
              hreq_old hout_old hreq_new hfold_As
              (fun _ h => nomatch h) (fun x hx => (hin_ok x hx).2.1)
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
            imodintro; iright; ileft; isplitl []; · ipureintro; rfl
            iapply (LLBC.Iris.lwp_mono (fun _ => branchPostNested_mono_cons))
            dsimp only [StmtGoalNested] at Hgoal_unw
            iapply Hgoal_unw $$ [] %ρ_p %ctx' %Φ_fail %Ψ %(⟨hwf_p, hCtxWF'⟩) Hfr_p Hwp_unw
            imodintro; iexact Hfn_sp
          by_cases hms : fd.hasNonStaticMutSignature = Bool.true
          · have hback_len' : panicBacks.length = fd.regions.length + (fd.regions.filter fun r => nestedInner.contains r).length :=
              Eq.trans (by simpa [idx, hms, nestedInner, FunDecl.nestedInnerRegionsDag] using hback_len)
                (congrArg (fd.regions.length + ·) (list_filter_contains_length_eq_dag hndR hsub_ni hndNI).symm)
            obtain ⟨ρ_p, hbind_p⟩ := bindCallPanicBacksDagAux_exists_of_buildDagAbsList As_panic hAs_p_eq panicBacks ρ₀ hback_len'
            have hbind_for : bindCallPanicBacksDagFor fd As_panic panicBacks ρ₀ = some ρ_p := hbind_p
            have hbacks_spec := bindCallPanicBacksDagAux_buildDagAbsList_hback hndR hsub_ni hndNI hlenA hlenP hnd_ids panicBacks ρ₀ ρ_p hback_len' (hAs_p_eq ▸ hbind_p)
            ihave Hwp_unw : LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_unw ρ_p) Ψ $$ [HΨ_it]
            · irevert HΨ_it; dsimp only [idx, Ψ_itree, Ψ_unw]; simp only [hms, hbind_for, ↓reduceIte]; iintro H; iexact H
            let pipePredG : RegionVar → BackClosure Eff → IProp GF := fun r bp => iprop(⌜ρ_p.getBack (pipeAbs r).absId = some bp⌝ ∗ pipePred r bp)
            let mainPredG : RegionVar → Bool → BackClosure Eff → IProp GF := fun r isInner bm =>
              iprop(⌜ρ_p.getBack (mainAbs r).absId = some
                (let srcTys := fd.mainOutDataTysDagPanicAt r
                 let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
                 if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)⌝ ∗ mainPred r isInner bm)
            ihave Hbacks_src : ([∗list] entry ∈ pairRegionsWithDagBacks fd.regions nestedInner panicBacks, srcEntryPred entry) $$ [Hbacks_list]
            · irevert Hbacks_list; dsimp only [idx, srcEntryPred, pipePred, mainPred, outerOf, outlChildren, nestedInner, FunDecl.nestedInnerRegionsDag, paramTys]
              simp only [hms, Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H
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
            iapply (hfinish ρ_p
              (fun vk => getVar_bindCallPanicBacksDagFor hbind_for vk)
              (fun A hA => getBack_bindCallPanicBacksDagFor_of_not_mem hbind_for fun hm => by
                obtain ⟨C, hC, hCid⟩ := List.mem_map.mp hm
                exact hAs_p_fresh C hC (hCid ▸ List.mem_map_of_mem hA)))
            isplitl []
            · imodintro; dsimp only [ProgFnSpecsNested, LLBC.Iris.LAllFnSpecs, funSpecFnNested, funSpecArgsNested]; iexact HfnSpecs_unp
            · iframe Habs_p Hwp_unw Hinterm_fin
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
            let ρ_p : SemEnv Eff := bindDefaultCallBacks As_panic ρ₀
            have hback_def_r : ∀ r ∈ fd.regions, ρ_p.getBack (mainAbs r).absId = some
                (let srcTys := fd.mainOutDataTysDagPanicAt r
                 let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
                 if srcTys == tgtTys then unitBackITreeNested
                 else wrapNestedMainBack srcTys tgtTys unitBackITreeNested) := by
              intro r hr
              have hr_ns : r ≠ staticRegion := ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr
              have hmem_m : mainAbs r ∈ As_panic := hmem_m_all hr
              obtain ⟨k_i, hk_bnd, hk_eq⟩ := List.mem_iff_getElem.mp hmem_m
              have hgb := getBack_bindDefaultCallBacks_of_nodup As_panic ρ₀ hAs_p_nd
                (List.getElem?_eq_some_iff.mpr ⟨hk_bnd, hk_eq⟩)
              have hbms_nil := projInputsDag_bms_eq_nil_of_hasNonStaticMutBorrows_false hr_ns
                hparams_sh hparams_hm_f (hin_dag r hr)
              have hprojs_nil := projInputsDag_projBorrows_eq_nil_of_hasNonStaticMutBorrows_false hr_ns
                hparams_sh hparams_hm_f (hin_dag r hr)
              have h_bm_out : (mainAbs r).borrowsMutData = [] := by
                have h1 : (A_in r).1.flatMap activeBorrowMutTys = [] := by
                  rw [hA_in_vals r hr, List.flatMap_append, hbms_nil.1, hbms_nil.2, List.append_nil]
                dsimp only [RegionAbs.borrowsMutData, mainAbs, dagMainPanicAbs]
                exact List.flatMap_eq_nil_iff.mpr fun w hw =>
                  activeBorrowsMutData_eq_nil_of_activeBorrowMutTys_eq_nil w
                    (List.flatMap_eq_nil_iff.mp h1 w hw)
              have h_pb_nil : (mainAbs r).projBorrowsData = [] := by
                simp only [RegionAbs.projBorrowsData, mainAbs, dagMainPanicAbs]
                exact hprojs_nil
              have h_ppb_nil : (mainAbs r).pendingProjBorrowsData = [] := by
                simp only [RegionAbs.pendingProjBorrowsData, mainAbs, dagMainPanicAbs]
                refine List.filterMap_eq_nil_iff.mpr fun p hp => ?_
                obtain ⟨_, _, rfl⟩ := projInputsDag_projs_projBorrows (hin_dag r hr) p hp
                rfl
              have hallOut_nil : (mainAbs r).allOutSlotData.map Prod.snd = [] := by
                simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, h_bm_out, h_pb_nil, h_ppb_nil]
              have hp_sh : ∀ p ∈ fd.params, p.2.staticShapeOk = Bool.true := fun p hp =>
                hparams_sh p.2 (List.mem_map_of_mem hp)
              have hp_all : ∀ p ∈ fd.params, p.2.hasNonStaticMutBorrows = Bool.false := fun p hp =>
                hparams_hm_f p.2 (List.mem_map_of_mem hp)
              have hback_nil : fd.backOutDataTysAt r = [] := by
                simp only [FunDecl.backOutDataTysAt, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
                  List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
                exact ⟨fun p hp => directMutDataTysAt_eq_nil_of_hasNonStaticMutBorrows_false_dag hr_ns (hp_all p hp),
                  fun p hp => projMutDataTysAt_eq_nil_of_hasNonStaticMutBorrows_false_dag hr_ns (hp_sh p hp) (hp_all p hp)⟩
              have hnest_nil : (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r) = [] :=
                List.flatMap_eq_nil_iff.mpr fun τ hτ => by
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
                  exact nestedMutInnerDataTysAtDag_eq_nil_of_hasNonStaticMutBorrows_false (hp_sh p hp) (hp_all p hp)
              have hchild_m : (mainAbs r).childOutTys = fd.outerChildDataTysDagPanicAt r :=
                dag_A_main_panic_childOutTys_eq (mainVals := fun ρ => (A_in ρ).1) (mainProjs := fun ρ => (A_in ρ).2)
                  (noPureShr := noPureShr) rfl rfl hlenA houtl_eq hr
              have hsrc_tgt : fd.mainOutDataTysDagPanicAt r =
                  (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys := by
                dsimp only [FunDecl.mainOutDataTysDagPanicAt]
                rw [hback_nil, hnest_nil, hallOut_nil, hchild_m]
                simp
              have hbm_nil : (mainAbs r).borrowMutDataTys = [] := by
                simp [RegionAbs.borrowMutDataTys, RegionAbs.outSlotData, h_bm_out, h_pb_nil]
              dsimp only [ρ_p]
              rw [hgb, hbm_nil]
              simp only [hsrc_tgt, beq_self_eq_true, ↓reduceIte]
              rfl
            ihave Hwp_unw : LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_unw ρ_p) Ψ $$ [HΨ_it]
            · irevert HΨ_it
              dsimp only [idx, Ψ_itree, Ψ_unw]
              simp only [hmf, Bool.false_eq_true, ↓reduceIte]
              iintro H; iexact H
            let pipePredD : RegionVar → BackClosure Eff → IProp GF := fun r bp =>
              iprop(⌜ρ_p.getBack (pipeAbs r).absId = some bp⌝ ∗ pipePred r bp)
            let mainPredD : RegionVar → Bool → BackClosure Eff → IProp GF := fun r isInner bm =>
              iprop(⌜ρ_p.getBack (mainAbs r).absId = some
                (let srcTys := fd.mainOutDataTysDagPanicAt r
                 let tgtTys := (mainAbs r).allOutSlotData.map Prod.snd ++ (mainAbs r).childOutTys
                 if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)⌝ ∗
                mainPred r isInner bm)
            ihave Hbacks_norm := (bigSepL_mem_conseq (GF := GF)
              (Q := fun entry =>
                let r := entry.1
                if entry.2.1 then
                  match entry.2.2 with
                  | [b_pipe, b_main] => iprop(pipePredD r b_pipe ∗ mainPredD r true b_main)
                  | _ => iprop(False)
                else
                  match entry.2.2 with
                  | [b_main] => mainPredD r false b_main
                  | _ => iprop(False))
              fun entry hentry => by
                dsimp only [idx] at hentry ⊢
                simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hentry
                have hdef_e : entry.1 ∈ fd.regions ∧ entry.2 = (Bool.false, [unitBackITreeNested]) := by
                  have hentry' : entry ∈ pairRegionsWithDagBacks fd.regions []
                      (fd.regions.flatMap fun r =>
                        if ([] : List RegionVar).contains r then [unitBackITreeNested, unitBackITreeNested]
                        else [unitBackITreeNested]) := by
                    have hni_nil' : nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] := hni_nil
                    simpa [hni_nil'] using hentry
                  exact mem_pairRegionsWithDagBacks_default fd.regions hentry'
                have hfl_e : entry.2.1 = Bool.false := congrArg Prod.fst hdef_e.2
                have hbs_eq : entry.2.2 = [unitBackITreeNested] := congrArg Prod.snd hdef_e.2
                simp only [hfl_e, Bool.false_eq_true, ↓reduceIte]
                rw [hbs_eq]
                iintro Hm
                isplitl []
                · ipureintro; exact hback_def_r entry.1 hdef_e.1
                · dsimp only [mainPred, outerOf, outlChildren, nestedInner, FunDecl.nestedInnerRegionsDag, paramTys]
                  simp only [hmf, Bool.false_eq_true, ↓reduceIte]
                  iexact Hm) $$ Hbacks_list
            ihave Habs_p : OwnAbsListNested γt E L S S_sym ρ_p ctx' fracsReq' fracsOut' As_panic
                (edgesExtraOuts []) (edgesExtraIns []) (edgesExtraShrOuts []) (edgesExtraShrIns []) $$ [Hbacks_norm]
            · rw [heds.1, heds.2.1, heds.2.2.1, heds.2.2.2, hAs_flat_eq]
              iapply (funSpecPostNested_dag_to_ownAbsList (GF := GF) (Eff := Eff) (γt := γt) (E := E)
                (L' := L) (S' := S) (S_sym' := S_sym) (ρ_abs := ρ_p) (ctx' := ctx')
                (fracsReq' := fracsReq') (fracsOut' := fracsOut')
                nestedInner pipeAbs mainAbs pipePredD mainPredD fd.regions backs_def hback_len_def
                (fun r _ hni => False.elim (by rw [hni_nil] at hni; cases hni))
                (fun r hr bm => by
                  have hni_f : nestedInner.contains r = Bool.false := by simp [hni_nil]
                  iintro ⟨%hbm, Hm⟩
                  iapply (hmain_ent ρ_p r hr bm hbm)
                  rw [hni_f]; iexact Hm))
              have heq_list :
                  pairRegionsWithDagBacks idx.fd.regions
                    (nestedInnerRegionsDagOf idx.fd.regions (idx.fd.params.map Prod.snd) idx.fd.retTy)
                    (if idx.fd.hasNonStaticMutSignature then panicBacks
                     else idx.fd.regions.flatMap fun r =>
                       if (nestedInnerRegionsDagOf idx.fd.regions (idx.fd.params.map Prod.snd) idx.fd.retTy).contains r
                       then [unitBackITreeNested, unitBackITreeNested] else [unitBackITreeNested]) =
                  pairRegionsWithDagBacks fd.regions nestedInner backs_def := by
                dsimp only [idx, backs_def, nestedInner, FunDecl.nestedInnerRegionsDag]
                simp only [hmf, Bool.false_eq_true, ↓reduceIte]; rfl
              irevert Hbacks_norm
              rw [heq_list]
              dsimp only
              iintro H; iexact H
            iapply (hfinish ρ_p
              (fun vk => getVar_bindDefaultCallBacks As_panic ρ₀ vk)
              (fun A hA => getBack_bindDefaultCallBacks_of_not_mem As_panic ρ₀ fun hm => by
                obtain ⟨C, hC, hCid⟩ := List.mem_map.mp hm
                exact hAs_p_fresh C hC (hCid ▸ List.mem_map_of_mem hA)))
            isplitl []
            · imodintro; dsimp only [ProgFnSpecsNested, LLBC.Iris.LAllFnSpecs, funSpecFnNested, funSpecArgsNested]; iexact HfnSpecs_unp
            · iframe Habs_p Hwp_unw Hinterm_fin
        | _ =>
          irevert Hpost; dsimp only [funSpecPostNested, idx]; iintro Hpost
          iexfalso; iexact Hpost

end StmtCallSymbolicDagWithPanicSound

end LeanDev.LLBCSharp.IrisWP
