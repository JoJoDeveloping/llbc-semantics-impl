import LeanDev.LLBCSharp.IrisWP.StateRelReborrowBorrow
import LeanDev.LLBCSharp.IrisWP.StateRelSoundProj

/-!
# Complete, Hook-Free Soundness of `StateRelITree` (`StateRelComplete`)

Assembles unconditional `stateRelITree_sound` from `StateRelSound`,
`stateRel_reborrowSharedLoan_general`, and `stateRel_reborrowSharedBorrow_general`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

/-! ## Stage 1a Companion Fixes: `absClearSymB` (P1-2) and `absPermProjs` (P1-1) -/

section Stage1aFixes

private theorem list_perm_flatMap' {α β : Type} (f : α → List β) {xs ys : List α}
    (hp : xs.Perm ys) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction hp with
  | nil => exact .nil
  | cons _ _ ih => exact .append_left _ ih
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact .append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem list_mem_abs_eq_of_nodup {abs : List RegionAbs} (hnd : (abs.map RegionAbs.absId).Nodup)
    {A B : RegionAbs} (hA : A ∈ abs) (hB : B ∈ abs) (hEq : B.absId = A.absId) : B = A := by
  induction abs with
  | nil => cases hA
  | cons X xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd hA hB
    rcases hB with rfl | hB <;> rcases hA with rfl | hA
    · rfl
    · exact False.elim (hnd.1 (hEq ▸ List.mem_map_of_mem hA))
    · exact False.elim (hnd.1 (hEq.symm ▸ List.mem_map_of_mem hB))
    · exact ih hnd.2 hA hB

/-! ### P1-2: Soundness of `StateRelITree.absClearSymB` -/

private theorem stateProjWF_of_projs_preserved_sub {Ω Ω' : State} (hproj : StateProjWF Ω)
    (hprojs_map : Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)))
    (hin_nd : ∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup)
    (hout_nd : ∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup)
    (hsb_sub : ∀ σ, σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω)
    (hany_sub : ∀ σ τ, stateContainsAnySymWithTy Ω' σ τ → stateContainsAnySymWithTy Ω σ τ)
    (hsymB_sub : ∀ σ τ, stateContainsSymBWithTy Ω' σ τ → stateContainsSymBWithTy Ω σ τ) :
    StateProjWF Ω' := by
  have hprojs_only : Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) hprojs_map
  have mem_projs_orig : ∀ {A' : RegionAbs}, A' ∈ Ω'.abs →
      ∃ A ∈ Ω.abs, A'.absId = A.absId ∧ A'.projs = A.projs := by
    intro A' hA'
    have hmem : (A'.absId, A'.projs) ∈ Ω.abs.map (fun A => (A.absId, A.projs)) := by
      rw [← hprojs_map]; exact List.mem_map_of_mem hA'
    obtain ⟨A, hA, hpeq⟩ := List.mem_map.mp hmem
    have hpair := Prod.mk.inj hpeq
    exact ⟨A, hA, hpair.1.symm, hpair.2.symm⟩
  have hsb_type_sub : ∀ σ τ, StateSymBType Ω' σ τ → StateSymBType Ω σ τ := by
    rintro σ τ (hv | ⟨B', hB', ℓ, hkp⟩)
    · exact .inl (hsymB_sub σ τ hv)
    · obtain ⟨B, hB, _, hpeq⟩ := mem_projs_orig hB'
      exact .inr ⟨B, hB, ℓ, hpeq ▸ hkp⟩
  have hcount_eq : ∀ P, (Ω'.abs.map fun B => B.projs.countP P).sum =
      (Ω.abs.map fun B => B.projs.countP P).sum := by
    intro P
    have h1 : (Ω'.abs.map fun B => B.projs.countP P) = (Ω'.abs.map RegionAbs.projs).map (·.countP P) := by
      simp [List.map_map, Function.comp_def]
    have h2 : (Ω.abs.map fun B => B.projs.countP P) = (Ω.abs.map RegionAbs.projs).map (·.countP P) := by
      simp [List.map_map, Function.comp_def]
    rw [h1, h2, hprojs_only]
  have hflat_regions_eq : ∀ σ,
      (Ω'.abs.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
      (Ω.abs.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
    intro σ
    have hrewrite : ∀ (As : List RegionAbs),
        (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
        ((As.map RegionAbs.projs).flatMap fun ps => (ps.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
      intro As; induction As with
      | nil => rfl
      | cons B Bs ih => simp only [List.flatMap_cons, List.map_cons, ih]
    rw [hrewrite Ω'.abs, hrewrite Ω.abs, hprojs_only]
  refine ⟨hin_nd, hout_nd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A' hA' ℓ σ τ hkp hm
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.noKeyPresInValSymBs A hA ℓ σ τ (hpeq ▸ hkp) (hsb_sub σ hm)
  · intro A' hA' ℓ σ τ hkp ⟨τ', hca⟩
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.noKeyPresInValSyms A hA ℓ σ τ (hpeq ▸ hkp) ⟨τ', hany_sub σ τ' hca⟩
  · intro A₁' hA₁' ℓ₁ σ τ₁ hkp₁ A₂' hA₂' ℓ₂ τ₂ hkp₂
    obtain ⟨A₁, hA₁, _, hpeq₁⟩ := mem_projs_orig hA₁'
    obtain ⟨A₂, hA₂, _, hpeq₂⟩ := mem_projs_orig hA₂'
    exact hproj.keyPresUnique A₁ hA₁ ℓ₁ σ τ₁ (hpeq₁ ▸ hkp₁) A₂ hA₂ ℓ₂ τ₂ (hpeq₂ ▸ hkp₂)
  · intro A₁' hA₁' ℓ₁ σ τ₁ hkp₁ A₂' hA₂' ℓ₂ τ₂ hkp₂
    obtain ⟨A₁, hA₁, hid₁, hpeq₁⟩ := mem_projs_orig hA₁'
    obtain ⟨A₂, hA₂, hid₂, hpeq₂⟩ := mem_projs_orig hA₂'
    rw [hid₁, hid₂]
    exact hproj.keyPresUniqueAbs A₁ hA₁ ℓ₁ σ τ₁ (hpeq₁ ▸ hkp₁) A₂ hA₂ ℓ₂ τ₂ (hpeq₂ ▸ hkp₂)
  · intro A' hA' ℓ σ τ hkp ℓ' τ' hkp'
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.keyPresUniqueLoan A hA ℓ σ τ (hpeq ▸ hkp) ℓ' τ' (hpeq ▸ hkp')
  · intro A' hA' ℓ σ τ hkp
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    rw [hcount_eq, hcount_eq]
    exact hproj.keyPresHasMoreProjLoans A hA ℓ σ τ (hpeq ▸ hkp)
  · intro A' hA' σ τ R hpb hm
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.noProjBorrowsInValSymBs A hA σ τ R (hpeq ▸ hpb) (hsb_sub σ hm)
  · intro A' hA' σ τ hst τ' R hpl
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.projLoansEqUpToRegions A hA σ τ (hsb_type_sub σ τ hst) τ' R (hpeq ▸ hpl)
  · intro A' hA' σ τ hst τ' R hpl
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.projLoansRefRegionMatch A hA σ τ (hsb_type_sub σ τ hst) τ' R (hpeq ▸ hpl)
  · intro σ τ hst
    exact hproj.noRefInRef σ τ (hsb_type_sub σ τ hst)
  · intro σ; rw [hflat_regions_eq σ]; exact hproj.projLoanRegionsNodup σ

private theorem stateProjWF_preserves_absClearSymB {Ω : State} {A : RegionAbs}
    {σ : SymId} {τ : Ty} {pre suf : List Val}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.symB σ τ] ++ suf) :
    StateProjWF (Ω.updateAbsVals A.absId (pre ++ suf)) := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hsub : ∀ u ∈ pre ++ suf, u ∈ A.vals := fun u hu => by
    rw [hvals]
    rcases List.mem_append.mp hu with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  have hprojs_map : (Ω.updateAbsVals A.absId (pre ++ suf)).abs.map (fun B => (B.absId, B.projs)) =
      Ω.abs.map (fun B => (B.absId, B.projs)) := by
    dsimp only [State.updateAbsVals]; rw [List.map_map]
    exact List.map_congr_left fun B _ => by by_cases h : B.absId = A.absId <;> simp [h]
  have hmem_cases : ∀ {B' : RegionAbs}, B' ∈ (Ω.updateAbsVals A.absId (pre ++ suf)).abs →
      B' = { A with vals := pre ++ suf } ∨ B' ∈ Ω.abs := by
    intro B' hB'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases hBid : B.absId = A.absId
    · have hBA := list_mem_abs_eq_of_nodup hall hmemA hB hBid; subst hBA; simp
    · simp [hBid, hB]
  refine stateProjWF_of_projs_preserved_sub hproj hprojs_map ?_ ?_ ?_ ?_ ?_
  · intro B' hB'
    rcases hmem_cases hB' with rfl | hB
    · have hnd := hproj.inSlotNodup A hmemA
      simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData] at hnd ⊢
      simpa [hvals, Val.activeLoansMutData] using hnd
    · exact hproj.inSlotNodup B' hB
  · intro B' hB'
    rcases hmem_cases hB' with rfl | hB
    · have hnd := hproj.outSlotNodup A hmemA
      simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData] at hnd ⊢
      simpa [hvals, Val.activeBorrowsMutData] using hnd
    · exact hproj.outSlotNodup B' hB
  · intro σ' hm
    rw [mem_stateValSymBs_iff] at hm ⊢
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩
    · exact .inl ⟨id, v, hg, hc⟩
    · rcases hmem_cases hB' with rfl | hB
      · exact .inr ⟨A, hmemA, v, hsub v hv, hc⟩
      · exact .inr ⟨B', hB, v, hv, hc⟩
  · rintro σ' τ' (⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩)
    · exact .inl ⟨id, v, hg, hc⟩
    · rcases hmem_cases hB' with rfl | hB
      · exact .inr ⟨A, hmemA, v, hsub v hv, hc⟩
      · exact .inr ⟨B', hB, v, hv, hc⟩
  · rintro σ' τ' (⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩)
    · exact .inl ⟨id, v, hg, hc⟩
    · rcases hmem_cases hB' with rfl | hB
      · exact .inr ⟨A, hmemA, v, hsub v hv, hc⟩
      · exact .inr ⟨B', hB, v, hv, hc⟩

private theorem reorgWF_preserves_absClearSymB {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {σ : SymId} {τ : Ty} {pre suf : List Val} {ρ : SemEnv Eff}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.symB σ τ] ++ suf) (huniq : Ω_l.UniqueAbsAt A.absId) :
    ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hsub : ∀ w ∈ pre ++ suf, w ∈ A.vals := fun w hw => by
    rw [hvals]
    rcases List.mem_append.mp hw with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  refine reorgWF_of_stateRel hwf
    (.absClearSymB (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hvals huniq)
    (.absClearSymB hA hvals huniq)
    (fun σ' τ' hc => ?_) ?_
    (stateProjWF_preserves_absClearSymB hwf.wf.allUniqueAbs hwf.projWF hA hvals)
  · rcases hc with ⟨id, v, hid, hv⟩ | ⟨B, hB, w, hw, hws⟩
    · exact hwf.symWT σ' τ' (.inl ⟨id, v, hid, hv⟩)
    · simp only [State.updateAbsVals, List.mem_map] at hB
      rcases hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := list_mem_abs_eq_of_nodup hwf.wf.allUniqueAbs hmemA hB₀ hBid; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hw
        exact hwf.symWT σ' τ' (.inr ⟨B₀, hmemA, w, hsub w hw, hws⟩)
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hw
        exact hwf.symWT σ' τ' (.inr ⟨B₀, hB₀, w, hw, hws⟩)
  · refine ⟨hwf.noNestedRef.1, fun B hB w hw => ?_⟩
    simp only [State.updateAbsVals, List.mem_map] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    by_cases hBid : B₀.absId = A.absId
    · have hBA := list_mem_abs_eq_of_nodup hwf.wf.allUniqueAbs hmemA hB₀ hBid; subst hBA
      simp only [beq_self_eq_true, ↓reduceIte] at hw
      exact hwf.noNestedRef.2 B₀ hmemA w (hsub w hw)
    · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hw
      exact hwf.noNestedRef.2 B₀ hB₀ w hw

private theorem extSymCtxPin_updateAbsVals' {S_sym_ext S_sym : SymCtx} {Ω : State}
    {absId : AbsId} {vals' : List Val}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hnv' : ∀ σ, (∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω.containsValsSym σ → ¬ (Ω.updateAbsVals absId vals').containsValsSym σ) :
    ExtSymCtxPin S_sym_ext S_sym (Ω.updateAbsVals absId vals') := by
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
  refine ⟨⟨_, List.mem_map_of_mem hB, τ, R, ?_⟩, ?_, hnv' σ ⟨B, hB, τ, R, hp⟩ hnv, hS⟩
  · simp only [State.updateAbsVals] at *; split <;> exact hp
  · intro C hC p hpc hpl
    simp only [State.updateAbsVals, List.mem_map] at hC
    rcases hC with ⟨C₀, hC₀, rfl⟩
    split at hpc <;> exact hnopl C₀ hC₀ p hpc hpl

private theorem stateRel_absClearSymB_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {σ : SymId} {τ : Ty} {pre suf : List Val}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.symB σ τ] ++ suf)
    (huniq : Ω_l.UniqueAbsAt A.absId) {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ⊢
      ⌜ReorgWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ S_sym_ext := by
  have hmemA := List.mem_of_find?_eq_some hA
  let A' : RegionAbs := { A with vals := pre ++ suf }
  have hwf' := reorgWF_preserves_absClearSymB hwf hA hvals huniq
  have hsub : ∀ u ∈ pre ++ suf, u ∈ A.vals := fun u hu => by
    rw [hvals]
    rcases List.mem_append.mp hu with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  have hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := by
    simp [A', regionAbsLoanMutTys, hvals, activeLoanMutTys]
  have hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := by
    simp [A', regionAbsBorrowMutTys, hvals, activeBorrowMutTys]
  have hbshr : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ := fun ℓ => by
    simp [A', RegionAbs.containsBorrowShrRes, hvals, Val.containsBorrowShrRes]
  have hlshr : ∀ ℓ, A'.containsLoanShr ℓ = A.containsLoanShr ℓ := fun ℓ => by
    simp [A', RegionAbs.containsLoanShr, hvals, Val.containsLoanShr]
  have hlmut : ∀ ℓ, A'.containsLoanMut ℓ = A.containsLoanMut ℓ := fun ℓ => by
    simp [A', RegionAbs.containsLoanMut, hvals, Val.containsLoanMut]
  have hkpl : ∀ ℓ, A'.containsKeyPresLoan ℓ = A.containsKeyPresLoan ℓ := fun _ => rfl
  have hloan_eq : ∀ ℓ, A'.containsLoan ℓ = A.containsLoan ℓ := fun ℓ => by
    simp [A', RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsKeyPresLoan, hvals, Val.containsLoan]
  have htrip : ∀ ℓs p ℓ, NestedShrTriple (pre ++ suf) ℓs p ℓ → NestedShrTriple A.vals ℓs p ℓ :=
    fun _ _ _ ⟨z, hz, hT⟩ => ⟨z, hsub z hz, hT⟩
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
  have hall_A : ∀ B₀ ∈ Ω_l.abs, B₀.absId = A.absId → B₀ = A := fun B₀ hB₀ hBid =>
    list_mem_abs_eq_of_nodup hnd hmemA hB₀ hBid
  have hnd' : ((Ω_l.updateAbsVals A.absId (pre ++ suf)).abs.map RegionAbs.absId).Nodup := by
    have hmap : (Ω_l.updateAbsVals A.absId (pre ++ suf)).abs.map RegionAbs.absId = Ω_l.abs.map RegionAbs.absId := by
      dsimp only [State.updateAbsVals]; rw [List.map_map]
      exact List.map_congr_left fun B _ => by by_cases h : B.absId = A.absId <;> simp [h]
    exact hmap ▸ hnd
  have hsb_perm : (stateValSymBs Ω_l).Perm (σ :: stateValSymBs (Ω_l.updateAbsVals A.absId (pre ++ suf))) := by
    have hval_perm : (A.vals.flatMap valAllSymBs).Perm (σ :: (pre ++ suf).flatMap valAllSymBs) := by
      rw [hvals, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, valAllSymBs, List.flatMap_append, List.append_assoc, List.singleton_append]
      exact List.perm_middle
    have h1 := absValSymBs_updateAbsVals (pre ++ suf) hmemA hnd
    have h2 := absValSymBs_removeAbs hmemA hnd
    have h3 : (Ω_l.abs.flatMap (fun B => B.vals.flatMap valAllSymBs)).Perm
        (σ :: ((Ω_l.updateAbsVals A.absId (pre ++ suf)).abs.flatMap (fun B => B.vals.flatMap valAllSymBs))) := by
      refine h2.trans ((hval_perm.append_right _).trans ?_)
      simp only [List.cons_append]
      exact .cons σ (h1.symm)
    simpa only [stateValSymBs, State.updateAbsVals] using
      (h3.append_left (stateEnvSymBs Ω_l.env)).trans List.perm_middle
  have hfind_st : ∀ ℓ, (Ω_l.updateAbsVals A.absId (pre ++ suf)).findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ := by
    intro ℓ; apply Option.ext; intro w
    rw [State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ),
      State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)]
    constructor
    · rintro (h | ⟨B, hB, z, hz, hfz⟩)
      · exact .inl h
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBid : B₀.absId = A.absId
        · have hBA := hall_A B₀ hB₀ hBid; subst hBA
          simp only [beq_self_eq_true, ↓reduceIte] at hz
          exact .inr ⟨B₀, hmemA, z, hsub z hz, hfz⟩
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hz
          exact .inr ⟨B₀, hB₀, z, hz, hfz⟩
    · rintro (h | ⟨B₀, hB₀, z, hz, hfz⟩)
      · exact .inl h
      · by_cases hBid : B₀.absId = A.absId
        · have hBA := hall_A B₀ hB₀ hBid; subst hBA
          rw [hvals] at hz
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with (hp | rfl) | hs
          · exact .inr ⟨A', List.mem_map.mpr ⟨B₀, hmemA, by simp [A']⟩, z, List.mem_append_left _ hp, hfz⟩
          · simp [Val.findSharedLoan?] at hfz
          · exact .inr ⟨A', List.mem_map.mpr ⟨B₀, hmemA, by simp [A']⟩, z, List.mem_append_right _ hs, hfz⟩
        · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, z, hz, hfz⟩
  have hclshr_eq : ∀ ℓ, (Ω_l.updateAbsVals A.absId (pre ++ suf)).containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := by
    intro ℓ; constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_A B₀ hB₀ hBid; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hc
        exact .inr ⟨B₀, hmemA, hlshr ℓ ▸ hc⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc
        exact .inr ⟨B₀, hB₀, hc⟩
    · exact .inl h
    · by_cases hBid : B.absId = A.absId
      · have hBA := hall_A B hB hBid; subst hBA
        exact .inr ⟨A', List.mem_map.mpr ⟨B, hmemA, by simp [A']⟩, (hlshr ℓ).symm ▸ hc⟩
      · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, hc⟩
  have hcbor_eq : ∀ ℓ, (Ω_l.updateAbsVals A.absId (pre ++ suf)).containsBorrowShrRes ℓ ↔
      Ω_l.containsBorrowShrRes ℓ := by
    intro ℓ; constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_A B₀ hB₀ hBid; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hc
        exact .inr ⟨B₀, hmemA, hbshr ℓ ▸ hc⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc
        exact .inr ⟨B₀, hB₀, hc⟩
    · exact .inl h
    · by_cases hBid : B.absId = A.absId
      · have hBA := hall_A B hB hBid; subst hBA
        exact .inr ⟨A', List.mem_map.mpr ⟨B, hmemA, by simp [A']⟩, (hbshr ℓ).symm ▸ hc⟩
      · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, hc⟩
  have hfold_out : foldAbsFrac (Ω_l.updateAbsVals A.absId (pre ++ suf)).abs fracsOut = foldAbsFrac Ω_l.abs fracsOut :=
    foldAbsFrac_updateAbsVals fracsOut A.absId (pre ++ suf)
  isplitl []; · ipureintro; exact hwf'
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []
  · ipureintro
    refine extSymCtxPin_updateAbsVals' hpin fun σ' _ hnv hc => ?_
    rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨x, hx, hcx⟩ | hΩ
    · apply hnv; refine .inr ⟨A, hmemA, ?_⟩
      exact List.any_eq_true.mpr ⟨x, hsub x hx, hcx⟩
    · exact hnv hΩ
  isplitl []
  · ipureintro
    have henv_eq : (Ω_l.updateAbsVals A.absId (pre ++ suf)).env = Ω_l.env := rfl
    simp only [hfold_out, henv_eq]
    refine ⟨hnd', ?_, ?_, ?_, hls, hcov, fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
        hshr_e, ?_, ?_, hS, ?_,
        hagree.congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ), ?_, hS_ext⟩
    · have hnd_cons := hsb_perm.nodup_iff.mp hsb_nd
      exact (List.nodup_cons.mp hnd_cons).2
    · intro σ' hm
      exact hsb_some σ' (hsb_perm.symm.subset (List.mem_cons_of_mem σ hm))
    · intro B hB p hp
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBid : B₀.absId = A.absId
      · simp only [beq_iff_eq.mpr hBid, ↓reduceIte] at hp; exact hproj_some B₀ hB₀ p hp
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hp; exact hproj_some B₀ hB₀ p hp
    · intro ℓ B hB hc
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_A B₀ hB₀ hBid; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢
        exact hshr_a ℓ B₀ hmemA (hlshr ℓ ▸ hc)
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        exact hshr_a ℓ B₀ hB₀ hc
    · intro ℓ q hq
      obtain ⟨hbor_q, hnoc, hft⟩ := hqt ℓ q hq
      exact ⟨(hcbor_eq ℓ).mpr hbor_q, fun hc => hnoc ((hclshr_eq ℓ).mp hc), hft⟩
    · intro ℓ v_shr hf'
      exact hval ℓ v_shr ((hfind_st ℓ).symm.trans hf')
    · intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, fun hc => hnshr ((hclshr_eq ℓ).mp hc), ?_, heqL⟩
      · rcases hcl with hE | ⟨B₀, hB₀, hc⟩
        · exact .inl hE
        · by_cases hBid : B₀.absId = A.absId
          · have hBA := hall_A B₀ hB₀ hBid; subst hBA
            exact .inr ⟨A', List.mem_map.mpr ⟨B₀, hmemA, by simp [A']⟩, (hloan_eq ℓ).symm ▸ hc⟩
          · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
      · rintro (hE | ⟨B, hB, hc⟩)
        · exact hnmut (.inl hE)
        · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBid : B₀.absId = A.absId
          · have hBA := hall_A B₀ hB₀ hBid; subst hBA
            simp only [beq_self_eq_true, ↓reduceIte] at hc
            exact hnmut (.inr ⟨B₀, hmemA, hlmut ℓ ▸ hc⟩)
          · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc
            exact hnmut (.inr ⟨B₀, hB₀, hc⟩)
  · isplitl [Henv]
    · dsimp only [State.updateAbsVals]; iexact Henv
    isplitl [Habs]
    · icases (OwnAbsList.focus_abs hnd hmemA).1 $$ Habs with ⟨HA, Hrest⟩
      icases OwnAbsEntry.extract_dom $$ HA with ⟨HA, ⟨%hq_req, _⟩⟩
      dsimp only [State.updateAbsVals]
      iapply (OwnAbsList.updateAbsVals (vals' := pre ++ suf) hnd hmemA).mpr
      isplitl [HA]
      · iapply (OwnAbsEntry.congr_abs (A := A) (A' := A') rfl hmut hbor hbshr
          (fun ℓ hs => by rw [hlshr ℓ]; exact hq_req ℓ hs) rfl htrip) $$ HA
      · iexact Hrest
    isplitl [Hpool]
    · iexact Hpool
    · ihave Hsb' := (symRawShrBagOf_perm hsb_perm).mp $$ Hsb
      dsimp only [symRawShrBagOf]
      icases Hsb' with ⟨_, Hsb''⟩
      iexact Hsb''

/-! ### P1-1: Soundness of `StateRelITree.absPermProjs` -/

private theorem absProj_eq_of_hasUniqueKeyPresLoans
    {ps : List AbsProj} (hu : AbsProj.hasUniqueKeyPresLoans ps = Bool.true)
    {ℓ : Loan} {σ₁ : SymId} {τ₁ : Ty} {σ₂ : SymId} {τ₂ : Ty}
    (hm₁ : AbsProj.keyPres ℓ σ₁ τ₁ ∈ ps) (hm₂ : AbsProj.keyPres ℓ σ₂ τ₂ ∈ ps) :
    σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  induction ps with
  | nil => cases hm₁
  | cons p rest ih =>
    cases p with
    | keyPres ℓ' σ' τ' =>
      simp only [AbsProj.hasUniqueKeyPresLoans, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false] at hu
      rcases List.mem_cons.mp hm₁ with h1 | h1 <;> rcases List.mem_cons.mp hm₂ with h2 | h2
      · injection h1; injection h2; exact ⟨by subst_vars; rfl, by subst_vars; rfl⟩
      · injection h1 with hℓ _ _; subst hℓ
        have hbad := hu.1 (.keyPres ℓ σ₂ τ₂) h2; simp at hbad
      · injection h2 with hℓ _ _; subst hℓ
        have hbad := hu.1 (.keyPres ℓ σ₁ τ₁) h1; simp at hbad
      · exact ih hu.2 h1 h2
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      rcases List.mem_cons.mp hm₁ with h1 | h1
      · cases h1
      · rcases List.mem_cons.mp hm₂ with h2 | h2
        · cases h2
        · exact ih hu h1 h2

private theorem absProjKeyPresFor?_isSome_of_mem {ℓ : Loan} {σ : SymId} {τ : Ty}
    {ps : List AbsProj} (h : AbsProj.keyPres ℓ σ τ ∈ ps) :
    (absProjKeyPresFor? ℓ ps).isSome = Bool.true := by
  induction ps with
  | nil => cases h
  | cons p rest ih =>
    cases p with
    | keyPres ℓ' σ' τ' =>
      dsimp only [absProjKeyPresFor?]
      rcases List.mem_cons.mp h with h1 | h1
      · cases h1; simp
      · split
        · rfl
        · exact ih h1
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      rcases List.mem_cons.mp h with h1 | h1
      · cases h1
      · exact ih h1

private theorem absProjKeyPresFor?_perm_of_hasUniqueKeyPresLoans
    {ps₀ ps₁ : List AbsProj} (hperm : ps₀.Perm ps₁)
    (huniq : AbsProj.hasUniqueKeyPresLoans ps₀ = Bool.true) (ℓ : Loan) :
    absProjKeyPresFor? ℓ ps₁ = absProjKeyPresFor? ℓ ps₀ := by
  cases h₀ : absProjKeyPresFor? ℓ ps₀ with
  | none =>
    cases h₁ : absProjKeyPresFor? ℓ ps₁ with
    | none => rfl
    | some p₁ =>
      have hm₀ := hperm.symm.subset (absProjKeyPresFor?_mem h₁)
      have hsome := absProjKeyPresFor?_isSome_of_mem hm₀
      rw [h₀] at hsome; cases hsome
  | some p₀ =>
    cases h₁ : absProjKeyPresFor? ℓ ps₁ with
    | none =>
      have hm₁ := hperm.subset (absProjKeyPresFor?_mem h₀)
      have hsome := absProjKeyPresFor?_isSome_of_mem hm₁
      rw [h₁] at hsome; cases hsome
    | some p₁ =>
      have hm₀ := absProjKeyPresFor?_mem h₀
      have hm₁ := hperm.symm.subset (absProjKeyPresFor?_mem h₁)
      obtain ⟨h1, h2⟩ := absProj_eq_of_hasUniqueKeyPresLoans huniq hm₁ hm₀
      exact congrArg some (Prod.ext h1 h2)

private theorem stateProjWF_preserves_absPermProjs {Ω : State} {A : RegionAbs} {projs' : List AbsProj}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.projs.Perm projs') :
    StateProjWF (Ω.updateAbsProjs A.absId projs') := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hsb_eq : stateValSymBs (Ω.updateAbsProjs A.absId projs') = stateValSymBs Ω :=
    stateValSymBs_updateAbsProjs Ω A.absId projs'
  have hmem_cases : ∀ {B' : RegionAbs}, B' ∈ (Ω.updateAbsProjs A.absId projs').abs →
      B' = { A with projs := projs' } ∨ (B' ∈ Ω.abs ∧ B'.absId ≠ A.absId) := by
    intro B' hB'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases hBid : B.absId = A.absId
    · have hBA := list_mem_abs_eq_of_nodup hall hmemA hB hBid; subst hBA; simp
    · simp [hBid, hB]
  have hmem_orig : ∀ {B' : RegionAbs}, B' ∈ (Ω.updateAbsProjs A.absId projs').abs →
      ∃ B ∈ Ω.abs, B'.absId = B.absId ∧ B'.vals = B.vals ∧ B.projs.Perm B'.projs := by
    intro B' hB'
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · exact ⟨A, hmemA, rfl, rfl, hperm⟩
    · exact ⟨B', hB, rfl, rfl, .refl _⟩
  have hany_iff : ∀ σ τ, stateContainsAnySymWithTy (Ω.updateAbsProjs A.absId projs') σ τ ↔
      stateContainsAnySymWithTy Ω σ τ := by
    intro σ τ; constructor
    · rintro (⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · obtain ⟨B, hB, _, hveq, _⟩ := hmem_orig hB'
        exact .inr ⟨B, hB, v, hveq ▸ hv, hc⟩
    · rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · by_cases hBid : B.absId = A.absId
        · have hBA := list_mem_abs_eq_of_nodup hall hmemA hB hBid; subst hBA
          exact .inr ⟨{ B with projs := projs' }, List.mem_map.mpr ⟨B, hmemA, by simp⟩, v, hv, hc⟩
        · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, v, hv, hc⟩
  have hsymB_iff : ∀ σ τ, stateContainsSymBWithTy (Ω.updateAbsProjs A.absId projs') σ τ ↔
      stateContainsSymBWithTy Ω σ τ := by
    intro σ τ; constructor
    · rintro (⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · obtain ⟨B, hB, _, hveq, _⟩ := hmem_orig hB'
        exact .inr ⟨B, hB, v, hveq ▸ hv, hc⟩
    · rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · by_cases hBid : B.absId = A.absId
        · have hBA := list_mem_abs_eq_of_nodup hall hmemA hB hBid; subst hBA
          exact .inr ⟨{ B with projs := projs' }, List.mem_map.mpr ⟨B, hmemA, by simp⟩, v, hv, hc⟩
        · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, v, hv, hc⟩
  have hsb_type_iff : ∀ σ τ, StateSymBType (Ω.updateAbsProjs A.absId projs') σ τ ↔ StateSymBType Ω σ τ := by
    intro σ τ; constructor
    · rintro (hv | ⟨B', hB', ℓ, hkp⟩)
      · exact .inl ((hsymB_iff σ τ).mp hv)
      · obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
        exact .inr ⟨B, hB, ℓ, hp.symm.subset hkp⟩
    · rintro (hv | ⟨B, hB, ℓ, hkp⟩)
      · exact .inl ((hsymB_iff σ τ).mpr hv)
      · by_cases hBid : B.absId = A.absId
        · have hBA := list_mem_abs_eq_of_nodup hall hmemA hB hBid; subst hBA
          exact .inr ⟨{ B with projs := projs' }, List.mem_map.mpr ⟨B, hmemA, by simp⟩, ℓ, hperm.subset hkp⟩
        · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, ℓ, hkp⟩
  have hcnt_eq : ∀ (P : AbsProj → Bool),
      ((Ω.updateAbsProjs A.absId projs').abs.map (fun B => B.projs.countP P)).sum =
        (Ω.abs.map (fun B => B.projs.countP P)).sum := by
    intro P
    dsimp only [State.updateAbsProjs]
    rw [List.map_map]; congr 1
    exact List.map_congr_left fun B hB => by
      dsimp only [Function.comp_def]
      by_cases hBid : B.absId = A.absId
      · have hBA := list_mem_abs_eq_of_nodup hall hmemA hB hBid; subst hBA
        simp [hperm.symm.countP_eq]
      · simp [hBid]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B' hB'
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · have hnd := hproj.inSlotNodup A hmemA
      have hp : ({ A with projs := projs' } : RegionAbs).inSlotData.Perm A.inSlotData := by
        simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData]
        exact .append (.refl _) (hperm.symm.filterMap _)
      exact hp.nodup_iff.mpr hnd
    · exact hproj.inSlotNodup B' hB
  · intro B' hB'
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · have hnd := hproj.outSlotNodup A hmemA
      have hp : ({ A with projs := projs' } : RegionAbs).outSlotData.Perm A.outSlotData := by
        simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData]
        exact .append (.refl _) (hperm.symm.filterMap _)
      exact hp.nodup_iff.mpr hnd
    · exact hproj.outSlotNodup B' hB
  · intro B' hB' ℓ σ τ hkp hm
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    exact hproj.noKeyPresInValSymBs B hB ℓ σ τ (hp.symm.subset hkp) (hsb_eq ▸ hm)
  · intro B' hB' ℓ σ τ hkp ⟨τ', hca⟩
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    exact hproj.noKeyPresInValSyms B hB ℓ σ τ (hp.symm.subset hkp) ⟨τ', (hany_iff σ τ').mp hca⟩
  · intro B₁' hB₁' ℓ₁ σ τ₁ hkp₁ B₂' hB₂' ℓ₂ τ₂ hkp₂
    obtain ⟨B₁, hB₁, _, _, hp₁⟩ := hmem_orig hB₁'
    obtain ⟨B₂, hB₂, _, _, hp₂⟩ := hmem_orig hB₂'
    exact hproj.keyPresUnique B₁ hB₁ ℓ₁ σ τ₁ (hp₁.symm.subset hkp₁) B₂ hB₂ ℓ₂ τ₂ (hp₂.symm.subset hkp₂)
  · intro B₁' hB₁' ℓ₁ σ τ₁ hkp₁ B₂' hB₂' ℓ₂ τ₂ hkp₂
    obtain ⟨B₁, hB₁, hid₁, _, hp₁⟩ := hmem_orig hB₁'
    obtain ⟨B₂, hB₂, hid₂, _, hp₂⟩ := hmem_orig hB₂'
    rw [hid₁, hid₂]
    exact hproj.keyPresUniqueAbs B₁ hB₁ ℓ₁ σ τ₁ (hp₁.symm.subset hkp₁) B₂ hB₂ ℓ₂ τ₂ (hp₂.symm.subset hkp₂)
  · intro B' hB' ℓ σ τ hkp ℓ' τ' hkp'
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    exact hproj.keyPresUniqueLoan B hB ℓ σ τ (hp.symm.subset hkp) ℓ' τ' (hp.symm.subset hkp')
  · intro B' hB' ℓ σ τ hkp
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    rw [hcnt_eq, hcnt_eq]
    exact hproj.keyPresHasMoreProjLoans B hB ℓ σ τ (hp.symm.subset hkp)
  · intro B' hB' σ τ R hpb hm
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    exact hproj.noProjBorrowsInValSymBs B hB σ τ R (hp.symm.subset hpb) (hsb_eq ▸ hm)
  · intro B' hB' σ τ hst τ' R hpl
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    exact hproj.projLoansEqUpToRegions B hB σ τ ((hsb_type_iff σ τ).mp hst) τ' R (hp.symm.subset hpl)
  · intro B' hB' σ τ hst τ' R hpl
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    exact hproj.projLoansRefRegionMatch B hB σ τ ((hsb_type_iff σ τ).mp hst) τ' R (hp.symm.subset hpl)
  · intro σ τ hst
    exact hproj.noRefInRef σ τ ((hsb_type_iff σ τ).mp hst)
  · intro σ
    have hperm_reg : ((Ω.updateAbsProjs A.absId projs').abs.flatMap fun B =>
        (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Perm
        (Ω.abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
      dsimp only [State.updateAbsProjs]
      suffices h : ∀ (As : List RegionAbs), (As.map RegionAbs.absId).Nodup → A ∈ As →
          ((As.map fun B => if B.absId == A.absId then { B with projs := projs' } else B).flatMap fun B =>
            (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Perm
            (As.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) from
        h Ω.abs hall hmemA
      intro As hndAs hmAs
      induction As with
      | nil => cases hmAs
      | cons B Bs ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hndAs
        simp only [List.map_cons, List.flatMap_cons]
        by_cases hBid : B.absId = A.absId
        · have hndB : ((B :: Bs).map RegionAbs.absId).Nodup :=
            List.nodup_cons.mpr ⟨by simpa [List.mem_map] using hndAs.1, hndAs.2⟩
          have hBA : B = A := list_mem_abs_eq_of_nodup hndB hmAs List.mem_cons_self hBid
          subst hBA
          have hmap_bs : Bs.map (fun C => if C.absId == B.absId then { C with projs := projs' } else C) = Bs :=
            (List.map_congr_left fun C hC => by
              have hne : C.absId ≠ B.absId := fun heq => hndAs.1 ⟨C, hC, heq⟩
              simp [hne]).trans (List.map_id Bs)
          simp only [beq_self_eq_true, ↓reduceIte, hmap_bs]
          exact .append (list_perm_flatMap' AbsProj.regions (hperm.symm.filter _)) (.refl _)
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]
          have hmemA_bs : A ∈ Bs := by
            rcases List.mem_cons.mp hmAs with rfl | hm
            · exact absurd rfl hBid
            · exact hm
          exact .append (.refl _) (ih hndAs.2 hmemA_bs)
    exact hperm_reg.nodup_iff.mpr (hproj.projLoanRegionsNodup σ)

private theorem reorgWF_preserves_absPermProjs {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {projs' : List AbsProj} {ρ ρ' : SemEnv Eff}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hperm : A.projs.Perm projs') (huniqKp : AbsProj.hasUniqueKeyPresLoans A.projs = Bool.true)
    (hpendNodup : A.pendingProjLoansData.Nodup ∧ A.pendingProjBorrowsData.Nodup)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    ReorgWF (Ω_l.updateAbsProjs A.absId projs') ρ' := by
  have hmemA := List.mem_of_find?_eq_some hA
  refine reorgWF_of_stateRel hwf
    (.absPermProjs (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hperm huniqKp hpendNodup huniq)
    (.absPermProjs hA hperm huniqKp hpendNodup huniq)
    (fun σ τ hc => ?_) ?_
    (stateProjWF_preserves_absPermProjs hwf.wf.allUniqueAbs hwf.projWF hA hperm)
  · have hc' : stateContainsSymWithTy Ω_l σ τ := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, w, hw, hws⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        exact .inr ⟨B₀, hB₀, w, (by split at hw <;> exact hw), hws⟩
    obtain ⟨hv, hlook, hty⟩ := hwf.symWT σ τ hc'
    refine ⟨hv, ?_, hty⟩
    simpa [SemEnv.getVar, hρ σ] using hlook
  · refine ⟨hwf.noNestedRef.1, fun B hB w hw => ?_⟩
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    exact hwf.noNestedRef.2 B₀ hB₀ w (by split at hw <;> exact hw)

private theorem absProjShrInputs_perm {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} {ps₀ ps₁ : List AbsProj} (hp : ps₀.Perm ps₁) :
    absProjShrInputs (GF := GF) γt S_sym ps₀ ⊢ absProjShrInputs γt S_sym ps₁ := by
  induction hp with
  | nil => exact .rfl
  | cons p _ ih =>
    cases p <;> dsimp only [absProjShrInputs]
    · exact BI.sep_mono .rfl ih
    · exact ih
    · exact ih
    · exact ih
    · exact ih
  | swap x y l =>
    cases x <;> cases y <;> dsimp only [absProjShrInputs]
    all_goals first | exact .rfl | exact (BI.sep_assoc.symm.trans ((BI.sep_congr_left BI.sep_comm).trans BI.sep_assoc)).1
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem absProjShrOutputs_perm {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} {ps₀ ps₁ : List AbsProj} (hp : ps₀.Perm ps₁) :
    absProjShrOutputs (GF := GF) γt S_sym ps₀ ⊢ absProjShrOutputs γt S_sym ps₁ := by
  induction hp with
  | nil => exact .rfl
  | cons p _ ih =>
    cases p <;> dsimp only [absProjShrOutputs]
    · exact ih
    · exact BI.sep_mono .rfl ih
    · exact ih
    · exact ih
    · exact ih
  | swap x y l =>
    cases x <;> cases y <;> dsimp only [absProjShrOutputs]
    all_goals first | exact .rfl | exact (BI.sep_assoc.symm.trans ((BI.sep_congr_left BI.sep_comm).trans BI.sep_assoc)).1
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def projSlotSep {GF : BundledGFunctors} {α : Type}
    (atomSep : (SlotKey × DataTy × α) → DataVal → IProp GF) :
    List (SlotKey × DataTy × α) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | x :: xs, hv :: hvs => iprop(atomSep x hv ∗ projSlotSep atomSep xs hvs)
  | _, _ => iprop(False)

private theorem projSlotSep_append_cons {GF : BundledGFunctors} {α : Type}
    (atomSep : (SlotKey × DataTy × α) → DataVal → IProp GF)
    (pre suf : List (SlotKey × DataTy × α)) (p : SlotKey × DataTy × α)
    (hvs₁ hvs₂ : List DataVal) (hv : DataVal) (hlen : hvs₁.length = pre.length) :
    projSlotSep atomSep (pre ++ p :: suf) (hvs₁ ++ hv :: hvs₂) ⊢
      atomSep p hv ∗ projSlotSep atomSep (pre ++ suf) (hvs₁ ++ hvs₂) := by
  induction pre generalizing hvs₁ with
  | nil => cases hvs₁ with | nil => exact .rfl | cons _ _ => cases hlen
  | cons q pre ih =>
    cases hvs₁ with | nil => cases hlen | cons w hvs₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    dsimp only [List.cons_append, projSlotSep]
    iintro ⟨Hq, Hrest⟩
    icases (ih hvs₁ hlen) $$ Hrest with ⟨Hp, Hs⟩
    isplitl [Hp]; · iexact Hp
    · isplitl [Hq]; · iexact Hq
      · iexact Hs

private def projKeyOf {α : Type} (x : SlotKey × DataTy × α) : SlotKey × DataTy := (x.1, x.2.1)

private theorem lookupSlotDataVal_proj_append_self {α : Type}
    {pre suf : List (SlotKey × DataTy × α)} {p : SlotKey × DataTy × α}
    {hvs₁ hvs₂ : List DataVal} {hv : DataVal}
    (hlen : hvs₁.length = pre.length) (hnot : projKeyOf p ∉ pre.map projKeyOf) :
    lookupSlotDataVal (((pre ++ p :: suf).map projKeyOf).zip (hvs₁ ++ hv :: hvs₂)) (projKeyOf p) = hv := by
  induction pre generalizing hvs₁ with
  | nil => cases hvs₁ with | nil => simp [lookupSlotDataVal, projKeyOf] | cons _ _ => cases hlen
  | cons q pre ih =>
    cases hvs₁ with | nil => cases hlen | cons w hvs₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : projKeyOf q ≠ projKeyOf p := fun h => hnot.1 h.symm
    simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupSlotDataVal, List.findSome?_cons,
      beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact ih hlen hnot.2

private theorem lookupSlotDataVal_proj_append_ne {α : Type}
    {pre suf : List (SlotKey × DataTy × α)} {p q : SlotKey × DataTy × α}
    {hvs₁ hvs₂ : List DataVal} {hv : DataVal}
    (hlen : hvs₁.length = pre.length) (hne : projKeyOf q ≠ projKeyOf p) :
    lookupSlotDataVal (((pre ++ p :: suf).map projKeyOf).zip (hvs₁ ++ hv :: hvs₂)) (projKeyOf q) =
      lookupSlotDataVal (((pre ++ suf).map projKeyOf).zip (hvs₁ ++ hvs₂)) (projKeyOf q) := by
  induction pre generalizing hvs₁ with
  | nil =>
    cases hvs₁ with | nil => _ | cons _ _ => cases hlen
    simp [lookupSlotDataVal, hne.symm]
  | cons r pre ih =>
    cases hvs₁ with | nil => cases hlen | cons w hvs₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    by_cases hqr : projKeyOf r = projKeyOf q
    · simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupSlotDataVal, List.findSome?_cons,
        beq_iff_eq, hqr, ↓reduceIte]
    · have ih' := ih hlen
      simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupSlotDataVal, List.findSome?_cons,
        beq_false_of_ne hqr, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
      exact ih'

private theorem projSlotSep_perm {GF : BundledGFunctors} {α : Type}
    (atomSep : (SlotKey × DataTy × α) → DataVal → IProp GF)
    {slots₁ slots₂ : List (SlotKey × DataTy × α)} {hvs : List DataVal}
    (hperm : slots₁.Perm slots₂) (hnd : (slots₂.map projKeyOf).Nodup)
    (hlen : hvs.length = slots₂.length) :
    projSlotSep atomSep slots₂ hvs ⊢
      projSlotSep atomSep slots₁
        ((slots₁.map projKeyOf).map (lookupSlotDataVal ((slots₂.map projKeyOf).zip hvs))) := by
  have hsplit_mem : ∀ {β : Type} {x : β} {xs : List β}, x ∈ xs → ∃ pre suf, xs = pre ++ x :: suf := by
    intro β x xs hx; induction xs with
    | nil => cases hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hy
      · exact ⟨[], ys, rfl⟩
      · obtain ⟨pre, suf, rfl⟩ := ih hy; exact ⟨y :: pre, suf, rfl⟩
  have hsplit_idx : ∀ {β : Type} (k : Nat) (xs : List β), k < xs.length →
      ∃ (pre : List β) (x : β) (suf : List β), xs = pre ++ x :: suf ∧ pre.length = k := by
    intro β k; induction k with
    | zero => intro xs hk; cases xs with | nil => cases hk | cons x xs => exact ⟨[], x, xs, rfl, rfl⟩
    | succ k ih =>
      intro xs hk; cases xs with | nil => cases hk | cons y ys =>
      obtain ⟨pre, x, suf, rfl, hlen⟩ := ih ys (Nat.lt_of_succ_lt_succ hk)
      exact ⟨y :: pre, x, suf, rfl, congrArg Nat.succ hlen⟩
  induction slots₁ generalizing slots₂ hvs with
  | nil =>
    have hnil := hperm.nil_eq; subst hnil
    cases hvs with | nil => exact .rfl | cons _ _ => cases hlen
  | cons p rest ih =>
    obtain ⟨pre, suf, rfl⟩ := hsplit_mem (hperm.subset List.mem_cons_self)
    obtain ⟨hvs₁, hv, hvs₂, rfl, hlen₁⟩ := hsplit_idx pre.length hvs (by rw [hlen]; simp)
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
    have hnot_pre : projKeyOf p ∉ pre.map projKeyOf :=
      fun hm => hnd.2.2 (projKeyOf p) hm (projKeyOf p) List.mem_cons_self rfl
    have hperm_rest : rest.Perm (pre ++ suf) := (hperm.trans List.perm_middle).cons_inv
    have hnd_rest : ((pre ++ suf).map projKeyOf).Nodup := by
      simp only [List.map_append, List.nodup_append]
      exact ⟨hnd.1, hnd.2.1.2, fun a ha b hb => hnd.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    have hlen_rest : (hvs₁ ++ hvs₂).length = (pre ++ suf).length := by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    have hnd_1 : ((p :: rest).map projKeyOf).Nodup :=
      (hperm.map projKeyOf).nodup_iff.mpr (by
        simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]; exact hnd)
    simp only [List.map_cons, List.nodup_cons] at hnd_1
    have hmap_rest : (rest.map projKeyOf).map (lookupSlotDataVal (((pre ++ p :: suf).map projKeyOf).zip (hvs₁ ++ hv :: hvs₂))) =
        (rest.map projKeyOf).map (lookupSlotDataVal (((pre ++ suf).map projKeyOf).zip (hvs₁ ++ hvs₂))) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun q hq => ?_
      have hne : projKeyOf q ≠ projKeyOf p := fun he => hnd_1.1 (he ▸ List.mem_map_of_mem hq)
      exact lookupSlotDataVal_proj_append_ne hlen₁ hne
    rw [List.map_cons, List.map_cons, lookupSlotDataVal_proj_append_self hlen₁ hnot_pre, hmap_rest]
    dsimp only [projSlotSep]
    refine (projSlotSep_append_cons atomSep pre suf p hvs₁ hvs₂ hv hlen₁).trans ?_
    exact BI.sep_mono .rfl (ih hperm_rest hnd_rest hlen_rest)

private def projLoansTyped (ps : List AbsProj) :
    List (SlotKey × DataTy × SymId × Ty × List RegionVar) :=
  ps.filterMap fun p => match p with
    | .projLoans σ τ R => (giveBackDataTy? R τ).map fun dty => (.symProj σ R, dty, σ, τ, R)
    | _ => none

private def projBorrowsTyped (ps : List AbsProj) :
    List (SlotKey × DataTy × SymId × Ty × List RegionVar) :=
  ps.filterMap fun p => match p with
    | .projBorrows σ τ R => (giveBackDataTy? R τ).map fun dty => (.symProj σ R, dty, σ, τ, R)
    | _ => none

private theorem projLoansTyped_keys (ps : List AbsProj) :
    (projLoansTyped ps).map projKeyOf = ps.filterMap AbsProj.projLoansSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projLoans σ τ R =>
      dsimp only [projLoansTyped, List.filterMap_cons, AbsProj.projLoansSlotData?]
      cases hgb : giveBackDataTy? R τ with
      | none => simp [projLoansTyped] at ih ⊢; exact ih
      | some dty => simp [projLoansTyped, projKeyOf] at ih ⊢; exact ih
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih

private theorem projBorrowsTyped_keys (ps : List AbsProj) :
    (projBorrowsTyped ps).map projKeyOf = ps.filterMap AbsProj.projBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projBorrows σ τ R =>
      dsimp only [projBorrowsTyped, List.filterMap_cons, AbsProj.projBorrowsSlotData?]
      cases hgb : giveBackDataTy? R τ with
      | none => simp [projBorrowsTyped] at ih ⊢; exact ih
      | some dty => simp [projBorrowsTyped, projKeyOf] at ih ⊢; exact ih
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih

private theorem absProjMutInputs_eq_projSlotSep {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (S_sym : SymCtx)
    (ps : List AbsProj) (hvs : List DataVal) :
    absProjMutInputs (GF := GF) γt S_sym ps hvs =
      projSlotSep (fun x hv => projMutAtom γt S_sym x.2.2.1 x.2.2.2.1 x.2.2.2.2 hv)
        (projLoansTyped ps) hvs := by
  induction ps generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    cases p with
    | projLoans σ τ R =>
      dsimp only [absProjMutInputs, projLoansTyped, List.filterMap_cons]
      cases hgb : giveBackDataTy? R τ with
      | none => simp [projLoansTyped] at ih ⊢; exact ih hvs
      | some dty =>
        cases hvs with
        | nil => rfl
        | cons hv hvs' => simp [projLoansTyped, projSlotSep, ih hvs']
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih hvs

private theorem absProjMutOutputs_eq_projSlotSep {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (S_sym : SymCtx)
    (ps : List AbsProj) (hvs : List DataVal) :
    absProjMutOutputs (GF := GF) γt S_sym ps hvs =
      projSlotSep (fun x hv => projMutAtom γt S_sym x.2.2.1 x.2.2.2.1 x.2.2.2.2 hv)
        (projBorrowsTyped ps) hvs := by
  induction ps generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    cases p with
    | projBorrows σ τ R =>
      dsimp only [absProjMutOutputs, projBorrowsTyped, List.filterMap_cons]
      cases hgb : giveBackDataTy? R τ with
      | none => simp [projBorrowsTyped] at ih ⊢; exact ih hvs
      | some dty =>
        cases hvs with
        | nil => rfl
        | cons hv hvs' => simp [projBorrowsTyped, projSlotSep, ih hvs']
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih hvs

private theorem lookupSlotDataVal_loans_proj_perm_eq
    {l p₁ p₂ : List (SlotKey × DataTy)} {hvs : List DataVal}
    (hnd_l : l.Nodup)
    (hl_loan : ∀ x ∈ l, ∃ ℓ, x.1 = .loan ℓ)
    (hp₁_sp : ∀ x ∈ p₁, ∃ σ t, x.1 = .symProj σ t)
    (hlen : hvs.length = l.length + p₂.length) :
    (l ++ p₁).map (lookupSlotDataVal ((l ++ p₂).zip hvs)) =
      hvs.take l.length ++ p₁.map (lookupSlotDataVal (p₂.zip (hvs.drop l.length))) := by
  have hlen_l : l.length = (hvs.take l.length).length := by simp [hlen]
  have hzip_split : (l ++ p₂).zip hvs = l.zip (hvs.take l.length) ++ p₂.zip (hvs.drop l.length) := by
    have hz := List.zip_append (r₁ := p₂) (r₂ := hvs.drop l.length) hlen_l
    rwa [List.take_append_drop] at hz
  have hmap_l : l.map (lookupSlotDataVal (l.zip (hvs.take l.length) ++ p₂.zip (hvs.drop l.length))) =
      hvs.take l.length := by
    have hl_step : ∀ (xs : List (SlotKey × DataTy)) (vs : List DataVal) (tail : List ((SlotKey × DataTy) × DataVal)),
        xs.Nodup → vs.length = xs.length →
        xs.map (lookupSlotDataVal (xs.zip vs ++ tail)) = vs := by
      intro xs vs tail hnd hvl
      induction xs generalizing vs with
      | nil => cases vs with | nil => rfl | cons _ _ => cases hvl
      | cons x xs ih =>
        cases vs with | nil => cases hvl | cons v vs' =>
        rw [List.nodup_cons] at hnd
        have hhd : lookupSlotDataVal ((x :: xs).zip (v :: vs') ++ tail) x = v := by simp [lookupSlotDataVal]
        have htl : xs.map (lookupSlotDataVal ((x :: xs).zip (v :: vs') ++ tail)) =
            xs.map (lookupSlotDataVal (xs.zip vs' ++ tail)) :=
          List.map_congr_left fun y hy => by
            have hne : x ≠ y := fun he => hnd.1 (he ▸ hy)
            simp [lookupSlotDataVal, hne]
        rw [List.map_cons, hhd, htl, ih vs' hnd.2 (Nat.succ.inj hvl)]
    exact hl_step l (hvs.take l.length) _ hnd_l hlen_l.symm
  have hmap_p : p₁.map (lookupSlotDataVal (l.zip (hvs.take l.length) ++ p₂.zip (hvs.drop l.length))) =
      p₁.map (lookupSlotDataVal (p₂.zip (hvs.drop l.length))) := by
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨σ, t, hxsp⟩ := hp₁_sp x hx
    have hnone : (l.zip (hvs.take l.length)).findSome?
        (fun e => if e.1 = x then some e.2 else none) = none := by
      rw [List.findSome?_eq_none_iff]
      intro e he
      obtain ⟨ℓ, heℓ⟩ := hl_loan e.1 (List.of_mem_zip he).1
      have hne : e.1 ≠ x := fun h => by rw [h, hxsp] at heℓ; cases heℓ
      simp [hne]
    simp only [lookupSlotDataVal, List.findSome?_append]
    have hnone' : (l.zip (hvs.take l.length)).findSome?
        (fun e => if e.1 == x then some e.2 else none) = none := by
      simpa using hnone
    rw [hnone', Option.none_or]
  rw [List.map_append, hzip_split, hmap_l, hmap_p]

private theorem ownAbsEntry_absPermProjs {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} {A : RegionAbs} {projs' : List AbsProj}
    (hperm : A.projs.Perm projs')
    (huniqKp : AbsProj.hasUniqueKeyPresLoans A.projs = Bool.true)
    (hnd_in_A : A.inSlotData.Nodup)
    (hnd_out_A : A.outSlotData.Nodup)
    {v_back : BackClosure Eff} (hvb_look : ρ.getBack A.absId = some v_back) :
    let A' : RegionAbs := { A with projs := projs' }
    let v_back' : BackClosure Eff := fun inVals' =>
      let inTable' := A'.inSlotData.zip inVals'
      let argsForA := A.inSlotData.map (lookupSlotDataVal inTable') ++ inVals'.drop A'.inSlotData.length
      LeanDev.ITree.ITree.bind (v_back argsForA) fun outVals =>
        let outTable := A.outSlotData.zip outVals
        LeanDev.ITree.ITree.ret (A'.outSlotData.map (lookupSlotDataVal outTable) ++ outVals.drop A.outSlotData.length)
    let ρ' := ρ.setBack A.absId v_back'
    OwnAbsEntry (GF := GF) γt E L S S_sym ρ q_req f_out A ⊢
      OwnAbsEntry γt E L S S_sym ρ' q_req f_out A' := by
  intro A' v_back' ρ'
  have hnd_in_parts := List.nodup_append.mp hnd_in_A
  have hnd_out_parts := List.nodup_append.mp hnd_out_A
  have hnd_lm_slots : (A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup := hnd_in_parts.1
  have hnd_bm_slots : (A.borrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup := hnd_out_parts.1
  have hnd_pl_A : A.projLoansData.Nodup := hnd_in_parts.2.1
  have hnd_pb_A : A.projBorrowsData.Nodup := hnd_out_parts.2.1
  have hperm_pl : A.projLoansData.Perm A'.projLoansData := hperm.filterMap _
  have hperm_pb : A'.projBorrowsData.Perm A.projBorrowsData := hperm.symm.filterMap _
  have hnd_pl_A' : A'.projLoansData.Nodup := hperm_pl.nodup_iff.mp hnd_pl_A
  have hpl_sp : ∀ (B : RegionAbs) (x : SlotKey × DataTy), x ∈ B.projLoansData → ∃ σ t, x.1 = .symProj σ t := by
    intro B x hx
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hx
    cases p <;> simp [AbsProj.projLoansSlotData?] at hp
    obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  have hpb_sp : ∀ (B : RegionAbs) (x : SlotKey × DataTy), x ∈ B.projBorrowsData → ∃ σ t, x.1 = .symProj σ t := by
    intro B x hx
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hx
    cases p <;> simp [AbsProj.projBorrowsSlotData?] at hp
    obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  have hlm_loan : ∀ x ∈ A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)), ∃ ℓ, x.1 = .loan ℓ := by
    intro x hx; obtain ⟨⟨ℓ, _⟩, _, rfl⟩ := List.mem_map.mp hx; exact ⟨ℓ, rfl⟩
  have hbm_loan : ∀ x ∈ A.borrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)), ∃ ℓ, x.1 = .loan ℓ := by
    intro x hx; obtain ⟨⟨ℓ, _⟩, _, rfl⟩ := List.mem_map.mp hx; exact ⟨ℓ, rfl⟩
  have hmut_len : A'.numLoansMut = A.numLoansMut := rfl
  have hbor_len : A'.numBorrowsMut = A.numBorrowsMut := rfl
  have hmut_tys : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := rfl
  have hbor_tys : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
  have hkp_eq : ∀ p ∈ regionAbsBorrowMutTys A,
      absProjKeyPresFor? p.1 A.projs = absProjKeyPresFor? p.1 projs' := fun p _ =>
    (absProjKeyPresFor?_perm_of_hasUniqueKeyPresLoans hperm huniqKp p.1).symm
  dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨#HagA, %v_back₀, %rawHeld, %projShrHeld, %projMutHeld, ⟨%hvb, %hq_req⟩, Hraw, Hpsh, Hpmh, %hf_out, Hboth⟩
  have hvb_eq : v_back₀ = v_back := Option.some.inj (hvb.symm.trans hvb_look)
  subst hvb_eq
  isplitl []; · iexact HagA
  iexists v_back', rawHeld, projShrHeld, projMutHeld
  isplitl []; · ipureintro; exact ⟨by simp [A', ρ'], hq_req⟩
  iframe Hraw Hpsh Hpmh
  isplitl []; · ipureintro; exact hf_out
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd_ls Hshr Hraw' Hpsh' Hpsi
    ihave Hpsi0 := absProjShrInputs_perm hperm.symm $$ Hpsi
    imod Hrel $$ %hp %ls_in %hnd_ls Hshr Hraw' Hpsh' Hpsi0 with ⟨%ls_out, %hls_out, Hshr_out, Hpso⟩
    imodintro; iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iexact Hshr_out
    · iapply (absProjShrOutputs_perm hperm) $$ Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %inHVs %Φ_panic %Ψ %ls_in ⟨%hlen, %hcov_in⟩ Hwp Hmut Hpmi Hpmh' Hshr Hraw' Hpsh' Hpsi
    have hmutI : A'.numLoansMutI = A.numLoansMutI := rfl
    have hl_eq : A'.loansMutData = A.loansMutData := rfl
    have hb_eq : A'.borrowsMutData = A.borrowsMutData := rfl
    have hmut_len' : A'.numLoansMut = (A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).length := by
      rw [List.length_map, RegionAbs.loansMutData_length]; rfl
    have hbor_len' : A.numBorrowsMut = (A.borrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).length := by
      rw [List.length_map, RegionAbs.borrowsMutData_length]
    have hlen_in : inHVs.length = (A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).length + A'.projLoansData.length := by
      simpa [RegionAbs.inSlotData, RegionAbs.loansMutData_length, RegionAbs.numInSlots,
        RegionAbs.inSlotData_length, hmutI, A'] using hlen
    have hargs_eq : A.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip inHVs)) =
        inHVs.take A'.numLoansMut ++ A.projLoansData.map (lookupSlotDataVal (A'.projLoansData.zip (inHVs.drop A'.numLoansMut))) := by
      rw [RegionAbs.inSlotData, RegionAbs.inSlotData, hl_eq,
        lookupSlotDataVal_loans_proj_perm_eq hnd_lm_slots hlm_loan (hpl_sp A) hlen_in, hmut_len']
    have hlen_take_in' : (inHVs.take A'.numLoansMut).length = A'.numLoansMut := by
      rw [List.length_take_of_le]; rw [hlen_in, hmut_len']; exact Nat.le_add_right _ _
    have hlen_take_in : (inHVs.take A'.numLoansMut).length = A.numLoansMut := hlen_take_in'.trans hmut_len
    have hlen_drop_in : (inHVs.drop A'.numLoansMut).length = A'.projLoansData.length := by
      rw [List.length_drop, hlen_in, hmut_len']; omega
    have hargs_len : (A.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip inHVs))).length = A.numInSlots := by
      rw [hargs_eq, List.length_append, hlen_take_in, List.length_map,
        RegionAbs.numInSlots_eq, RegionAbs.projLoansData]
    let Ψ_mid : List DataVal → IProp GF := fun outVals =>
      LeanDev.ITree.Iris.wpMWith (E := Eff) E Φ_panic
        (LeanDev.ITree.ITree.ret (E := LeanDev.ITree.BaseE ⊕ₑ Eff)
          (A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outVals)) ++
            outVals.drop A.outSlotData.length)) Ψ
    have hdrop_in_nil : inHVs.drop A'.inSlotData.length = [] :=
      List.drop_of_length_le (by simp only [RegionAbs.inSlotData, List.length_append, hl_eq, hlen_in, Nat.le_refl])
    irevert Hwp
    dsimp only [v_back', LeanDev.ITree.Iris.wpMWith]
    rw [hdrop_in_nil, List.append_nil, LeanDev.ITree.Iris.wpWith_bind_eq]
    iintro Hwp_old
    have h_tl : ∀ (a b : List DataVal) (n : Nat), a.length = n → (a ++ b).take n = a :=
      fun a b n h => h ▸ List.take_left
    have h_dl : ∀ (a b : List DataVal) (n : Nat), a.length = n → (a ++ b).drop n = b :=
      fun a b n h => h ▸ List.drop_left
    have htake_args : (A.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip inHVs))).take A.numLoansMut =
        inHVs.take A'.numLoansMut := by
      rw [hargs_eq, ← hmut_len]; exact h_tl _ _ _ hlen_take_in'
    have hdrop_args : (A.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip inHVs))).drop A.numLoansMut =
        A.projLoansData.map (lookupSlotDataVal (A'.projLoansData.zip (inHVs.drop A'.numLoansMut))) := by
      rw [hargs_eq, ← hmut_len]; exact h_dl _ _ _ hlen_take_in'
    ihave Hmut' : absMutLoanInputs γt L (regionAbsLoanMutTys A)
        ((A.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip inHVs))).take A.numLoansMut) $$ [Hmut]
    · rw [htake_args, hmut_tys, hmut_len]; iexact Hmut
    ihave Hpmi' : absProjMutInputs γt S_sym A.projs
        ((A.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip inHVs))).drop A.numLoansMut) $$ [Hpmi]
    · rw [hdrop_args, absProjMutInputs_eq_projSlotSep, absProjMutInputs_eq_projSlotSep]
      have hp_t : (projLoansTyped A.projs).Perm (projLoansTyped A'.projs) := hperm.filterMap _
      have hnd_t : ((projLoansTyped A'.projs).map projKeyOf).Nodup := by
        rw [projLoansTyped_keys]; exact hnd_pl_A'
      have hlen_t : (inHVs.drop A'.numLoansMut).length = (projLoansTyped A'.projs).length := by
        dsimp only [RegionAbs.projLoansData] at hlen_drop_in
        rw [hlen_drop_in, ← (projLoansTyped_keys A'.projs), List.length_map]
      have hperm_call := projSlotSep_perm (fun x hv => projMutAtom (GF := GF) γt S_sym x.2.2.1 x.2.2.2.1 x.2.2.2.2 hv)
        hp_t hnd_t hlen_t
      rw [projLoansTyped_keys, projLoansTyped_keys] at hperm_call
      dsimp only [RegionAbs.projLoansData]
      iapply hperm_call; iexact Hpmi
    ihave Hpsi' := absProjShrInputs_perm hperm.symm $$ Hpsi
    imod Hfun $$ %(A.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip inHVs))) %Φ_panic %Ψ_mid %ls_in
        %⟨hargs_len, hcov_in⟩ Hwp_old Hmut' Hpmi' Hpmh' Hshr Hraw' Hpsh' Hpsi' with
      ⟨%outVals, %ls_out, ⟨%hlen_out, %hcov_out⟩, HΨ_mid, Hout, Hpmo, Hshr_out, Hpso⟩
    have hlen_out' : outVals.length = (A.borrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).length + A.projBorrowsData.length := by
      simpa [RegionAbs.outSlotData, RegionAbs.borrowsMutData_length, RegionAbs.numOutSlots,
        RegionAbs.outSlotData_length] using hlen_out
    have hret_eq : A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outVals)) =
        outVals.take A.numBorrowsMut ++ A'.projBorrowsData.map (lookupSlotDataVal (A.projBorrowsData.zip (outVals.drop A.numBorrowsMut))) := by
      rw [RegionAbs.outSlotData, RegionAbs.outSlotData, hb_eq,
        lookupSlotDataVal_loans_proj_perm_eq hnd_bm_slots hbm_loan (hpb_sp A') hlen_out', hbor_len']
    have hlen_take_out : (outVals.take A.numBorrowsMut).length = A'.numBorrowsMut := by
      rw [hbor_len, List.length_take_of_le]
      rw [hlen_out', hbor_len']; exact Nat.le_add_right _ _
    have hlen_drop_out : (outVals.drop A.numBorrowsMut).length = A.projBorrowsData.length := by
      rw [List.length_drop, hlen_out', hbor_len']; omega
    have hret_len' : (A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outVals))).length = A'.numOutSlots := by
      rw [hret_eq, List.length_append, hlen_take_out, List.length_map,
        RegionAbs.numOutSlots_eq, RegionAbs.projBorrowsData]
    have hdrop_out_nil : outVals.drop A.outSlotData.length = [] :=
      List.drop_of_length_le (by simp only [RegionAbs.outSlotData, List.length_append, hlen_out', Nat.le_refl])
    irevert HΨ_mid; dsimp only [Ψ_mid, LeanDev.ITree.Iris.wpMWith]
    rw [hdrop_out_nil, List.append_nil, LeanDev.ITree.Iris.wpWith_ret]
    iintro HΨ_mid; imod HΨ_mid with HΨ
    imodintro; iexists (A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outVals))), ls_out
    isplitl []; · ipureintro; exact ⟨hret_len', hcov_out⟩
    iframe HΨ Hshr_out
    have htake_ret : (A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outVals))).take A'.numBorrowsMut =
        outVals.take A.numBorrowsMut := by
      rw [hret_eq, ← hlen_take_out]; exact List.take_left
    have hdrop_ret : (A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outVals))).drop A'.numBorrowsMut =
        A'.projBorrowsData.map (lookupSlotDataVal (A.projBorrowsData.zip (outVals.drop A.numBorrowsMut))) := by
      rw [hret_eq, ← hlen_take_out]; exact List.drop_left
    isplitl [Hout]
    · rw [htake_ret, hbor_tys]
      rw [absMutBorrowOutputsWithKP_congr_projs hkp_eq]
      iexact Hout
    isplitl [Hpmo]
    · rw [hdrop_ret, absProjMutOutputs_eq_projSlotSep, absProjMutOutputs_eq_projSlotSep]
      have hp_b : (projBorrowsTyped A'.projs).Perm (projBorrowsTyped A.projs) := hperm.symm.filterMap _
      have hnd_b : ((projBorrowsTyped A.projs).map projKeyOf).Nodup := by
        rw [projBorrowsTyped_keys]; exact hnd_pb_A
      have hlen_b : (outVals.drop A.numBorrowsMut).length = (projBorrowsTyped A.projs).length := by
        dsimp only [RegionAbs.projBorrowsData] at hlen_drop_out
        rw [hlen_drop_out, ← (projBorrowsTyped_keys A.projs), List.length_map]
      have hperm_ret := projSlotSep_perm (fun x hv => projMutAtom (GF := GF) γt S_sym x.2.2.1 x.2.2.2.1 x.2.2.2.2 hv)
        hp_b hnd_b hlen_b
      rw [projBorrowsTyped_keys, projBorrowsTyped_keys] at hperm_ret
      dsimp only [RegionAbs.projBorrowsData]
      iapply hperm_ret; iexact Hpmo
    · iapply (absProjShrOutputs_perm hperm) $$ Hpso

private theorem stateRel_absPermProjs_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {projs' : List AbsProj}
    {k_r : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hperm : A.projs.Perm projs') (huniqKp : AbsProj.hasUniqueKeyPresLoans A.projs = Bool.true)
    (hpendNodup : A.pendingProjLoansData.Nodup ∧ A.pendingProjBorrowsData.Nodup)
    (huniq : Ω_l.UniqueAbsAt A.absId) {S_sym_ext : SymCtx} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (synthesizeAbsPermProjsITree A projs' k_r ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω_l.updateAbsProjs A.absId projs') ρ'⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.updateAbsProjs A.absId projs') ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ := by
  let A' : RegionAbs := { A with projs := projs' }
  have hmemA := List.mem_of_find?_eq_some hA
  have hnd_in_A : A.inSlotData.Nodup := hwf.projWF.inSlotNodup A hmemA
  have hnd_out_A : A.outSlotData.Nodup := hwf.projWF.outSlotNodup A hmemA
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩ Hwp
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, Henv, Habs, Hpool, Hsb⟩
  icases (OwnAbsList.focus_abs hnd hmemA).1 $$ Habs with ⟨HA, Hrest⟩
  have hvb_ex : OwnAbsEntry (GF := GF) γt E L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A ⊢
      OwnAbsEntry γt E L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A ∗
      ⌜∃ v_back, ρ.getBack A.absId = some v_back⌝ := by
    refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
    dsimp only [OwnAbsEntry]; iintro ⟨_, %vb, %rh, %psh, %pmh, ⟨%hvb, _⟩, _⟩; ipureintro; exact ⟨vb, hvb⟩
  icases hvb_ex $$ HA with ⟨HA, %⟨v_back, hvb_look⟩⟩
  let v_back' : BackClosure Eff := fun inVals' =>
    let inTable' := A'.inSlotData.zip inVals'
    let argsForA := A.inSlotData.map (lookupSlotDataVal inTable') ++ inVals'.drop A'.inSlotData.length
    LeanDev.ITree.ITree.bind (v_back argsForA) fun outVals =>
      let outTable := A.outSlotData.zip outVals
      LeanDev.ITree.ITree.ret (A'.outSlotData.map (lookupSlotDataVal outTable) ++ outVals.drop A.outSlotData.length)
  let ρ' := ρ.setBack A.absId v_back'
  have hρ_sym : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun _ => rfl
  have hwf' := reorgWF_preserves_absPermProjs hwf hA hperm huniqKp hpendNodup huniq hρ_sym
  have hall_A : ∀ B₀ ∈ Ω_l.abs, B₀.absId = A.absId → B₀ = A := fun B₀ hB₀ hBid =>
    list_mem_abs_eq_of_nodup hnd hmemA hB₀ hBid
  have hnd' : ((Ω_l.updateAbsProjs A.absId projs').abs.map RegionAbs.absId).Nodup := by
    have hmap : (Ω_l.updateAbsProjs A.absId projs').abs.map RegionAbs.absId = Ω_l.abs.map RegionAbs.absId := by
      dsimp only [State.updateAbsProjs]; rw [List.map_map]
      exact List.map_congr_left fun B _ => by by_cases h : B.absId = A.absId <;> simp [h]
    exact hmap ▸ hnd
  have hsb_eq : stateValSymBs (Ω_l.updateAbsProjs A.absId projs') = stateValSymBs Ω_l :=
    stateValSymBs_updateAbsProjs Ω_l A.absId projs'
  have hfold_out : foldAbsFrac (Ω_l.updateAbsProjs A.absId projs').abs fracsOut = foldAbsFrac Ω_l.abs fracsOut := by
    dsimp only [foldAbsFrac, State.updateAbsProjs]; rw [List.foldr_map]
    congr 1; funext B; split <;> simp
  have hfind_st : ∀ ℓ, (Ω_l.updateAbsProjs A.absId projs').findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ := by
    intro ℓ; dsimp only [State.findSharedLoanVal?, State.updateAbsProjs]
    congr 1; simp only [List.findSome?_map]; funext _
    exact congrArg (fun fn => List.findSome? fn Ω_l.abs)
      (funext fun B => by dsimp only [Function.comp_def]; by_cases h : B.absId = A.absId <;> simp [h])
  have hclshr_eq : ∀ ℓ, (Ω_l.updateAbsProjs A.absId projs').containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := by
    intro ℓ; simp only [State.containsLoanShr, State.updateAbsProjs, RegionAbs.containsLoanShr]
    constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact .inr ⟨B₀, hB₀, by split at hc <;> exact hc⟩
    · exact .inl h
    · exact .inr ⟨_, List.mem_map_of_mem hB, by split <;> exact hc⟩
  have hcbor_eq : ∀ ℓ, (Ω_l.updateAbsProjs A.absId projs').containsBorrowShrRes ℓ ↔
      Ω_l.containsBorrowShrRes ℓ := by
    intro ℓ; simp only [State.containsBorrowShrRes, State.updateAbsProjs, RegionAbs.containsBorrowShrRes]
    constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact .inr ⟨B₀, hB₀, by split at hc <;> exact hc⟩
    · exact .inl h
    · exact .inr ⟨_, List.mem_map_of_mem hB, by split <;> exact hc⟩
  have hpin' : ExtSymCtxPin S_sym_ext S_sym (Ω_l.updateAbsProjs A.absId projs') := by
    intro σ sr hs
    obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hSs⟩ := hpin σ sr hs
    refine ⟨?_, ?_, ?_, hSs⟩
    · by_cases hBid : B.absId = A.absId
      · have hBA := hall_A B hB hBid; subst hBA
        exact ⟨A', List.mem_map.mpr ⟨B, hmemA, by simp [A']⟩, τ, R, hperm.subset hp⟩
      · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, τ, R, hp⟩
    · intro C hC p hpc hpl
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      by_cases hCid : C₀.absId = A.absId
      · have hCA := hall_A C₀ hC₀ hCid; subst hCA
        simp only [beq_self_eq_true, ↓reduceIte] at hpc
        exact hnopl C₀ hC₀ p (hperm.symm.subset hpc) hpl
      · simp only [beq_false_of_ne hCid, Bool.false_eq_true, ↓reduceIte] at hpc
        exact hnopl C₀ hC₀ p hpc hpl
    · intro hc; apply hnv
      rcases hc with hE | ⟨B, hB, hcs⟩
      · exact .inl hE
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        exact .inr ⟨B₀, hB₀, by split at hcs <;> exact hcs⟩
  irevert Hwp
  have hpend_in_A : A.pendingProjLoansData = [] := List.filterMap_eq_nil_iff.mpr fun p hp => by
    have hnp := hwf.noPendingProjs A hmemA p hp
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
      AbsProj.pendingProjLoansSlotData?] at hnp ⊢
  have hpend_out_A : A.pendingProjBorrowsData = [] := List.filterMap_eq_nil_iff.mpr fun p hp => by
    have hnp := hwf.noPendingProjs A hmemA p hp
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
      AbsProj.pendingProjBorrowsSlotData?] at hnp ⊢
  have hpend_in_A' : ({ A with projs := projs' } : RegionAbs).pendingProjLoansData = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by
      have hnp := hwf.noPendingProjs A hmemA p (hperm.mem_iff.mpr hp)
      cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
        AbsProj.pendingProjLoansSlotData?] at hnp ⊢
  have hpend_out_A' : ({ A with projs := projs' } : RegionAbs).pendingProjBorrowsData = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by
      have hnp := hwf.noPendingProjs A hmemA p (hperm.mem_iff.mpr hp)
      cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
        AbsProj.pendingProjBorrowsSlotData?] at hnp ⊢
  have hsyn_eq : synthesizeAbsPermProjsITree A projs' k_r ρ = k_r ρ' := by
    simp only [synthesizeAbsPermProjsITree, hvb_look, hpend_in_A, hpend_out_A, hpend_in_A', hpend_out_A',
      List.append_nil]; rfl
  rw [hsyn_eq]
  iintro Hwp
  imodintro; iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  isplitr [Hwp]
  · iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin'
    isplitl []
    · ipureintro
      have henv_eq : (Ω_l.updateAbsProjs A.absId projs').env = Ω_l.env := rfl
      simp only [hfold_out, henv_eq, hsb_eq]
      refine ⟨hnd', hsb_nd, hsb_some, ?_, hls, hcov, fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
          hshr_e, ?_, ?_, hS, ?_,
          (hagree.congr_env (fun σ _ => (hρ_sym σ).symm)).congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ),
          ?_, hS_ext⟩
      · intro B hB p hp
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBid : B₀.absId = A.absId
        · have hBA := hall_A B₀ hB₀ hBid; subst hBA
          simp only [beq_self_eq_true, ↓reduceIte] at hp
          exact hproj_some B₀ hB₀ p (hperm.symm.subset hp)
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hp
          exact hproj_some B₀ hB₀ p hp
      · intro ℓ B hB hc
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBid : B₀.absId = A.absId
        · have hBA := hall_A B₀ hB₀ hBid; subst hBA
          simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢; exact hshr_a ℓ B₀ hB₀ hc
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hshr_a ℓ B₀ hB₀ hc
      · intro ℓ q hq; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
        exact ⟨(hcbor_eq ℓ).mpr hbor, fun hc => hnoc ((hclshr_eq ℓ).mp hc), hft⟩
      · intro ℓ v_shr hf'
        obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval ℓ v_shr ((hfind_st ℓ).symm.trans hf')
        exact ⟨u_pl, hv_s, hSℓ, hns_u, hm.congr_env fun σ _ => (hρ_sym σ).symm⟩
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
        refine ⟨?_, fun hc => hnshr ((hclshr_eq ℓ).mp hc), ?_, heqL⟩
        · rcases hcl with hE | ⟨B₀, hB₀, hc⟩
          · exact .inl hE
          · by_cases hBid : B₀.absId = A.absId
            · have hBA := hall_A B₀ hB₀ hBid; subst hBA
              refine .inr ⟨A', List.mem_map.mpr ⟨B₀, hB₀, by simp [A']⟩, ?_⟩
              simp only [RegionAbs.containsLoan, Bool.or_eq_true] at hc ⊢
              rcases hc with hc | hkp
              · exact .inl hc
              · right; simp only [RegionAbs.containsKeyPresLoan, List.any_eq_true] at hkp ⊢
                obtain ⟨p, hp, hpkp⟩ := hkp
                exact ⟨p, hperm.subset hp, hpkp⟩
            · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
        · rintro (hE | ⟨B, hB, hc⟩)
          · exact hnmut (.inl hE)
          · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
            exact hnmut (.inr ⟨B₀, hB₀, by split at hc <;> exact hc⟩)
    · isplitl [Henv]
      · dsimp only [State.updateAbsProjs]
        iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} _ => ?_) $$ Henv
        exact OwnIdEntry.congr_env (fun _ => rfl) fun σ _ => (hρ_sym σ).symm
      · isplitl [HA Hrest]
        · dsimp only [State.updateAbsProjs]
          iapply (OwnAbsList.updateAbsProjs (projs' := projs') hnd hmemA).mpr
          isplitl [HA]
          · iapply (ownAbsEntry_absPermProjs hperm huniqKp hnd_in_A hnd_out_A hvb_look); iexact HA
          · iapply (OwnAbsList.congr_env fun B hB => ?_) $$ Hrest
            simp only [List.mem_filter, bne_iff_ne] at hB
            simp [ρ', SemEnv.getBack, SemEnv.setBack, hB.2]
        · isplitl [Hpool]; · iexact Hpool
          · rw [hsb_eq]; iexact Hsb
  · iexact Hwp

end Stage1aFixes

/-- Complete, hook-free soundness of `StateRelITree` on `OwnStateFrameAt`. -/
theorem stateRelITree_sound {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId}
    {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Ω_l Ω_r : State} {k_r k_l : ContITree Eff R} {ρ : SemEnv Eff}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    {hrel : StateRelITree Ω_l Ω_r k_r k_l} (hnonNested : hrel.IsNonNested)
    (hwf : ReorgWF Ω_l ρ)
    {S_sym_ext : SymCtx} :
    ⊢ OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (k_l ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ', ⌜ReorgWF Ω_r ρ'⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ) := by
  induction hnonNested generalizing ρ with
  | refl _ _ =>
    unfold LLBC.Iris.LUpd
    iintro Hfr Hwp Hth; imodintro; isplitl [Hth]; · iexact Hth
    iexists ρ; isplitl []; · ipureintro; exact hwf
    · iframe Hfr Hwp
  | trans _ _ ih₀₁ ih₁₂ =>
    unfold LLBC.Iris.LUpd
    iintro Hfr Hwp Hth
    have ih1 := ih₀₁ hwf
    unfold LLBC.Iris.LUpd at ih1
    imod ih1 $$ Hfr Hwp Hth with ⟨Hth, %ρ₁, %hwf₁, Hfr₁, Hwp₁⟩
    have ih2 := ih₁₂ hwf₁
    unfold LLBC.Iris.LUpd at ih2
    iapply ih2 $$ Hfr₁ Hwp₁ Hth
  | toSymbolic hlook hplain hfresh hupd he hsize hty huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (stateRel_toSymbolic_sound hwf hlook hplain hfresh hupd he hsize hty huniq) $$ Hfr Hwp
  | moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty =>
    exact stateRel_moveValue_sound hwf hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty
  | toAbs hlook htoAbs hnodup hfresh hnonNested =>
    exact stateRel_toAbs_sound hsub hwf hlook htoAbs hnodup hfresh hnonNested
  | mergeAbs hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncanc
      hnoUncancProj hdisjProjBorrows hdisjKeyPres huniqProjCancel _ _ _ _ _ _ _ hchild₀ hchild₁ =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (stateRel_mergeAbs_sound hwf hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncanc
      hnoUncancProj hdisjProjBorrows hdisjKeyPres huniqProjCancel hchild₀ hchild₁) $$ Hfr Hwp
  | clearAbs hA hempty _ _ huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_fupd_to_wp (stateRel_clearAbs_sound hwf hA hempty huniq)) $$ Hfr Hwp
  | @freshMutLoan Ω_l _ h v ℓ τ u k_r f_v hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr =>
    iintro Hfr Hwp
    cases h <;> iapply (stateRel_freshMutLoan_sound hwf hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr
      hnotInAbs hty hhasAddr) $$ Hfr Hwp
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hnotInShr hnotInAbs
      hhasAddr =>
    refine frame_LUpd_to_wp ?_
    iintro Hfr
    iapply (stateRel_freshSharedLoan_sound hwf hlook hfreshLoan hupd hnotLoanShr huniq
      hnotStepShr hcan hnotInAbs hnotInShr hhasAddr)
    iexact Hfr
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInShr
      hnotInAbs =>
    exact stateRel_reborrowMutBorrow_sound hwf hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInAbs
      hnotInShr
  | freshSharedBorrow hlook hfreshAnon he hty =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (stateRel_freshSharedBorrow_sound hwf hlook hfreshAnon he hty) $$ Hfr Hwp
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact stateRel_reborrowSharedLoan_general hwf hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he
      hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan _ hlook hnoBor hupd hfreshLoan huniq =>
    refine frame_LUpd_to_wp ?_
    iintro Hfr; iapply (reorg_endSharedLoan_sound hsub hwf hlook hnoBor hupd (fun _ => hfreshLoan) huniq); iexact Hfr
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_ent_to_wp (stateRel_absEndDupSharedBorrow_sound hwf hA hvals hloan huniq)) $$ Hfr Hwp
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq hfreshSplits hneSplits
      hnodupSplits hrewSplits =>
    exact stateRel_reborrowSharedBorrow_general hwf hloan hpart hfreshLoan hfreshAbs hupd hrew he
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_ent_to_wp (stateRel_absClearValue_sound hwf hA hplain hvals huniq)) $$ Hfr Hwp
  | absClearSymB hA hvals huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_ent_to_wp (stateRel_absClearSymB_sound hwf hA hvals huniq)) $$ Hfr Hwp
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_ent_to_wp (stateRel_absDeconstructPair_sound hwf hA hvals hplain₀ hplain₁ huniq)) $$ Hfr Hwp
  | absDeconstructSum hA hw hvals hplain huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_ent_to_wp (stateRel_absDeconstructSum_sound hwf hA hw hvals hplain huniq)) $$ Hfr Hwp
  | anonValue hfreshAnon hclear he =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (stateRel_anonValue_sound hwf hfreshAnon hclear he) $$ Hfr Hwp
  | absPerm hA hperm huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (stateRel_absPerm_sound hwf hA hperm huniq) $$ Hfr Hwp
  | absPermProjs hA hperm huniqKp hpendNodup huniq =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (stateRel_absPermProjs_sound hwf hA hperm huniqKp hpendNodup huniq) $$ Hfr Hwp
  | substLoan hfresh hvalid =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_ent_to_wp (stateRel_substLoan_sound hwf hfresh hvalid)) $$ Hfr Hwp
  | botCongr hlook hupd hty huniq hnotInBor =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_fupd_to_wp (stateRel_botCongr_sound hwf hlook hupd hty huniq hnotInBor)) $$ Hfr Hwp
  | borrowCongr hv hlook hupd hty huniq hnotInBor =>
    iintro Hfr Hwp; iapply LLBC.Iris.fupd_LUpd
    iapply (frame_fupd_to_wp (stateRel_borrowCongr_sound hwf hv hlook hupd hty huniq hnotInBor)) $$ Hfr Hwp
  | toSymbolicWithBorrows hlook hmove hmutPlain hflat hhb
      hnotInBor hnotInAbs hfreshSym hfreshAbs hupd htoAbs he hsize hty huniq hnoRefInRef hnoSymB haddr hnr =>
    iintro Hfr Hwp; iapply LLBC.Iris.LUpd_intro
    iapply (stateRel_toSymbolicWithBorrows_sound hwf hlook hmove hmutPlain hflat hhb hnotInBor hnotInAbs
      hfreshSym hfreshAbs hupd htoAbs he hsize hty huniq hnoRefInRef hnoSymB haddr hnr) $$ Hfr Hwp
  | substSymB hbound hfresh hvals =>
    iintro Hfr Hwp; iapply LLBC.Iris.LUpd_intro
    iapply (stateRel_substSymB_sound hwf hbound hfresh hvals) $$ Hfr Hwp
  | congr _ heq ih =>
    rw [heq ρ]
    exact ih hwf

end LeanDev.LLBCSharp.IrisWP
