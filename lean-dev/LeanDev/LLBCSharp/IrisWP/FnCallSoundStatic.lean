import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallExec
import LeanDev.LLBCSharp.StateWF.StaticWF

/-!
# Caller Pre/Post-Call Soundness Helpers for `'static` Lifetimes (`FnCallSoundStatic`)

Companion module for Stage 1b and Stage 2b DAG caller pre-call extraction and post-call
reassembly with first-class `'static` lifetimes:
1. Pure `'static` region, `FunDecl.hasNonStaticMutSignature`, and `mkStaticOutAbs` helpers.
2. Pre-call `OwnIntermNested` pool focusing with affine `'static` shared-fraction dropping
   (`ownIntermNested_focus_pool_static`) and `inShrs` / `allShrs` splitting (`shrFoldNested_split_static`).
3. `bindStaticCallBacks`, `bindCallBacksFor`, `bindCallBacksDagFor`, and `bindDefaultCallBacks`
   `SemEnv` lookup and static `isSome` preservation lemmas.
4. Post-call `clearStaticIdCtx`, `foldAbsFrac`, `findSharedLoanVal?`, and `OwnAbsListNested`
   assembly over `As_fin ++ mkStaticOutAbs staticId (A_out staticRegion).1`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure `'static` Region, Signature, & `mkStaticOutAbs` Helpers -/

theorem isStatic_false_of_regions_singleton_ne_call {A : RegionAbs} {r : RegionVar}
    (hreg : A.regions = [r]) (hne : r ≠ staticRegion) :
    A.isStatic = Bool.false := by
  cases hs : A.isStatic with
  | false => rfl
  | true =>
    have heq := ((RegionAbs.isStatic_iff A).mp hs).symm.trans hreg
    exact False.elim (hne (List.cons.inj heq).1.symm)

theorem ne_staticRegion_of_mem_of_not_contains {regions : List RegionVar}
    (hnoStatic : regions.contains staticRegion = Bool.false) {r : RegionVar} (hr : r ∈ regions) :
    r ≠ staticRegion := by
  intro heq
  subst heq
  rw [List.contains_iff_mem.mpr hr] at hnoStatic
  cases hnoStatic

theorem nodup_append_staticRegion {regions : List RegionVar}
    (hnd : regions.Nodup) (hnoStatic : regions.contains staticRegion = Bool.false) :
    (regions ++ [staticRegion]).Nodup := by
  refine List.nodup_append.mpr ⟨hnd, List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil,
    fun r hr s hs heq => ?_⟩
  rw [List.mem_singleton.mp hs] at heq
  exact ne_staticRegion_of_mem_of_not_contains hnoStatic hr heq

theorem mem_append_staticRegion_of_nonStaticRegions {τ : Ty} {regions : List RegionVar}
    (hregs : ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ regions) :
    ∀ ρ ∈ τ.allRegions, ρ ∈ regions ++ [staticRegion] := by
  intro ρ hρ
  by_cases hs : ρ = staticRegion
  · subst hs
    exact List.mem_append_right _ List.mem_cons_self
  · exact List.mem_append_left _ (hregs ρ ((Ty.mem_nonStaticRegions_iff ρ τ).mpr ⟨hρ, hs⟩))

theorem nonStaticRegions_containsRegion_false_of_not_mem {τ : Ty} {regions : List RegionVar}
    (hcov : ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ regions) {r : RegionVar}
    (hnr : r ∉ regions) (hne : r ≠ staticRegion) :
    τ.containsRegion r = Bool.false := by
  cases hc : τ.containsRegion r with
  | false => rfl
  | true =>
    have hall : r ∈ τ.allRegions := (Ty.mem_allRegions_iff_containsRegion r τ).mpr hc
    exact False.elim (hnr (hcov r ((Ty.mem_nonStaticRegions_iff r τ).mpr ⟨hall, hne⟩)))

private theorem collectNestedOuterRegions_nil_of_hasNonStaticMutBorrows_false (r : RegionVar) :
    ∀ (τ : Ty), τ.staticShapeOk = Bool.true → τ.hasNonStaticMutBorrows = Bool.false →
      τ.collectNestedOuterRegions r = [] ∧ τ.collectNestedOuterRegionsDag r = [] := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _ _; exact ⟨rfl, rfl⟩
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro hsh hnm
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnm
    obtain ⟨h0a, h0b⟩ := ih₀ hsh.1 hnm.1
    obtain ⟨h1a, h1b⟩ := ih₁ hsh.2 hnm.2
    exact ⟨by simp [Ty.collectNestedOuterRegions, h0a, h1a],
      by simp [Ty.collectNestedOuterRegionsDag, h0b, h1b]⟩
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro hsh hnm
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnm
    obtain ⟨h0a, h0b⟩ := ih₀ hsh.1.2 hnm.1
    obtain ⟨h1a, h1b⟩ := ih₁ hsh.2 hnm.2
    exact ⟨by simp [Ty.collectNestedOuterRegions, h0a, h1a],
      by simp [Ty.collectNestedOuterRegionsDag, h0b, h1b]⟩
  | unsafeCell τ₀ ih =>
    intro hsh hnm
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hsh
    exact ih hsh.2 hnm
  | ref ρ' τ₀ ih =>
    intro hsh hnm
    dsimp only [Ty.staticShapeOk] at hsh
    split at hsh
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsh
      have hnb := hsh.1
      have hnil : ∀ (t : Ty), t.hasBorrows = Bool.false →
          t.collectNestedOuterRegions r = [] ∧ t.collectNestedOuterRegionsDag r = [] := by
        intro t ht
        induction t with
        | bool | int | unit | rawPtr _ | adt _ => exact ⟨rfl, rfl⟩
        | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at ht
        | unsafeCell _ iht => exact iht ht
        | pair _ _ iht₀ iht₁ | sum _ _ iht₀ iht₁ =>
          simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
          exact ⟨by simp [Ty.collectNestedOuterRegions, (iht₀ ht.1).1, (iht₁ ht.2).1],
            by simp [Ty.collectNestedOuterRegionsDag, (iht₀ ht.1).2, (iht₁ ht.2).2]⟩
      exact hnil τ₀ hnb
    · simp only [Bool.and_eq_true] at hsh
      exact ih hsh.2 hnm
  | refMut ρ' τ₀ _ =>
    intro hsh hnm
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnm
    have heq : (ρ' == staticRegion) = Bool.true := by
      cases hne : (ρ' != staticRegion)
      · simpa [bne] using hne
      · rw [hne] at hnm; cases hnm.1
    dsimp only [Ty.staticShapeOk] at hsh
    simp only [heq, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hsh
    have hnb := hsh.1
    have hnil : ∀ (t : Ty), t.hasBorrows = Bool.false →
        t.collectNestedOuterRegions r = [] ∧ t.collectNestedOuterRegionsDag r = [] := by
      intro t ht
      induction t with
      | bool | int | unit | rawPtr _ | adt _ => exact ⟨rfl, rfl⟩
      | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at ht
      | unsafeCell _ iht => exact iht ht
      | pair _ _ iht₀ iht₁ | sum _ _ iht₀ iht₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        exact ⟨by simp [Ty.collectNestedOuterRegions, (iht₀ ht.1).1, (iht₁ ht.2).1],
          by simp [Ty.collectNestedOuterRegionsDag, (iht₀ ht.1).2, (iht₁ ht.2).2]⟩
    obtain ⟨h0, h1⟩ := hnil τ₀ hnb
    exact ⟨by simp [Ty.collectNestedOuterRegions, hnb, h0],
      by simp [Ty.collectNestedOuterRegionsDag, hnb, h1]⟩

theorem hasNonStaticMutSignature_true_of_nestedInner_ne_nil_call
    {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty} {fd : FunDecl}
    (hp : fd.params.map Prod.snd = paramTys) (hr : fd.retTy = retTy)
    (hpShape : paramTys.all Ty.staticShapeOk = Bool.true)
    (hrShape : retTy.staticShapeOk = Bool.true)
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ []) :
    fd.hasNonStaticMutSignature = Bool.true := by
  cases hms : fd.hasNonStaticMutSignature with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨_, hno_p, hno_r⟩ := (FunDecl.hasNonStaticMutSignature_eq_false_iff fd).mp hms
    obtain ⟨ρ, hρ_mem⟩ := List.exists_mem_of_ne_nil _ hne
    simp only [nestedInnerRegionsOf, List.mem_filter] at hρ_mem
    have hni : (outerRegionsOfInner (paramTys.map fun τ => ("", τ)) retTy ρ).isEmpty = Bool.false := by
      simpa [isNestedInnerRegion] using hρ_mem.2
    have houter : ∃ ρ_out, ρ_out ∈ outerRegionsOfInner (paramTys.map fun τ => ("", τ)) retTy ρ := by
      cases hlst : outerRegionsOfInner (paramTys.map fun τ => ("", τ)) retTy ρ with
      | nil => rw [hlst] at hni; simp at hni
      | cons ρ_out _ => exact ⟨ρ_out, by simp⟩
    obtain ⟨ρ_out, houter⟩ := houter
    simp only [outerRegionsOfInner, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at houter
    rcases houter with ⟨⟨_, τ⟩, hτ, hcol_mem⟩ | hret_mem
    · obtain ⟨τ', hτ', hpair⟩ := List.mem_map.mp hτ
      have hτ_eq : τ = τ' := (Prod.mk.inj hpair).2.symm
      subst hτ_eq
      have hsh_τ : τ.staticShapeOk = Bool.true := List.all_eq_true.mp hpShape τ hτ'
      rw [← hp] at hτ'
      obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hτ'
      have hp_false : p.2.hasNonStaticMutBorrows = Bool.false := by
        simp only [List.any_eq_false] at hno_p
        exact Bool.eq_false_iff.mpr (hno_p p hp_mem)
      rw [(collectNestedOuterRegions_nil_of_hasNonStaticMutBorrows_false ρ p.2 hsh_τ hp_false).1] at hcol_mem
      cases hcol_mem
    · rw [← hr] at hrShape hret_mem
      rw [(collectNestedOuterRegions_nil_of_hasNonStaticMutBorrows_false ρ fd.retTy hrShape hno_r).1] at hret_mem
      cases hret_mem

theorem hasNonStaticMutSignature_true_of_nestedInnerDag_ne_nil
    {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty} {fd : FunDecl}
    (hp : fd.params.map Prod.snd = paramTys) (hr : fd.retTy = retTy)
    (hpShape : paramTys.all Ty.staticShapeOk = Bool.true)
    (hrShape : retTy.staticShapeOk = Bool.true)
    (hne : nestedInnerRegionsDagOf regions paramTys retTy ≠ []) :
    fd.hasNonStaticMutSignature = Bool.true := by
  cases hms : fd.hasNonStaticMutSignature with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨_, hno_p, hno_r⟩ := (FunDecl.hasNonStaticMutSignature_eq_false_iff fd).mp hms
    obtain ⟨ρ, hρ_mem⟩ := List.exists_mem_of_ne_nil _ hne
    simp only [nestedInnerRegionsDagOf, List.mem_filter] at hρ_mem
    have hni : (outerRegionsOfInnerDag (paramTys.map fun τ => ("", τ)) retTy ρ).isEmpty = Bool.false := by
      simpa [isNestedInnerRegionDag] using hρ_mem.2
    have houter : ∃ ρ_out, ρ_out ∈ outerRegionsOfInnerDag (paramTys.map fun τ => ("", τ)) retTy ρ := by
      cases hlst : outerRegionsOfInnerDag (paramTys.map fun τ => ("", τ)) retTy ρ with
      | nil => rw [hlst] at hni; simp at hni
      | cons ρ_out _ => exact ⟨ρ_out, by simp⟩
    obtain ⟨ρ_out, houter⟩ := houter
    simp only [outerRegionsOfInnerDag, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at houter
    rcases houter with ⟨⟨_, τ⟩, hτ, hcol_mem⟩ | hret_mem
    · obtain ⟨τ', hτ', hpair⟩ := List.mem_map.mp hτ
      have hτ_eq : τ = τ' := (Prod.mk.inj hpair).2.symm
      subst hτ_eq
      have hsh_τ : τ.staticShapeOk = Bool.true := List.all_eq_true.mp hpShape τ hτ'
      rw [← hp] at hτ'
      obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hτ'
      have hp_false : p.2.hasNonStaticMutBorrows = Bool.false := by
        simp only [List.any_eq_false] at hno_p
        exact Bool.eq_false_iff.mpr (hno_p p hp_mem)
      rw [(collectNestedOuterRegions_nil_of_hasNonStaticMutBorrows_false ρ p.2 hsh_τ hp_false).2] at hcol_mem
      cases hcol_mem
    · rw [← hr] at hrShape hret_mem
      rw [(collectNestedOuterRegions_nil_of_hasNonStaticMutBorrows_false ρ fd.retTy hrShape hno_r).2] at hret_mem
      cases hret_mem

theorem buildNestedAbsList_filter_not_isStatic
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hnoStatic : regions.contains staticRegion = Bool.false) :
    (buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs
      mainVals mainProjs pipeChildTys outerEdgeTys noPureShr).filter (!·.isStatic) =
    buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs
      mainVals mainProjs pipeChildTys outerEdgeTys noPureShr := by
  rw [List.filter_eq_self]
  intro A hA
  simp only [buildNestedAbsList, List.mem_flatMap] at hA
  obtain ⟨ρ, hρ, hmem⟩ := hA
  have hne := ne_staticRegion_of_mem_of_not_contains hnoStatic hρ
  split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  · rcases hmem with rfl | rfl <;>
      (rw [Bool.not_eq_true']; exact isStatic_false_of_regions_singleton_ne_call rfl hne)
  · subst hmem; rw [Bool.not_eq_true']; exact isStatic_false_of_regions_singleton_ne_call rfl hne

theorem buildDagAbsList_filter_not_isStatic
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hnoStatic : regions.contains staticRegion = Bool.false) :
    (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives pipeVals pipeProjs
      mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr).filter (!·.isStatic) =
    buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives pipeVals pipeProjs
      mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr := by
  rw [List.filter_eq_self]
  intro A hA
  dsimp only [buildDagAbsList] at hA
  obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
  have hne := ne_staticRegion_of_mem_of_not_contains hnoStatic hρ
  split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  · rcases hmem with rfl | rfl <;>
      (rw [Bool.not_eq_true']; exact isStatic_false_of_regions_singleton_ne_call rfl hne)
  · subst hmem; rw [Bool.not_eq_true']; exact isStatic_false_of_regions_singleton_ne_call rfl hne

theorem absSumCnt_mkStaticOutAbs_eq (cnt : Val → Nat) (staticId : AbsId) (vals : List Val) :
    absSumCnt cnt (mkStaticOutAbs staticId vals) = listSumCnt cnt vals := by
  cases vals with
  | nil => simp [mkStaticOutAbs, absSumCnt, listSumCnt]
  | cons v vs => simp [mkStaticOutAbs, absSumCnt, listSumCnt]

theorem flatMap_vals_symBs_mkStaticOutAbs (staticId : AbsId) (vals : List Val) :
    (mkStaticOutAbs staticId vals).flatMap (fun A => A.vals.flatMap valAllSymBs) =
      vals.flatMap valAllSymBs := by
  cases vals <;> simp [mkStaticOutAbs]

/-! ## Section 2: Pre-Call `OwnIntermNested` Pool Focusing & `'static` Fraction Dropping -/

section PreCallFocusStatic

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem OwnAbsListNested.peek_static_req_none {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)} :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      ⌜∀ A ∈ abs, A.isStatic = Bool.true → ∀ ℓ, fracsReq A.absId ℓ = none⌝ ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  have hent : ∀ {A : RegionAbs},
      OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
        (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId) ⊢
        ⌜A.isStatic = Bool.true → ∀ ℓ, fracsReq A.absId ℓ = none⌝ ∗
        OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
          (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId) := by
    intro A
    dsimp only [OwnAbsEntryNested]
    cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · iintro H; isplitl []; · ipureintro; intro hc; cases hc
      · iexact H
    · iintro ⟨Hag, %v_back, %hback, %hq, %hrest⟩
      isplitl []; · ipureintro; intro _; exact hq
      · iframe Hag; iexists v_back; ipureintro; exact ⟨hback, hq, hrest⟩
  dsimp only [OwnAbsListNested]
  refine (BI.BigSepL.bigSepL_mono fun {_ _} _ => hent).trans ?_
  refine BI.BigSepL.bigSepL_sep_eqv.1.trans (BI.sep_mono_left ?_)
  exact BI.BigSepL.bigSepL_pure_intro.trans (BI.pure_mono fun h A hA =>
    let ⟨k, hk⟩ := List.mem_iff_getElem?.mp hA; h k A hk)

private theorem listSumCnt_pos_of_containsLoanShr {vals : List Val} {ℓ : Loan}
    (hc : (vals.any (Val.containsLoanShr ℓ)) = Bool.true) :
    1 ≤ listSumCnt (Val.countLoanShr ℓ) vals := by
  obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
  have hpos : 1 ≤ w.countLoanShr ℓ := Val.containsLoanShr_iff_countLoanShr_pos.mp hcw
  have hle : ∀ {vs : List Val}, w ∈ vs → w.countLoanShr ℓ ≤ listSumCnt (Val.countLoanShr ℓ) vs := by
    intro vs
    induction vs with
    | nil => intro h; cases h
    | cons v vs ih =>
      intro h
      simp only [listSumCnt, List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | htl
      · omega
      · have hrec := ih htl; dsimp only [listSumCnt] at hrec; omega
  exact Nat.le_trans hpos (hle hw)

private theorem listSumCnt_le_absSumCnt {As : List RegionAbs} {A : RegionAbs}
    (cnt : Val → Nat) (hA : A ∈ As) :
    listSumCnt cnt A.vals ≤ absSumCnt cnt As := by
  revert hA
  induction As with
  | nil => intro hA; cases hA
  | cons C Cs ih =>
    intro hA
    simp only [absSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hA with rfl | hCs
    · omega
    · have hrec := ih hCs; dsimp only [absSumCnt] at hrec; omega

private theorem absSumCnt_ge_add_of_ne_absId {As : List RegionAbs} {A B : RegionAbs} {ℓ : Loan}
    (hA : A ∈ As) (hB : B ∈ As) (hne : A ≠ B) :
    listSumCnt (Val.countLoanShr ℓ) A.vals + listSumCnt (Val.countLoanShr ℓ) B.vals ≤
      absSumCnt (Val.countLoanShr ℓ) As := by
  revert hA hB
  induction As with
  | nil => intro hA; cases hA
  | cons C Cs ih =>
    intro hA hB
    simp only [absSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hA with rfl | hA'
    · rcases List.mem_cons.mp hB with rfl | hB'
      · exact False.elim (hne rfl)
      · have hle := listSumCnt_le_absSumCnt (Val.countLoanShr ℓ) hB'
        dsimp only [absSumCnt] at hle; omega
    · rcases List.mem_cons.mp hB with rfl | hB'
      · have hle := listSumCnt_le_absSumCnt (Val.countLoanShr ℓ) hA'
        dsimp only [absSumCnt] at hle; omega
      · have hrec := ih hA' hB'
        dsimp only [absSumCnt] at hrec; omega

/-- Generalized `ownIntermNested_focus_pool_nl` allowing pre-call extraction to affinely drop
    `f_drop` fractions on `'static` shared loans `ℓ` backed by `A ∈ Ω.abs` with
    `A.isStatic = Bool.true ∧ A.containsLoanShr ℓ = Bool.true`. -/
theorem ownIntermNested_focus_pool_static {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List Loan}
    {symBs_held : List SymId}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff}
    (huniq : Ω.UniqueLoanShr) :
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
      ⌜ls_pool.Nodup ∧ (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
        (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
        (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
          ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym)⌝ ∗
      shrTokBag γt L S f_pool ls_pool ∗
      (∀ (f_pool' f_held' f_drop : FracMap),
        ⌜(∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
          (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
          (∀ ℓ, (f_drop ℓ).isSome = Bool.true →
            ∃ A ∈ Ω.abs, A.isStatic = Bool.true ∧ A.containsLoanShr ℓ = Bool.true) ∧
          (∀ ℓ, (f_held ℓ).isSome = Bool.true →
            (f_held' ℓ).isSome = Bool.true ∨ (f_drop ℓ).isSome = Bool.true) ∧
          FracMap.add (FracMap.add f_held' f_drop) f_pool' = FracMap.add f_held f_pool⌝ -∗
        shrTokBag γt L S f_pool' ls_pool -∗
        OwnIntermNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' f_held' qTargets ls_pool symBs_held L_ext S_ext Ω ρ) := by
  unfold OwnIntermNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hres, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hLext, %hSext, %hdag⟩, %hedge⟩,
    Henv, Habs, Hpool, Hsb⟩
  icases OwnAbsListNested.peek_static_req_none $$ Habs with ⟨%hstatic_req, Habs⟩
  isplitl []
  · ipureintro
    exact ⟨hls, hcov, hres, fun ℓ v_shr hf =>
      let ⟨u_pl, hv_s, hSℓ, _, hm⟩ := hval ℓ v_shr hf; ⟨u_pl, hv_s, hSℓ, hm⟩⟩
  isplitl [Hpool]; · iexact Hpool
  iintro %f_pool' %f_held' %f_drop ⟨%hcov', %hres', %hdrop_static, %hheld_imp, %hf_eq⟩ Hpool'
  let rest := FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)
  let f_tot' := FracMap.add f_held' (FracMap.add f_pool' rest)
  let f_tot := FracMap.add f_held (FracMap.add f_pool rest)
  have htot_drop : FracMap.add f_drop f_tot' = f_tot := by
    dsimp only [f_tot', f_tot]
    calc FracMap.add f_drop (FracMap.add f_held' (FracMap.add f_pool' rest))
      _ = FracMap.add (FracMap.add (FracMap.add f_held' f_drop) f_pool') rest := by
          rw [← FracMap.add_assoc f_drop f_held' (FracMap.add f_pool' rest),
            FracMap.add_comm f_drop f_held',
            FracMap.add_assoc (FracMap.add f_held' f_drop) f_pool' rest]
      _ = FracMap.add (FracMap.add f_held f_pool) rest := by rw [hf_eq]
      _ = FracMap.add f_held (FracMap.add f_pool rest) := by rw [FracMap.add_assoc]
  have htot_of_drop_none : ∀ {ℓ : Loan}, f_drop ℓ = none → f_tot' ℓ = f_tot ℓ := by
    intro ℓ hnone
    have h := congrFun htot_drop ℓ
    rw [FracMap.add_apply, hnone] at h
    cases hft : f_tot' ℓ <;> simp [optQpAdd, hft] at h <;> exact h
  iexists edges; isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov', hres', ?_, ?_, ?_, ?_,
      hval, hagree, hLext, hSext, hdag⟩, hedge⟩
    · intro ℓ ⟨id, v, hget, hv_shr⟩
      have hd_none : f_drop ℓ = none := by
        cases hd : f_drop ℓ with
        | none => rfl
        | some _ =>
          obtain ⟨A, hA, _, hA_shr⟩ := hdrop_static ℓ (by rw [hd]; rfl)
          rcases huniq ℓ with ⟨_, _, _, hcross⟩
          have he_pos : 1 ≤ v.countLoanShr ℓ := Val.containsLoanShr_iff_countLoanShr_pos.mp hv_shr
          have ha_pos : 1 ≤ absSumCnt (Val.countLoanShr ℓ) Ω.abs :=
            Nat.le_trans (listSumCnt_pos_of_containsLoanShr hA_shr)
              (listSumCnt_le_absSumCnt (Val.countLoanShr ℓ) hA)
          exact False.elim (hcross ⟨⟨id, v, hget, he_pos⟩, ha_pos⟩)
      rw [show FracMap.add f_held' (FracMap.add f_pool' rest) ℓ = f_tot' ℓ from rfl,
        htot_of_drop_none hd_none]
      exact hshr_e ℓ ⟨id, v, hget, hv_shr⟩
    · intro ℓ B hB hB_shr
      cases hd : f_drop ℓ with
      | none =>
        rw [show FracMap.add f_held' (FracMap.add f_pool' rest) ℓ = f_tot' ℓ from rfl,
          htot_of_drop_none hd]
        exact hshr_a ℓ B hB hB_shr
      | some _ =>
        obtain ⟨A, hA, hA_stat, hA_shr⟩ := hdrop_static ℓ (by rw [hd]; rfl)
        have hBA : B = A := by
          by_cases he : B = A
          · exact he
          · rcases huniq ℓ with ⟨_, _, habs_le, _⟩
            have h1 := listSumCnt_pos_of_containsLoanShr hB_shr
            have h2 := listSumCnt_pos_of_containsLoanShr hA_shr
            have hge := absSumCnt_ge_add_of_ne_absId hB hA he (ℓ := ℓ)
            omega
        subst hBA
        rw [hstatic_req B hB hA_stat ℓ]
        exact optQpLe_none _
    · intro ℓ q hq
      obtain ⟨hbor_or_held, hno_shr, htot_q⟩ := hqt ℓ q hq
      have hd_none : f_drop ℓ = none := by
        cases hd : f_drop ℓ with
        | none => rfl
        | some _ =>
          obtain ⟨A, hA, _, hA_shr⟩ := hdrop_static ℓ (by rw [hd]; rfl)
          exact False.elim (hno_shr (.inr ⟨A, hA, hA_shr⟩))
      have hbor_or_held' : Ω.containsBorrowShrRes ℓ ∨ (f_held' ℓ).isSome = Bool.true := by
        rcases hbor_or_held with hb | hh
        · exact .inl hb
        · rcases hheld_imp ℓ hh with hh' | hd'
          · exact .inr hh'
          · rw [hd_none] at hd'; cases hd'
      refine ⟨hbor_or_held', hno_shr, ?_⟩
      rw [show FracMap.add f_held' (FracMap.add f_pool' rest) ℓ = f_tot' ℓ from rfl,
        htot_of_drop_none hd_none]
      exact htot_q
    · intro ℓ hs'
      apply hS ℓ
      rw [show FracMap.add f_held (FracMap.add f_pool rest) = f_tot from rfl, ← htot_drop,
        FracMap.isSome_add, hs', Bool.or_true]
  · iframe Henv Habs Hpool' Hsb

end PreCallFocusStatic

/-! ## Section 3: `shrFoldNested` & `allShrs` Splitting Across `staticRegion` -/

private theorem shrFoldNested_cons (x : RegionVar × Loan × PosFrac × LLBC.Val)
    (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)) :
    shrFoldNested (x :: xs) = FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac) (shrFoldNested xs) := rfl

theorem shrFoldNested_filter_partition (xs : List (RegionVar × Loan × PosFrac × LLBC.Val))
    (p : (RegionVar × Loan × PosFrac × LLBC.Val) → Bool) :
    FracMap.add (shrFoldNested (xs.filter p)) (shrFoldNested (xs.filter (!p ·))) =
      shrFoldNested xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hpx : p x = Bool.true
    · simp only [List.filter_cons, hpx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        shrFoldNested_cons]
      rw [FracMap.add_assoc, ih]
    · have hpf : p x = Bool.false := Bool.eq_false_iff.mpr hpx
      simp only [List.filter_cons, hpf, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        shrFoldNested_cons]
      rw [← FracMap.add_assoc, FracMap.add_comm (shrFoldNested (xs.filter p)) _,
        FracMap.add_assoc, ih]

theorem shrTokAt_filter_nonStatic_eq {r : RegionVar} (hr : r ≠ staticRegion)
    (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) :
    shrTokAt r (xs.filter (·.1 != staticRegion)) = shrTokAt r xs := by
  dsimp only [shrTokAt]
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun x _ => ?_
  by_cases hxr : (x.1 == r) = Bool.true
  · have hne : (x.1 != staticRegion) = Bool.true :=
      bne_iff_ne.mpr ((beq_iff_eq.mp hxr).symm ▸ hr)
    simp [hxr, hne]
  · simp [Bool.eq_false_iff.mpr hxr]

/-- Split `rawInShrs := envInShrs ++ poolInShrs` into non-static `inShrs` (`x.1 != staticRegion`,
    kept in `f_held'`) and static `dropShrs` (`x.1 == staticRegion`, affinely dropped via
    `ownIntermNested_focus_pool_static`). -/
theorem shrFoldNested_split_static {Ω : State} {regions : List RegionVar}
    {L : Loan → LLBC.Loan} {S : ShrCtx}
    {envInShrs poolInShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnoStatic : regions.contains staticRegion = Bool.false)
    (hperm : allShrs.Perm ((envInShrs ++ poolInShrs).map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_raw : ∀ x ∈ envInShrs ++ poolInShrs,
      (x.1 ∈ regions ∨
        (x.1 = staticRegion ∧ ∃ A ∈ Ω.abs, A.isStatic = Bool.true ∧ A.containsLoanShr x.2.1 = Bool.true)) ∧
      Ω.containsLoanShr x.2.1 ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (hsym_regs : ∀ x ∈ symShrs, x.1 ∈ regions) :
    let rawInShrs := envInShrs ++ poolInShrs
    let inShrs := rawInShrs.filter (fun x => x.1 != staticRegion)
    let dropShrs := rawInShrs.filter (fun x => x.1 == staticRegion)
    FracMap.add (shrFoldNested inShrs) (shrFoldNested dropShrs) = shrFoldNested rawInShrs ∧
    (allShrs.filter (fun x => x.1 != staticRegion)).Perm
      (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) ∧
    (∀ x ∈ inShrs, x.1 ∈ regions ∧ Ω.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
    (∀ ℓ, (shrFoldNested dropShrs ℓ).isSome = Bool.true →
      ∃ A ∈ Ω.abs, A.isStatic = Bool.true ∧ A.containsLoanShr ℓ = Bool.true) ∧
    (∀ ℓ, (shrFoldNested envInShrs ℓ).isSome = Bool.true →
      (shrFoldNested inShrs ℓ).isSome = Bool.true ∨ (shrFoldNested dropShrs ℓ).isSome = Bool.true) ∧
    (∀ r ∈ regions, ∀ ℓ, (∃ x ∈ rawInShrs, x.1 = r ∧ x.2.1 = ℓ) ↔
      (∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)) := by
  intro rawInShrs inShrs dropShrs
  have hdrop_eq : dropShrs = rawInShrs.filter (fun x => !(x.1 != staticRegion)) := by
    dsimp only [dropShrs]
    refine List.filter_congr fun x _ => ?_
    simp [bne]
  have hpart : FracMap.add (shrFoldNested inShrs) (shrFoldNested dropShrs) = shrFoldNested rawInShrs := by
    rw [hdrop_eq]
    exact shrFoldNested_filter_partition rawInShrs (fun x => x.1 != staticRegion)
  refine ⟨hpart, ?_, ?_, ?_, ?_, ?_⟩
  · have hp_f := hperm.filter (fun x => x.1 != staticRegion)
    rw [List.filter_append] at hp_f
    have hmap_f_aux : ∀ (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)),
        (xs.map (fun x => (x.1, L x.2.1, x.2.2))).filter (fun x => x.1 != staticRegion) =
          (xs.filter (fun x => x.1 != staticRegion)).map (fun x => (x.1, L x.2.1, x.2.2)) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        by_cases hx : (x.1 != staticRegion) = Bool.true
        · simp [List.map_cons, hx, ih]
        · simp [List.map_cons, Bool.eq_false_iff.mpr hx, ih]
    have hmap_f : (rawInShrs.map (fun x => (x.1, L x.2.1, x.2.2))).filter (fun x => x.1 != staticRegion) =
        inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) :=
      hmap_f_aux rawInShrs
    have hsym_f : symShrs.filter (fun x => x.1 != staticRegion) = symShrs := by
      rw [List.filter_eq_self]
      intro x hx
      exact bne_iff_ne.mpr (ne_staticRegion_of_mem_of_not_contains hnoStatic (hsym_regs x hx))
    rwa [hmap_f, hsym_f] at hp_f
  · intro x hx
    obtain ⟨hx_raw, hx_ne⟩ := List.mem_filter.mp hx
    obtain ⟨hreg_or_st, hcon, hS_x⟩ := hin_raw x hx_raw
    rcases hreg_or_st with hreg | ⟨hst, _⟩
    · exact ⟨hreg, hcon, hS_x⟩
    · exact False.elim ((bne_iff_ne.mp hx_ne) hst)
  · intro ℓ hs
    obtain ⟨x, hx, rfl⟩ := (shrFoldNested_isSome_iff dropShrs ℓ).mp hs
    obtain ⟨hx_raw, hx_eq⟩ := List.mem_filter.mp hx
    obtain ⟨hreg_or_st, _, _⟩ := hin_raw x hx_raw
    rcases hreg_or_st with hreg | ⟨_, hA⟩
    · exact False.elim (ne_staticRegion_of_mem_of_not_contains hnoStatic hreg (beq_iff_eq.mp hx_eq))
    · exact hA
  · intro ℓ hs
    have hraw_s : (shrFoldNested rawInShrs ℓ).isSome = Bool.true := by
      dsimp only [rawInShrs]
      rw [shrFoldNested_append, FracMap.isSome_add, hs, Bool.true_or]
    rw [← hpart, FracMap.isSome_add, Bool.or_eq_true] at hraw_s
    exact hraw_s
  · intro r hr ℓ
    have hr_ne := ne_staticRegion_of_mem_of_not_contains hnoStatic hr
    constructor
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨x, List.mem_filter.mpr ⟨hx, bne_iff_ne.mpr hr_ne⟩, rfl, rfl⟩
    · rintro ⟨x, hx, h1, h2⟩
      exact ⟨x, (List.mem_filter.mp hx).1, h1, h2⟩

/-! ## Section 4: `bindStaticCallBacks`, `bindCallBacksFor`, & `bindCallBacksDagFor` Lemmas -/

section BindStaticBacksClean

variable {Eff : LeanDev.ITree.Effect}

theorem getBack_bindStaticCallBacks_isSome (As : List RegionAbs) (ρ : SemEnv Eff)
    (hnd : (As.map RegionAbs.absId).Nodup) {A : RegionAbs}
    (hA : A ∈ As) (hs : A.isStatic = Bool.true) :
    ((bindStaticCallBacks As ρ).getBack A.absId).isSome = Bool.true := by
  rw [getBack_bindStaticCallBacks_of_isStatic As ρ hnd hA hs]; rfl

theorem getBack_bindDefaultCallBacks_isSome (As : List RegionAbs) (ρ : SemEnv Eff)
    (hnd : (As.map RegionAbs.absId).Nodup) {A : RegionAbs} (hA : A ∈ As) :
    ((bindDefaultCallBacks As ρ).getBack A.absId).isSome = Bool.true := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hA
  rw [getBack_bindDefaultCallBacks_of_nodup As ρ hnd (List.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩)]
  rfl

theorem bindCallBacksDagAux_getVar {fd : FunDecl} :
    ∀ {rs : List RegionVar} {As : List RegionAbs} {bs : List (BackClosure Eff)}
      {ρ_in ρ_out : SemEnv Eff},
      bindCallBacksDagAux fd rs As bs ρ_in = some ρ_out →
      ∀ v, ρ_out.getVar v = ρ_in.getVar v
  | [], [], [], _, _, h, _ => by injection h with h'; subst h'; rfl
  | r :: rs, As, bs, ρ_in, ρ_out, h, v => by
    dsimp only [bindCallBacksDagAux] at h
    split at h
    · cases As with
      | nil => simp at h
      | cons Ap As1 =>
        cases As1 with
        | nil => simp at h
        | cons Am As' =>
          cases bs with
          | nil => simp at h
          | cons bp bs1 =>
            cases bs1 with
            | nil => simp at h
            | cons bm bs' =>
              exact (bindCallBacksDagAux_getVar h v).trans rfl
    · cases As with
      | nil => simp at h
      | cons Am As' =>
        cases bs with
        | nil => simp at h
        | cons bm bs' =>
          exact (bindCallBacksDagAux_getVar h v).trans rfl

theorem bindCallBacksDagAux_getBack_of_not_mem {fd : FunDecl} :
    ∀ {rs : List RegionVar} {As : List RegionAbs} {bs : List (BackClosure Eff)}
      {ρ_in ρ_out : SemEnv Eff} {a : AbsId},
      bindCallBacksDagAux fd rs As bs ρ_in = some ρ_out →
      a ∉ As.map RegionAbs.absId →
      ρ_out.getBack a = ρ_in.getBack a
  | [], [], [], _, _, _, h, _ => by injection h with h'; subst h'; rfl
  | r :: rs, As, bs, ρ_in, ρ_out, a, h, hnot => by
    dsimp only [bindCallBacksDagAux] at h
    split at h
    · cases As with
      | nil => simp at h
      | cons Ap As1 =>
        cases As1 with
        | nil => simp at h
        | cons Am As' =>
          cases bs with
          | nil => simp at h
          | cons bp bs1 =>
            cases bs1 with
            | nil => simp at h
            | cons bm bs' =>
              simp only [List.map_cons, List.mem_cons, not_or] at hnot
              rw [bindCallBacksDagAux_getBack_of_not_mem h hnot.2.2]
              simp [SemEnv.getBack, SemEnv.setBack, hnot.1, hnot.2.1]
    · cases As with
      | nil => simp at h
      | cons Am As' =>
        cases bs with
        | nil => simp at h
        | cons bm bs' =>
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          rw [bindCallBacksDagAux_getBack_of_not_mem h hnot.2]
          simp [SemEnv.getBack, SemEnv.setBack, hnot.1]

theorem not_mem_filter_not_isStatic_ids_of_nodup {As : List RegionAbs}
    (hnd : (As.map RegionAbs.absId).Nodup) {A : RegionAbs}
    (hA : A ∈ As) (hs : A.isStatic = Bool.true) :
    A.absId ∉ (As.filter (!·.isStatic)).map RegionAbs.absId := by
  intro hm
  obtain ⟨B, hBf, hBid⟩ := List.mem_map.mp hm
  obtain ⟨hB, hBns⟩ := List.mem_filter.mp hBf
  have hBA_aux : ∀ {xs : List RegionAbs} (_ : (xs.map RegionAbs.absId).Nodup)
      (_ : A ∈ xs) (_ : B ∈ xs), B.absId = A.absId → B = A := by
    intro xs
    induction xs with
    | nil => intro _ hA'; cases hA'
    | cons C Cs ih =>
      intro hnd' hA' hB' hid
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd'
      rcases List.mem_cons.mp hB' with rfl | hB''
      · rcases List.mem_cons.mp hA' with rfl | hA''
        · rfl
        · exact False.elim (hnd'.1 ⟨A, hA'', hid.symm⟩)
      · rcases List.mem_cons.mp hA' with rfl | hA''
        · exact False.elim (hnd'.1 ⟨B, hB'', hid⟩)
        · exact ih hnd'.2 hA'' hB'' hid
  have hBA : B = A := hBA_aux hnd hA hB hBid
  subst hBA
  simp [hs] at hBns

theorem getBack_bindCallBacksFor_of_not_mem {fd : FunDecl} {As : List RegionAbs}
    {backs : List (BackClosure Eff)} {ρ ρ' : SemEnv Eff}
    (h : bindCallBacksFor fd As backs ρ = some ρ') {a : AbsId}
    (hnot : a ∉ As.map RegionAbs.absId) :
    ρ'.getBack a = ρ.getBack a := by
  have hnot_ns : a ∉ (As.filter (!·.isStatic)).map RegionAbs.absId := fun hm => by
    obtain ⟨B, hBf, hBid⟩ := List.mem_map.mp hm
    exact hnot (List.mem_map.mpr ⟨B, (List.mem_filter.mp hBf).1, hBid⟩)
  have hnot_s : a ∉ (As.filter RegionAbs.isStatic).map RegionAbs.absId := fun hm => by
    obtain ⟨B, hBf, hBid⟩ := List.mem_map.mp hm
    exact hnot (List.mem_map.mpr ⟨B, (List.mem_filter.mp hBf).1, hBid⟩)
  dsimp only [bindCallBacksFor] at h
  split at h
  · exact (getBack_bindCallBacks_of_not_mem h hnot_ns).trans
      (getBack_bindStaticCallBacks_of_not_mem As ρ hnot_s)
  · exact (getBack_bindCallBacksNestedAux_of_not_mem h hnot_ns).trans
      (getBack_bindStaticCallBacks_of_not_mem As ρ hnot_s)

theorem getBack_bindCallBacksFor_static_isSome {fd : FunDecl} {As : List RegionAbs}
    {backs : List (BackClosure Eff)} {ρ ρ' : SemEnv Eff}
    (h : bindCallBacksFor fd As backs ρ = some ρ')
    (hnd : (As.map RegionAbs.absId).Nodup) {A : RegionAbs}
    (hA : A ∈ As) (hs : A.isStatic = Bool.true) :
    (ρ'.getBack A.absId).isSome = Bool.true := by
  have hnot_ns := not_mem_filter_not_isStatic_ids_of_nodup hnd hA hs
  dsimp only [bindCallBacksFor] at h
  split at h
  · rw [getBack_bindCallBacks_of_not_mem h hnot_ns,
      getBack_bindStaticCallBacks_of_isStatic As ρ hnd hA hs]; rfl
  · rw [getBack_bindCallBacksNestedAux_of_not_mem h hnot_ns,
      getBack_bindStaticCallBacks_of_isStatic As ρ hnd hA hs]; rfl

theorem getVar_bindCallBacksDagFor {fd : FunDecl} {As : List RegionAbs}
    {backs : List (BackClosure Eff)} {ρ ρ' : SemEnv Eff}
    (h : bindCallBacksDagFor fd As backs ρ = some ρ') (key : VarKey) :
    ρ'.getVar key = ρ.getVar key :=
  (bindCallBacksDagAux_getVar h key).trans (getVar_bindStaticCallBacks As ρ key)

theorem getBack_bindCallBacksDagFor_of_not_mem {fd : FunDecl} {As : List RegionAbs}
    {backs : List (BackClosure Eff)} {ρ ρ' : SemEnv Eff}
    (h : bindCallBacksDagFor fd As backs ρ = some ρ') {a : AbsId}
    (hnot : a ∉ As.map RegionAbs.absId) :
    ρ'.getBack a = ρ.getBack a := by
  have hnot_ns : a ∉ (As.filter (!·.isStatic)).map RegionAbs.absId := fun hm => by
    obtain ⟨B, hBf, hBid⟩ := List.mem_map.mp hm
    exact hnot (List.mem_map.mpr ⟨B, (List.mem_filter.mp hBf).1, hBid⟩)
  have hnot_s : a ∉ (As.filter RegionAbs.isStatic).map RegionAbs.absId := fun hm => by
    obtain ⟨B, hBf, hBid⟩ := List.mem_map.mp hm
    exact hnot (List.mem_map.mpr ⟨B, (List.mem_filter.mp hBf).1, hBid⟩)
  exact (bindCallBacksDagAux_getBack_of_not_mem h hnot_ns).trans
    (getBack_bindStaticCallBacks_of_not_mem As ρ hnot_s)

theorem getBack_bindCallBacksDagFor_static_isSome {fd : FunDecl} {As : List RegionAbs}
    {backs : List (BackClosure Eff)} {ρ ρ' : SemEnv Eff}
    (h : bindCallBacksDagFor fd As backs ρ = some ρ')
    (hnd : (As.map RegionAbs.absId).Nodup) {A : RegionAbs}
    (hA : A ∈ As) (hs : A.isStatic = Bool.true) :
    (ρ'.getBack A.absId).isSome = Bool.true := by
  have hnot_ns := not_mem_filter_not_isStatic_ids_of_nodup hnd hA hs
  rw [bindCallBacksDagAux_getBack_of_not_mem h hnot_ns,
    getBack_bindStaticCallBacks_of_isStatic As ρ hnd hA hs]; rfl

end BindStaticBacksClean

/-! ## Section 5: Post-Call `clearStaticIdCtx`, `foldAbsFrac`, `findSharedLoanVal?`, & `OwnAbsListNested` -/

section PostCallStaticReassembly

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Clear `consumers` and `edgeChildTys` at `staticId` in `ctx` so `staticId` cannot inherit
    stale transpose entries from a previously ended region abstraction ID. -/
def clearStaticIdCtx (staticId : AbsId) (ctx : NestedResCtx GF) : NestedResCtx GF :=
  { ctx with
    consumers := fun aid => if aid == staticId then [] else ctx.consumers aid
    edgeChildTys := fun aid cid => if aid == staticId then [] else ctx.edgeChildTys aid cid }

@[simp] theorem clearStaticIdCtx_resBor (staticId : AbsId) (ctx : NestedResCtx GF) :
    (clearStaticIdCtx staticId ctx).resBor = ctx.resBor := rfl

@[simp] theorem clearStaticIdCtx_resLoan (staticId : AbsId) (ctx : NestedResCtx GF) :
    (clearStaticIdCtx staticId ctx).resLoan = ctx.resLoan := rfl

@[simp] theorem clearStaticIdCtx_remAbs (staticId : AbsId) (ctx : NestedResCtx GF) :
    (clearStaticIdCtx staticId ctx).remAbs = ctx.remAbs := rfl

@[simp] theorem clearStaticIdCtx_remAbsShr (staticId : AbsId) (ctx : NestedResCtx GF) :
    (clearStaticIdCtx staticId ctx).remAbsShr = ctx.remAbsShr := rfl

@[simp] theorem clearStaticIdCtx_loanChildSlot (staticId : AbsId) (ctx : NestedResCtx GF) :
    (clearStaticIdCtx staticId ctx).loanChildSlot? = ctx.loanChildSlot? := rfl

theorem clearStaticIdCtx_consumers_self (staticId : AbsId) (ctx : NestedResCtx GF) :
    (clearStaticIdCtx staticId ctx).consumers staticId = [] := by
  simp [clearStaticIdCtx]

theorem clearStaticIdCtx_edgeChildTys_self (staticId : AbsId) (ctx : NestedResCtx GF) (cid : AbsId) :
    (clearStaticIdCtx staticId ctx).edgeChildTys staticId cid = [] := by
  simp [clearStaticIdCtx]

theorem clearStaticIdCtx_consumers_ne {staticId aid : AbsId} (hne : aid ≠ staticId) (ctx : NestedResCtx GF) :
    (clearStaticIdCtx staticId ctx).consumers aid = ctx.consumers aid := by
  simp [clearStaticIdCtx, hne]

theorem clearStaticIdCtx_edgeChildTys_ne {staticId aid : AbsId} (hne : aid ≠ staticId)
    (ctx : NestedResCtx GF) (cid : AbsId) :
    (clearStaticIdCtx staticId ctx).edgeChildTys aid cid = ctx.edgeChildTys aid cid := by
  simp [clearStaticIdCtx, hne]

theorem clearStaticIdCtx_childTys_ne {staticId aid : AbsId} (hne : aid ≠ staticId) (ctx : NestedResCtx GF) :
    (clearStaticIdCtx staticId ctx).childTys aid = ctx.childTys aid := by
  dsimp only [NestedResCtx.childTys]
  rw [clearStaticIdCtx_consumers_ne hne,
    show (clearStaticIdCtx staticId ctx).edgeChildTys aid = ctx.edgeChildTys aid from
      funext fun cid => clearStaticIdCtx_edgeChildTys_ne hne ctx cid]

theorem universalNestedCtxWF_clearStaticIdCtx (staticId : AbsId) {ctx : NestedResCtx GF}
    (hwf : UniversalNestedCtxWF ctx) :
    UniversalNestedCtxWF (clearStaticIdCtx staticId ctx) :=
  ⟨hwf.loanChildSlot_isChildOut, hwf.hresLoan_indep, hwf.hresLoan_dup, hwf.hresBor_dup⟩

theorem hctx_old_clearStaticIdCtx {Ω_n : State} {staticId : AbsId} {ctx ctx₀ : NestedResCtx GF}
    (hwaits : Ω_n.WaitsOnWF) (hfresh : Ω_n.FreshAbsId staticId)
    (hold : ∀ A ∈ Ω_n.abs,
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true →
        ctx₀.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → ctx₀.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true →
        ctx₀.resLoan ℓ = ctx.resLoan ℓ) ∧
      (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs →
        ctx₀.resLoan ℓ = ctx.resLoan ℓ ∧ ctx₀.loanChildSlot? ℓ = ctx.loanChildSlot? ℓ) ∧
      ctx₀.consumers A.absId = ctx.consumers A.absId ∧
      (∀ cid, ctx₀.edgeChildTys A.absId cid = ctx.edgeChildTys A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx₀.edgeChildTys pid A.absId = ctx.edgeChildTys pid A.absId) ∧
      (∀ cid ∈ ctx.consumers A.absId, ∀ v, ctx₀.remAbs A.absId cid v = ctx.remAbs A.absId cid v) ∧
      (∀ pid ∈ A.waitsOn, ∀ v, ctx₀.remAbs pid A.absId v = ctx.remAbs pid A.absId v) ∧
      (∀ cid ∈ ctx.consumers A.absId, ctx₀.remAbsShr A.absId cid = ctx.remAbsShr A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx₀.remAbsShr pid A.absId = ctx.remAbsShr pid A.absId)) :
    let ctx' := clearStaticIdCtx staticId ctx₀
    ∀ A ∈ Ω_n.abs,
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resLoan ℓ = ctx.resLoan ℓ) ∧
      (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs →
        ctx'.resLoan ℓ = ctx.resLoan ℓ ∧ ctx'.loanChildSlot? ℓ = ctx.loanChildSlot? ℓ) ∧
      ctx'.consumers A.absId = ctx.consumers A.absId ∧
      (∀ cid, ctx'.edgeChildTys A.absId cid = ctx.edgeChildTys A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.edgeChildTys pid A.absId = ctx.edgeChildTys pid A.absId) ∧
      (∀ cid ∈ ctx.consumers A.absId, ∀ v, ctx'.remAbs A.absId cid v = ctx.remAbs A.absId cid v) ∧
      (∀ pid ∈ A.waitsOn, ∀ v, ctx'.remAbs pid A.absId v = ctx.remAbs pid A.absId v) ∧
      (∀ cid ∈ ctx.consumers A.absId, ctx'.remAbsShr A.absId cid = ctx.remAbsShr A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.remAbsShr pid A.absId = ctx.remAbsShr pid A.absId) := by
  intro ctx' A hA
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hold A hA
  have hne_A : A.absId ≠ staticId := fun heq => hfresh ⟨A, hA, heq⟩
  refine ⟨h1, h2, h3, h4,
    (clearStaticIdCtx_consumers_ne hne_A ctx₀).trans h5,
    fun cid => (clearStaticIdCtx_edgeChildTys_ne hne_A ctx₀ cid).trans (h6 cid),
    fun pid hpid => ?_, h8, h9, h10, h11⟩
  obtain ⟨P, hP, rfl⟩ := hwaits.targets_exist A hA pid hpid
  have hne_P : P.absId ≠ staticId := fun heq => hfresh ⟨P, hP, heq⟩
  exact (clearStaticIdCtx_edgeChildTys_ne hne_P ctx₀ A.absId).trans (h7 P.absId hpid)

theorem hdag_As_append_mkStaticOutAbs_clearStaticIdCtx
    {As_fin : List RegionAbs} {staticId : AbsId} {vals : List Val}
    {ctx₀ : NestedResCtx GF}
    (hdisj : staticId ∉ As_fin.map RegionAbs.absId)
    (hno_wait_static : ∀ C ∈ As_fin, staticId ∉ C.waitsOn)
    (hdag_fin : ∀ B ∈ As_fin,
      (ctx₀.consumers B.absId).Nodup ∧
      (∀ cid, cid ∈ ctx₀.consumers B.absId ↔ ∃ C ∈ As_fin, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx₀.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
      ctx₀.consumers B.absId = B.consumers) :
    let ctx' := clearStaticIdCtx staticId ctx₀
    let As := As_fin ++ mkStaticOutAbs staticId vals
    ∀ B ∈ As,
      (ctx'.consumers B.absId).Nodup ∧
      (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
      ctx'.consumers B.absId = B.consumers := by
  intro ctx' As B hB
  rcases List.mem_append.mp hB with hB_fin | hB_st
  · have hne : B.absId ≠ staticId := fun heq => hdisj (heq ▸ List.mem_map_of_mem hB_fin)
    obtain ⟨hnd, hiff, hect, hcons⟩ := hdag_fin B hB_fin
    refine ⟨by rwa [clearStaticIdCtx_consumers_ne hne], fun cid => ?_,
      fun cid => (clearStaticIdCtx_edgeChildTys_ne hne ctx₀ cid).trans (hect cid),
      (clearStaticIdCtx_consumers_ne hne ctx₀).trans hcons⟩
    rw [clearStaticIdCtx_consumers_ne hne ctx₀, hiff]
    constructor
    · rintro ⟨C, hC, rfl, hw⟩
      exact ⟨C, List.mem_append_left _ hC, rfl, hw⟩
    · rintro ⟨C, hC, rfl, hw⟩
      rcases List.mem_append.mp hC with hC_fin | hC_st
      · exact ⟨C, hC_fin, rfl, hw⟩
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hC_st
        cases hw
  · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hB_st
    refine ⟨by simp [ctx', clearStaticIdCtx_consumers_self], fun cid => ?_,
      fun cid => by simp [ctx', clearStaticIdCtx_edgeChildTys_self, RegionAbs.edgeOutTysFor],
      by simp [ctx', clearStaticIdCtx_consumers_self, RegionAbs.consumers]⟩
    simp only [ctx', clearStaticIdCtx_consumers_self, List.not_mem_nil, false_iff, not_exists, not_and]
    intro C hC _ hw
    rcases List.mem_append.mp hC with hC_fin | hC_st
    · exact hno_wait_static C hC_fin hw
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hC_st
      cases hw

theorem foldAbsFrac_append_mkStaticOutAbs_call (As_fin : List RegionAbs)
    (staticId : AbsId) (vals : List Val) (f : AbsId → FracMap)
    (hempty : f staticId = FracMap.empty) :
    foldAbsFrac (As_fin ++ mkStaticOutAbs staticId vals) f = foldAbsFrac As_fin f := by
  have hst : foldAbsFrac (mkStaticOutAbs staticId vals) f = FracMap.empty := by
    cases vals with
    | nil => rfl
    | cons _ _ =>
      dsimp only [mkStaticOutAbs]
      change FracMap.add (f staticId) FracMap.empty = FracMap.empty
      rw [hempty, FracMap.empty_add]
  induction As_fin with
  | nil => dsimp only [List.nil_append]; exact hst
  | cons A As ih =>
    change FracMap.add (f A.absId) (foldAbsFrac (As ++ mkStaticOutAbs staticId vals) f) =
      FracMap.add (f A.absId) (foldAbsFrac As f)
    rw [ih]

private theorem valShrNodes_false_of_containsLoanShr_false :
    ∀ {v : Val}, (∀ ℓ', v.containsLoanShr ℓ' = Bool.false) → ∀ ℓ p, ¬ valShrNodes v ℓ p := by
  intro v hno ℓ p
  induction v generalizing p with
  | loanShr ℓ₀ _ _ =>
    have h := hno ℓ₀; simp [Val.containsLoanShr] at h
  | pair a b iha ihb =>
    have ha : ∀ ℓ', a.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
      have h := hno ℓ'; simp [Val.containsLoanShr, Bool.or_eq_false_iff] at h; exact h.1
    have hb : ∀ ℓ', b.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
      have h := hno ℓ'; simp [Val.containsLoanShr, Bool.or_eq_false_iff] at h; exact h.2
    rintro (⟨q, _, hq⟩ | ⟨q, _, hq⟩)
    · exact iha ha q hq
    · exact ihb hb q hq
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    rintro ⟨q, _, hq⟩
    exact ih hno q hq
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    simp [valShrNodes]

private theorem valShrTriples_false_of_containsLoanShr_false :
    ∀ {v : Val}, (∀ ℓ', v.containsLoanShr ℓ' = Bool.false) → ∀ ℓs p ℓ, ¬ valShrTriples v ℓs p ℓ := by
  intro v hno ℓs p ℓ
  induction v with
  | loanShr ℓ₀ _ _ =>
    have h := hno ℓ₀; simp [Val.containsLoanShr] at h
  | pair a b iha ihb =>
    have ha : ∀ ℓ', a.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
      have h := hno ℓ'; simp [Val.containsLoanShr, Bool.or_eq_false_iff] at h; exact h.1
    have hb : ∀ ℓ', b.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
      have h := hno ℓ'; simp [Val.containsLoanShr, Bool.or_eq_false_iff] at h; exact h.2
    rintro (h | h)
    · exact iha ha h
    · exact ihb hb h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih hno
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    simp [valShrTriples]

theorem ownAbsListNested_mkStaticOutAbs {γt : LLBC.ThreadId} {M : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx} {ρ_abs : SemEnv Eff}
    {ctx' : NestedResCtx GF} {fracsReq' fracsOut' : AbsId → FracMap}
    {staticId : AbsId} {vals : List Val}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hback : (ρ_abs.getBack staticId).isSome = Bool.true)
    (hreq : fracsReq' staticId = FracMap.empty)
    (hout : fracsOut' staticId = FracMap.empty)
    (hvals_wf : ∀ v ∈ vals, v.isStaticAbsVal = Bool.true)
    (hvals_no_inner_shr : ∀ v ∈ vals,
      (∃ ℓ τ, v = .loanMut ℓ τ) ∨ (∃ ℓ w, v = .loanShr ℓ w ∧ ∀ ℓ', w.containsLoanShr ℓ' = Bool.false))
    (heo : extraOutsOf staticId = [])
    (hei : extraInOf staticId = [])
    (heso : extraShrOutsOf staticId = [])
    (hesi : extraShrInOf staticId = []) :
    (emp : IProp GF) ⊢
      OwnAbsListNested γt M L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut'
        (mkStaticOutAbs staticId vals) extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  cases vals with
  | nil =>
    simp [mkStaticOutAbs, OwnAbsListNested]
  | cons v₀ vs =>
    obtain ⟨v_back, hv_back⟩ := Option.isSome_iff_exists.mp hback
    have hex : ∃ A_st : RegionAbs,
        mkStaticOutAbs staticId (v₀ :: vs) = [A_st] ∧ A_st.absId = staticId ∧ A_st.vals = v₀ :: vs :=
      ⟨{ absId := staticId, regions := [staticRegion], vals := v₀ :: vs, projs := [] }, rfl, rfl, rfl⟩
    obtain ⟨A_st, hmk, hid, hvals⟩ := hex
    have hwf := mkStaticOutAbs_staticWF (id := staticId) hvals_wf A_st (by rw [hmk]; exact List.mem_cons_self)
    have hpush := (OwnAbsListNested.pushAbs (GF := GF) (γt := γt) (M := M)
      (L := L') (S := S') (S_sym := S_sym') (ρ := ρ_abs) (ctx := ctx')
      (fracsReq := fracsReq') (fracsOut := fracsOut') [] A_st
      extraOutsOf extraInOf extraShrOutsOf extraShrInOf).2
    dsimp only [List.nil_append] at hpush
    have hempty : (emp : IProp GF) ⊢ OwnAbsListNested γt M L' S' S_sym' ρ_abs ctx'
        fracsReq' fracsOut' [] extraOutsOf extraInOf extraShrOutsOf extraShrInOf := .rfl
    rw [hmk]
    refine (BI.sep_emp.symm.1.trans (BI.sep_mono hempty ?_)).trans hpush
    rw [hid, heo, hei, heso, hesi]
    have htri : (emp : IProp GF) ⊢ TriplesAddrAgree L' S' (NestedShrTriple A_st.vals) := by
      rw [hvals]
      dsimp only [TriplesAddrAgree, NestedShrTriple]
      iintro _ !> %ℓs %ℓ %p %a_r %a %u_pl %hv_s ⟨⟨%z, %hz, %ht⟩, _⟩ _ _
      rcases hvals_no_inner_shr z hz with ⟨_, _, rfl⟩ | ⟨_, w, rfl, hnw⟩
      · cases ht
      · rcases ht with ⟨_, hn⟩ | ht'
        · exact False.elim (valShrNodes_false_of_containsLoanShr_false hnw ℓ p hn)
        · exact False.elim (valShrTriples_false_of_containsLoanShr_false hnw ℓs p ℓ ht')
    exact htri.trans (OwnAbsEntryNested.of_static hwf.1 (hid.symm ▸ hv_back)
      (fun ℓ => by rw [hreq]; rfl) (fun ℓ => by rw [hout]; rfl) hwf.2)

theorem ownAbsListNested_append_mkStaticOutAbs_call {γt : LLBC.ThreadId} {M : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx} {ρ_abs : SemEnv Eff}
    {ctx' : NestedResCtx GF} {fracsReq' fracsOut' : AbsId → FracMap}
    {As_fin : List RegionAbs} {staticId : AbsId} {vals : List Val}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hback : (ρ_abs.getBack staticId).isSome = Bool.true)
    (hreq : fracsReq' staticId = FracMap.empty)
    (hout : fracsOut' staticId = FracMap.empty)
    (hvals_wf : ∀ v ∈ vals, v.isStaticAbsVal = Bool.true)
    (hvals_no_inner_shr : ∀ v ∈ vals,
      (∃ ℓ τ, v = .loanMut ℓ τ) ∨ (∃ ℓ w, v = .loanShr ℓ w ∧ ∀ ℓ', w.containsLoanShr ℓ' = Bool.false))
    (heo : extraOutsOf staticId = [])
    (hei : extraInOf staticId = [])
    (heso : extraShrOutsOf staticId = [])
    (hesi : extraShrInOf staticId = []) :
    OwnAbsListNested (GF := GF) γt M L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut'
        As_fin extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut'
        (As_fin ++ mkStaticOutAbs staticId vals) extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  have hst := ownAbsListNested_mkStaticOutAbs (γt := γt) (M := M) (L' := L') (S' := S')
    (S_sym' := S_sym') (ρ_abs := ρ_abs) (ctx' := ctx') (fracsReq' := fracsReq') (fracsOut' := fracsOut')
    (staticId := staticId) (vals := vals) hback hreq hout hvals_wf hvals_no_inner_shr heo hei heso hesi
  dsimp only [OwnAbsListNested] at hst ⊢
  exact (BI.sep_emp.symm.1.trans (BI.sep_mono_right hst)).trans
    BI.BigSepL.bigSepL_append.2

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem edgesExtra_eq_nil_of_fresh_id (edges : List (HandoffEdge GF)) (aid : AbsId)
    (hno : ∀ e ∈ edges, e.prodId ≠ aid ∧ e.consId ≠ aid) :
    edgesExtraOuts edges aid = [] ∧ edgesExtraIns edges aid = [] ∧
      edgesExtraShrOuts edges aid = [] ∧ edgesExtraShrIns edges aid = [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [edgesExtraOuts]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hb; exact absurd (beq_iff_eq.mp hb) (hno e he).1
  · dsimp only [edgesExtraIns]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hb; exact absurd (beq_iff_eq.mp hb) (hno e he).2
  · dsimp only [edgesExtraShrOuts]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hb; exact absurd (beq_iff_eq.mp hb) (hno e he).1
  · dsimp only [edgesExtraShrIns]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hb; exact absurd (beq_iff_eq.mp hb) (hno e he).2

private theorem findSome?_eq_some_of_unique {α β : Type} (f : α → Option β) :
    ∀ {xs : List α} {b : β},
      (∃ x ∈ xs, f x = some b) →
      (∀ x ∈ xs, ∀ b', f x = some b' → b' = b) →
      xs.findSome? f = some b
  | [], _, ⟨_, hx, _⟩, _ => by cases hx
  | x :: xs, b, ⟨w, hw, hfw⟩, huniq => by
    dsimp only [List.findSome?]
    cases hfx : f x with
    | some b' => exact congrArg some (huniq x List.mem_cons_self b' hfx)
    | none =>
      rcases List.mem_cons.mp hw with rfl | htl
      · rw [hfx] at hfw; cases hfw
      · exact findSome?_eq_some_of_unique f ⟨w, htl, hfw⟩
          (fun y hy => huniq y (List.mem_cons_of_mem _ hy))

private theorem findSome?_eq_none_of_all_none {α β : Type} (f : α → Option β) :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = none) → xs.findSome? f = none
  | [], _ => rfl
  | x :: xs, hall => by
    dsimp only [List.findSome?]
    rw [hall x List.mem_cons_self]
    exact findSome?_eq_none_of_all_none f (fun y hy => hall y (List.mem_cons_of_mem _ hy))

/-- Unified `findSharedLoan?` & `findSharedLoanVal?` characterization for `Ω_n.pushAbsList As`
    covering both non-static region abstractions and `mkStaticOutAbs`. -/
theorem findSharedLoanVal?_pushAbsList_general {α : Type}
    (Ω_n : State) (As : List RegionAbs)
    (shrs : List α) (ℓOf : α → Loan) (vinOf : α → Val)
    (hfresh : ∀ e ∈ shrs, Ω_n.FreshLoan (ℓOf e))
    (hnd : (shrs.map ℓOf).Nodup)
    (hvin_clean : ∀ e ∈ shrs, ∀ ℓ, (vinOf e).findSharedLoan? ℓ = none)
    (hexists : ∀ e ∈ shrs, ∃ A ∈ As, Val.loanShr (ℓOf e) (vinOf e) ∈ A.vals)
    (honly : ∀ A ∈ As, ∀ w ∈ A.vals,
      (∀ ℓ, w.findSharedLoan? ℓ = none) ∨ ∃ e ∈ shrs, w = .loanShr (ℓOf e) (vinOf e)) :
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? (ℓOf e))) =
      some (vinOf e)) ∧
    (∀ e ∈ shrs, (Ω_n.pushAbsList As).findSharedLoanVal? (ℓOf e) = some (vinOf e)) ∧
    (∀ ℓ, ℓ ∉ shrs.map ℓOf → (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ) ∧
    (∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∃ e ∈ shrs, ℓOf e = ℓ ∧ w = vinOf e) := by
  have heq_of_loan_eq : ∀ {e₁ e₂ : α}, e₁ ∈ shrs → e₂ ∈ shrs → ℓOf e₁ = ℓOf e₂ → vinOf e₁ = vinOf e₂ := by
    intro e₁ e₂ h₁ h₂ hℓ
    suffices hsame : e₁ = e₂ from hsame ▸ rfl
    have hsame_aux : ∀ {xs : List α} (_ : (xs.map ℓOf).Nodup)
        (_ : e₁ ∈ xs) (_ : e₂ ∈ xs), ℓOf e₁ = ℓOf e₂ → e₁ = e₂ := by
      intro xs
      induction xs with
      | nil => intro _ h₁'; cases h₁'
      | cons a rest ih =>
        intro hnd' h₁' h₂' hℓ'
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd'
        rcases List.mem_cons.mp h₁' with rfl | h₁''
        · rcases List.mem_cons.mp h₂' with rfl | h₂''
          · rfl
          · exact False.elim (hnd'.1 ⟨e₂, h₂'', hℓ'.symm⟩)
        · rcases List.mem_cons.mp h₂' with rfl | h₂''
          · exact False.elim (hnd'.1 ⟨e₁, h₁'', hℓ'⟩)
          · exact ih hnd'.2 h₁'' h₂'' hℓ'
    exact hsame_aux hnd h₁ h₂ hℓ
  have hval_spec : ∀ {A : RegionAbs} (_ : A ∈ As) {w : Val} (_ : w ∈ A.vals) {ℓ : Loan} {u : Val},
      w.findSharedLoan? ℓ = some u → ∃ e ∈ shrs, ℓOf e = ℓ ∧ u = vinOf e := by
    intro A hA w hw ℓ u hfw
    rcases honly A hA w hw with hclean | ⟨e, he, rfl⟩
    · rw [hclean ℓ] at hfw; cases hfw
    · dsimp only [Val.findSharedLoan?] at hfw
      by_cases hbeq : (ℓOf e == ℓ) = Bool.true
      · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hfw
        exact ⟨e, he, beq_iff_eq.mp hbeq, hfw.symm⟩
      · simp only [Bool.eq_false_iff.mpr hbeq, Bool.false_eq_true, ↓reduceIte,
          hvin_clean e he ℓ] at hfw
        cases hfw
  have h1 : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? (ℓOf e))) =
      some (vinOf e) := by
    intro e he
    obtain ⟨A₀, hA₀, hw₀⟩ := hexists e he
    refine findSome?_eq_some_of_unique _ ⟨A₀, hA₀, ?_⟩ fun A hA u hAu => ?_
    · refine findSome?_eq_some_of_unique _ ⟨.loanShr (ℓOf e) (vinOf e), hw₀, by simp [Val.findSharedLoan?]⟩
        fun w hw u hfw => ?_
      obtain ⟨e', he', hℓ', rfl⟩ := hval_spec hA₀ hw hfw
      exact heq_of_loan_eq he' he hℓ'
    · obtain ⟨w, hw, hfw⟩ := List.exists_of_findSome?_eq_some hAu
      obtain ⟨e', he', hℓ', rfl⟩ := hval_spec hA hw hfw
      exact heq_of_loan_eq he' he hℓ'
  have h_env_none_of_fresh : ∀ {ℓ : Loan}, Ω_n.FreshLoan ℓ →
      (Iris.Std.FiniteMap.toList (M := StateF) Ω_n.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) = none ∧
      Ω_n.abs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = none := by
    intro ℓ hfr
    have hcs_of_find : ∀ {u w' : Val}, u.findSharedLoan? ℓ = some w' → u.containsLoan ℓ = Bool.true := by
      intro u
      induction u with
      | loanShr ℓ₀ v₀ ih =>
        intro w' hf
        dsimp only [Val.findSharedLoan?] at hf
        by_cases hb : (ℓ₀ == ℓ) = Bool.true
        · simp [Val.containsLoan, beq_iff_eq.mp hb]
        · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at hf
          simp [Val.containsLoan, ih hf]
      | pair v₀ v₁ ih₀ ih₁ =>
        intro w' hf
        dsimp only [Val.findSharedLoan?] at hf
        cases h0 : v₀.findSharedLoan? ℓ with
        | some _ => simp [Val.containsLoan, ih₀ h0]
        | none => rw [h0] at hf; simp [Val.containsLoan, ih₁ hf]
      | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih =>
        intro w' hf
        dsimp only [Val.findSharedLoan?] at hf
        simp [Val.containsLoan, ih hf]
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
      | sym _ _ | symB _ _ | ignored _ =>
        intro w' hf; cases hf
    have hv_none : ∀ (v : Val), (v.containsLoan ℓ = Bool.true → False) → v.findSharedLoan? ℓ = none := by
      intro v hno
      cases hf : v.findSharedLoan? ℓ with
      | none => rfl
      | some w => exact False.elim (hno (hcs_of_find hf))
    refine ⟨findSome?_eq_none_of_all_none _ fun ⟨id, v⟩ hmem => ?_,
      findSome?_eq_none_of_all_none _ fun A hA =>
        findSome?_eq_none_of_all_none _ fun w hw => ?_⟩
    · have hid : Ω_n id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω_n.env) (k := id) (v := v)).mp hmem
      exact hv_none v fun hc => hfr (.inl ⟨id, v, hid, hc⟩)
    · exact hv_none w fun hc => hfr (.inr ⟨A, hA, by
        simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
        exact Or.inl ⟨w, hw, hc⟩⟩)
  have hfindSome_append : ∀ {α β : Type} (f : α → Option β) (xs ys : List α),
      (xs ++ ys).findSome? f = (xs.findSome? f <|> ys.findSome? f) := by
    intro α β f xs ys
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      dsimp only [List.cons_append, List.findSome?]
      cases f x <;> simp [ih, HOrElse.hOrElse, OrElse.orElse]
  refine ⟨h1, fun e he => ?_, fun ℓ hnot => ?_, fun ℓ w hfind => ?_⟩
  · obtain ⟨he_none, ha_none⟩ := h_env_none_of_fresh (hfresh e he)
    dsimp only [State.findSharedLoanVal?, State.pushAbsList]
    rw [he_none, hfindSome_append, ha_none]
    exact h1 e he
  · have hAs_none : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = none :=
      findSome?_eq_none_of_all_none _ fun A hA =>
        findSome?_eq_none_of_all_none _ fun w hw => by
          cases hf : w.findSharedLoan? ℓ with
          | none => rfl
          | some u =>
            obtain ⟨e, he, hℓ, _⟩ := hval_spec hA hw hf
            exact False.elim (hnot (hℓ ▸ List.mem_map_of_mem he))
    dsimp only [State.findSharedLoanVal?, State.pushAbsList]
    rw [hfindSome_append, hAs_none]
    cases (Iris.Std.FiniteMap.toList (M := StateF) Ω_n.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) <;>
      cases Ω_n.abs.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) <;> rfl
  · obtain ⟨A, hA, hfA⟩ := List.exists_of_findSome?_eq_some hfind
    obtain ⟨v, hv, hfv⟩ := List.exists_of_findSome?_eq_some hfA
    exact hval_spec hA hv hfv

end PostCallStaticReassembly

end LeanDev.LLBCSharp.IrisWP
