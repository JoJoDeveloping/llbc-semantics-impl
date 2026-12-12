import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedFinal

/-!
# Stage 1b Nested Call Assembly & Execution Soundness (`StmtSoundNestedExec`)

Completes Stage 1b nested call soundness (`symEvalStmt_call_nested_sound` and
`symEvalStmt_call_flat_in_nested_sound` over `OwnStateNestedBaseFrameAt` and
`NestedReorgBaseWF`) plus `box_leak_mut_wellShapedNested2Sig` /
`box_leak_mut_retNestedChildMatchesErase`.

1. **Section 1**: `outActiveParent_unique_dataTys`, `NestedResCtx` call-extension construction,
   `buildNestedAbsList` → `OwnAbsListNested` assembly (`funSpecPostNested_rs_to_ownAbsList`),
   and the flat-callee bridge (`nestedInnerRegionsOf = []` → `OwnAbsListNested`).
2. **Section 2**: `OwnIntermNested`, `evalArgs_lwp_nested_sound`, `stmt_assign_nested_finish`,
   and post-call `NestedReorgBaseWF` preservation (`callSymbolic_nested_wf`).
3. **Section 3**: `symEvalStmt_call_nested_sound`, `symEvalStmt_call_flat_in_nested_sound`,
   and `box_leak_mut_wellShapedNested2Sig` / `box_leak_mut_retNestedChildMatchesErase`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure `outerChildDataTysAt` Alignment & `OwnAbsListNested` Assembly -/

section NestedAbsAssembly

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nodup_eraseDups {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α), xs.eraseDups.Nodup :=
  list_nodup_eraseDups

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mem_eraseDups_iff {α : Type _} [BEq α] [LawfulBEq α] {x : α} {xs : List α} :
    x ∈ xs.eraseDups ↔ x ∈ xs :=
  List.mem_eraseDups

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem outerRegionsOfInnerTys_nodup (paramTys : List Ty) (retTy : Ty) (r : RegionVar) :
    (outerRegionsOfInnerTys paramTys retTy r).Nodup := by
  dsimp only [outerRegionsOfInnerTys, outerRegionsOfInner]
  exact list_nodup_eraseDups _

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem collectNestedOuterRegions_mem_of_nestedMutInnerDataTysForOuter {ρ_out r : RegionVar} :
    ∀ {τ : Ty}, (Ty.nestedMutInnerDataTysForOuter ρ_out r τ).isEmpty = Bool.false →
      ρ_out ∈ τ.collectNestedOuterRegions r
  | .pair τ₀ τ₁, h => by
    dsimp only [Ty.nestedMutInnerDataTysForOuter] at h
    dsimp only [Ty.collectNestedOuterRegions]
    rw [mem_eraseDups_iff]
    cases h₀ : (Ty.nestedMutInnerDataTysForOuter ρ_out r τ₀).isEmpty with
    | false => exact List.mem_append_left _ (collectNestedOuterRegions_mem_of_nestedMutInnerDataTysForOuter h₀)
    | true =>
      have h0_nil : Ty.nestedMutInnerDataTysForOuter ρ_out r τ₀ = [] := List.isEmpty_iff.mp h₀
      rw [h0_nil, List.nil_append] at h
      exact List.mem_append_right _ (collectNestedOuterRegions_mem_of_nestedMutInnerDataTysForOuter h)
  | .refMut ρ' τ_in, h => by
    dsimp only [Ty.nestedMutInnerDataTysForOuter] at h
    by_cases hcond : (ρ' == ρ_out && ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · simp only [hcond, ↓reduceIte] at h
      have h1 : ρ' = ρ_out := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1.1.1
      have h2 : (ρ' != r) = Bool.true := by
        simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.1.2
      have h3 : τ_in.hasBorrows = Bool.true := by
        simp only [Bool.and_eq_true] at hcond; exact hcond.1.1.2
      have h4 : τ_in.flatMut = Bool.true := by
        simp only [Bool.and_eq_true] at hcond; exact hcond.1.2
      have h5 : τ_in.containsRegion r = Bool.true := by
        simp only [Bool.and_eq_true] at hcond; exact hcond.2
      subst h1
      dsimp only [Ty.collectNestedOuterRegions]
      simp only [h2, h3, h4, h5, Bool.and_self, ↓reduceIte]
      rw [mem_eraseDups_iff]
      exact List.mem_cons_self
    · have hcf : (ρ' == ρ_out && ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.false :=
        Bool.eq_false_iff.mpr hcond
      simp [hcf] at h
  | .bool, h | .int, h | .unit, h | .rawPtr _, h | .sum _ _, h | .ref _ _, h | .unsafeCell _, h
  | .adt _, h => by simp [Ty.nestedMutInnerDataTysForOuter] at h

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedMutInnerDataTysForOuter_mem_allRegions {ρ_out r : RegionVar} :
    ∀ {τ : Ty}, (Ty.nestedMutInnerDataTysForOuter ρ_out r τ).isEmpty = Bool.false →
      ρ_out ∈ τ.allRegions
  | .pair τ₀ τ₁, h => by
    dsimp only [Ty.nestedMutInnerDataTysForOuter] at h
    cases h₀ : (Ty.nestedMutInnerDataTysForOuter ρ_out r τ₀).isEmpty with
    | false => exact List.mem_append_left _ (nestedMutInnerDataTysForOuter_mem_allRegions h₀)
    | true =>
      have h0_nil : Ty.nestedMutInnerDataTysForOuter ρ_out r τ₀ = [] := List.isEmpty_iff.mp h₀
      rw [h0_nil, List.nil_append] at h
      exact List.mem_append_right _ (nestedMutInnerDataTysForOuter_mem_allRegions h)
  | .refMut ρ' τ_in, h => by
    dsimp only [Ty.nestedMutInnerDataTysForOuter] at h
    by_cases hcond : (ρ' == ρ_out && ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · have h1 : ρ' = ρ_out := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1.1.1
      subst h1; exact List.mem_cons_self
    · simp [Bool.eq_false_iff.mpr hcond] at h
  | .bool, h | .int, h | .unit, h | .rawPtr _, h | .sum _ _, h | .ref _ _, h | .unsafeCell _, h
  | .adt _, h => by simp [Ty.nestedMutInnerDataTysForOuter] at h

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem sum_length_nestedMutInnerDataTysForOuter_ge {r : RegionVar} {retTy : Ty}
    {outers : List RegionVar}
    (hcover : ∀ ρ_out, (Ty.nestedMutInnerDataTysForOuter ρ_out r retTy).isEmpty = Bool.false →
      ρ_out ∈ outers) :
    (retTy.nestedMutInnerDataTysAt r).length ≤
      (outers.flatMap (fun ρ_out => Ty.nestedMutInnerDataTysForOuter ρ_out r retTy)).length := by
  induction retTy generalizing outers with
  | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
    simp [Ty.nestedMutInnerDataTysAt]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    have hc₀ : ∀ ρ_out, (Ty.nestedMutInnerDataTysForOuter ρ_out r τ₀).isEmpty = Bool.false → ρ_out ∈ outers := by
      intro ρ_out h0
      apply hcover
      dsimp only [Ty.nestedMutInnerDataTysForOuter]
      cases hne0 : Ty.nestedMutInnerDataTysForOuter ρ_out r τ₀ with
      | nil => simp [hne0] at h0
      | cons _ _ => simp
    have hc₁ : ∀ ρ_out, (Ty.nestedMutInnerDataTysForOuter ρ_out r τ₁).isEmpty = Bool.false → ρ_out ∈ outers := by
      intro ρ_out h1
      apply hcover
      dsimp only [Ty.nestedMutInnerDataTysForOuter]
      cases hne1 : Ty.nestedMutInnerDataTysForOuter ρ_out r τ₁ with
      | nil => simp [hne1] at h1
      | cons _ _ => simp
    have hsum_pair :
        (outers.flatMap (fun ρ_out => Ty.nestedMutInnerDataTysForOuter ρ_out r (τ₀.pair τ₁))).length =
        (outers.flatMap (fun ρ_out => Ty.nestedMutInnerDataTysForOuter ρ_out r τ₀)).length +
        (outers.flatMap (fun ρ_out => Ty.nestedMutInnerDataTysForOuter ρ_out r τ₁)).length := by
      clear hc₀ hc₁ hcover ih₀ ih₁
      induction outers with
      | nil => simp
      | cons a rest ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.length_append,
          List.length_append, List.length_append]
        change (Ty.nestedMutInnerDataTysForOuter a r τ₀ ++ Ty.nestedMutInnerDataTysForOuter a r τ₁).length +
          (rest.flatMap (fun ρ_out => Ty.nestedMutInnerDataTysForOuter ρ_out r (τ₀.pair τ₁))).length = _
        rw [List.length_append, ih]
        omega
    rw [hsum_pair]
    dsimp only [Ty.nestedMutInnerDataTysAt]
    rw [List.length_append]
    exact Nat.add_le_add (ih₀ hc₀) (ih₁ hc₁)
  | refMut ρ' τ_in =>
    by_cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · cases hgb : giveBackDataTy? [r] τ_in with
      | none =>
        simp [Ty.nestedMutInnerDataTysAt, hcond, hgb]
      | some dty =>
        have hmem : ρ' ∈ outers := by
          apply hcover
          simp [Ty.nestedMutInnerDataTysForOuter, hcond, hgb]
        clear hcover
        have hc_le : ∀ (xs : List RegionVar), ρ' ∈ xs →
            (Ty.nestedMutInnerDataTysAt r (.refMut ρ' τ_in)).length ≤
              (xs.flatMap (fun ρ_out => Ty.nestedMutInnerDataTysForOuter ρ_out r (.refMut ρ' τ_in))).length := by
          intro xs hx
          induction xs with
          | nil => cases hx
          | cons x xs ihx =>
            simp only [List.flatMap_cons, List.length_append]
            rcases List.mem_cons.mp hx with rfl | hx'
            · dsimp only [Ty.nestedMutInnerDataTysAt, Ty.nestedMutInnerDataTysForOuter]
              simp only [beq_self_eq_true, Bool.true_and, hcond, ↓reduceIte]
              omega
            · have := ihx hx'; omega
        exact hc_le outers hmem
    · have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.false :=
        Bool.eq_false_iff.mpr hcond
      dsimp only [Ty.nestedMutInnerDataTysAt]
      rw [hcf]
      simp

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flatMap_length_ge_of_mem {α β : Type _} {f : α → List β} {xs : List α}
    (hnd : xs.Nodup) {ys : List α} (hsub : ∀ y ∈ ys, y ∈ xs) (hy_nd : ys.Nodup) :
    (ys.flatMap f).length ≤ (xs.flatMap f).length := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.nodup_cons] at hy_nd
    simp only [List.flatMap_cons, List.length_append]
    have hy_in : y ∈ xs := hsub y List.mem_cons_self
    have hsplit := List.mem_iff_append.mp hy_in
    rcases hsplit with ⟨xs₀, xs₁, rfl⟩
    have hnd_sub : (xs₀ ++ xs₁).Nodup := by
      have := List.nodup_append.mp hnd
      have hnd1 := (List.nodup_cons.mp this.2.1).2
      exact List.nodup_append.mpr ⟨this.1, hnd1, fun a ha b hb heq =>
        this.2.2 a ha b (List.mem_cons_of_mem _ hb) heq⟩
    have hsub' : ∀ z ∈ ys, z ∈ xs₀ ++ xs₁ := fun z hz => by
      have hz_in := hsub z (List.mem_cons_of_mem _ hz)
      rcases List.mem_append.mp hz_in with h0 | h1
      · exact List.mem_append_left _ h0
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · exact False.elim (hy_nd.1 hz)
        · exact List.mem_append_right _ h1'
    have hrec := ih hnd_sub hsub' hy_nd.2
    have hlen_xs : ((xs₀ ++ y :: xs₁).flatMap f).length =
        (f y).length + ((xs₀ ++ xs₁).flatMap f).length := by
      simp [List.flatMap_append, List.flatMap_cons, List.length_append]; omega
    rw [hlen_xs]
    exact Nat.add_le_add_left hrec _

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flatMap_length_le_of_le {α β : Type _} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, (f x).length ≤ (g x).length) →
      (xs.flatMap f).length ≤ (xs.flatMap g).length
  | [], _ => Nat.le_refl 0
  | x :: xs, hle => by
    simp only [List.flatMap_cons, List.length_append]
    exact Nat.add_le_add (hle x List.mem_cons_self)
      (flatMap_length_le_of_le fun y hy => hle y (List.mem_cons_of_mem _ hy))

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flatMap_length_strict_of_extra {α β : Type _} {f g : α → List β} {xs : List α}
    (hle : ∀ x ∈ xs, (f x).length ≤ (g x).length)
    {x₀ : α} (hx₀ : x₀ ∈ xs) (hgt : (f x₀).length < (g x₀).length) :
    (xs.flatMap f).length < (xs.flatMap g).length := by
  induction xs with
  | nil => cases hx₀
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hx₀ with rfl | hx'
    · have hrest : (xs.flatMap f).length ≤ (xs.flatMap g).length :=
        flatMap_length_le_of_le fun y hy => hle y (List.mem_cons_of_mem _ hy)
      omega
    · have h0 := hle x List.mem_cons_self
      have hrec := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) hx'
      omega

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem outActiveParent_unique_dataTys (fd : FunDecl)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (_hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions) :
    ∀ {r ρ_out : RegionVar},
      r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy →
      ρ_out ∈ outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r →
      ρ_out ∈ fd.regions →
      fd.outerChildDataTysAt ρ_out = Ty.nestedMutInnerDataTysForOuter ρ_out r fd.retTy := by
  intro r ρ_out hr hρ_out hρ_out_reg
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
  let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
  have hne_ni : nestedInner ≠ [] := fun h => by change r ∈ nestedInner at hr; rw [h] at hr; cases hr
  have halign_eq :
      (((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).flatMap
        (outerChildDataTysSig fd.regions paramTys fd.retTy)) =
        fd.retTy.nestedMutInnerDataTysAt r :=
    wellShapedNested2Sig_outerChildDataTys_eq hne_ni hws2 hr
  have hcover : ∀ ρ', (Ty.nestedMutInnerDataTysForOuter ρ' r fd.retTy).isEmpty = Bool.false →
      ρ' ∈ (outerOf r).filter (fun ρ' => fd.regions.contains ρ') := by
    intro ρ' hne'
    have hmem_o : ρ' ∈ outerOf r := by
      dsimp only [outerOf, outerRegionsOfInnerTys, outerRegionsOfInner]
      rw [mem_eraseDups_iff]
      exact List.mem_append_right _ (collectNestedOuterRegions_mem_of_nestedMutInnerDataTysForOuter hne')
    exact List.mem_filter.mpr ⟨hmem_o, (wellShapedNested2Sig_outer_closed hne_ni hws2 hr ρ' hmem_o).1⟩
  have hge_for_outer : ∀ ρ' ∈ (outerOf r).filter (fun ρ' => fd.regions.contains ρ'),
      (Ty.nestedMutInnerDataTysForOuter ρ' r fd.retTy).length ≤ (fd.outerChildDataTysAt ρ').length := by
    intro ρ' hρ'
    have hρ'_mem : r ∈ nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ') := by
      refine List.mem_filter.mpr ⟨hr, ?_⟩
      exact decide_eq_true (List.mem_filter.mp hρ').1
    obtain ⟨xs₀, xs₁, hsplit⟩ := List.mem_iff_append.mp hρ'_mem
    dsimp only [FunDecl.outerChildDataTysAt]
    change (Ty.nestedMutInnerDataTysForOuter ρ' r fd.retTy).length ≤
      ((nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ')).flatMap
        (fun ρ_in => Ty.nestedMutInnerDataTysForOuter ρ' ρ_in fd.retTy)).length
    rw [hsplit, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append]
    omega
  have hnot_gt : ∀ ρ' ∈ (outerOf r).filter (fun ρ' => fd.regions.contains ρ'),
      ¬ (Ty.nestedMutInnerDataTysForOuter ρ' r fd.retTy).length < (fd.outerChildDataTysAt ρ').length := by
    intro ρ' hρ' hlt
    have hstrict := flatMap_length_strict_of_extra hge_for_outer hρ' hlt
    have hchild_eq : ∀ ρ', outerChildDataTysSig fd.regions paramTys fd.retTy ρ' = fd.outerChildDataTysAt ρ' :=
      fun _ => rfl
    have heq_len : (((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).flatMap
        fd.outerChildDataTysAt).length = (fd.retTy.nestedMutInnerDataTysAt r).length := by
      have hl := congrArg List.length halign_eq
      have hfm : (List.filter (fun ρ' => fd.regions.contains ρ') (outerOf r)).flatMap
          (outerChildDataTysSig fd.regions paramTys fd.retTy) =
          (List.filter (fun ρ' => fd.regions.contains ρ') (outerOf r)).flatMap fd.outerChildDataTysAt := rfl
      rw [hfm] at hl; exact hl
    have hsum_ge := sum_length_nestedMutInnerDataTysForOuter_ge hcover
    omega
  have hρ_out_f : ρ_out ∈ (outerOf r).filter (fun ρ' => fd.regions.contains ρ') :=
    List.mem_filter.mpr ⟨hρ_out, decide_eq_true hρ_out_reg⟩
  have hlen_eq : (Ty.nestedMutInnerDataTysForOuter ρ_out r fd.retTy).length =
      (fd.outerChildDataTysAt ρ_out).length := by
    have h1 := hge_for_outer ρ_out hρ_out_f
    have h2 := hnot_gt ρ_out hρ_out_f
    omega
  have hρ_out_mem : r ∈ nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ_out) :=
    List.mem_filter.mpr ⟨hr, decide_eq_true hρ_out⟩
  have hsplit := List.mem_iff_append.mp hρ_out_mem
  rcases hsplit with ⟨xs₀, xs₁, hsplit_eq⟩
  have hbody : fd.outerChildDataTysAt ρ_out =
      (xs₀.flatMap (fun ρ_in => Ty.nestedMutInnerDataTysForOuter ρ_out ρ_in fd.retTy)) ++
        Ty.nestedMutInnerDataTysForOuter ρ_out r fd.retTy ++
        (xs₁.flatMap (fun ρ_in => Ty.nestedMutInnerDataTysForOuter ρ_out ρ_in fd.retTy)) := by
    dsimp only [FunDecl.outerChildDataTysAt]
    change ((nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ_out)).flatMap
      (fun ρ_in => Ty.nestedMutInnerDataTysForOuter ρ_out ρ_in fd.retTy)) = _
    rw [hsplit_eq, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [hbody, List.length_append, List.length_append] at hlen_eq
  have h0_nil : xs₀.flatMap (fun ρ_in => Ty.nestedMutInnerDataTysForOuter ρ_out ρ_in fd.retTy) = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  have h1_nil : xs₁.flatMap (fun ρ_in => Ty.nestedMutInnerDataTysForOuter ρ_out ρ_in fd.retTy) = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  rw [hbody, h0_nil, h1_nil, List.nil_append, List.append_nil]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem lookupRegionAbsId?_of_nodup_zip {rs : List RegionVar} {ids : List AbsId}
    (hnd : rs.Nodup) (hlen : ids.length = rs.length) :
    ∀ i (hi : i < rs.length),
      lookupRegionAbsId? (ids.zip rs) rs[i] = some (ids[i]'(by omega)) := by
  induction rs generalizing ids with
  | nil => intro i hi; cases hi
  | cons r rs ih =>
    cases ids with
    | nil => simp at hlen
    | cons id ids =>
      simp only [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro i hi
      cases i with
      | zero =>
        simp [lookupRegionAbsId?, List.zip_cons_cons]
      | succ j =>
        have hj : j < rs.length := Nat.lt_of_succ_lt_succ hi
        have hne : rs[j] ≠ r := fun h => hnd.1 (h ▸ List.getElem_mem hj)
        have hbeq : (r == rs[j]) = Bool.false := beq_false_of_ne (Ne.symm hne)
        change lookupRegionAbsId? ((id, r) :: ids.zip rs) rs[j] = some ids[j]
        simp only [lookupRegionAbsId?, List.findSome?, hbeq]
        exact ih hnd.2 hlen j hj

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedInnerRegionsOf_nodup (regions : List RegionVar) (paramTys : List Ty) (retTy : Ty)
    (hnd : regions.Nodup) : (nestedInnerRegionsOf regions paramTys retTy).Nodup :=
  list_nodup_filter _ hnd

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem lookupRegionAbsId?_mem_getD {rs : List RegionVar} {ids : List AbsId}
    (hnd : rs.Nodup) (hlen : ids.length = rs.length) {r : RegionVar} (hr : r ∈ rs) :
    ∃ id ∈ ids, (lookupRegionAbsId? (ids.zip rs) r).getD 0 = id ∧
      lookupRegionAbsId? (ids.zip rs) r = some id := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hlk := lookupRegionAbsId?_of_nodup_zip hnd hlen i hi
  exact ⟨ids[i]'(by omega), List.getElem_mem (by omega), by simp [hlk], hlk⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem nodup_getElem_inj {α : Type _} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i] = xs[j] → i = j
  | [], _, _, _, hi, _, _ => by cases hi
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    simp only [List.nodup_cons] at hnd
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact False.elim (hnd.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    simp only [List.nodup_cons] at hnd
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact False.elim (hnd.1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    simp only [List.nodup_cons] at hnd
    exact congrArg Nat.succ (nodup_getElem_inj hnd.2 (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) heq)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem lookupRegionAbsId?_inj_of_nodup {rs : List RegionVar} {ids : List AbsId}
    (hnd_r : rs.Nodup) (hnd_id : ids.Nodup) (hlen : ids.length = rs.length)
    {r₁ r₂ : RegionVar} (h1 : r₁ ∈ rs) (h2 : r₂ ∈ rs)
    (heq : (lookupRegionAbsId? (ids.zip rs) r₁).getD 0 = (lookupRegionAbsId? (ids.zip rs) r₂).getD 0) :
    r₁ = r₂ := by
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp h2
  have hlk₁ := lookupRegionAbsId?_of_nodup_zip hnd_r hlen i₁ hi₁
  have hlk₂ := lookupRegionAbsId?_of_nodup_zip hnd_r hlen i₂ hi₂
  rw [hlk₁, hlk₂, Option.getD_some, Option.getD_some] at heq
  have hi_eq : i₁ = i₂ := nodup_getElem_inj hnd_id (by omega) (by omega) heq
  subst hi_eq; rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerRegionsOfInnerTys_eq_filter {paramTys : List Ty} {retTy : Ty} {r : RegionVar} :
    outerRegionsOfInner (paramTys.map (fun τ => ("", τ))) retTy r =
      outerRegionsOfInnerTys paramTys retTy r := rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem isNestedInnerRegion_eq_tys {paramTys : List Ty} {retTy : Ty} {r : RegionVar} :
    isNestedInnerRegion (paramTys.map (fun τ => ("", τ))) retTy r =
      isNestedInnerRegion (paramTys.map (fun τ => ("", τ))) retTy r := rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem pairRegionsWithNestedBacks_mem_backs {regions nestedInner : List RegionVar}
    {backs : List (BackClosure Eff)} :
    ∀ {r b_pipe b_main}, (r, Bool.true, [b_pipe, b_main]) ∈ pairRegionsWithNestedBacks regions nestedInner backs →
      ∃ i, i < regions.length ∧ regions[i]? = some r ∧ nestedInner.contains r = Bool.true := by
  induction regions generalizing backs with
  | nil => intro r b_pipe b_main hm; cases hm
  | cons r₀ rs ih =>
    intro r b_pipe b_main hm
    dsimp only [pairRegionsWithNestedBacks] at hm
    by_cases hn : nestedInner.contains r₀ = Bool.true
    · simp only [hn, ↓reduceIte] at hm
      cases backs with
      | nil => cases hm
      | cons b0 rest =>
        cases rest with
        | nil => cases hm
        | cons b1 rest' =>
          rcases List.mem_cons.mp hm with heq | hm'
          · cases heq; exact ⟨0, by simp, rfl, hn⟩
          · obtain ⟨i, hi, hg, hc⟩ := ih hm'
            exact ⟨i + 1, by simp [hi], by simpa using hg, hc⟩
    · have hnf : nestedInner.contains r₀ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hm
      cases backs with
      | nil => cases hm
      | cons b0 rest =>
        rcases List.mem_cons.mp hm with heq | hm'
        · cases heq
        · obtain ⟨i, hi, hg, hc⟩ := ih hm'
          exact ⟨i + 1, by simp [hi], by simpa using hg, hc⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem filter_cons_true {α : Type _} (p : α → Bool) (a : α) (l : List α)
    (h : p a = Bool.true) : (a :: l).filter p = a :: l.filter p := by
  simp [h]

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem pairRegionsWithNestedBacks_spec {regions nestedInner : List RegionVar} :
    ∀ {backs : List (BackClosure Eff)},
      backs.length = regions.length + (regions.filter (fun r => nestedInner.contains r)).length →
      (pairRegionsWithNestedBacks regions nestedInner backs).map Prod.fst = regions ∧
      ∀ r ∈ regions,
        if nestedInner.contains r then
          ∃ b_pipe b_main, (r, Bool.true, [b_pipe, b_main]) ∈ pairRegionsWithNestedBacks regions nestedInner backs
        else
          ∃ b_main, (r, Bool.false, [b_main]) ∈ pairRegionsWithNestedBacks regions nestedInner backs := by
  induction regions with
  | nil => intro backs _; exact ⟨rfl, fun r hr => by cases hr⟩
  | cons r₀ rs ih =>
    intro backs hlen
    by_cases hn : nestedInner.contains r₀ = Bool.true
    · have hf : ((r₀ :: rs).filter (fun r => nestedInner.contains r)).length =
          1 + (rs.filter (fun r => nestedInner.contains r)).length := by
        rw [filter_cons_true _ _ _ hn, List.length_cons, Nat.add_comm]
      rw [List.length_cons, hf] at hlen
      cases backs with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons b_pipe rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
        | cons b_main backs' =>
          have hlen' : backs'.length = rs.length + (rs.filter (fun r => nestedInner.contains r)).length := by
            simp only [List.length_cons] at hlen; omega
          obtain ⟨hmap, hmem⟩ := ih hlen'
          dsimp only [pairRegionsWithNestedBacks]
          simp only [hn, ↓reduceIte]
          refine ⟨by simp [hmap], fun r hr => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hr'
          · simp only [hn, ↓reduceIte]
            exact ⟨b_pipe, b_main, List.mem_cons_self⟩
          · have hrec := hmem r hr'
            by_cases hnr : nestedInner.contains r = Bool.true
            · simp only [hnr, ↓reduceIte] at hrec ⊢
              obtain ⟨bp, bm, hbm⟩ := hrec
              exact ⟨bp, bm, List.mem_cons_of_mem _ hbm⟩
            · have hnrf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hnr
              simp only [hnrf, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
              obtain ⟨bm, hbm⟩ := hrec
              exact ⟨bm, List.mem_cons_of_mem _ hbm⟩
    · have hnf : nestedInner.contains r₀ = Bool.false := Bool.eq_false_iff.mpr hn
      have hf : ((r₀ :: rs).filter (fun r => nestedInner.contains r)).length =
          (rs.filter (fun r => nestedInner.contains r)).length := by
        rw [List.filter_cons, ite_eq_right (by intro h; exact absurd h hn)]
      rw [List.length_cons, hf] at hlen
      cases backs with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons b_main backs' =>
        have hlen' : backs'.length = rs.length + (rs.filter (fun r => nestedInner.contains r)).length := by
          simp only [List.length_cons] at hlen; omega
        obtain ⟨hmap, hmem⟩ := ih hlen'
        dsimp only [pairRegionsWithNestedBacks]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp [hmap], fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr'
        · simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨b_main, List.mem_cons_self⟩
        · have hrec := hmem r hr'
          by_cases hnr : nestedInner.contains r = Bool.true
          · simp only [hnr, ↓reduceIte] at hrec ⊢
            obtain ⟨bp, bm, hbm⟩ := hrec
            exact ⟨bp, bm, List.mem_cons_of_mem _ hbm⟩
          · have hnrf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hnr
            simp only [hnrf, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
            obtain ⟨bm, hbm⟩ := hrec
            exact ⟨bm, List.mem_cons_of_mem _ hbm⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_activeBorrowMutTys_eq_nil_of_hasMutBorrows_false {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      τ.hasMutBorrows = Bool.false → ProjInput Ω r v τ vals projs →
      vals.flatMap activeBorrowMutTys = [] := by
  intro v τ vals projs hnm hpi
  induction hpi with
  | ignore _ | symProj _ _ _ _ _ => simp
  | shared _ => simp [activeBorrowMutTys]
  | sharedOpaque _ _ _ _ _ => split <;> simp [activeBorrowMutTys]
  | «mut» _ => simp [Ty.hasMutBorrows] at hnm
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
    simp [ih₀ hnm.1, ih₁ hnm.2]
  | sumLeft _ _ _ ih =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm; exact ih hnm.1
  | sumRight _ _ _ ih =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm; exact ih hnm.2
  | sharedNested _ hunf _ _ _ ih =>
    have hnil := ih (Ty.canUnfoldShared_hasMutBorrows_false hunf)
    simp only [List.flatMap_append, hnil, List.append_nil]
    split <;> simp [activeBorrowMutTys]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_loans_in_val {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs →
      ∀ p ∈ vals.flatMap activeBorrowMutTys, 1 ≤ v.countBorrowMut p.1 := by
  intro v τ vals projs hpi
  induction hpi with
  | ignore _ | shared _ | symProj _ _ _ _ _ =>
    intro p hp; cases hp
  | sharedOpaque _ _ _ _ _ =>
    intro p hp; split at hp <;> simp [activeBorrowMutTys] at hp
  | sharedNested _ hunf _ _ hinner _ =>
    intro p hp
    have hnil := projInput_activeBorrowMutTys_eq_nil_of_hasMutBorrows_false
      (Ty.canUnfoldShared_hasMutBorrows_false hunf) hinner
    simp only [List.flatMap_append, hnil, List.append_nil] at hp
    split at hp <;> simp [activeBorrowMutTys] at hp
  | «mut» _ =>
    intro p hp
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, activeBorrowMutTys,
      List.mem_singleton] at hp
    rw [hp]; simp [Val.countBorrowMut]
  | pair _ _ ih₀ ih₁ =>
    intro p hp
    simp only [List.flatMap_append, List.mem_append] at hp
    rcases hp with hp | hp
    · exact Nat.le_trans (ih₀ p hp) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ih₁ p hp) (Nat.le_add_left _ _)
  | sumLeft _ _ _ ih | sumRight _ _ _ ih =>
    intro p hp; exact ih p hp

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputNested_loans_in_val {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      (∀ p ∈ dir.flatMap activeBorrowMutTys, 1 ≤ v.countBorrowMut p.1) ∧
      (∀ p ∈ pipe, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r] ∧ 1 ≤ v.countBorrowMut ℓ) := by
  intro allowAny v τ dir nest projs pipe hpi
  induction hpi with
  | base h =>
    exact ⟨projInput_loans_in_val h, fun p hp => by cases hp⟩
  | symProjInner _ _ _ =>
    exact ⟨(fun p hp => by cases hp), (fun p hp => by cases hp)⟩
  | pair _ _ ih₀ ih₁ =>
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp only [List.flatMap_append, List.mem_append] at hp
      rcases hp with hp | hp
      · exact Nat.le_trans (ih₀.1 p hp) (Nat.le_add_right _ _)
      · exact Nat.le_trans (ih₁.1 p hp) (Nat.le_add_left _ _)
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨ℓ, τ_in, rfl, hc⟩ := ih₀.2 p hp
        exact ⟨ℓ, τ_in, rfl, Nat.le_trans hc (Nat.le_add_right _ _)⟩
      · obtain ⟨ℓ, τ_in, rfl, hc⟩ := ih₁.2 p hp
        exact ⟨ℓ, τ_in, rfl, Nat.le_trans hc (Nat.le_add_left _ _)⟩
  | sumLeft _ _ _ ih | sumRight _ _ _ ih =>
    exact ⟨fun p hp => ih.1 p hp, fun p hp => ih.2 p hp⟩
  | @mutNested _ ℓ _ ρ' τ_in _ _ _ _ _ _ _ _ ih =>
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · by_cases heq : (r == ρ') = Bool.true
      · simp only [heq, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          activeBorrowMutTys, List.mem_singleton] at hp
        subst hp; simp [Val.countBorrowMut]
      · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
    · by_cases hcond : (r != ρ' && Ty.containsRegion r τ_in) = Bool.true
      · simp only [hcond, ↓reduceIte, List.singleton_append, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨_, _, rfl, by simp [Val.countBorrowMut]⟩
        · obtain ⟨ℓ', τ', rfl, hc⟩ := ih.2 p hp'
          exact ⟨ℓ', τ', rfl, by dsimp only [Val.countBorrowMut]; omega⟩
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at hp; cases hp

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputsNested_loans_in_argVals {Ω : State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      (∀ p ∈ dir.flatMap activeBorrowMutTys, 1 ≤ (vs.map (·.countBorrowMut p.1)).sum) ∧
      (∀ p ∈ pipe, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r] ∧ 1 ≤ (vs.map (·.countBorrowMut ℓ)).sum) := by
  intro vs τs dir nest projs pipe hpis
  induction hpis with
  | nil => simp
  | cons hhead _ ih =>
    have hh := projInputNested_loans_in_val hhead
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp only [List.flatMap_append, List.mem_append] at hp
      rcases hp with hp | hp
      · simp only [List.map_cons, List.sum_cons]
        exact Nat.le_trans (hh.1 p hp) (Nat.le_add_right _ _)
      · simp only [List.map_cons, List.sum_cons]
        exact Nat.le_trans (ih.1 p hp) (Nat.le_add_left _ _)
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨ℓ, τ_in, rfl, hc⟩ := hh.2 p hp
        exact ⟨ℓ, τ_in, rfl, by simp only [List.map_cons, List.sum_cons]; exact Nat.le_trans hc (Nat.le_add_right _ _)⟩
      · obtain ⟨ℓ, τ_in, rfl, hc⟩ := ih.2 p hp
        exact ⟨ℓ, τ_in, rfl, by simp only [List.map_cons, List.sum_cons]; exact Nat.le_trans hc (Nat.le_add_left _ _)⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem nestedChildEraseOk_llbcNestedPendingLoansAt {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val},
      τ.nestedChildEraseOk r = Bool.true →
      ∀ p ∈ llbcNestedPendingLoansAt r τ v,
        isNestedMutSlot p.2 = Bool.true ∧ p.2.containsRegion r = Bool.true ∧
        giveBackDataTy? [r] p.2 = some (eraseTyData p.2) := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
    intro v _ p hp
    cases v <;> simp [llbcNestedPendingLoansAt] at hp
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hok p hp
    simp only [Ty.nestedChildEraseOk, Bool.and_eq_true] at hok
    cases v with
    | pair v₀ v₁ =>
      simp only [llbcNestedPendingLoansAt] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ih₀ hok.1 p hp
      · exact ih₁ hok.2 p hp
    | lit _ | rawPtr _ _ | bot _ | left _ _ | right _ _ | loanMut _ _ | loanShr _ _
    | borrowMut _ _ | borrowShr _ | borrowRes _ | ptr _ | loc _ _
    | unsafeCell _ _ _ | adt _ _ _ _ | unsafeCellShr _ _ _ | adtShr _ _ _ =>
      simp [llbcNestedPendingLoansAt] at hp
  | refMut ρ' τ_in =>
    intro v hok p hp
    cases v with
    | borrowMut ℓ_pl _ =>
      dsimp only [llbcNestedPendingLoansAt] at hp
      cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) with
      | true =>
        simp only [hcond, ↓reduceIte, List.mem_singleton] at hp; subst hp
        simp only [Bool.and_eq_true] at hcond
        have hnm : isNestedMutSlot τ_in = Bool.true := by
          simp [isNestedMutSlot, hcond.1.1.2, Ty.flatMut_imp_nestedMutShapeOk hcond.1.2]
        have hcb : (τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true := by
          simp [hcond.1.1.2, hcond.1.2, hcond.2]
        dsimp only [Ty.nestedChildEraseOk] at hok
        simp only [hcb, ↓reduceIte, beq_iff_eq] at hok
        exact ⟨hnm, hcond.2, hok⟩
      | false =>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
    | lit _ | rawPtr _ _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _ | loanShr _ _
    | borrowShr _ | borrowRes _ | ptr _ | loc _ _
    | unsafeCell _ _ _ | adt _ _ _ _ | unsafeCellShr _ _ _ | adtShr _ _ _ =>
      simp [llbcNestedPendingLoansAt] at hp

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem length_le_flatMap_of_mem {α β : Type _} (f : α → List β) {a : α} :
    ∀ {xs : List α}, a ∈ xs → (f a).length ≤ (xs.flatMap f).length
  | [], ha => by cases ha
  | x :: xs, ha => by
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | ha'
    · omega
    · have := length_le_flatMap_of_mem f ha'; omega

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flatMap_length_ge_two_of_mem_nodup {α β : Type _} {f : α → List β} :
    ∀ {xs : List α}, xs.Nodup → ∀ {a b : α}, a ∈ xs → b ∈ xs → a ≠ b →
      (f a).length + (f b).length ≤ (xs.flatMap f).length
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, hnd, a, b, ha, hb, hne => by
    simp only [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact False.elim (hne rfl)
      · have hle := length_le_flatMap_of_mem f hb'; omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have hle := length_le_flatMap_of_mem f ha'; omega
      · exact @flatMap_length_ge_two_of_mem_nodup α β f xs hnd.2 a b ha' hb' hne |> fun h => by omega

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem activeMuts_unique_region_of_hws2 (fd : FunDecl)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    {muts : List RetMutLeafN}
    (_hmut_reg : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions)
    (hmut_noself : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false)
    (hmut_gb : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
        giveBackDataTy? [r] m.τ = some (eraseTyData m.τ))
    (houter_child : ∀ ρ_out r,
      Ty.nestedMutInnerDataTysForOuter ρ_out r fd.retTy =
        (muts.filter (fun m => m.ρ == ρ_out && m.ρ != r && isNestedMutSlot m.τ && m.τ.containsRegion r)).filterMap
          (fun m => giveBackDataTy? [r] m.τ)) :
    ∀ {m : RetMutLeafN} {r₁ r₂ : RegionVar},
      m ∈ muts →
      r₁ ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy →
      r₂ ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy →
      isNestedMutSlot m.τ = Bool.true →
      m.τ.containsRegion r₁ = Bool.true →
      m.τ.containsRegion r₂ = Bool.true →
      r₁ = r₂ := by
  intro m r₁ r₂ hm hr₁ hr₂ hnm hcr₁ hcr₂
  by_cases heq : r₁ = r₂
  · exact heq
  · exfalso
    let paramTys := fd.params.map Prod.snd
    let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
    let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
    have hne_ni : nestedInner ≠ [] := fun h => by change r₁ ∈ nestedInner at hr₁; rw [h] at hr₁; cases hr₁
    have hnd_reg : fd.regions.Nodup := wellShapedNested2Sig_nodup hne_ni hws2
    have hnd_ni : nestedInner.Nodup := nestedInnerRegionsOf_nodup _ _ _ hnd_reg
    have hne1 : m.ρ ≠ r₁ := fun h => by subst h; rw [hmut_noself m hm hnm] at hcr₁; cases hcr₁
    have hne2 : m.ρ ≠ r₂ := fun h => by subst h; rw [hmut_noself m hm hnm] at hcr₂; cases hcr₂
    have hgb1 := hmut_gb r₁ hr₁ m hm hnm hcr₁
    have hgb2 := hmut_gb r₂ hr₂ m hm hnm hcr₂
    have hpos_fun : ∀ r, m.ρ ≠ r → m.τ.containsRegion r = Bool.true →
        giveBackDataTy? [r] m.τ = some (eraseTyData m.τ) →
        0 < (Ty.nestedMutInnerDataTysForOuter m.ρ r fd.retTy).length := by
      intro r hner hcr hgb
      rw [houter_child m.ρ r]
      have hfil : m ∈ muts.filter (fun m' => m'.ρ == m.ρ && m'.ρ != r && isNestedMutSlot m'.τ && m'.τ.containsRegion r) := by
        refine List.mem_filter.mpr ⟨hm, ?_⟩
        simp [bne_iff_ne.mpr hner, hnm, hcr]
      obtain ⟨xs₀, xs₁, hsp⟩ := List.mem_iff_append.mp hfil
      rw [hsp, List.filterMap_append, List.filterMap_cons, hgb, List.length_append, List.length_cons]
      omega
    have hpos1 := hpos_fun r₁ hne1 hcr₁ hgb1
    have hpos2 := hpos_fun r₂ hne2 hcr₂ hgb2
    have hmem_outer : ∀ r, 0 < (Ty.nestedMutInnerDataTysForOuter m.ρ r fd.retTy).length →
        m.ρ ∈ outerOf r := by
      intro r hpos
      dsimp only [outerOf, outerRegionsOfInnerTys, outerRegionsOfInner]
      rw [mem_eraseDups_iff]
      refine List.mem_append_right _ (collectNestedOuterRegions_mem_of_nestedMutInnerDataTysForOuter ?_)
      cases hne_l : Ty.nestedMutInnerDataTysForOuter m.ρ r fd.retTy with
      | nil => simp [hne_l] at hpos
      | cons _ _ => rfl
    have ho1 : m.ρ ∈ outerOf r₁ := hmem_outer r₁ hpos1
    have ho2 : m.ρ ∈ outerOf r₂ := hmem_outer r₂ hpos2
    have hm_reg : m.ρ ∈ fd.regions :=
      List.contains_iff_mem.mp (wellShapedNested2Sig_outer_closed hne_ni hws2 hr₁ m.ρ ho1).1
    have huniq := outActiveParent_unique_dataTys fd hws2 hret_regs hr₁ ho1 hm_reg
    have hsum := @flatMap_length_ge_two_of_mem_nodup RegionVar DataTy
      (fun ρ_in => Ty.nestedMutInnerDataTysForOuter m.ρ ρ_in fd.retTy)
      (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains m.ρ))
      (list_nodup_filter _ hnd_ni) r₁ r₂
      (List.mem_filter.mpr ⟨hr₁, show (outerOf r₁).contains m.ρ = Bool.true from List.elem_iff.mpr ho1⟩)
      (List.mem_filter.mpr ⟨hr₂, show (outerOf r₂).contains m.ρ = Bool.true from List.elem_iff.mpr ho2⟩)
      heq
    have hlen_child : fd.outerChildDataTysAt m.ρ =
        (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains m.ρ)).flatMap
          (fun ρ_in => Ty.nestedMutInnerDataTysForOuter m.ρ ρ_in fd.retTy) := rfl
    rw [← hlen_child, huniq] at hsum
    omega

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem buildNestedAbsList_mem_classify
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    (hndR : regions.Nodup) (hndNI : nestedInner.Nodup)
    (hlenA : absIds.length = regions.length) (hlenP : pipeIds.length = nestedInner.length) :
    ∀ {A : RegionAbs},
      A ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs →
      (∃ r id_m, r ∈ regions ∧ ¬ nestedInner.contains r = Bool.true ∧
        lookupRegionAbsId? (absIds.zip regions) r = some id_m ∧
        A = { absId := id_m, regions := [r], vals := mainVals r, projs := mainProjs r, waitsOn := [],
              edgeOutTys := (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap
                (fun r_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, [])) }) ∨
      (∃ r id_m id_p, r ∈ nestedInner ∧ r ∈ regions ∧
        lookupRegionAbsId? (absIds.zip regions) r = some id_m ∧
        lookupRegionAbsId? (pipeIds.zip nestedInner) r = some id_p ∧
        (A = { absId := id_p, regions := [r], vals := pipeVals r, projs := pipeProjs r,
               waitsOn := (outerOf r).filterMap (lookupRegionAbsId? (absIds.zip regions)),
               edgeOutTys := [(id_m, [])] } ∨
         A = { absId := id_m, regions := [r], vals := mainVals r, projs := mainProjs r, waitsOn := [id_p] })) := by
  intro A hA
  dsimp only [buildNestedAbsList] at hA
  obtain ⟨r, hr_reg, hmem_r⟩ := List.mem_flatMap.mp hA
  obtain ⟨id_m, _, hget_m, hlk_m⟩ := lookupRegionAbsId?_mem_getD hndR hlenA hr_reg
  by_cases hn : nestedInner.contains r = Bool.true
  · have hr_ni : r ∈ nestedInner := List.contains_iff_mem.mp hn
    obtain ⟨id_p, _, hget_p, hlk_p⟩ := lookupRegionAbsId?_mem_getD hndNI hlenP hr_ni
    simp only [hn, ↓reduceIte, hget_m, hget_p, List.mem_cons] at hmem_r
    exact .inr ⟨r, id_m, id_p, hr_ni, hr_reg, hlk_m, hlk_p, by
      rcases hmem_r with rfl | hmem_r
      · exact .inl rfl
      · rcases hmem_r with rfl | h_nil
        · exact .inr rfl
        · cases h_nil⟩
  · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hn
    simp only [hnf, Bool.false_eq_true, ↓reduceIte, hget_m, List.mem_singleton] at hmem_r
    exact .inl ⟨r, id_m, hr_reg, hn, hlk_m, hmem_r⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem retTy_outerParent_props (fd : FunDecl)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    {muts : List RetMutLeafN}
    (_hmut_reg : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions)
    (hmut_noself : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false)
    (hmut_gb : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
        giveBackDataTy? [r] m.τ = some (eraseTyData m.τ))
    (houter_child : ∀ ρ_out r,
      Ty.nestedMutInnerDataTysForOuter ρ_out r fd.retTy =
        (muts.filter (fun m => m.ρ == ρ_out && m.ρ != r && isNestedMutSlot m.τ && m.τ.containsRegion r)).filterMap
          (fun m => giveBackDataTy? [r] m.τ)) :
    ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      let activeMuts := muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)
      (∀ m ∈ activeMuts, m.ρ ∈ outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r ∧
        m.ρ ∈ fd.regions ∧ m.ρ ≠ r ∧ giveBackDataTy? [r] m.τ = some (eraseTyData m.τ)) ∧
      (∀ ρ_p, (∃ m ∈ activeMuts, m.ρ = ρ_p) →
        (∀ m ∈ activeMuts, m.ρ = ρ_p) ∧
        ∀ ρ' ∈ (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r).filter (fun ρ' => fd.regions.contains ρ'),
          ρ' ≠ ρ_p → fd.outerChildDataTysAt ρ' = []) := by
  intro r hr
  let paramTys := fd.params.map Prod.snd
  let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
  have hrc := List.all_eq_true.mp hret_child _ hr
  simp only [Bool.and_eq_true] at hrc
  have houterActive_le : ((outerOf r).filter (fun ρ' =>
      fd.regions.contains ρ' && !(fd.retTy.nestedMutInnerDataTysForOuter ρ' r).isEmpty)).length ≤ 1 := by
    simpa [outerOf] using hrc.1.1.1.1
  have hmem_core : ∀ m ∈ muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r),
      m.ρ ∈ outerOf r ∧ m.ρ ∈ fd.regions ∧ m.ρ ≠ r ∧ giveBackDataTy? [r] m.τ = some (eraseTyData m.τ) := by
    intro m hm
    obtain ⟨hm_in, hcond⟩ := List.mem_filter.mp hm
    simp only [Bool.and_eq_true] at hcond
    have hne_ni : nestedInnerRegionsOf fd.regions paramTys fd.retTy ≠ [] :=
      fun h => by rw [h] at hr; cases hr
    have hner : m.ρ ≠ r := fun h => by subst h; rw [hmut_noself m hm_in hcond.1] at hcond; cases hcond.2
    have hgb := hmut_gb r hr m hm_in hcond.1 hcond.2
    have hmem_out : m.ρ ∈ outerOf r := by
      dsimp only [outerOf, outerRegionsOfInnerTys, outerRegionsOfInner]
      rw [mem_eraseDups_iff]
      refine List.mem_append_right _ (collectNestedOuterRegions_mem_of_nestedMutInnerDataTysForOuter ?_)
      rw [houter_child m.ρ r]
      have hfil : m ∈ muts.filter (fun m' => m'.ρ == m.ρ && m'.ρ != r && isNestedMutSlot m'.τ && m'.τ.containsRegion r) := by
        refine List.mem_filter.mpr ⟨hm_in, ?_⟩
        simp [bne_iff_ne.mpr hner, hcond.1, hcond.2]
      obtain ⟨xs₀, xs₁, hsp⟩ := List.mem_iff_append.mp hfil
      rw [hsp, List.filterMap_append, List.filterMap_cons, hgb]
      cases List.filterMap (fun m => giveBackDataTy? [r] m.τ) xs₀ <;> simp
    have hm_reg : m.ρ ∈ fd.regions :=
      List.contains_iff_mem.mp (wellShapedNested2Sig_outer_closed hne_ni hws2 hr m.ρ hmem_out).1
    exact ⟨hmem_out, hm_reg, hner, hgb⟩
  refine ⟨hmem_core, fun ρ_p ⟨m₀, hm₀, hρ₀⟩ => ?_⟩
  subst hρ₀
  have hmem_oa : ∀ m ∈ muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r),
      m.ρ ∈ (outerOf r).filter (fun ρ' =>
        fd.regions.contains ρ' && !(fd.retTy.nestedMutInnerDataTysForOuter ρ' r).isEmpty) := by
    intro m hm
    obtain ⟨hm_in, hcond⟩ := List.mem_filter.mp hm
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨ho, hreg, hner, hgb⟩ := hmem_core m hm
    refine List.mem_filter.mpr ⟨ho, ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨by simpa using hreg, ?_⟩
    rw [houter_child m.ρ r]
    have hfil : m ∈ muts.filter (fun m' => m'.ρ == m.ρ && m'.ρ != r && isNestedMutSlot m'.τ && m'.τ.containsRegion r) := by
      refine List.mem_filter.mpr ⟨hm_in, ?_⟩
      simp [bne_iff_ne.mpr hner, hcond.1, hcond.2]
    obtain ⟨xs₀, xs₁, hsp⟩ := List.mem_iff_append.mp hfil
    rw [hsp, List.filterMap_append, List.filterMap_cons, hgb]
    cases List.filterMap (fun m => giveBackDataTy? [r] m.τ) xs₀ <;> simp
  have hmem0 := hmem_oa m₀ hm₀
  have hall_eq : ∀ m ∈ muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r),
      m.ρ = m₀.ρ := fun m hm => by
    have hmem1 := hmem_oa m hm
    cases hoa : (outerOf r).filter (fun ρ' =>
        fd.regions.contains ρ' && !(fd.retTy.nestedMutInnerDataTysForOuter ρ' r).isEmpty) with
    | nil => rw [hoa] at hmem0; cases hmem0
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hoa, List.mem_singleton] at hmem0 hmem1
        exact hmem1.trans hmem0.symm
      | cons b rest' =>
        rw [hoa] at houterActive_le; simp at houterActive_le
  refine ⟨hall_eq, fun ρ' hρ' hne => ?_⟩
  obtain ⟨hρ'_o, hρ'_r⟩ := List.mem_filter.mp hρ'
  have hρ'_reg : ρ' ∈ fd.regions := by simpa using hρ'_r
  rw [outActiveParent_unique_dataTys fd hws2 hret_regs hr hρ'_o hρ'_reg]
  cases hne_e : (fd.retTy.nestedMutInnerDataTysForOuter ρ' r).isEmpty with
  | true => exact List.isEmpty_iff.mp hne_e
  | false =>
    exfalso
    have hmem' : ρ' ∈ (outerOf r).filter (fun ρ'' =>
        fd.regions.contains ρ'' && !(fd.retTy.nestedMutInnerDataTysForOuter ρ'' r).isEmpty) := by
      refine List.mem_filter.mpr ⟨hρ'_o, ?_⟩
      simp [hρ'_reg, hne_e]
    cases hoa : (outerOf r).filter (fun ρ'' =>
        fd.regions.contains ρ'' && !(fd.retTy.nestedMutInnerDataTysForOuter ρ'' r).isEmpty) with
    | nil => rw [hoa] at hmem'; cases hmem'
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hoa, List.mem_singleton] at hmem0 hmem'
        exact hne (hmem'.trans hmem0.symm)
      | cons b rest' =>
        rw [hoa] at houterActive_le; simp at houterActive_le

/-- Extended `NestedResCtx` for a Stage 1b nested call:
    - `resBor`: overrides caller `ctx.resBor ℓ` on active nested input borrow loans `inBorLoans` to `resBor (L' ℓ)`
    - `resLoan`: overrides caller `ctx.resLoan ℓ` on fresh output loans `muts` to `resLoan m.ℓ_pl`
    - `remAbs`: overrides caller `ctx.remAbs (id_pipe r)` to `remAbs r` and `ctx.remAbs (id_main r)` to `emp`
    - `remAbsShr`: overrides caller `ctx.remAbsShr (id_pipe r) (id_main r)` to `remAbsShr r` and
      `ctx.remAbsShr (id_main ρ') (id_pipe r)` (for `ρ' ∉ nestedInner`) to `outerChildEdgeShr ρ' r`
    - `childTys`: overrides `ctx.childTys (id_main ρ')` to `fd.outerChildDataTysAt ρ'` (for `ρ' ∉ nestedInner`),
      `ctx.childTys (id_pipe r)` to `fd.remSlotTysFor r`, and `ctx.childTys (id_main r)` to `[]`
    - `loanChildSlot?`: overrides `m.ℓ_out` (for active nested `m ∈ muts` targeting inner `r`) to
      `some (.childOut (id_main m.ρ) idx)`. -/
def callNestedCtxExt
    (ctx : NestedResCtx GF)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (L' : Loan → LLBC.Loan)
    (fd : FunDecl) (absIds pipeIds : List AbsId)
    (inBorLoans : List Loan) (childSlotPairs : List (Loan × SlotKey))
    (muts : List RetMutLeafN) : NestedResCtx GF :=
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
  let mainPairs := absIds.zip fd.regions
  let pipePairs := pipeIds.zip nestedInner
  { resBor := fun ℓ => if inBorLoans.contains ℓ then resBor (L' ℓ) else ctx.resBor ℓ
    resLoan := fun ℓ =>
      match muts.find? (fun m => m.ℓ_out == ℓ) with
      | some m => resLoan m.ℓ_pl
      | none => ctx.resLoan ℓ
    remAbs := fun aid cid v =>
      match pipePairs.find? (fun p => p.1 == aid) with
      | some (_, r) =>
        if cid == (lookupRegionAbsId? mainPairs r |>.getD 0) then remAbs r v else iprop(emp)
      | none =>
        match mainPairs.find? (fun p => p.1 == aid) with
        | some _ => iprop(emp)
        | none => ctx.remAbs aid cid v
    remAbsShr := fun aid cid =>
      match pipePairs.find? (fun p => p.1 == aid) with
      | some (_, r) =>
        if cid == (lookupRegionAbsId? mainPairs r |>.getD 0) then remAbsShr r else iprop(emp)
      | none =>
        match mainPairs.find? (fun p => p.1 == aid) with
        | some (_, ρ) =>
          if nestedInner.contains ρ then iprop(emp)
          else
            match pipePairs.find? (fun p => p.1 == cid) with
            | some (_, r_in) => outerChildEdgeShr ρ r_in
            | none => iprop(emp)
        | none => ctx.remAbsShr aid cid
    consumers := fun aid =>
      match pipePairs.find? (fun p => p.1 == aid) with
      | some (_, r) => [lookupRegionAbsId? mainPairs r |>.getD 0]
      | none =>
        match mainPairs.find? (fun p => p.1 == aid) with
        | some (_, ρ) =>
          if nestedInner.contains ρ then []
          else (nestedInner.filter (fun r_in =>
            (outerRegionsOfInnerTys paramTys fd.retTy r_in).contains ρ)).filterMap
              (lookupRegionAbsId? pipePairs)
        | none => ctx.consumers aid
    edgeChildTys := fun aid cid =>
      match pipePairs.find? (fun p => p.1 == aid) with
      | some (_, r) =>
        if cid == (lookupRegionAbsId? mainPairs r |>.getD 0) then fd.remSlotTysFor r else []
      | none =>
        match mainPairs.find? (fun p => p.1 == aid) with
        | some (_, ρ) =>
          if nestedInner.contains ρ then []
          else
            match pipePairs.find? (fun p => p.1 == cid) with
            | some (_, r_in) =>
              if (outerRegionsOfInnerTys paramTys fd.retTy r_in).contains ρ then
                fd.outerEdgeDataTysAt ρ r_in
              else []
            | none => []
        | none => ctx.edgeChildTys aid cid
    loanChildSlot? := fun ℓ =>
      match childSlotPairs.find? (fun p => p.1 == ℓ) with
      | some (_, sk) => some sk
      | none => ctx.loanChildSlot? ℓ }

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_zip_fst_eq {rs : List RegionVar} {ids : List AbsId}
    (hnd_id : ids.Nodup) (hlen : ids.length = rs.length) :
    ∀ i (hi : i < ids.length),
      (ids.zip rs).find? (fun p => p.1 == ids[i]) = some (ids[i], rs[i]'(by omega)) := by
  induction ids generalizing rs with
  | nil => intro i hi; cases hi
  | cons id ids ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.nodup_cons] at hnd_id
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro i hi
      cases i with
      | zero =>
        simp [List.zip_cons_cons]
      | succ j =>
        have hj : j < ids.length := Nat.lt_of_succ_lt_succ hi
        have hne : id ≠ ids[j] := fun h => hnd_id.1 (h ▸ List.getElem_mem hj)
        change ((id, r) :: ids.zip rs).find? (fun p => p.1 == ids[j]) = some (ids[j], rs[j])
        simp only [List.find?_cons, beq_false_of_ne hne]
        exact ih hnd_id.2 hlen j hj

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_zip_fst_none_of_not_mem {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} {ys : List β} {a : α}, a ∉ xs → (xs.zip ys).find? (fun p => p.1 == a) = none
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, _ :: ys, a, ha => by
    have hne : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    simp only [List.zip_cons_cons, List.find?_cons, beq_false_of_ne hne]
    exact find?_zip_fst_none_of_not_mem fun h => ha (List.mem_cons_of_mem _ h)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_muts_mem {muts : List RetMutLeafN}
    (hnd : (muts.map RetMutLeafN.ℓ_out).Nodup) {m : RetMutLeafN} (hm : m ∈ muts) :
    muts.find? (fun m' => m'.ℓ_out == m.ℓ_out) = some m := by
  induction muts with
  | nil => cases hm
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp
    · have hne : a.ℓ_out ≠ m.ℓ_out := fun h => hnd.1 ⟨m, hm', h.symm⟩
      simp only [List.find?_cons, beq_false_of_ne hne]; exact ih hnd.2 hm'

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_muts_none_of_not_mem {muts : List RetMutLeafN} {ℓ : Loan}
    (hnot : ℓ ∉ muts.map RetMutLeafN.ℓ_out) :
    muts.find? (fun m => m.ℓ_out == ℓ) = none := by
  induction muts with
  | nil => rfl
  | cons a rest ih =>
    have hne : a.ℓ_out ≠ ℓ := fun h => hnot (h ▸ List.mem_cons_self)
    simp only [List.find?_cons, beq_false_of_ne hne]
    exact ih fun hm => hnot (List.mem_cons_of_mem _ hm)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_pairs_mem {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)}, (xs.map Prod.fst).Nodup → ∀ {a : α} {b : β}, (a, b) ∈ xs →
      xs.find? (fun p => p.1 == a) = some (a, b)
  | [], _, _, _, h => by cases h
  | (x, y) :: rest, hnd, a, b, hmem => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq; simp
    · have hne : x ≠ a := fun h => hnd.1 ⟨(a, b), hmem', h.symm⟩
      simp only [List.find?_cons, beq_false_of_ne hne]
      exact find?_pairs_mem hnd.2 hmem'

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_pairs_none {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {a : α}, a ∉ xs.map Prod.fst → xs.find? (fun p => p.1 == a) = none
  | [], _, _ => rfl
  | (x, y) :: rest, a, hnot => by
    have hne : x ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
    simp only [List.find?_cons, beq_false_of_ne hne]
    exact find?_pairs_none fun h => hnot (List.mem_cons_of_mem _ h)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem childSlotPairs_nodup_fst
    {fd : FunDecl}
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    {muts : List RetMutLeafN}
    (hmut_nd : (muts.map RetMutLeafN.ℓ_out).Nodup)
    (hmut_reg : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions)
    (hmut_noself : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false)
    (hmut_gb : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
        giveBackDataTy? [r] m.τ = some (eraseTyData m.τ))
    (houter_child : ∀ ρ_out r,
      Ty.nestedMutInnerDataTysForOuter ρ_out r fd.retTy =
        (muts.filter (fun m => m.ρ == ρ_out && m.ρ != r && isNestedMutSlot m.τ && m.τ.containsRegion r)).filterMap
          (fun m => giveBackDataTy? [r] m.τ))
    (id_main id_pipe : RegionVar → AbsId)
    (hnd_ni : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).Nodup) :
    let nestedInner := nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy
    let pairs := nestedInner.flatMap fun r =>
      (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).mapIdx fun idx m =>
        (m.ℓ_out, SlotKey.childOut (id_main m.ρ) (id_pipe r) idx)
    (pairs.map Prod.fst).Nodup := by
  intro nestedInner pairs
  have hnodup_filter_fst : ∀ r, ((muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).map
      RetMutLeafN.ℓ_out).Nodup := fun r => by
    suffices hgen : ∀ (ms : List RetMutLeafN) (p : RetMutLeafN → Bool),
        (ms.map RetMutLeafN.ℓ_out).Nodup → ((ms.filter p).map RetMutLeafN.ℓ_out).Nodup from
      hgen muts _ hmut_nd
    intro ms p hnd
    induction ms with
    | nil => exact .nil
    | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      by_cases hp : p a = Bool.true
      · rw [filter_cons_true _ _ _ hp]
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        exact ⟨fun ⟨m, hm, heq⟩ => hnd.1 ⟨m, (List.mem_filter.mp hm).1, heq⟩, ih hnd.2⟩
      · have hpf : p a = Bool.false := Bool.eq_false_iff.mpr hp
        have hfl : ((a :: rest).filter p) = rest.filter p := by simp [hpf]
        rw [hfl]
        exact ih hnd.2
  have hsub_fst : ∀ r,
      ((muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).mapIdx fun idx m =>
        (m.ℓ_out, SlotKey.childOut (id_main m.ρ) (id_pipe r) idx)).map Prod.fst =
      (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).map RetMutLeafN.ℓ_out := by
    intro r
    apply List.ext_getElem
    · simp [List.length_mapIdx]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_mapIdx]
  have hdisj : ∀ r₁ ∈ nestedInner, ∀ r₂ ∈ nestedInner, r₁ ≠ r₂ →
      ∀ x ∈ (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r₁)).map RetMutLeafN.ℓ_out,
        x ∉ (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r₂)).map RetMutLeafN.ℓ_out := by
    intro r₁ hr₁ r₂ hr₂ hne x hx₁ hx₂
    obtain ⟨m₁, hm₁, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨m₂, hm₂, heq_ℓ⟩ := List.mem_map.mp hx₂
    obtain ⟨hm₁_in, hc₁⟩ := List.mem_filter.mp hm₁
    obtain ⟨hm₂_in, hc₂⟩ := List.mem_filter.mp hm₂
    simp only [Bool.and_eq_true] at hc₁ hc₂
    have hm_eq : m₁ = m₂ := by
      have hf1 := find?_muts_mem hmut_nd hm₁_in
      have hf2 := find?_muts_mem hmut_nd hm₂_in
      rw [heq_ℓ, hf1] at hf2; cases hf2; rfl
    subst hm_eq
    exact hne (activeMuts_unique_region_of_hws2 fd hws2 hret_regs hmut_reg hmut_noself hmut_gb houter_child
      hm₁_in hr₁ hr₂ hc₁.1 hc₁.2 hc₂.2)
  have hmap_nd : (nestedInner.flatMap (fun r =>
      ((muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).mapIdx fun idx m =>
        (m.ℓ_out, SlotKey.childOut (id_main m.ρ) (id_pipe r) idx)).map Prod.fst)).Nodup := by
    suffices hgen : ∀ (ni : List RegionVar), ni.Nodup →
        (∀ r₁ ∈ ni, ∀ r₂ ∈ ni, r₁ ≠ r₂ →
          ∀ x ∈ (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r₁)).map RetMutLeafN.ℓ_out,
            x ∉ (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r₂)).map RetMutLeafN.ℓ_out) →
        (ni.flatMap (fun r =>
          ((muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).mapIdx fun idx m =>
            (m.ℓ_out, SlotKey.childOut (id_main m.ρ) (id_pipe r) idx)).map Prod.fst)).Nodup from
      hgen nestedInner hnd_ni hdisj
    intro ni hnd_i hdisj_i
    induction ni with
    | nil => exact .nil
    | cons r rs ih =>
      simp only [List.nodup_cons] at hnd_i
      simp only [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · rw [hsub_fst r]; exact hnodup_filter_fst r
      · exact ih hnd_i.2 (fun r₁ h1 r₂ h2 => hdisj_i r₁ (List.mem_cons_of_mem _ h1) r₂ (List.mem_cons_of_mem _ h2))
      · intro a ha b hb heq; subst heq
        rw [hsub_fst r] at ha
        obtain ⟨r₂, hr₂, hb₂⟩ := List.mem_flatMap.mp hb
        rw [hsub_fst r₂] at hb₂
        exact hdisj_i r List.mem_cons_self r₂ (List.mem_cons_of_mem _ hr₂)
          (fun h => hnd_i.1 (h ▸ hr₂)) a ha hb₂
  simpa only [pairs, List.map_flatMap] using hmap_nd

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem findSome?_append_right_of_fst_ne {α β : Type _} {f : α → Option β} :
    ∀ {xs ys : List α}, (∀ x ∈ xs, f x = none) → (xs ++ ys).findSome? f = ys.findSome? f
  | [], _, _ => rfl
  | x :: xs, ys, h => by
    simp only [List.cons_append, List.findSome?_cons, h x List.mem_cons_self]
    exact findSome?_append_right_of_fst_ne fun a ha => h a (List.mem_cons_of_mem _ ha)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem findSome?_zip_unique_slot {slots : List (SlotKey × DataTy)} {vals : List DataVal}
    {p : SlotKey × DataTy} :
    ∀ {i : Nat} (hi : i < slots.length) (hv : slots.length = vals.length),
      slots[i] = p →
      (∀ j (hj : j < slots.length), slots[j].1 = p.1 → j = i) →
      (slots.zip vals).findSome? (fun (q, dv) => if q == p then some dv else none) =
        some (vals[i]'(by omega)) := by
  induction slots generalizing vals with
  | nil => intro i hi; cases hi
  | cons s ss ih =>
    cases vals with
    | nil => intro i hi hv; simp at hv
    | cons v vs =>
      intro i hi hv hget huniq
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hget; subst hget
        simp [List.zip_cons_cons]
      | succ j =>
        have hne_s : s.1 ≠ p.1 := fun h => by
          have hj := huniq 0 (by simp) (by simpa using h)
          cases hj
        have hne_pair : (s == p) = Bool.false := beq_false_of_ne fun h => hne_s (by rw [h])
        simp only [List.zip_cons_cons, List.findSome?_cons, hne_pair]
        exact ih (Nat.lt_of_succ_lt_succ hi) (by simpa using hv)
          (by simpa using hget) (fun j' hj' heq => by
            have := huniq (j' + 1) (Nat.succ_lt_succ hj') (by simpa using heq)
            omega)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupSlotDataVal_append_unique
    {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {slots : List (SlotKey × DataTy)} {vals : List DataVal}
    {p : SlotKey × DataTy} {i : Nat} (hi : i < slots.length) (hv : slots.length = vals.length)
    (hnapp : ∀ e ∈ appliedTable, e.1.1 ≠ p.1)
    (hget : slots[i] = p)
    (huniq : ∀ j (hj : j < slots.length), slots[j].1 = p.1 → j = i) :
    lookupSlotDataVal (appliedTable ++ slots.zip vals) p = vals[i]'(by omega) := by
  dsimp only [lookupSlotDataVal]
  rw [findSome?_append_right_of_fst_ne (fun e he => by
    have hne : (e.1 == p) = Bool.false := beq_false_of_ne fun h => hnapp e he (by rw [h])
    simp [hne])]
  rw [findSome?_zip_unique_slot hi hv hget huniq]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem childOutSlotData_single_parent_eq
    (ctx' : NestedResCtx GF) (id_main : RegionVar → AbsId)
    {aid : AbsId} {r : RegionVar} {outerParents : List RegionVar}
    (hnd : outerParents.Nodup)
    {ρ_p : RegionVar} (hmem : ρ_p ∈ outerParents)
    (hzero : ∀ ρ' ∈ outerParents, ρ' ≠ ρ_p → ctx'.edgeChildTys (id_main ρ') aid = []) :
    (RegionAbs.mk aid [r] [] [] (outerParents.map id_main) [] Bool.false).childOutSlotData ctx'.edgeChildTys =
      (ctx'.edgeChildTys (id_main ρ_p) aid).mapIdx fun idx t => (SlotKey.childOut (id_main ρ_p) aid idx, t) := by
  dsimp only [RegionAbs.childOutSlotData]
  induction outerParents with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.flatMap_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have htail : (rest.map id_main).flatMap
          (fun cid => (ctx'.edgeChildTys cid aid).mapIdx fun idx t => (SlotKey.childOut cid aid idx, t)) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro cid hcid
        obtain ⟨ρ', hρ', rfl⟩ := List.mem_map.mp hcid
        have hne : ρ' ≠ ρ_p := fun h => hnd.1 (h ▸ hρ')
        rw [hzero ρ' (List.mem_cons_of_mem _ hρ') hne]; rfl
      rw [htail, List.append_nil]
    · have ha : a ≠ ρ_p := fun h => hnd.1 (h ▸ hrest)
      rw [hzero a List.mem_cons_self ha]
      simp only [List.mapIdx_nil, List.nil_append]
      exact ih hnd.2 hrest (fun ρ' hρ' hne => hzero ρ' (List.mem_cons_of_mem _ hρ') hne)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem filter_sub_eq_of_forall {α : Type _} (p q : α → Bool) :
    ∀ {xs : List α}, (∀ x ∈ xs, q x = Bool.true → p x = Bool.true) →
      xs.filter (fun x => p x && q x) = xs.filter q
  | [], _ => rfl
  | x :: xs, himp => by
    by_cases hq : q x = Bool.true
    · have hp := himp x List.mem_cons_self hq
      simp [hp, hq]
      exact filter_sub_eq_of_forall p q fun y hy => himp y (List.mem_cons_of_mem _ hy)
    · have hqf : q x = Bool.false := Bool.eq_false_iff.mpr hq
      simp [hqf]
      exact filter_sub_eq_of_forall p q fun y hy => himp y (List.mem_cons_of_mem _ hy)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem filterMap_eq_map_of_forall_some {α β : Type _} (f : α → Option β) (g : α → β) :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = some (g x)) → xs.filterMap f = xs.map g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x List.mem_cons_self, List.map_cons]
    exact congrArg _ (filterMap_eq_map_of_forall_some f g fun y hy => h y (List.mem_cons_of_mem _ hy))

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem pipe_childOutSlotData_eq
    (fd : FunDecl)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    {muts : List RetMutLeafN}
    (hmut_reg : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions)
    (hmut_noself : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false)
    (hmut_gb : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
        giveBackDataTy? [r] m.τ = some (eraseTyData m.τ))
    (houter_child : ∀ ρ_out r,
      Ty.nestedMutInnerDataTysForOuter ρ_out r fd.retTy =
        (muts.filter (fun m => m.ρ == ρ_out && m.ρ != r && isNestedMutSlot m.τ && m.τ.containsRegion r)).filterMap
          (fun m => giveBackDataTy? [r] m.τ))
    (ctx' : NestedResCtx GF) (id_main : RegionVar → AbsId)
    {r : RegionVar} (hr : r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    {aid : AbsId}
    (hchild_ctx : ∀ ρ' ∈ (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r).filter (fun ρ' => fd.regions.contains ρ'),
      ctx'.edgeChildTys (id_main ρ') aid = fd.outerEdgeDataTysAt ρ' r)
    {vals : List Val} {projs : List AbsProj}
    {m₀ : RetMutLeafN}
    (hm₀ : m₀ ∈ muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)) :
    let outerParents := (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r).filter
      (fun ρ' => fd.regions.contains ρ')
    let activeMuts := muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)
    (∀ m ∈ activeMuts, m.ρ = m₀.ρ) ∧
    (RegionAbs.mk aid [r] vals projs (outerParents.map id_main) [] Bool.false).childOutSlotData ctx'.edgeChildTys =
      (activeMuts.map (fun m => eraseTyData m.τ)).mapIdx
        fun idx t => (SlotKey.childOut (id_main m₀.ρ) aid idx, t) := by
  intro outerParents activeMuts
  have hprops := retTy_outerParent_props fd hws2 hret_regs hret_child hmut_reg hmut_noself hmut_gb houter_child r hr
  obtain ⟨hmem_core, huniq_p⟩ := hprops
  obtain ⟨hall_m, hzero_p⟩ := huniq_p m₀.ρ ⟨m₀, hm₀, rfl⟩
  have hρ_p_mem : m₀.ρ ∈ outerParents :=
    List.mem_filter.mpr ⟨(hmem_core _ hm₀).1, by simpa using (hmem_core _ hm₀).2.1⟩
  have hchild_eq := childOutSlotData_single_parent_eq ctx' id_main (aid := aid) (r := r)
    (list_nodup_filter _ (outerRegionsOfInnerTys_nodup _ _ _)) hρ_p_mem
    (fun ρ' hρ' hne => by
      have hρ'_f := List.mem_filter.mp hρ'
      rw [hchild_ctx ρ' hρ']
      dsimp only [FunDecl.outerEdgeDataTysAt]
      rw [← outActiveParent_unique_dataTys fd hws2 hret_regs hr hρ'_f.1 (by simpa using hρ'_f.2)]
      exact hzero_p ρ' hρ' hne)
  have hchild_eq' : (RegionAbs.mk aid [r] vals projs (outerParents.map id_main) [] Bool.false).childOutSlotData ctx'.edgeChildTys =
      (ctx'.edgeChildTys (id_main m₀.ρ) aid).mapIdx fun idx t => (SlotKey.childOut (id_main m₀.ρ) aid idx, t) :=
    hchild_eq
  have hfil_eq :
      muts.filter (fun m => (m.ρ == m₀.ρ && m.ρ != r) && (isNestedMutSlot m.τ && m.τ.containsRegion r)) =
        activeMuts := by
    refine filter_sub_eq_of_forall (fun (m : RetMutLeafN) => m.ρ == m₀.ρ && m.ρ != r)
      (fun (m : RetMutLeafN) => isNestedMutSlot m.τ && m.τ.containsRegion r) fun m hm hq => ?_
    have hm' : m ∈ activeMuts := List.mem_filter.mpr ⟨hm, hq⟩
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    exact ⟨hall_m m hm', (hmem_core m hm').2.2.1⟩
  have hfil_eq' :
      muts.filter (fun m => m.ρ == m₀.ρ && m.ρ != r && isNestedMutSlot m.τ && m.τ.containsRegion r) =
        activeMuts := by
    simpa [Bool.and_assoc] using hfil_eq
  have hfm_eq :
      (muts.filter (fun m => m.ρ == m₀.ρ && m.ρ != r && isNestedMutSlot m.τ && m.τ.containsRegion r)).filterMap
        (fun m => giveBackDataTy? [r] m.τ) =
        activeMuts.map (fun m => eraseTyData m.τ) := by
    rw [hfil_eq']
    exact filterMap_eq_map_of_forall_some (fun m => giveBackDataTy? [r] m.τ) (fun m => eraseTyData m.τ)
      fun m hm => (hmem_core m hm).2.2.2
  have hct_eq : ctx'.edgeChildTys (id_main m₀.ρ) aid = activeMuts.map (fun m => eraseTyData m.τ) := by
    rw [hchild_ctx _ hρ_p_mem]
    dsimp only [FunDecl.outerEdgeDataTysAt]
    rw [houter_child m₀.ρ r, hfm_eq]
  refine ⟨hall_m, ?_⟩
  rw [← hct_eq]
  exact hchild_eq'

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem pipe_lookupPendingLoanInVal_eq
    (fd : FunDecl)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    {muts : List RetMutLeafN}
    (hmut_reg : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions)
    (hmut_noself : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false)
    (hmut_gb : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
        giveBackDataTy? [r] m.τ = some (eraseTyData m.τ))
    (houter_child : ∀ ρ_out r,
      Ty.nestedMutInnerDataTysForOuter ρ_out r fd.retTy =
        (muts.filter (fun m => m.ρ == ρ_out && m.ρ != r && isNestedMutSlot m.τ && m.τ.containsRegion r)).filterMap
          (fun m => giveBackDataTy? [r] m.τ))
    (ctx' : NestedResCtx GF) (id_main : RegionVar → AbsId)
    {r : RegionVar} (hr : r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    {pipe_in pipe_out : List AbsProj} {pendingLoansIn pendingBorrowsOut : List (LLBC.Loan × Ty)}
    (aid : AbsId)
    (hchild_ctx : ∀ ρ' ∈ (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r).filter (fun ρ' => fd.regions.contains ρ'),
      ctx'.edgeChildTys (id_main ρ') aid = fd.outerEdgeDataTysAt ρ' r)
    (hloan_slot : ∀ idx (hi : idx < (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).length),
      let m := (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r))[idx]
      ctx'.loanChildSlot? m.ℓ_out = some (SlotKey.childOut (id_main m.ρ) aid idx))
    (hpipe_in_wf : ∀ p ∈ pipe_in, ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r])
    (hpend_len_eq : (pipe_in.filterMap AbsProj.pendingProjLoansSlotData?).length =
      (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length)
    (hpipe_out_eq : pipe_out = (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).map
      fun m => .pendingProjBorrows m.ℓ_out m.τ [r])
    (hpend_bor_eq : pendingBorrowsOut = (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).map
      fun m => (m.ℓ_pl, m.τ)) :
    let outerParents := (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r).filter
      (fun ρ' => fd.regions.contains ρ')
    let A : RegionAbs := RegionAbs.mk aid [r] [] (pipe_in ++ pipe_out) (outerParents.map id_main) [] Bool.false
    ∀ (appliedTable : List ((SlotKey × DataTy) × DataVal)) (pipeIns : List DataVal),
      (∀ e ∈ appliedTable, ∀ aid_w ∈ A.waitsOn, ∀ i, e.1.1 ≠ SlotKey.childOut aid_w aid i) →
      (hlen_p : pipeIns.length = (A.allInSlotData ctx'.edgeChildTys).length) →
      ∀ i (hi : i < pipe_out.length),
        match pipe_out[i], pendingBorrowsOut[i]'(by simp [hpipe_out_eq, hpend_bor_eq] at hi ⊢; exact hi) with
        | .pendingProjBorrows m_ℓ m_τ _, _ =>
            lookupPendingLoanInVal ctx' (appliedTable ++ (A.allInSlotData ctx'.edgeChildTys).zip pipeIns) m_ℓ m_τ =
              (pipeIns.drop (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length)[i]'(by
                let activeMuts := muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)
                have hi_am : i < activeMuts.length := by simpa [hpipe_out_eq] using hi
                have hm_am : activeMuts[i] ∈ activeMuts := List.getElem_mem hi_am
                have hcs := pipe_childOutSlotData_eq fd hws2 hret_regs hret_child hmut_reg hmut_noself
                  hmut_gb houter_child ctx' id_main hr hchild_ctx (vals := [])
                  (projs := pipe_in ++ pipe_out) hm_am
                have hproj_nil : A.projLoansData = [] := by
                  dsimp only [RegionAbs.projLoansData, A]
                  rw [List.filterMap_eq_nil_iff]
                  intro p hp
                  rcases List.mem_append.mp hp with hp | hp
                  · obtain ⟨_, _, rfl⟩ := hpipe_in_wf p hp; rfl
                  · rw [hpipe_out_eq] at hp; obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp; rfl
                have hall_len : (A.allInSlotData ctx'.edgeChildTys).length =
                    A.pendingProjLoansData.length + (A.childOutSlotData ctx'.edgeChildTys).length := by
                  simp [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData, hproj_nil, A]
                have hpl : A.pendingProjLoansData.length =
                    (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length := by
                  dsimp only [RegionAbs.pendingProjLoansData, A]
                  rw [pendingProjLoansData_append_right_borrows pipe_in pipe_out (fun p hp => by
                    rw [hpipe_out_eq] at hp
                    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
                    exact ⟨m.ℓ_out, m.τ, [r], rfl⟩)]
                  exact hpend_len_eq
                have hco_len : (A.childOutSlotData ctx'.edgeChildTys).length = activeMuts.length := by
                  change (A.childOutSlotData ctx'.edgeChildTys).length = activeMuts.length
                  rw [show A = RegionAbs.mk aid [r] [] (pipe_in ++ pipe_out) (outerParents.map id_main) [] Bool.false from rfl]
                  rw [hcs.2]
                  simp [List.length_mapIdx, activeMuts]
                rw [List.length_drop, hlen_p, hall_len, hpl, hco_len]; omega)
        | _, _ => False := by
  intro outerParents A appliedTable pipeIns hnapp hlen_p i hi
  let activeMuts := muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)
  have hi_am : i < activeMuts.length := by simpa [hpipe_out_eq] using hi
  have hm_am : activeMuts[i] ∈ activeMuts := List.getElem_mem hi_am
  have hget_po : pipe_out[i] = AbsProj.pendingProjBorrows activeMuts[i].ℓ_out activeMuts[i].τ [r] := by
    dsimp only [activeMuts]; simp [hpipe_out_eq]
  have hget_pb : pendingBorrowsOut[i]'(by simp [hpipe_out_eq, hpend_bor_eq] at hi ⊢; exact hi) =
      (activeMuts[i].ℓ_pl, activeMuts[i].τ) := by
    dsimp only [activeMuts]; simp [hpend_bor_eq]
  have hcs := pipe_childOutSlotData_eq fd hws2 hret_regs hret_child hmut_reg hmut_noself
    hmut_gb houter_child ctx' id_main hr hchild_ctx (vals := [])
    (projs := pipe_in ++ pipe_out) hm_am
  have hpl : A.pendingProjLoansData.length =
      (pendingLoansIn.filterMap fun p => giveBackDataTy? [r] p.2).length := by
    dsimp only [RegionAbs.pendingProjLoansData, A]
    rw [pendingProjLoansData_append_right_borrows pipe_in pipe_out (fun p hp => by
      rw [hpipe_out_eq] at hp
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨m.ℓ_out, m.τ, [r], rfl⟩)]
    exact hpend_len_eq
  have hproj_nil : A.projLoansData = [] := by
    dsimp only [RegionAbs.projLoansData, A]
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨_, _, rfl⟩ := hpipe_in_wf p hp; rfl
    · rw [hpipe_out_eq] at hp; obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hall_in : A.allInSlotData ctx'.edgeChildTys =
      A.pendingProjLoansData ++ A.childOutSlotData ctx'.edgeChildTys := by
    simp [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData, hproj_nil, A]
  have hpend_no_co : ∀ e ∈ A.pendingProjLoansData,
      ∀ idx', e.1 ≠ SlotKey.childOut (id_main activeMuts[i].ρ) aid idx' := by
    intro e he idx' heq
    dsimp only [RegionAbs.pendingProjLoansData, A] at he
    rw [pendingProjLoansData_append_right_borrows pipe_in pipe_out (fun p hp => by
      rw [hpipe_out_eq] at hp
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨m.ℓ_out, m.τ, [r], rfl⟩)] at he
    obtain ⟨q, hq, hqm⟩ := List.mem_filterMap.mp he
    obtain ⟨ℓ, τ, rfl⟩ := hpipe_in_wf q hq
    dsimp only [AbsProj.pendingProjLoansSlotData?] at hqm
    cases hgb : giveBackDataTy? [r] τ with
    | none => simp [hgb] at hqm
    | some _ => simp [hgb] at hqm; rw [← hqm] at heq; cases heq
  have hzip_split : (A.allInSlotData ctx'.edgeChildTys).zip pipeIns =
      (A.pendingProjLoansData.zip (pipeIns.take A.pendingProjLoansData.length)) ++
      ((A.childOutSlotData ctx'.edgeChildTys).zip (pipeIns.drop A.pendingProjLoansData.length)) := by
    have hlen_ge : A.pendingProjLoansData.length ≤ pipeIns.length := by
      rw [hlen_p, hall_in, List.length_append]; omega
    have htake_len : (pipeIns.take A.pendingProjLoansData.length).length = A.pendingProjLoansData.length :=
      List.length_take_of_le hlen_ge
    conv => lhs; rw [hall_in, ← List.take_append_drop A.pendingProjLoansData.length pipeIns]
    exact List.zip_append htake_len.symm
  have hzip_assoc : appliedTable ++ (A.allInSlotData ctx'.edgeChildTys).zip pipeIns =
      (appliedTable ++ A.pendingProjLoansData.zip (pipeIns.take A.pendingProjLoansData.length)) ++
      ((A.childOutSlotData ctx'.edgeChildTys).zip (pipeIns.drop A.pendingProjLoansData.length)) := by
    rw [hzip_split, List.append_assoc]
  have hprops := retTy_outerParent_props fd hws2 hret_regs hret_child hmut_reg hmut_noself hmut_gb houter_child r hr
  have hρ_p_mem : activeMuts[i].ρ ∈ outerParents :=
    List.mem_filter.mpr ⟨(hprops.1 _ hm_am).1, by simpa using (hprops.1 _ hm_am).2.1⟩
  have hwaits_mem : id_main activeMuts[i].ρ ∈ A.waitsOn :=
    List.mem_map.mpr ⟨activeMuts[i].ρ, hρ_p_mem, rfl⟩
  have hco_eq : A.childOutSlotData ctx'.edgeChildTys =
      (activeMuts.map (fun m => eraseTyData m.τ)).mapIdx
        fun idx t => (SlotKey.childOut (id_main activeMuts[i].ρ) aid idx, t) := hcs.2
  have hco_len : (A.childOutSlotData ctx'.edgeChildTys).length = activeMuts.length := by
    rw [hco_eq]; simp [List.length_mapIdx]
  have hdrop_len : (A.childOutSlotData ctx'.edgeChildTys).length =
      (pipeIns.drop A.pendingProjLoansData.length).length := by
    rw [List.length_drop, hlen_p, hall_in, List.length_append]; omega
  have hco_get : ∀ j (hj : j < (A.childOutSlotData ctx'.edgeChildTys).length),
      (A.childOutSlotData ctx'.edgeChildTys)[j] =
        (SlotKey.childOut (id_main activeMuts[i].ρ) aid j, eraseTyData (activeMuts[j]'(by rw [hco_len] at hj; exact hj)).τ) := by
    intro j hj
    have helem : ∀ {α : Type _} {l₁ l₂ : List α}, l₁ = l₂ →
        ∀ {k} (h₁ : k < l₁.length) (h₂ : k < l₂.length), l₁[k]'h₁ = l₂[k]'h₂ := by
      intro _ _ _ h; subst h; intros; rfl
    have hidx : j < ((activeMuts.map (fun m => eraseTyData m.τ)).mapIdx
        fun idx t => (SlotKey.childOut (id_main activeMuts[i].ρ) aid idx, t)).length := by
      rw [← hco_eq]; exact hj
    exact (helem hco_eq hj hidx).trans (by simp [List.getElem_mapIdx, List.getElem_map])
  have hget_co : (A.childOutSlotData ctx'.edgeChildTys)[i]'(by rw [hco_len]; exact hi_am) =
      (SlotKey.childOut (id_main activeMuts[i].ρ) aid i, eraseTyData activeMuts[i].τ) :=
    hco_get i (by rw [hco_len]; exact hi_am)
  have huniq_co : ∀ j (hj : j < (A.childOutSlotData ctx'.edgeChildTys).length),
      (A.childOutSlotData ctx'.edgeChildTys)[j].1 = SlotKey.childOut (id_main activeMuts[i].ρ) aid i → j = i := by
    intro j hj heq_sk
    rw [hco_get j hj] at heq_sk; cases heq_sk; rfl
  have hslot_lk := hloan_slot i hi_am
  have hres := lookupSlotDataVal_append_unique (appliedTable := appliedTable ++
      A.pendingProjLoansData.zip (pipeIns.take A.pendingProjLoansData.length))
    (slots := A.childOutSlotData ctx'.edgeChildTys)
    (vals := pipeIns.drop A.pendingProjLoansData.length)
    (p := (SlotKey.childOut (id_main activeMuts[i].ρ) aid i, eraseTyData activeMuts[i].τ))
    (i := i) (by rw [hco_len]; exact hi_am) hdrop_len
    (fun e he => by
      rcases List.mem_append.mp he with he_app | he_zip
      · exact hnapp e he_app _ hwaits_mem i
      · have he_l := List.of_mem_zip he_zip
        exact hpend_no_co e.1 he_l.1 i)
    hget_co huniq_co
  split
  · rename_i m_ℓ m_τ _ hpo_eq
    rw [hget_po] at hpo_eq; cases hpo_eq
    dsimp only [lookupPendingLoanInVal]
    rw [hslot_lk]
    dsimp only
    change lookupSlotDataVal (appliedTable ++ (A.allInSlotData ctx'.edgeChildTys).zip pipeIns)
      (SlotKey.childOut (id_main activeMuts[i].ρ) aid i, eraseTyData activeMuts[i].τ) = _
    rw [hzip_assoc, hres]; simp only [hpl]
  · rename_i hne
    exact False.elim (hne activeMuts[i].ℓ_out activeMuts[i].τ [r] hget_po)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_empty_of_containsRegion_false {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      τ.containsRegion r = Bool.false → ProjInput Ω r v τ vals projs → vals = [] ∧ projs = [] := by
  intro v τ vals projs hno hpi
  induction hpi with
  | ignore _ => exact ⟨rfl, rfl⟩
  | shared _ | «mut» _ =>
    simp [Ty.containsRegion] at hno
  | sharedOpaque =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    rcases ‹_ = _ ∨ Ty.containsRegion r _ = Bool.true› with rfl | hcr
    · exact False.elim (hno.1 rfl)
    · rw [hcr] at hno; cases hno.2
  | sharedNested _ _ _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    have hneq : (r == _) = Bool.false := beq_false_of_ne hno.1
    obtain ⟨h0, h1⟩ := ih hno.2
    simp [hneq, h0, h1]
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    obtain ⟨h0, h1⟩ := ih₀ hno.1
    obtain ⟨h2, h3⟩ := ih₁ hno.2
    simp [h0, h1, h2, h3]
  | sumLeft _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno; exact ih hno.1
  | sumRight _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno; exact ih hno.2
  | symProj _ _ _ _ _ =>
    rename_i τ_p _ _ _ _ _
    simp [hno] at *

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputNested_empty_of_containsRegion_false {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      τ.containsRegion r = Bool.false →
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      dir = [] ∧ nest = [] ∧ projs = [] ∧ pipe = [] := by
  intro allowAny v τ dir nest projs pipe hno hpi
  induction hpi with
  | base h =>
    obtain ⟨h1, h2⟩ := projInput_empty_of_containsRegion_false hno h
    exact ⟨h1, rfl, h2, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
    obtain ⟨a0, b0, c0, d0⟩ := ih₀ hno.1
    obtain ⟨a1, b1, c1, d1⟩ := ih₁ hno.2
    simp [a0, b0, c0, d0, a1, b1, c1, d1]
  | sumLeft _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno; exact ih hno.1
  | sumRight _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno; exact ih hno.2
  | @mutNested _ _ _ ρ' τ_in _ _ _ _ _ _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    have hneq : (r == ρ') = Bool.false := beq_false_of_ne hno.1
    obtain ⟨a, b, c, _⟩ := ih hno.2
    simp [hneq, hno.2, a, b, c]
  | symProjInner hreg =>
    rw [hreg] at hno; cases hno

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem eraseDups_append_eq_nil {α : Type _} [BEq α] [LawfulBEq α] {xs ys : List α}
    (h : (xs ++ ys).eraseDups = []) : xs = [] ∧ ys = [] := by
  have happ : xs ++ ys = [] := by
    cases h0 : xs ++ ys with
    | nil => rfl
    | cons z _ =>
      have hm : z ∈ (xs ++ ys).eraseDups := mem_eraseDups_iff.mpr (h0 ▸ List.mem_cons_self)
      rw [h] at hm; cases hm
  exact List.append_eq_nil_iff.mp happ

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputNested_nest_empty_of_collectNestedOuter_empty {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      allowAny = Bool.false → τ.collectNestedOuterRegions r = [] →
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      nest = [] ∧ pipe = [] := by
  intro allowAny v τ dir nest projs pipe ha hc hpi
  induction hpi with
  | base _ => exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    dsimp only [Ty.collectNestedOuterRegions] at hc
    obtain ⟨h0, h1⟩ := eraseDups_append_eq_nil hc
    obtain ⟨n0, p0⟩ := ih₀ ha h0
    obtain ⟨n1, p1⟩ := ih₁ ha h1
    simp [n0, p0, n1, p1]
  | sumLeft _ _ _ ih =>
    dsimp only [Ty.collectNestedOuterRegions] at hc
    exact ih ha (eraseDups_append_eq_nil hc).1
  | sumRight _ _ _ ih =>
    dsimp only [Ty.collectNestedOuterRegions] at hc
    exact ih ha (eraseDups_append_eq_nil hc).2
  | @mutNested allowA ℓ v_in ρ' τ_in _ _ _ _ hbor hflat hnoSelf hinner =>
    by_cases heq : (r == ρ') = Bool.true
    · have hrp : r = ρ' := beq_iff_eq.mp heq
      subst hrp
      simp only [beq_self_eq_true, bne_self_eq_false, Bool.false_and, ↓reduceIte, true_and]
      rfl
    · have hneq : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr heq
      have hne : r ≠ ρ' := fun h => heq (beq_iff_eq.mpr h)
      by_cases hcr : τ_in.containsRegion r = Bool.true
      · exfalso
        dsimp only [Ty.collectNestedOuterRegions] at hc
        simp only [bne_iff_ne.mpr hne.symm, hbor, hflat, hcr, Bool.and_self, ↓reduceIte] at hc
        have hmem : ρ' ∈ (ρ' :: Ty.collectNestedOuterRegions r τ_in).eraseDups :=
          mem_eraseDups_iff.mpr List.mem_cons_self
        rw [hc] at hmem; cases hmem
      · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        obtain ⟨a, b, _, _⟩ := projInputNested_empty_of_containsRegion_false hcf hinner
        simp [hneq, hcf, a, b]
  | symProjInner => cases ha

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projInputsNested_nest_empty_of_not_inner {Ω : State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      (∀ τ ∈ τs, τ.collectNestedOuterRegions r = []) →
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      nest = [] ∧ pipe = [] := by
  intro vs τs dir nest projs pipe hc hpis
  induction hpis with
  | nil => exact ⟨rfl, rfl⟩
  | cons hhead _ ih =>
    obtain ⟨n0, p0⟩ := projInputNested_nest_empty_of_collectNestedOuter_empty rfl (hc _ List.mem_cons_self) hhead
    obtain ⟨n1, p1⟩ := ih fun τ hτ => hc τ (List.mem_cons_of_mem _ hτ)
    simp [n0, p0, n1, p1]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projOutputNested_pipe_empty_of_collectNestedOuter_empty {Ω : State} {r : RegionVar} :
    ∀ {τ : Ty} {v : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj},
      τ.collectNestedOuterRegions r = [] → ProjOutputNested Ω τ v A_out P_out → P_out r = [] := by
  intro τ v A_out P_out hc hout
  induction hout with
  | base _ => rfl
  | pair _ _ _ ih₀ ih₁ =>
    dsimp only [Ty.collectNestedOuterRegions] at hc
    obtain ⟨h0, h1⟩ := eraseDups_append_eq_nil hc
    simp [ih₀ h0, ih₁ h1]
  | @refMutNested ρ' τ_in ℓ σ hbor hflat hnoSelf =>
    by_cases hcr : τ_in.containsRegion r = Bool.true
    · exfalso
      have hne : ρ' ≠ r := fun h => by subst h; rw [hnoSelf] at hcr; cases hcr
      dsimp only [Ty.collectNestedOuterRegions] at hc
      simp only [bne_iff_ne.mpr hne, hbor, hflat, hcr, Bool.and_self, ↓reduceIte] at hc
      have hmem : ρ' ∈ (ρ' :: Ty.collectNestedOuterRegions r τ_in).eraseDups :=
        mem_eraseDups_iff.mpr List.mem_cons_self
      rw [hc] at hmem; cases hmem
    · simp [Bool.eq_false_iff.mpr hcr]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem outerRegionsOfInnerTys_eq_nil_of_not_inner
    {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty} {r : RegionVar}
    (hr : r ∈ regions) (hni : r ∉ nestedInnerRegionsOf regions paramTys retTy) :
    (∀ τ ∈ paramTys, τ.collectNestedOuterRegions r = []) ∧ retTy.collectNestedOuterRegions r = [] := by
  have hnot_in : isNestedInnerRegion (paramTys.map (fun τ => ("", τ))) retTy r = Bool.false := by
    by_cases hb : isNestedInnerRegion (paramTys.map (fun τ => ("", τ))) retTy r = Bool.true
    · exact False.elim (hni (List.mem_filter.mpr ⟨hr, hb⟩))
    · exact Bool.eq_false_iff.mpr hb
  simp only [isNestedInnerRegion, outerRegionsOfInner, Bool.not_eq_false',
    List.isEmpty_iff, List.flatMap_map] at hnot_in
  obtain ⟨hp, hr'⟩ := eraseDups_append_eq_nil hnot_in
  exact ⟨fun τ hτ => List.flatMap_eq_nil_iff.mp hp τ hτ, hr'⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nodup_perm_of_mem_iff {α : Type _} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ x, x ∈ xs ↔ x ∈ ys) → xs.Perm ys
  | [], ys, _, _, hmem => by
    cases ys with
    | nil => exact .nil
    | cons y _ => exfalso; exact absurd ((hmem y).mpr List.mem_cons_self) (by simp)
  | x :: xs, ys, hndx, hndy, hmem => by
    simp only [List.nodup_cons] at hndx
    have hx_y : x ∈ ys := (hmem x).mp List.mem_cons_self
    obtain ⟨ys₀, ys₁, rfl⟩ := List.mem_iff_append.mp hx_y
    have hnd_sub : (ys₀ ++ ys₁).Nodup := by
      have ha := List.nodup_append.mp hndy
      exact List.nodup_append.mpr ⟨ha.1, (List.nodup_cons.mp ha.2.1).2, fun a h1 b h2 heq =>
        ha.2.2 a h1 b (List.mem_cons_of_mem _ h2) heq⟩
    have hsub : ∀ z, z ∈ xs ↔ z ∈ ys₀ ++ ys₁ := fun z => by
      constructor
      · intro hz
        have hzy := (hmem z).mp (List.mem_cons_of_mem _ hz)
        rcases List.mem_append.mp hzy with h0 | h1
        · exact List.mem_append_left _ h0
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact False.elim (hndx.1 hz)
          · exact List.mem_append_right _ h1'
      · intro hz
        have hzx := (hmem z).mpr (by
          rcases List.mem_append.mp hz with h0 | h1
          · exact List.mem_append_left _ h0
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1))
        rcases List.mem_cons.mp hzx with rfl | hzx'
        · exfalso
          rcases List.mem_append.mp hz with h0 | h1
          · exact (List.nodup_append.mp hndy).2.2 z h0 z List.mem_cons_self rfl
          · exact (List.nodup_cons.mp (List.nodup_append.mp hndy).2.1).1 h1
        · exact hzx'
    exact (List.Perm.cons x (nodup_perm_of_mem_iff hndx.2 hnd_sub hsub)).trans List.perm_middle.symm

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem newEdges_extraOuts_and_extraIns
    {regions nestedInner : List RegionVar} {id_main id_pipe : RegionVar → AbsId}
    (outerOf : RegionVar → List RegionVar)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (hndR : regions.Nodup) (hndNI : nestedInner.Nodup)
    (hnd_o : ∀ r ∈ nestedInner, (outerOf r).Nodup)
    (hinjM : ∀ r₁ ∈ regions, ∀ r₂ ∈ regions, id_main r₁ = id_main r₂ → r₁ = r₂)
    (hinjP : ∀ r₁ ∈ nestedInner, ∀ r₂ ∈ nestedInner, id_pipe r₁ = id_pipe r₂ → r₁ = r₂)
    (hdisj_MP : ∀ r₁ ∈ regions, ∀ r₂ ∈ nestedInner, id_main r₁ ≠ id_pipe r₂)
    (hsub_ni : ∀ r ∈ nestedInner, r ∈ regions)
    (houter_ok : ∀ r ∈ nestedInner, ∀ ρ' ∈ outerOf r, ρ' ∈ regions ∧ !nestedInner.contains ρ' = Bool.true) :
    let newEdges : List (HandoffEdge GF) :=
      (regions.filter (fun ρ' => !nestedInner.contains ρ')).flatMap fun ρ' =>
        (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ')).map fun ρ_in =>
          ⟨id_main ρ', id_pipe ρ_in, outerChildEdge ρ' ρ_in, iprop(emp)⟩
    (∀ ρ' ∈ regions, ¬ nestedInner.contains ρ' = Bool.true →
      edgesExtraOuts newEdges (id_main ρ') =
        (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ')).map
          (fun ρ_in => (id_pipe ρ_in, outerChildEdge ρ' ρ_in)) ∧
      edgesExtraIns newEdges (id_main ρ') = []) ∧
    (∀ r ∈ nestedInner,
      edgesExtraOuts newEdges (id_pipe r) = [] ∧
      (edgesExtraIns newEdges (id_pipe r)).Perm
        (((outerOf r).filter (fun ρ' => regions.contains ρ')).map
          (fun ρ' => (id_main ρ', outerChildEdge ρ' r)))) ∧
    (∀ r ∈ nestedInner,
      edgesExtraOuts newEdges (id_main r) = [] ∧
      edgesExtraIns newEdges (id_main r) = []) := by
  intro newEdges
  have hnot_prod_pipe : ∀ aid_p, (∀ ρ' ∈ regions, !nestedInner.contains ρ' = Bool.true → id_main ρ' ≠ aid_p) →
      edgesExtraOuts newEdges aid_p = [] := by
    intro aid_p hne
    dsimp only [edgesExtraOuts, newEdges]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hbeq
    obtain ⟨ρ', hρ', he_r⟩ := List.mem_flatMap.mp he
    obtain ⟨hρ'_m, hρ'_n⟩ := List.mem_filter.mp hρ'
    obtain ⟨ρ_in, _, rfl⟩ := List.mem_map.mp he_r
    exact hne ρ' hρ'_m hρ'_n (beq_iff_eq.mp hbeq)
  have hnot_cons_main : ∀ r, r ∈ regions → edgesExtraIns newEdges (id_main r) = [] := by
    intro r hr
    dsimp only [edgesExtraIns, newEdges]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hbeq
    obtain ⟨ρ', _, he_r⟩ := List.mem_flatMap.mp he
    obtain ⟨ρ_in, hρ_in, rfl⟩ := List.mem_map.mp he_r
    exact hdisj_MP r hr ρ_in (List.mem_filter.mp hρ_in).1 (beq_iff_eq.mp hbeq).symm
  refine ⟨fun ρ' hρ' hn => ⟨?_, hnot_cons_main ρ' hρ'⟩,
    fun r hr => ⟨hnot_prod_pipe (id_pipe r) (fun ρ' hρ' _ => hdisj_MP ρ' hρ' r hr), ?_⟩,
    fun r hr => ⟨?_, hnot_cons_main r (hsub_ni r hr)⟩⟩
  · have hfil_main : newEdges.filter (fun e => e.prodId == id_main ρ') =
        (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ')).map fun ρ_in =>
          ⟨id_main ρ', id_pipe ρ_in, outerChildEdge ρ' ρ_in, iprop(emp)⟩ := by
      dsimp only [newEdges]
      rw [List.filter_flatMap]
      have hρ'_mem : ρ' ∈ regions.filter (fun ρ => !nestedInner.contains ρ) :=
        List.mem_filter.mpr ⟨hρ', by simpa [List.contains_iff_mem] using hn⟩
      obtain ⟨xs₀, xs₁, hsp⟩ := List.mem_iff_append.mp hρ'_mem
      have hnd_fil := list_nodup_filter (fun ρ => !nestedInner.contains ρ) hndR
      rw [hsp] at hnd_fil ⊢
      rw [List.flatMap_append, List.flatMap_cons]
      have hz0 : (xs₀.flatMap (fun x => ((nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains x)).map
          (fun ρ_in => (⟨id_main x, id_pipe ρ_in, outerChildEdge x ρ_in, iprop(emp)⟩ : HandoffEdge GF))).filter
          (fun e => e.prodId == id_main ρ'))) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro x hx
        rw [List.filter_eq_nil_iff]
        intro e he hb
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        have hx_r : x ∈ regions := (List.mem_filter.mp (by rw [hsp]; exact List.mem_append_left _ hx)).1
        have heq_x := hinjM x hx_r ρ' hρ' (beq_iff_eq.mp hb)
        subst heq_x
        exact (List.nodup_append.mp hnd_fil).2.2 _ hx _ List.mem_cons_self rfl
      have hz1 : (xs₁.flatMap (fun x => ((nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains x)).map
          (fun ρ_in => (⟨id_main x, id_pipe ρ_in, outerChildEdge x ρ_in, iprop(emp)⟩ : HandoffEdge GF))).filter
          (fun e => e.prodId == id_main ρ'))) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro x hx
        rw [List.filter_eq_nil_iff]
        intro e he hb
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        have hx_r : x ∈ regions := (List.mem_filter.mp (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))).1
        have heq_x := hinjM x hx_r ρ' hρ' (beq_iff_eq.mp hb)
        subst heq_x
        exact (List.nodup_cons.mp (List.nodup_append.mp hnd_fil).2.1).1 hx
      have hself : ((nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ')).map
          (fun ρ_in => (⟨id_main ρ', id_pipe ρ_in, outerChildEdge ρ' ρ_in, iprop(emp)⟩ : HandoffEdge GF))).filter
          (fun e => e.prodId == id_main ρ') =
          (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ')).map
          (fun ρ_in => ⟨id_main ρ', id_pipe ρ_in, outerChildEdge ρ' ρ_in, iprop(emp)⟩) := by
        rw [List.filter_eq_self]
        intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; simp
      rw [hz0, hself, hz1, List.nil_append, List.append_nil]
    dsimp only [edgesExtraOuts]
    rw [hfil_main, List.map_map]; rfl
  · have hperm_reg : (regions.filter (fun ρ' => !nestedInner.contains ρ' && (outerOf r).contains ρ')).Perm
        ((outerOf r).filter (fun ρ' => regions.contains ρ')) := by
      refine nodup_perm_of_mem_iff (list_nodup_filter _ hndR) (list_nodup_filter _ (hnd_o r hr)) fun ρ' => ?_
      simp only [List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
      constructor
      · intro ⟨h1, _, h3⟩; exact ⟨h3, h1⟩
      · intro ⟨h1, h2⟩; exact ⟨h2, (houter_ok r hr ρ' h1).2, h1⟩
    have hex_eq : edgesExtraIns newEdges (id_pipe r) =
        (regions.filter (fun ρ' => !nestedInner.contains ρ' && (outerOf r).contains ρ')).map
          (fun ρ' => (id_main ρ', outerChildEdge ρ' r)) := by
      dsimp only [edgesExtraIns, newEdges]
      rw [List.filter_flatMap, List.map_flatMap]
      clear hperm_reg
      have hfil_eq : ∀ (xs : List RegionVar) (p q : RegionVar → Bool),
          xs.filter (fun x => p x && q x) = (xs.filter p).filter q := by
        intro xs p q
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          cases hp : p x <;> cases hq : q x <;>
          simp only [List.filter_cons, hp, hq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
      rw [hfil_eq regions (fun ρ' => !nestedInner.contains ρ') (fun ρ' => (outerOf r).contains ρ')]
      clear hndR
      have hstep_map : ∀ ou : List RegionVar,
          (ou.flatMap fun a =>
            (((nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains a)).map
              (fun ρ_in => (⟨id_main a, id_pipe ρ_in, outerChildEdge a ρ_in, iprop(emp)⟩ : HandoffEdge GF))).filter
              (fun e => e.consId == id_pipe r)).map (fun e => (e.prodId, e.pred))) =
          (ou.filter (fun ρ' => (outerOf r).contains ρ')).map (fun ρ' => (id_main ρ', outerChildEdge ρ' r)) := by
        intro ou
        induction ou with
        | nil => rfl
        | cons ρ' rest ih =>
          have hstep : (((nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ')).map
              (fun ρ_in => (⟨id_main ρ', id_pipe ρ_in, outerChildEdge ρ' ρ_in, iprop(emp)⟩ : HandoffEdge GF))).filter
              (fun e => e.consId == id_pipe r)).map (fun e => (e.prodId, e.pred)) =
              if (outerOf r).contains ρ' then [(id_main ρ', outerChildEdge ρ' r)] else [] := by
            by_cases ho : (outerOf r).contains ρ' = Bool.true
            · simp only [ho, ↓reduceIte]
              have hmem_ni : r ∈ nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ') :=
                List.mem_filter.mpr ⟨hr, ho⟩
              obtain ⟨xs₀, xs₁, hsp⟩ := List.mem_iff_append.mp hmem_ni
              have hnd_f := list_nodup_filter (fun ρ_in => (outerOf ρ_in).contains ρ') hndNI
              rw [hsp] at hnd_f ⊢
              simp only [List.map_append, List.map_cons, List.filter_append, List.filter_cons, beq_self_eq_true, ↓reduceIte]
              have hf0 : ∀ (xs : List RegionVar), (∀ a ∈ xs, a ≠ r) → (∀ a ∈ xs, a ∈ nestedInner) →
                  ((xs.map (fun ρ_in => (⟨id_main ρ', id_pipe ρ_in, outerChildEdge ρ' ρ_in, iprop(emp)⟩ : HandoffEdge GF))).filter
                    (fun e => e.consId == id_pipe r)) = [] := fun xs hne hsub => by
                rw [List.filter_eq_nil_iff]
                intro e he hb
                obtain ⟨ρ_in, hρ_in, rfl⟩ := List.mem_map.mp he
                exact hne ρ_in hρ_in (hinjP ρ_in (hsub ρ_in hρ_in) r hr (beq_iff_eq.mp hb))
              have hx0_ne : ∀ a ∈ xs₀, a ≠ r := fun a ha heq => by
                subst heq; exact (List.nodup_append.mp hnd_f).2.2 a ha a List.mem_cons_self rfl
              have hx1_ne : ∀ a ∈ xs₁, a ≠ r := fun a ha heq => by
                subst heq; exact (List.nodup_cons.mp (List.nodup_append.mp hnd_f).2.1).1 ha
              have hx0_sub : ∀ a ∈ xs₀, a ∈ nestedInner := fun a ha =>
                (List.mem_filter.mp (by rw [hsp]; exact List.mem_append_left _ ha)).1
              have hx1_sub : ∀ a ∈ xs₁, a ∈ nestedInner := fun a ha =>
                (List.mem_filter.mp (by rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ha))).1
              rw [hf0 xs₀ hx0_ne hx0_sub, hf0 xs₁ hx1_ne hx1_sub]; rfl
            · have hof : (outerOf r).contains ρ' = Bool.false := Bool.eq_false_iff.mpr ho
              simp only [hof, Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff, List.filter_eq_nil_iff]
              intro e he hb
              obtain ⟨ρ_in, hρ_in, rfl⟩ := List.mem_map.mp he
              obtain ⟨hρ_in_m, hρ_in_c⟩ := List.mem_filter.mp hρ_in
              have heq := hinjP ρ_in hρ_in_m r hr (beq_iff_eq.mp hb)
              subst heq; rw [hρ_in_c] at hof; cases hof
          by_cases ho : (outerOf r).contains ρ' = Bool.true
          · simp only [List.flatMap_cons, List.filter_cons, ho, ↓reduceIte, List.map_cons]
            rw [hstep, ih]; simp only [ho, ↓reduceIte]; rfl
          · have hof : (outerOf r).contains ρ' = Bool.false := Bool.eq_false_iff.mpr ho
            simp only [List.flatMap_cons, List.filter_cons, hof, Bool.false_eq_true, ↓reduceIte]
            rw [hstep, ih]; simp only [hof, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact hstep_map _
    rw [hex_eq]
    exact hperm_reg.map _
  · dsimp only [edgesExtraOuts, newEdges]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hb
    obtain ⟨ρ', hρ', he_r⟩ := List.mem_flatMap.mp he
    obtain ⟨hρ'_m, hρ'_n⟩ := List.mem_filter.mp hρ'
    obtain ⟨ρ_in, _, rfl⟩ := List.mem_map.mp he_r
    have heq := hinjM ρ' hρ'_m r (hsub_ni r hr) (beq_iff_eq.mp hb)
    subst heq; rw [List.contains_iff_mem.mpr hr] at hρ'_n; cases hρ'_n

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInnerDataTysAt_nil {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.nestedMutInnerDataTysAt r = [] → llbcNestedParamMutSlotsAt r τ v = []
  | .pair τ₀ τ₁, v, h => by
    simp only [Ty.nestedMutInnerDataTysAt, List.append_eq_nil_iff] at h
    cases v with
    | pair v₀ v₁ =>
      simp [llbcNestedParamMutSlotsAt,
        llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInnerDataTysAt_nil h.1,
        llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInnerDataTysAt_nil h.2]
    | _ => rfl
  | .refMut ρ' τ_in, v, h => by
    cases v with
    | borrowMut _ _ =>
      dsimp only [Ty.nestedMutInnerDataTysAt] at h
      dsimp only [llbcNestedParamMutSlotsAt]
      cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r)
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [hcond, ↓reduceIte] at h ⊢
        cases hgb : giveBackDataTy? [r] τ_in <;> simp [hgb] at h ⊢
    | _ => rfl
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _
  | .sum _ _, v, _ | .ref _ _, v, _ | .unsafeCell _, v, _ | .adt _, v, _ => by cases v <;> rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem noNestedMutUnderRegion_llbcBorrowsOutAtNested {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val},
      τ.noNestedMutUnderRegion r = Bool.true →
      ∀ p ∈ llbcBorrowsOutAtNested r τ v, isNestedMutSlot p.2 = Bool.false
  | .pair τ₀ τ₁, v, h, p, hp => by
    simp only [Ty.noNestedMutUnderRegion, Bool.and_eq_true] at h
    cases v with
    | pair v₀ v₁ =>
      simp only [llbcBorrowsOutAtNested, List.mem_append] at hp
      rcases hp with hp | hp
      · exact noNestedMutUnderRegion_llbcBorrowsOutAtNested h.1 p hp
      · exact noNestedMutUnderRegion_llbcBorrowsOutAtNested h.2 p hp
    | _ => simp [llbcBorrowsOutAtNested] at hp
  | .refMut ρ' τ_in, v, h, p, hp => by
    cases v with
    | borrowMut _ _ =>
      dsimp only [llbcBorrowsOutAtNested] at hp
      cases heq : (ρ' == r)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
      · simp only [heq, ↓reduceIte, List.mem_singleton] at hp; subst hp
        simp only [Ty.noNestedMutUnderRegion, heq, ↓reduceIte, Bool.not_eq_true'] at h
        exact h
    | _ => simp [llbcBorrowsOutAtNested] at hp
  | .bool, v, _, _, hp | .int, v, _, _, hp | .unit, v, _, _, hp | .rawPtr _, v, _, _, hp
  | .sum _ _, v, _, _, hp | .ref _ _, v, _, _, hp | .unsafeCell _, v, _, _, hp
  | .adt _, v, _, _, hp => by cases v <;> simp [llbcBorrowsOutAtNested] at hp

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valShrNodes_mkSym_false (σ : SymId) (τ : Ty) (ℓ : LLBC.Loan) (p : LLBC.ValHole) :
    ¬ valShrNodes (Val.mkSym σ τ) ℓ p := by
  dsimp only [Val.mkSym]; cases τ.hasBorrows <;> simp [valShrNodes]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem valShrTriples_loanMut_false (ℓ₀ : Loan) (τ : Ty) (ℓs : LLBC.Loan) (p : LLBC.ValHole) (ℓ : LLBC.Loan) :
    ¬ valShrTriples (.loanMut ℓ₀ τ) ℓs p ℓ := by
  simp [valShrTriples]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem valShrTriples_loanShr_mkSym_false (ℓ₀ : Loan) (σ : SymId) (τ : Ty)
    (ℓs : LLBC.Loan) (p : LLBC.ValHole) (ℓ : LLBC.Loan) :
    ¬ valShrTriples (.loanShr ℓ₀ (Val.mkSym σ τ)) ℓs p ℓ := by
  dsimp only [valShrTriples]
  rintro (⟨_, hn⟩ | ht)
  · exact valShrNodes_mkSym_false σ τ ℓ p hn
  · exact valShrTriples_mkSym_false σ τ ℓs p ℓ ht

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem triplesAddrAgree_empty_of_no_triples {L' : Loan → LLBC.Loan} {S' : ShrCtx} {vals : List Val}
    (hnone : ∀ w ∈ vals, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ) :
    ⊢ TriplesAddrAgree (GF := GF) L' S' (NestedShrTriple vals) := by
  dsimp only [TriplesAddrAgree, NestedShrTriple]
  iintro !> %ℓs %ℓ %p %a_r %a %u_pl %hv_s ⟨⟨%z, %hz, %ht⟩, _⟩ _ _
  exact False.elim (hnone z hz ℓs p ℓ ht)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem pipe_out_length_eq_outerChildSum
    (fd : FunDecl)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    {muts : List RetMutLeafN}
    (hmut_reg : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions)
    (hmut_noself : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion m.ρ = Bool.false)
    (hmut_gb : ∀ r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
        giveBackDataTy? [r] m.τ = some (eraseTyData m.τ))
    (houter_child : ∀ ρ_out r,
      Ty.nestedMutInnerDataTysForOuter ρ_out r fd.retTy =
        (muts.filter (fun m => m.ρ == ρ_out && m.ρ != r && isNestedMutSlot m.τ && m.τ.containsRegion r)).filterMap
          (fun m => giveBackDataTy? [r] m.τ))
    (ctx' : NestedResCtx GF) (id_main : RegionVar → AbsId)
    {r : RegionVar} (hr : r ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
    {aid : AbsId}
    (hchild_ctx : ∀ ρ' ∈ (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r).filter (fun ρ' => fd.regions.contains ρ'),
      ctx'.edgeChildTys (id_main ρ') aid = fd.outerEdgeDataTysAt ρ' r) :
    let outerParents := (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy r).filter
      (fun ρ' => fd.regions.contains ρ')
    ((outerParents.map fun ρ' => (ρ', (ctx'.edgeChildTys (id_main ρ') aid).length)).map Prod.snd).sum =
      (muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).length := by
  intro outerParents
  let activeMuts := muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)
  cases hact : activeMuts with
  | nil =>
    have hsum_eq : ((outerParents.map fun ρ' => (ρ', (ctx'.edgeChildTys (id_main ρ') aid).length)).map Prod.snd).sum =
        (outerParents.map fun ρ' => (fd.outerChildDataTysAt ρ').length).sum := by
      rw [List.map_map]; congr 1; apply List.map_congr_left
      intro ρ' hρ'; dsimp only [Function.comp_apply]; rw [hchild_ctx ρ' hρ']
      have hρ'_f := List.mem_filter.mp hρ'
      dsimp only [FunDecl.outerEdgeDataTysAt]
      rw [outActiveParent_unique_dataTys fd hws2 hret_regs hr hρ'_f.1 (by simpa using hρ'_f.2)]
    rw [hsum_eq]
    have hzero : ∀ ρ' ∈ outerParents, fd.outerChildDataTysAt ρ' = [] := fun ρ' hρ' => by
      obtain ⟨hρ'_o, hρ'_r⟩ := List.mem_filter.mp hρ'
      rw [outActiveParent_unique_dataTys fd hws2 hret_regs hr hρ'_o (by simpa using hρ'_r), houter_child ρ' r]
      have hsub : muts.filter (fun m => m.ρ == ρ' && m.ρ != r && isNestedMutSlot m.τ && m.τ.containsRegion r) = [] := by
        rw [List.filter_eq_nil_iff]
        intro m hm hcond
        have hm_am : m ∈ activeMuts := by
          refine List.mem_filter.mpr ⟨hm, ?_⟩
          simp only [Bool.and_eq_true] at hcond
          simp [hcond.1.2, hcond.2]
        rw [hact] at hm_am; cases hm_am
      rw [hsub]; rfl
    clear hchild_ctx hsum_eq
    suffices hgen : ∀ l : List RegionVar, (∀ ρ' ∈ l, fd.outerChildDataTysAt ρ' = []) →
        (l.map fun ρ' => (fd.outerChildDataTysAt ρ').length).sum =
          (([] : List RetMutLeafN).length) by
      change _ = activeMuts.length; rw [hact]; exact hgen outerParents hzero
    intro l hz
    induction l with
    | nil => rfl
    | cons ρ' rest ih =>
      simp only [List.map_cons, List.sum_cons, hz ρ' List.mem_cons_self]
      rw [List.length_nil, Nat.zero_add]
      exact ih fun x hx => hz x (List.mem_cons_of_mem _ hx)
  | cons m₀ rest =>
    have hm₀ : m₀ ∈ muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) := by
      change m₀ ∈ activeMuts; rw [hact]; exact List.mem_cons_self
    have hcs := pipe_childOutSlotData_eq fd hws2 hret_regs hret_child hmut_reg hmut_noself
      hmut_gb houter_child ctx' id_main hr hchild_ctx (vals := []) (projs := []) hm₀
    have hco_len : ((RegionAbs.mk aid [r] [] [] (outerParents.map id_main) [] Bool.false).childOutSlotData ctx'.edgeChildTys).length =
        activeMuts.length := by
      rw [hcs.2]; simp [List.length_mapIdx]; rfl
    have hco_sum : ((RegionAbs.mk aid [r] [] [] (outerParents.map id_main) [] Bool.false).childOutSlotData ctx'.edgeChildTys).length =
        (outerParents.map fun ρ' => (ctx'.edgeChildTys (id_main ρ') aid).length).sum := by
      rw [RegionAbs.childOutSlotData_length]; dsimp only; rw [List.map_map]; rfl
    rw [List.map_map]; exact hco_sum.symm.trans hco_len

def overrideAbsFracN (base : AbsId → FracMap) (pairs : List (AbsId × FracMap)) (a : AbsId) :
    FracMap :=
  match pairs.find? (fun p => p.1 == a) with
  | some p => p.2
  | none => base a

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem overrideAbsFracN_mem {base : AbsId → FracMap} :
    ∀ {pairs : List (AbsId × FracMap)}, (pairs.map Prod.fst).Nodup →
      ∀ {p : AbsId × FracMap}, p ∈ pairs → overrideAbsFracN base pairs p.1 = p.2
  | [], _, _, h => by cases h
  | x :: xs, hnd, p, hp => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp [overrideAbsFracN]
    · have hne : x.1 ≠ p.1 := fun h => hnd.1 ⟨p, hp', h.symm⟩
      simp only [overrideAbsFracN, List.find?_cons, beq_false_of_ne hne]
      exact overrideAbsFracN_mem hnd.2 hp'

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem overrideAbsFracN_not_mem {base : AbsId → FracMap} :
    ∀ {pairs : List (AbsId × FracMap)} {a : AbsId},
      a ∉ pairs.map Prod.fst → overrideAbsFracN base pairs a = base a
  | [], _, _ => rfl
  | x :: xs, a, hnot => by
    have hne : x.1 ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
    simp only [overrideAbsFracN, List.find?_cons, beq_false_of_ne hne]
    exact overrideAbsFracN_not_mem fun hm => hnot (List.mem_cons_of_mem _ hm)

def buildNestedAbsPrefix (regions rs nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId) (outerOf : RegionVar → List RegionVar)
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy := fun _ => [])
    (outerEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
    (noPureShr : Bool := Bool.false) : List RegionAbs :=
  let mainPairs := absIds.zip regions
  let pipePairs := pipeIds.zip nestedInner
  rs.flatMap fun r =>
    let aid_m := lookupRegionAbsId? mainPairs r |>.getD 0
    if nestedInner.contains r then
      let aid_p := lookupRegionAbsId? pipePairs r |>.getD 0
      let waits := (outerOf r).filterMap (lookupRegionAbsId? mainPairs)
      [ { absId := aid_p, regions := [r], vals := pipeVals r, projs := pipeProjs r,
          waitsOn := waits, edgeOutTys := [(aid_m, pipeChildTys r)], noPureShr := noPureShr },
        { absId := aid_m, regions := [r], vals := mainVals r, projs := mainProjs r,
          waitsOn := [aid_p], edgeOutTys := [], noPureShr := noPureShr } ]
    else
      let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap fun r_in =>
        (lookupRegionAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys r r_in)
      [ { absId := aid_m, regions := [r], vals := mainVals r, projs := mainProjs r,
          waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr } ]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem nestedMutInnerDataTysAt_eq_nil_of_collectNestedOuter_nil {r : RegionVar} :
    ∀ {τ : Ty}, τ.collectNestedOuterRegions r = [] → τ.nestedMutInnerDataTysAt r = []
  | .pair τ₀ τ₁, hc => by
    dsimp only [Ty.collectNestedOuterRegions] at hc
    obtain ⟨h0, h1⟩ := eraseDups_append_eq_nil hc
    simp [Ty.nestedMutInnerDataTysAt,
      nestedMutInnerDataTysAt_eq_nil_of_collectNestedOuter_nil h0,
      nestedMutInnerDataTysAt_eq_nil_of_collectNestedOuter_nil h1]
  | .refMut ρ' τ_in, hc => by
    by_cases heq : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · exfalso
      dsimp only [Ty.collectNestedOuterRegions] at hc
      simp only [heq, ↓reduceIte] at hc
      have hmem : ρ' ∈ (ρ' :: Ty.collectNestedOuterRegions r τ_in).eraseDups :=
        mem_eraseDups_iff.mpr List.mem_cons_self
      rw [hc] at hmem; cases hmem
    · have hnef := Bool.eq_false_iff.mpr heq
      simp [Ty.nestedMutInnerDataTysAt, hnef]
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _
  | .sum _ _, _ | .ref _ _, _ | .unsafeCell _, _ | .adt _, _ => rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.collectNestedOuterRegions r = [] → llbcNestedAdtShrSlotsAt r τ v = []
  | .pair τ₀ τ₁, v, hc => by
    dsimp only [Ty.collectNestedOuterRegions] at hc
    obtain ⟨h0, h1⟩ := eraseDups_append_eq_nil hc
    cases v with
    | pair v₀ v₁ =>
      simp [llbcNestedAdtShrSlotsAt,
        llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil h0,
        llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil h1]
    | _ => rfl
  | .refMut ρ' τ_in, v, hc => by
    cases v with
    | borrowMut _ _ =>
      by_cases heq : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
      · exfalso
        dsimp only [Ty.collectNestedOuterRegions] at hc
        simp only [heq, ↓reduceIte] at hc
        have hmem : ρ' ∈ (ρ' :: Ty.collectNestedOuterRegions r τ_in).eraseDups :=
          mem_eraseDups_iff.mpr List.mem_cons_self
        rw [hc] at hmem; cases hmem
      · have hnef := Bool.eq_false_iff.mpr heq
        simp [llbcNestedAdtShrSlotsAt, hnef]
    | _ => rfl
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _
  | .sum _ _, v, _ | .ref _ _, v, _ | .unsafeCell _, v, _ | .adt _, v, _ => by cases v <;> rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem buildNestedAbsPrefix_cons (regions : List RegionVar) (r : RegionVar)
    (rs nestedInner : List RegionVar) (absIds pipeIds : List AbsId) (outerOf : RegionVar → List RegionVar)
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy := fun _ => [])
    (outerEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
    (noPureShr : Bool := Bool.false) :
    buildNestedAbsPrefix regions (r :: rs) nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
        pipeChildTys outerEdgeTys noPureShr =
      (let mainPairs := absIds.zip regions
       let pipePairs := pipeIds.zip nestedInner
       let aid_m := lookupRegionAbsId? mainPairs r |>.getD 0
       if nestedInner.contains r then
         let aid_p := lookupRegionAbsId? pipePairs r |>.getD 0
         let waits := (outerOf r).filterMap (lookupRegionAbsId? mainPairs)
         [ { absId := aid_p, regions := [r], vals := pipeVals r, projs := pipeProjs r,
             waitsOn := waits, edgeOutTys := [(aid_m, pipeChildTys r)], noPureShr := noPureShr },
           { absId := aid_m, regions := [r], vals := mainVals r, projs := mainProjs r,
             waitsOn := [aid_p], edgeOutTys := [], noPureShr := noPureShr } ]
       else
         let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap fun r_in =>
           (lookupRegionAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys r r_in)
         [ { absId := aid_m, regions := [r], vals := mainVals r, projs := mainProjs r,
             waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr } ]) ++
      buildNestedAbsPrefix regions rs nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
        pipeChildTys outerEdgeTys noPureShr :=
  rfl

theorem buildNestedAbsPrefix_to_ownAbsList
    {γt : LLBC.ThreadId} {E : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx} {ρ_abs : SemEnv Eff}
    {ctx' : NestedResCtx GF} {fracsReq' fracsOut' : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (regions nestedInner : List RegionVar) (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar)
    (pipeProjs mainProjs : RegionVar → List AbsProj) (mainVals : RegionVar → List Val)
    (pipeChildTys : RegionVar → List DataTy) (outerEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool)
    (pipeEntry : RegionVar → BackClosure Eff → IProp GF)
    (mainNestEntry mainOutEntry : RegionVar → BackClosure Eff → IProp GF) :
    ∀ (rs : List RegionVar) (backs : List (BackClosure Eff)),
      (∀ r ∈ rs, r ∈ regions) →
      backs.length = rs.length + (rs.filter (fun r => nestedInner.contains r)).length →
      (∀ r ∈ rs, nestedInner.contains r = Bool.true → ∀ bp bm,
        (r, Bool.true, [bp, bm]) ∈ pairRegionsWithNestedBacks rs nestedInner backs →
        let aid_p := lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0
        let aid_m := lookupRegionAbsId? (absIds.zip regions) r |>.getD 0
        let waits := (outerOf r).filterMap (lookupRegionAbsId? (absIds.zip regions))
        let A_p : RegionAbs := RegionAbs.mk aid_p [r] [] (pipeProjs r) waits [(aid_m, pipeChildTys r)] noPureShr
        pipeEntry r bp ⊢
          OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' aid_p) (fracsOut' aid_p) A_p
            (extraOutsOf aid_p) (extraInOf aid_p) (extraShrOutsOf aid_p) (extraShrInOf aid_p)) →
      (∀ r ∈ rs, nestedInner.contains r = Bool.true → ∀ bp bm,
        (r, Bool.true, [bp, bm]) ∈ pairRegionsWithNestedBacks rs nestedInner backs →
        let aid_p := lookupRegionAbsId? (pipeIds.zip nestedInner) r |>.getD 0
        let aid_m := lookupRegionAbsId? (absIds.zip regions) r |>.getD 0
        let A_m : RegionAbs := RegionAbs.mk aid_m [r] (mainVals r) (mainProjs r) [aid_p] [] noPureShr
        mainNestEntry r bm ⊢
          OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' aid_m) (fracsOut' aid_m) A_m
            (extraOutsOf aid_m) (extraInOf aid_m) (extraShrOutsOf aid_m) (extraShrInOf aid_m)) →
      (∀ r ∈ rs, nestedInner.contains r = Bool.false → ∀ bm,
        (r, Bool.false, [bm]) ∈ pairRegionsWithNestedBacks rs nestedInner backs →
        let aid_m := lookupRegionAbsId? (absIds.zip regions) r |>.getD 0
        let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap fun r_in =>
          (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, outerEdgeTys r r_in)
        let A_m : RegionAbs := RegionAbs.mk aid_m [r] (mainVals r) (mainProjs r) [] outEdges noPureShr
        mainOutEntry r bm ⊢
          OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' aid_m) (fracsOut' aid_m) A_m
            (extraOutsOf aid_m) (extraInOf aid_m) (extraShrOutsOf aid_m) (extraShrInOf aid_m)) →
      ([∗list] entry ∈ pairRegionsWithNestedBacks rs nestedInner backs,
        let r := entry.1
        if entry.2.1 then
          match entry.2.2 with
          | [b_pipe, b_main] => iprop(pipeEntry r b_pipe ∗ mainNestEntry r b_main)
          | _ => iprop(False)
        else
          match entry.2.2 with
          | [b_main] => mainOutEntry r b_main
          | _ => iprop(False)) ⊢
        OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut'
          (buildNestedAbsPrefix regions rs nestedInner absIds pipeIds outerOf
            (fun _ => []) pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr)
          extraOutsOf extraInOf extraShrOutsOf extraShrInOf
  | [], _, _, _, _, _, _ => by simp [OwnAbsListNested, buildNestedAbsPrefix, pairRegionsWithNestedBacks]
  | r :: rs, backs, hsub, hlen, hpipe_one, hmain_nest_one, hmain_out_one => by
    have hr : r ∈ (r :: rs) := List.mem_cons_self
    have hsub' : ∀ x ∈ rs, x ∈ regions := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    by_cases hn : nestedInner.contains r = Bool.true
    · have hf : ((r :: rs).filter (fun x => nestedInner.contains x)).length =
          1 + (rs.filter (fun x => nestedInner.contains x)).length := by
        rw [List.filter_cons]; simp only [hn, ↓reduceIte, List.length_cons]; omega
      rw [List.length_cons, hf] at hlen
      cases backs with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons bp rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
        | cons bm bs =>
          have hlen' : bs.length = rs.length + (rs.filter (fun x => nestedInner.contains x)).length := by
            simp only [List.length_cons] at hlen; omega
          have hpr_eq : pairRegionsWithNestedBacks (r :: rs) nestedInner (bp :: bm :: bs) =
              (r, Bool.true, [bp, bm]) :: pairRegionsWithNestedBacks rs nestedInner bs := by
            dsimp only [pairRegionsWithNestedBacks]; simp only [hn, ↓reduceIte]
          have hpipe_tl : ∀ x ∈ rs, nestedInner.contains x = Bool.true → ∀ bp' bm',
              (x, Bool.true, [bp', bm']) ∈ pairRegionsWithNestedBacks rs nestedInner bs → _ :=
            fun x hx hnx bp' bm' hm =>
              hpipe_one x (List.mem_cons_of_mem _ hx) hnx bp' bm' (hpr_eq ▸ List.mem_cons_of_mem _ hm)
          have hmn_tl : ∀ x ∈ rs, nestedInner.contains x = Bool.true → ∀ bp' bm',
              (x, Bool.true, [bp', bm']) ∈ pairRegionsWithNestedBacks rs nestedInner bs → _ :=
            fun x hx hnx bp' bm' hm =>
              hmain_nest_one x (List.mem_cons_of_mem _ hx) hnx bp' bm' (hpr_eq ▸ List.mem_cons_of_mem _ hm)
          have hmo_tl : ∀ x ∈ rs, nestedInner.contains x = Bool.false → ∀ bm',
              (x, Bool.false, [bm']) ∈ pairRegionsWithNestedBacks rs nestedInner bs → _ :=
            fun x hx hnx bm' hm =>
              hmain_out_one x (List.mem_cons_of_mem _ hx) hnx bm' (hpr_eq ▸ List.mem_cons_of_mem _ hm)
          have ih := buildNestedAbsPrefix_to_ownAbsList regions nestedInner absIds pipeIds outerOf
            pipeProjs mainProjs mainVals pipeChildTys outerEdgeTys noPureShr
            pipeEntry mainNestEntry mainOutEntry
            rs bs hsub' hlen' hpipe_tl hmn_tl hmo_tl
          rw [hpr_eq, buildNestedAbsPrefix_cons (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr)]
          simp only [hn, ↓reduceIte, List.cons_append, List.nil_append]
          dsimp only [OwnAbsListNested]
          iintro H
          icases (BI.BigSepL.bigSepL_cons).mp $$ H with ⟨H1, Hrest⟩
          irevert H1; dsimp only; simp only [↓reduceIte]; iintro ⟨Hp, Hm⟩
          iapply (BI.BigSepL.bigSepL_cons (Φ := fun _ A =>
            OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' A.absId) (fracsOut' A.absId) A
              (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId))).mpr
          isplitl [Hp]; · iapply (hpipe_one r hr hn bp bm (hpr_eq ▸ List.mem_cons_self)) $$ Hp
          iapply (BI.BigSepL.bigSepL_cons (Φ := fun _ A =>
            OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' A.absId) (fracsOut' A.absId) A
              (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId))).mpr
          isplitl [Hm]; · iapply (hmain_nest_one r hr hn bp bm (hpr_eq ▸ List.mem_cons_self)) $$ Hm
          dsimp only [OwnAbsListNested] at ih
          iapply ih $$ Hrest
    · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hn
      have hf : ((r :: rs).filter (fun x => nestedInner.contains x)).length =
          (rs.filter (fun x => nestedInner.contains x)).length := by
        rw [List.filter_cons]; simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      rw [List.length_cons, hf] at hlen
      cases backs with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons bm bs =>
        have hlen' : bs.length = rs.length + (rs.filter (fun x => nestedInner.contains x)).length := by
          simp only [List.length_cons] at hlen; omega
        have hpr_eq : pairRegionsWithNestedBacks (r :: rs) nestedInner (bm :: bs) =
            (r, Bool.false, [bm]) :: pairRegionsWithNestedBacks rs nestedInner bs := by
          dsimp only [pairRegionsWithNestedBacks]; simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        have hpipe_tl : ∀ x ∈ rs, nestedInner.contains x = Bool.true → ∀ bp' bm',
            (x, Bool.true, [bp', bm']) ∈ pairRegionsWithNestedBacks rs nestedInner bs → _ :=
          fun x hx hnx bp' bm' hm =>
            hpipe_one x (List.mem_cons_of_mem _ hx) hnx bp' bm' (hpr_eq ▸ List.mem_cons_of_mem _ hm)
        have hmn_tl : ∀ x ∈ rs, nestedInner.contains x = Bool.true → ∀ bp' bm',
            (x, Bool.true, [bp', bm']) ∈ pairRegionsWithNestedBacks rs nestedInner bs → _ :=
          fun x hx hnx bp' bm' hm =>
            hmain_nest_one x (List.mem_cons_of_mem _ hx) hnx bp' bm' (hpr_eq ▸ List.mem_cons_of_mem _ hm)
        have hmo_tl : ∀ x ∈ rs, nestedInner.contains x = Bool.false → ∀ bm',
            (x, Bool.false, [bm']) ∈ pairRegionsWithNestedBacks rs nestedInner bs → _ :=
          fun x hx hnx bm' hm =>
            hmain_out_one x (List.mem_cons_of_mem _ hx) hnx bm' (hpr_eq ▸ List.mem_cons_of_mem _ hm)
        have ih := buildNestedAbsPrefix_to_ownAbsList regions nestedInner absIds pipeIds outerOf
          pipeProjs mainProjs mainVals pipeChildTys outerEdgeTys noPureShr
          pipeEntry mainNestEntry mainOutEntry
          rs bs hsub' hlen' hpipe_tl hmn_tl hmo_tl
        rw [hpr_eq, buildNestedAbsPrefix_cons (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (noPureShr := noPureShr)]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        dsimp only [OwnAbsListNested]
        iintro H
        icases (BI.BigSepL.bigSepL_cons).mp $$ H with ⟨Hm, Hrest⟩
        irevert Hm; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hm
        iapply (BI.BigSepL.bigSepL_cons (Φ := fun _ A =>
          OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' A.absId) (fracsOut' A.absId) A
            (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId))).mpr
        isplitl [Hm]; · iapply (hmain_out_one r hr hnf bm (hpr_eq ▸ List.mem_cons_self)) $$ Hm
        dsimp only [OwnAbsListNested] at ih
        iapply ih $$ Hrest

theorem flat_call_if_hasProjSig_to_projG
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd : FunDecl} {arg_llbcs : List LLBC.Val} {v_ret_llbc : LLBC.Val}
    {shrRets allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (_hlen_p : fd.params.length = arg_llbcs.length) :
    ∀ (rs : List RegionVar) (backHVs : List (BackClosure Eff)),
      ([∗list] p ∈ rs.zip backHVs,
        if fd.hasProjSig then
          ConcreteAbsInterpProjG (GF := GF) γt E p.1
            (llbcLoansAt p.1 fd.retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc)
            (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
            ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)
        else
          ConcreteAbsInterpG (GF := GF) γt E
            (llbcLoansAt p.1 fd.retTy v_ret_llbc)
            ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)) ⊢
      [∗list] p ∈ rs.zip backHVs,
        ConcreteAbsInterpProjG (GF := GF) γt E p.1
          (llbcLoansAt p.1 fd.retTy v_ret_llbc)
          (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc)
          (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
          ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
          ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
          ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack) := by
  by_cases hproj : fd.hasProjSig = Bool.true
  · intro rs backHVs
    have hcongr : (fun (_ : Nat) (p : RegionVar × BackClosure Eff) =>
        if fd.hasProjSig then
          ConcreteAbsInterpProjG (GF := GF) γt E p.1
            (llbcLoansAt p.1 fd.retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc)
            (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
            ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)
        else
          ConcreteAbsInterpG (GF := GF) γt E
            (llbcLoansAt p.1 fd.retTy v_ret_llbc)
            ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)) =
        (fun (_ : Nat) (p : RegionVar × BackClosure Eff) =>
          ConcreteAbsInterpProjG (GF := GF) γt E p.1
            (llbcLoansAt p.1 fd.retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc)
            (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
            ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)) := by
      funext _ p; simp only [hproj, ↓reduceIte]
    rw [hcongr]
  · have hnproj : fd.hasProjSig = Bool.false := Bool.eq_false_iff.mpr hproj
    have hnproj' := hnproj
    simp only [FunDecl.hasProjSig, Bool.or_eq_false_iff] at hnproj'
    rcases hnproj' with ⟨hret, hps⟩
    have hret_m : ∀ r, llbcMutProjSlotsAt r fd.retTy v_ret_llbc = [] := fun r =>
      llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false v_ret_llbc hret
    have hret_s : ∀ r, adtShrSlotsAt r fd.retTy v_ret_llbc = [] := fun r =>
      adtShrSlotsAt_eq_nil_of_hasProjTy_false v_ret_llbc hret
    have hp_m : ∀ r, ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] := fun r => by
      rw [List.flatMap_eq_nil_iff]
      intro q hq
      have hnp : q.1.2.hasProjTy = Bool.false := Bool.eq_false_iff.mpr fun ht =>
        absurd (List.any_eq_true.mpr ⟨q.1, (List.of_mem_zip hq).1, ht⟩) (by rw [hps]; decide)
      exact llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false q.2 hnp
    have hp_s : ∀ r, ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) = [] := fun r => by
      rw [List.flatMap_eq_nil_iff]
      intro q hq
      have hnp : q.1.2.hasProjTy = Bool.false := Bool.eq_false_iff.mpr fun ht =>
        absurd (List.any_eq_true.mpr ⟨q.1, (List.of_mem_zip hq).1, ht⟩) (by rw [hps]; decide)
      exact adtShrSlotsAt_eq_nil_of_hasProjTy_false q.2 hnp
    intro rs
    induction rs with
    | nil =>
      intro backHVs; simp only [List.zip_nil_left]
      exact BI.Affine.affine.trans (BI.BigSepL.bigSepL_nil).mpr
    | cons r rs ih =>
      intro backHVs
      cases backHVs with
      | nil =>
        simp only [List.zip_nil_right]
        exact BI.Affine.affine.trans (BI.BigSepL.bigSepL_nil).mpr
      | cons vb vbs =>
        dsimp only [List.zip_cons_cons]
        iintro H
        icases (BI.BigSepL.bigSepL_cons).mp $$ H with ⟨H1, Htl⟩
        iapply (BI.BigSepL.bigSepL_cons).mpr
        isplitl [H1]
        · have hel : (if fd.hasProjSig then
              ConcreteAbsInterpProjG (GF := GF) γt E r
                (llbcLoansAt r fd.retTy v_ret_llbc)
                (llbcMutProjSlotsAt r fd.retTy v_ret_llbc)
                (adtShrSlotsAt r fd.retTy v_ret_llbc)
                ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2)
                ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                (shrTokAt r shrRets) (shrTokAt r allShrs) vb (!fd.emitBack)
            else
              ConcreteAbsInterpG (GF := GF) γt E
                (llbcLoansAt r fd.retTy v_ret_llbc)
                ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2)
                (shrTokAt r shrRets) (shrTokAt r allShrs) vb (!fd.emitBack)) ⊢
              ConcreteAbsInterpProjG (GF := GF) γt E r
                (llbcLoansAt r fd.retTy v_ret_llbc)
                (llbcMutProjSlotsAt r fd.retTy v_ret_llbc)
                (adtShrSlotsAt r fd.retTy v_ret_llbc)
                ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2)
                ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                (shrTokAt r shrRets) (shrTokAt r allShrs) vb (!fd.emitBack) := by
            simp only [hnproj, Bool.false_eq_true, ↓reduceIte]
            rw [hret_m r, hret_s r, hp_m r, hp_s r]
            exact (concreteAbsInterpG_iff_projG (GF := GF) γt E r _ _ _ _ vb (!fd.emitBack)).mp
          iapply hel $$ H1
        · iapply (ih vbs) $$ Htl

theorem flat_call_projG_to_ownAbsList
    {γt : LLBC.ThreadId} {E : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {loansInFn : RegionVar → List (LLBC.Loan × Ty)}
    {projMutInFn projShrInFn : RegionVar → List (Ty × LLBC.Val)}
    {borrowsOutFn : RegionVar → List (LLBC.Loan × Ty)}
    {projMutOutFn projShrOutFn : RegionVar → List (Ty × LLBC.Val)}
    {shrInFn shrOutFn : RegionVar → List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {absMk : RegionVar → RegionAbs} {calleePureShr : Bool}
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → calleePureShr = Bool.true)
    {absIds : List AbsId} {regions : List RegionVar} {backHVs : List (BackClosure Eff)}
    (hlen_a : absIds.length = regions.length) (hlen_b : backHVs.length = regions.length)
    (hcons : ∀ A ∈ (absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 },
      ctx'.consumers A.absId = [])
    (hq : ∀ q ∈ absIds.zip (regions.zip backHVs),
      let A : RegionAbs := { absMk q.2.1 with absId := q.1 }
      let r : RegionVar := q.2.1
      ρ_abs.getBack q.1 = some q.2.2 ∧
      (∀ ℓ, (fracsReq' q.1 ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
      (∀ ℓ, (fracsOut' q.1 ℓ).isSome = A.containsTopBorrowShrRes ℓ) ∧
      (∀ hvs, absMutLoanInputs (GF := GF) γt L' (regionAbsLoanMutTys A) hvs ⊢
        absMutLoanInputs (GF := GF) γt id (loansInFn r) hvs) ∧
      (loansInFn r).length = A.numLoansMut ∧
      A.numBorrowsMut = (borrowsOutFn r).length ∧
      (A.projs.filterMap AbsProj.projLoansSlotData?).length = (projMutInFn r).length ∧
      (A.projs.filterMap AbsProj.projBorrowsSlotData?).length = (projMutOutFn r).length ∧
      (∀ hvs, hvs.length = A.numBorrowsMut →
        concreteAbsMutOutputs (GF := GF) γt (borrowsOutFn r) hvs ⊢
          absMutBorrowOutputs γt L' (regionAbsBorrowMutTys A) hvs) ∧
      (∀ hvs, hvs.length = (projMutInFn r).length →
        absProjMutInputs (GF := GF) γt S_sym A.projs hvs ⊢ concreteProjMut γt r (projMutInFn r) hvs) ∧
      (∀ hvs, hvs.length = (projMutOutFn r).length →
        concreteProjMut (GF := GF) γt r (projMutOutFn r) hvs ⊢ absProjMutOutputs γt S_sym A.projs hvs) ∧
      (∀ ls_in,
        iprop(⌜ls_in.Nodup ∧ (∀ ℓ, (fracsReq' q.1 ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ ∗
          shrTokBag (GF := GF) γt L' S' (fracsReq' q.1) ls_in ∗ absProjShrInputs γt S_sym A.projs) ⊢
          iprop(rawShrTokBag γt (shrInFn r) ∗ concreteProjShr γt r (projShrInFn r))) ∧
      (iprop(rawShrTokBag (GF := GF) γt (shrOutFn r) ∗ concreteProjShr γt r (projShrOutFn r)) ⊢
        iprop(∃ ls_out, ⌜ls_out.Nodup ∧ (∀ ℓ, (fracsOut' q.1 ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
          shrTokBag γt L' S' (fracsOut' q.1) ls_out ∗ absProjShrOutputs γt S_sym A.projs)) ∧
      (∀ w ∈ A.vals, valNoNestedLoanShr w = Bool.true))
    (hwaits : ∀ A ∈ (absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 }, A.waitsOn = [])
    (hnop : ∀ A ∈ (absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 },
      ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnolm : ∀ A ∈ (absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 },
      ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnobm : ∀ A ∈ (absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 },
      ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnotStatic : ∀ A ∈ (absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 },
      A.isStatic = Bool.false) :
    ([∗list] p ∈ regions.zip backHVs,
      ConcreteAbsInterpProjG (GF := GF) γt E p.1 (loansInFn p.1) (projMutInFn p.1) (projShrInFn p.1)
        (borrowsOutFn p.1) (projMutOutFn p.1) (projShrOutFn p.1)
        (shrInFn p.1) (shrOutFn p.1) p.2 calleePureShr) ⊢
      OwnAbsListNested γt E L' S' S_sym ρ_abs ctx' fracsReq' fracsOut'
        ((absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 }) := by
  have hown := @concreteAbsInterpProjG_list_to_ownAbsList hlc GF _ Eff _ γt E L' S' S_sym ρ_abs
    fracsReq' fracsOut' loansInFn projMutInFn projShrInFn borrowsOutFn projMutOutFn projShrOutFn
    shrInFn shrOutFn absMk calleePureShr hpure absIds regions backHVs hlen_a hlen_b hq
  have hlift := OwnAbsListNested.of_ownAbsList (GF := GF) (γt := γt) (M := E)
    (L := L') (S := S') (S_sym := S_sym) (ρ := ρ_abs) (ctx := ctx')
    (fracsReq := fracsReq') (fracsOut := fracsOut') hwaits hnop hnolm hnobm hcons hnotStatic
  exact BI.entails_trans hown hlift

end NestedAbsAssembly

end LeanDev.LLBCSharp.IrisWP
