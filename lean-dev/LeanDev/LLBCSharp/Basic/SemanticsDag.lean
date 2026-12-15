import LeanDev.LLBCSharp.Basic.SemanticsBase

/-!
# Stage 2b General-DAG Pure Structural & Accessor Lemmas

Companion module to `SemanticsDagBase` and `SemanticsBase` providing pure structural,
edge/consumer-matching, freshness, pending-projector, and signature-extraction lemmas
for general-DAG abstractions (`buildDagAbsList`, `ProjOutputDag`, `InitExternDag`,
`ProjInputDag`, `WellTypedArgDag`, `InstSig.mkDag`, `InitSym.mkDag`, `FinalSym.mkDag`).

Does NOT import `EnvStateITree` or any Iris modules.
-/

namespace LeanDev.LLBCSharp

/-! ## 1. `lookupDagAbsId?` & `outlivesChildrenFor` Helpers -/

private theorem nodup_getElem_inj_local {α : Type _} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: _, hnd, 0, j + 1, _, hj, heq => by
    exfalso
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact hnd.1 (heq ▸ List.getElem_mem _)
  | _ :: _, hnd, i + 1, 0, hi, _, heq => by
    exfalso
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact hnd.1 (heq.symm ▸ List.getElem_mem _)
  | _ :: _, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_inj_local hnd.2 (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) heq)

theorem nestedInnerRegionsDagOf_nodup {regions : List RegionVar} (hndReg : regions.Nodup)
    (paramTys : List Ty) (retTy : Ty) :
    (nestedInnerRegionsDagOf regions paramTys retTy).Nodup := by
  dsimp only [nestedInnerRegionsDagOf]
  exact hndReg.filter _

theorem FunDecl.nestedInnerRegionsDag_nodup {fd : FunDecl} (hndReg : fd.regions.Nodup) :
    fd.nestedInnerRegionsDag.Nodup :=
  nestedInnerRegionsDagOf_nodup hndReg _ _


theorem lookupDagAbsId?_mem {absIds : List AbsId} {rs : List RegionVar}
    (hlen : absIds.length = rs.length) (hnd : rs.Nodup) {ρ : RegionVar} (hρ : ρ ∈ rs) :
    ∃ aid ∈ absIds, lookupDagAbsId? (absIds.zip rs) ρ = some aid := by
  induction rs generalizing absIds with
  | nil => cases hρ
  | cons r rs ih =>
    cases absIds with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hρ with rfl | htl
      · exact ⟨a, List.mem_cons_self, by simp [lookupDagAbsId?]⟩
      · obtain ⟨aid, haid, hlk⟩ := ih hlen hnd.2 htl
        have hne : (r == ρ) = Bool.false := beq_false_of_ne (fun h => hnd.1 (h ▸ htl))
        refine ⟨aid, List.mem_cons_of_mem _ haid, ?_⟩
        dsimp only [lookupDagAbsId?] at hlk ⊢
        rw [List.zip_cons_cons, List.findSome?_cons]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact hlk

theorem lookupDagAbsId?_some_iff {absIds : List AbsId} {rs : List RegionVar}
    (hlen : absIds.length = rs.length) (hnd : rs.Nodup) {ρ : RegionVar} {aid : AbsId} :
    lookupDagAbsId? (absIds.zip rs) ρ = some aid ↔
      ∃ i, ∃ hi : i < rs.length, rs[i] = ρ ∧ absIds[i]'(hlen ▸ hi) = aid := by
  induction rs generalizing absIds with
  | nil =>
    cases absIds <;> simp [lookupDagAbsId?]
  | cons r rs ih =>
    cases absIds with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnd
      constructor
      · intro hlk
        by_cases hρ : (r == ρ) = Bool.true
        · have hreq : r = ρ := beq_iff_eq.mp hρ
          dsimp only [lookupDagAbsId?] at hlk
          rw [List.zip_cons_cons, List.findSome?_cons] at hlk
          simp only [hρ, ↓reduceIte, Option.some.injEq] at hlk
          exact ⟨0, Nat.zero_lt_succ _, hreq, hlk⟩
        · have hrf : (r == ρ) = Bool.false := Bool.eq_false_iff.mpr hρ
          dsimp only [lookupDagAbsId?] at hlk
          rw [List.zip_cons_cons, List.findSome?_cons] at hlk
          simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hlk
          obtain ⟨j, hj, hrj, haj⟩ := (ih hlen hnd.2).mp hlk
          exact ⟨j + 1, Nat.succ_lt_succ hj, hrj, haj⟩
      · rintro ⟨i, hi, hri, hai⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hri hai
          subst hri; subst hai
          simp [lookupDagAbsId?]
        | succ j =>
          simp only [List.getElem_cons_succ] at hri hai
          have hj : j < rs.length := Nat.lt_of_succ_lt_succ hi
          have hne : (r == ρ) = Bool.false := beq_false_of_ne (fun h => by
            subst h; exact hnd.1 (hri ▸ List.getElem_mem hj))
          dsimp only [lookupDagAbsId?]
          rw [List.zip_cons_cons, List.findSome?_cons]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact (ih hlen hnd.2).mpr ⟨j, hj, hri, hai⟩

theorem lookupDagAbsId?_getElem {absIds : List AbsId} {rs : List RegionVar}
    (hlen : absIds.length = rs.length) (hnd : rs.Nodup) {i : Nat} (hi : i < rs.length) :
    lookupDagAbsId? (absIds.zip rs) rs[i] = some (absIds[i]'(hlen ▸ hi)) :=
  (lookupDagAbsId?_some_iff hlen hnd).mpr ⟨i, hi, rfl, rfl⟩

theorem lookupDagAbsId?_inj {absIds : List AbsId} {rs : List RegionVar}
    (hlen : absIds.length = rs.length) (hndAbs : absIds.Nodup) (hndRs : rs.Nodup)
    {ρ₁ ρ₂ : RegionVar} {aid : AbsId}
    (h₁ : lookupDagAbsId? (absIds.zip rs) ρ₁ = some aid)
    (h₂ : lookupDagAbsId? (absIds.zip rs) ρ₂ = some aid) :
    ρ₁ = ρ₂ := by
  obtain ⟨i, hi, rfl, ha₁⟩ := (lookupDagAbsId?_some_iff hlen hndRs).mp h₁
  obtain ⟨j, hj, rfl, ha₂⟩ := (lookupDagAbsId?_some_iff hlen hndRs).mp h₂
  have hij : i = j := nodup_getElem_inj_local hndAbs (hlen ▸ hi) (hlen ▸ hj) (ha₁.trans ha₂.symm)
  subst hij; rfl

theorem lookupDagAbsId?_getD_inj {absIds : List AbsId} {rs : List RegionVar}
    (hlen : absIds.length = rs.length) (hndAbs : absIds.Nodup) (hndRs : rs.Nodup)
    {ρ₁ ρ₂ : RegionVar} (hρ₁ : ρ₁ ∈ rs) (hρ₂ : ρ₂ ∈ rs)
    (heq : (lookupDagAbsId? (absIds.zip rs) ρ₁).getD 0 =
           (lookupDagAbsId? (absIds.zip rs) ρ₂).getD 0) :
    ρ₁ = ρ₂ := by
  obtain ⟨a₁, _, hlk₁⟩ := lookupDagAbsId?_mem hlen hndRs hρ₁
  obtain ⟨a₂, _, hlk₂⟩ := lookupDagAbsId?_mem hlen hndRs hρ₂
  rw [hlk₁, hlk₂] at heq
  dsimp only [Option.getD] at heq
  subst heq
  exact lookupDagAbsId?_inj hlen hndAbs hndRs hlk₁ hlk₂

theorem lookupDagAbsId?_getD_mem {absIds : List AbsId} {rs : List RegionVar}
    (hlen : absIds.length = rs.length) (hnd : rs.Nodup) {ρ : RegionVar} (hρ : ρ ∈ rs) :
    (lookupDagAbsId? (absIds.zip rs) ρ).getD 0 ∈ absIds := by
  obtain ⟨aid, haid, hlk⟩ := lookupDagAbsId?_mem hlen hnd hρ
  rw [hlk]; exact haid

theorem outlivesChildrenFor_mem_iff {regions nestedInner : List RegionVar}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {r_long r_short : RegionVar} :
    r_short ∈ outlivesChildrenFor regions nestedInner outerOf outlives r_long ↔
      (r_long, r_short) ∈ outlives ∧ r_short ∈ regions ∧ r_short ≠ r_long ∧
      (!(nestedInner.contains r_long && (outerOf r_long).contains r_short)) = Bool.true := by
  simp only [outlivesChildrenFor, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨⟨rl, rs⟩, hmem, hif⟩
    by_cases hc : (rl == r_long && regions.contains rs && rs != r_long &&
        !(nestedInner.contains r_long && (outerOf r_long).contains rs)) = Bool.true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hif
      subst hif
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
      rcases hc with ⟨⟨⟨rfl, hreg⟩, hne⟩, hnot⟩
      exact ⟨hmem, List.contains_iff_mem.mp hreg, hne, hnot⟩
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at hif
      cases hif
  · rintro ⟨hmem, hreg, hne, hnot⟩
    refine ⟨(r_long, r_short), hmem, ?_⟩
    have hc : (r_long == r_long && regions.contains r_short && r_short != r_long &&
        !(nestedInner.contains r_long && (outerOf r_long).contains r_short)) = Bool.true := by
      rw [beq_self_eq_true, List.contains_iff_mem.mpr hreg, bne_iff_ne.mpr hne, hnot]
      rfl
    simp only [hc, ↓reduceIte]

theorem outlivesChildrenFor_mem_regions {regions nestedInner : List RegionVar}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {r_long r_short : RegionVar}
    (h : r_short ∈ outlivesChildrenFor regions nestedInner outerOf outlives r_long) :
    r_short ∈ regions :=
  (outlivesChildrenFor_mem_iff.mp h).2.1

/-! ## 2. `buildDagAbsList` Structural, `edgeOutTys`, `waitsOn`, & `consumers` Lemmas -/

private theorem flatMap_length_add_filter {α : Type _} (l : List α) (p : α → Bool) :
    (l.flatMap (fun x => if p x then [(), ()] else [()])).length =
      l.length + (l.filter p).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.filter_cons]
    by_cases hx : p x = Bool.true
    · simp only [hx, ↓reduceIte, List.length_cons, List.length_nil] at ih ⊢
      omega
    · have hxf : p x = Bool.false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at ih ⊢
      omega

theorem buildDagAbsList_length (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar) (outlives : List (RegionVar × RegionVar))
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool)
    (hndReg : regions.Nodup) (hndNi : nestedInner.Nodup)
    (hsub : ∀ ρ ∈ nestedInner, ρ ∈ regions) :
    (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr).length =
      regions.length + nestedInner.length := by
  have hmap_len :
      (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
        pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr).length =
        (regions.flatMap (fun ρ => if nestedInner.contains ρ then [(), ()] else [()])).length := by
    have hunit : ∀ (l₁ : List RegionAbs) (l₂ : List Unit),
        l₁.map (fun _ => ()) = l₂ → l₁.length = l₂.length := fun l₁ l₂ h => by
      simpa using congrArg List.length h
    refine hunit _ _ ?_
    simp only [buildDagAbsList, List.map_flatMap]
    congr 1; funext ρ
    split <;> rfl
  rw [hmap_len, flatMap_length_add_filter]
  congr 1
  have hndFilt : (regions.filter (fun ρ => nestedInner.contains ρ)).Nodup :=
    hndReg.filter _
  have hcount : ∀ {l : List RegionVar}, l.Nodup → ∀ ρ : RegionVar,
      l.count ρ = if ρ ∈ l then 1 else 0 := by
    intro l hl ρ
    induction l with
    | nil => simp
    | cons y ys ih =>
      rw [List.nodup_cons] at hl
      by_cases hxy : ρ = y
      · subst hxy
        have h0 : ys.count ρ = 0 := List.count_eq_zero.mpr hl.1
        simp [h0]
      · have hmem_iff : (ρ ∈ y :: ys) ↔ (ρ ∈ ys) := by simp [hxy]
        simp [Ne.symm hxy, ih hl.2, hmem_iff]
  have hperm : (regions.filter (fun ρ => nestedInner.contains ρ)).Perm nestedInner := by
    rw [List.perm_iff_count]
    intro ρ
    rw [hcount hndFilt ρ, hcount hndNi ρ]
    by_cases hmem : ρ ∈ nestedInner
    · have hmem_f : ρ ∈ regions.filter (fun r => nestedInner.contains r) :=
        List.mem_filter.mpr ⟨hsub ρ hmem, List.contains_iff_mem.mpr hmem⟩
      simp only [hmem, hmem_f, ↓reduceIte]
    · have hnm : ρ ∉ regions.filter (fun r => nestedInner.contains r) := fun h =>
        hmem (List.contains_iff_mem.mp (List.mem_filter.mp h).2)
      simp only [hmem, hnm, ↓reduceIte]
  exact hperm.length_eq

theorem buildDagAbsList_map_absId_eq (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar) (outlives : List (RegionVar × RegionVar))
    (pv₁ pv₂ : RegionVar → List Val) (pp₁ pp₂ : RegionVar → List AbsProj)
    (mv₁ mv₂ : RegionVar → List Val) (mp₁ mp₂ : RegionVar → List AbsProj)
    (pct₁ pct₂ : RegionVar → List DataTy)
    (oet₁ oet₂ lyt₁ lyt₂ : RegionVar → RegionVar → List DataTy)
    (nps₁ nps₂ : Bool) :
    (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pv₁ pp₁ mv₁ mp₁ pct₁ oet₁ lyt₁ nps₁).map RegionAbs.absId =
    (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pv₂ pp₂ mv₂ mp₂ pct₂ oet₂ lyt₂ nps₂).map RegionAbs.absId := by
  simp only [buildDagAbsList, List.map_flatMap]
  congr 1; funext ρ
  split <;> rfl

theorem buildDagAbsList_map_absId_regions_eq (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar) (outlives : List (RegionVar × RegionVar))
    (pv₁ pv₂ : RegionVar → List Val) (pp₁ pp₂ : RegionVar → List AbsProj)
    (mv₁ mv₂ : RegionVar → List Val) (mp₁ mp₂ : RegionVar → List AbsProj)
    (pct₁ pct₂ : RegionVar → List DataTy)
    (oet₁ oet₂ lyt₁ lyt₂ : RegionVar → RegionVar → List DataTy)
    (nps₁ nps₂ : Bool) :
    (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pv₁ pp₁ mv₁ mp₁ pct₁ oet₁ lyt₁ nps₁).map (fun A => (A.absId, A.regions)) =
    (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pv₂ pp₂ mv₂ mp₂ pct₂ oet₂ lyt₂ nps₂).map (fun A => (A.absId, A.regions)) := by
  simp only [buildDagAbsList, List.map_flatMap]
  congr 1; funext ρ
  split <;> rfl

theorem buildDagAbsList_eq_of_absId {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlenMain : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = nestedInner.length)
    (hndAll : (absIds ++ pipeIds).Nodup)
    (hndReg : regions.Nodup) (hndNi : nestedInner.Nodup)
    (hsub : ∀ ρ ∈ nestedInner, ρ ∈ regions)
    {A B : RegionAbs}
    (hA : A ∈ buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr)
    (hB : B ∈ buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr)
    (hid : A.absId = B.absId) : A = B := by
  have hnd := (buildDagAbsList_nodup_absId regions nestedInner absIds pipeIds outerOf outlives
    pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    hndReg hsub hndNi hlenMain hlenPipe hndAll).1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
  have hid' : ((buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr).map
      RegionAbs.absId)[i]'(by simp [hi]) =
    ((buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr).map
      RegionAbs.absId)[j]'(by simp [hj]) := by
    simpa using hid
  have hij : i = j := nodup_getElem_inj_local hnd (by simp [hi]) (by simp [hj]) hid'
  subst hij; rfl

theorem buildDagAbsList_mem_pipe {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    {ρ : RegionVar} (hρ : ρ ∈ regions) (hni : ρ ∈ nestedInner) :
    { absId := (lookupDagAbsId? (pipeIds.zip nestedInner) ρ).getD 0
      regions := [ρ]
      vals := pipeVals ρ
      projs := pipeProjs ρ
      waitsOn := ((outerOf ρ).filter (fun ρ' => regions.contains ρ')).filterMap
        (lookupDagAbsId? (absIds.zip regions))
      edgeOutTys := [((lookupDagAbsId? (absIds.zip regions) ρ).getD 0, pipeChildTys ρ)]
      noPureShr := noPureShr } ∈
    buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr := by
  dsimp only [buildDagAbsList]
  rw [List.mem_flatMap]
  refine ⟨ρ, hρ, ?_⟩
  simp only [List.contains_iff_mem.mpr hni, ↓reduceIte]
  exact List.mem_cons_self

theorem buildDagAbsList_mem_main {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    {ρ : RegionVar} (hρ : ρ ∈ regions) :
    { absId := (lookupDagAbsId? (absIds.zip regions) ρ).getD 0
      regions := [ρ]
      vals := mainVals ρ
      projs := mainProjs ρ
      waitsOn :=
        let mainWaitsOutl := (outlivesChildrenFor regions nestedInner outerOf outlives ρ).filterMap
          (lookupDagAbsId? (absIds.zip regions))
        if nestedInner.contains ρ then
          (lookupDagAbsId? (pipeIds.zip nestedInner) ρ).getD 0 :: mainWaitsOutl
        else mainWaitsOutl
      edgeOutTys :=
        let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap
          fun r_in => (lookupDagAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe =>
            (id_pipe, outerEdgeTys ρ r_in)
        let outlEdgesOut :=
          (regions.filter (fun r_long =>
            (outlivesChildrenFor regions nestedInner outerOf outlives r_long).contains ρ)).filterMap
            fun r_long => (lookupDagAbsId? (absIds.zip regions) r_long).map fun id_long =>
              (id_long, outlivesEdgeTys ρ r_long)
        nestEdgesOut ++ outlEdgesOut
      noPureShr := noPureShr } ∈
    buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr := by
  dsimp only [buildDagAbsList]
  rw [List.mem_flatMap]
  refine ⟨ρ, hρ, ?_⟩
  by_cases hni : nestedInner.contains ρ = Bool.true
  · simp only [hni, ↓reduceIte]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · have hnf : nestedInner.contains ρ = Bool.false := Bool.eq_false_iff.mpr hni
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_singleton_self _

theorem buildDagAbsList_mem_cases {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool} {A : RegionAbs}
    (hA : A ∈ buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr) :
    (∃ ρ ∈ regions, ρ ∈ nestedInner ∧
      A = { absId := (lookupDagAbsId? (pipeIds.zip nestedInner) ρ).getD 0
            regions := [ρ]
            vals := pipeVals ρ
            projs := pipeProjs ρ
            waitsOn := ((outerOf ρ).filter (fun ρ' => regions.contains ρ')).filterMap
              (lookupDagAbsId? (absIds.zip regions))
            edgeOutTys := [((lookupDagAbsId? (absIds.zip regions) ρ).getD 0, pipeChildTys ρ)]
            noPureShr := noPureShr }) ∨
    (∃ ρ ∈ regions,
      A = { absId := (lookupDagAbsId? (absIds.zip regions) ρ).getD 0
            regions := [ρ]
            vals := mainVals ρ
            projs := mainProjs ρ
            waitsOn :=
              let mainWaitsOutl := (outlivesChildrenFor regions nestedInner outerOf outlives ρ).filterMap
                (lookupDagAbsId? (absIds.zip regions))
              if nestedInner.contains ρ then
                (lookupDagAbsId? (pipeIds.zip nestedInner) ρ).getD 0 :: mainWaitsOutl
              else mainWaitsOutl
            edgeOutTys :=
              let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap
                fun r_in => (lookupDagAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe =>
                  (id_pipe, outerEdgeTys ρ r_in)
              let outlEdgesOut :=
                (regions.filter (fun r_long =>
                  (outlivesChildrenFor regions nestedInner outerOf outlives r_long).contains ρ)).filterMap
                  fun r_long => (lookupDagAbsId? (absIds.zip regions) r_long).map fun id_long =>
                    (id_long, outlivesEdgeTys ρ r_long)
              nestEdgesOut ++ outlEdgesOut
            noPureShr := noPureShr }) := by
  dsimp only [buildDagAbsList] at hA
  rw [List.mem_flatMap] at hA
  obtain ⟨ρ, hρ, hmem⟩ := hA
  by_cases hni : nestedInner.contains ρ = Bool.true
  · simp only [hni, ↓reduceIte] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem₂
    · exact Or.inl ⟨ρ, hρ, List.contains_iff_mem.mp hni, rfl⟩
    · rcases List.mem_singleton.mp hmem₂ with rfl
      exact Or.inr ⟨ρ, hρ, by simp only [hni, ↓reduceIte]⟩
  · have hnf : nestedInner.contains ρ = Bool.false := Bool.eq_false_iff.mpr hni
    simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hmem
    rcases List.mem_singleton.mp hmem with rfl
    exact Or.inr ⟨ρ, hρ, by simp only [hnf, Bool.false_eq_true, ↓reduceIte]⟩

private theorem filterMap_lookup_nodup {absIds : List AbsId} {rs rs' : List RegionVar}
    (hlen : absIds.length = rs.length) (hndAbs : absIds.Nodup) (hndRs : rs.Nodup)
    (hndRs' : rs'.Nodup) :
    (rs'.filterMap (lookupDagAbsId? (absIds.zip rs))).Nodup := by
  induction rs' with
  | nil => simp
  | cons r tl ih =>
    rw [List.nodup_cons] at hndRs'
    have iht := ih hndRs'.2
    dsimp only [List.filterMap_cons]
    cases hlk : lookupDagAbsId? (absIds.zip rs) r with
    | none => exact iht
    | some aid =>
      rw [List.nodup_cons]
      refine ⟨?_, iht⟩
      intro hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨r₂, hr₂, hlk₂⟩ := hmem
      have heq := lookupDagAbsId?_inj hlen hndAbs hndRs hlk hlk₂
      subst heq
      exact hndRs'.1 hr₂

theorem buildDagAbsList_waitsOn_nodup {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlenMain : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = nestedInner.length)
    (hndAll : (absIds ++ pipeIds).Nodup)
    (hndReg : regions.Nodup) (hndNi : nestedInner.Nodup)
    (hndOuter : ∀ ρ ∈ nestedInner, (outerOf ρ).Nodup)
    {A : RegionAbs}
    (hA : A ∈ buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr) :
    A.waitsOn.Nodup := by
  have hndAbs : absIds.Nodup := (List.nodup_append.mp hndAll).1
  have hndPipe : pipeIds.Nodup := (List.nodup_append.mp hndAll).2.1
  have hdisj := (List.nodup_append.mp hndAll).2.2
  rcases buildDagAbsList_mem_cases hA with ⟨ρ, hρ, hni, rfl⟩ | ⟨ρ, hρ, rfl⟩
  · exact filterMap_lookup_nodup hlenMain hndAbs hndReg ((hndOuter ρ hni).filter _)
  · dsimp only
    have hndOutl :
        ((outlivesChildrenFor regions nestedInner outerOf outlives ρ).filterMap
          (lookupDagAbsId? (absIds.zip regions))).Nodup :=
      filterMap_lookup_nodup hlenMain hndAbs hndReg (outlivesChildrenFor_nodup _ _ _ _ _)
    by_cases hni : nestedInner.contains ρ = Bool.true
    · simp only [hni, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, hndOutl⟩
      intro hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨rs, hrs, hlk⟩ := hmem
      have haid_abs : (lookupDagAbsId? (absIds.zip regions) rs).getD 0 ∈ absIds :=
        lookupDagAbsId?_getD_mem hlenMain hndReg (outlivesChildrenFor_mem_regions hrs)
      have haid_pipe : (lookupDagAbsId? (pipeIds.zip nestedInner) ρ).getD 0 ∈ pipeIds :=
        lookupDagAbsId?_getD_mem hlenPipe hndNi (List.contains_iff_mem.mp hni)
      rw [hlk] at haid_abs
      exact hdisj _ haid_abs _ haid_pipe rfl
    · have hnf : nestedInner.contains ρ = Bool.false := Bool.eq_false_iff.mpr hni
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact hndOutl

theorem buildDagAbsList_consumers_nodup {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlenMain : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = nestedInner.length)
    (hndAll : (absIds ++ pipeIds).Nodup)
    (hndReg : regions.Nodup) (hndNi : nestedInner.Nodup)
    {A : RegionAbs}
    (hA : A ∈ buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr) :
    A.consumers.Nodup := by
  have hndAbs : absIds.Nodup := (List.nodup_append.mp hndAll).1
  have hndPipe : pipeIds.Nodup := (List.nodup_append.mp hndAll).2.1
  have hdisj := (List.nodup_append.mp hndAll).2.2
  rcases buildDagAbsList_mem_cases hA with ⟨ρ, _, _, rfl⟩ | ⟨ρ, _, rfl⟩
  · simp [RegionAbs.consumers]
  · simp only [RegionAbs.consumers, List.map_append, List.nodup_append]
    have hmap_nest :
        (((nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
          (lookupDagAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe =>
            (id_pipe, outerEdgeTys ρ r_in)).map Prod.fst) =
        ((nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap
          (lookupDagAbsId? (pipeIds.zip nestedInner))) := by
      induction (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)) with
      | nil => rfl
      | cons r tl ih =>
        dsimp only [List.filterMap_cons]
        cases hlk : lookupDagAbsId? (pipeIds.zip nestedInner) r with
        | none => simp [ih]
        | some id_pipe => simp [ih]
    have hmap_outl :
        (((regions.filter (fun r_long =>
          (outlivesChildrenFor regions nestedInner outerOf outlives r_long).contains ρ)).filterMap
          fun r_long => (lookupDagAbsId? (absIds.zip regions) r_long).map fun id_long =>
            (id_long, outlivesEdgeTys ρ r_long)).map Prod.fst) =
        ((regions.filter (fun r_long =>
          (outlivesChildrenFor regions nestedInner outerOf outlives r_long).contains ρ)).filterMap
          (lookupDagAbsId? (absIds.zip regions))) := by
      induction (regions.filter (fun r_long =>
          (outlivesChildrenFor regions nestedInner outerOf outlives r_long).contains ρ)) with
      | nil => rfl
      | cons r tl ih =>
        dsimp only [List.filterMap_cons]
        cases hlk : lookupDagAbsId? (absIds.zip regions) r with
        | none => simp [ih]
        | some id_long => simp [ih]
    rw [hmap_nest, hmap_outl]
    refine ⟨filterMap_lookup_nodup hlenPipe hndPipe hndNi (hndNi.filter _),
            filterMap_lookup_nodup hlenMain hndAbs hndReg (hndReg.filter _), ?_⟩
    intro x hx₁ x₂ hx₂ hne
    subst hne
    rw [List.mem_filterMap] at hx₁ hx₂
    obtain ⟨r_in, _, hlk₁⟩ := hx₁
    obtain ⟨r_long, _, hlk₂⟩ := hx₂
    obtain ⟨i, hi, _, hai₁⟩ := (lookupDagAbsId?_some_iff hlenPipe hndNi).mp hlk₁
    obtain ⟨j, hj, _, hai₂⟩ := (lookupDagAbsId?_some_iff hlenMain hndReg).mp hlk₂
    exact hdisj _ (hai₂ ▸ List.getElem_mem (hlenMain ▸ hj)) _
      (hai₁ ▸ List.getElem_mem (hlenPipe ▸ hi)) rfl

theorem buildDagAbsList_edgeOutTysFor_pipe {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlenMain : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = nestedInner.length)
    (hndAll : (absIds ++ pipeIds).Nodup)
    (hndReg : regions.Nodup) (hndNi : nestedInner.Nodup)
    (hsub : ∀ ρ ∈ nestedInner, ρ ∈ regions)
    {ρ : RegionVar} (hρ : ρ ∈ regions) (hni : ρ ∈ nestedInner)
    {A : RegionAbs}
    (hA : A ∈ buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr)
    (hid : A.absId = (lookupDagAbsId? (pipeIds.zip nestedInner) ρ).getD 0) :
    A.edgeOutTysFor ((lookupDagAbsId? (absIds.zip regions) ρ).getD 0) = pipeChildTys ρ ∧
    ∀ cid, cid ≠ (lookupDagAbsId? (absIds.zip regions) ρ).getD 0 → A.edgeOutTysFor cid = [] := by
  have hpipe := buildDagAbsList_mem_pipe
    (pipeVals := pipeVals) (pipeProjs := pipeProjs)
    (mainVals := mainVals) (mainProjs := mainProjs)
    (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys)
    (outlivesEdgeTys := outlivesEdgeTys) (noPureShr := noPureShr)
    (outerOf := outerOf) (outlives := outlives) (absIds := absIds) (pipeIds := pipeIds)
    hρ hni
  have heq : A = _ := buildDagAbsList_eq_of_absId hlenMain hlenPipe hndAll hndReg hndNi hsub hA hpipe hid
  subst heq
  constructor
  · simp [RegionAbs.edgeOutTysFor]
  · intro cid hne
    have hfalse : (((lookupDagAbsId? (absIds.zip regions) ρ).getD 0) == cid) = Bool.false :=
      beq_false_of_ne (Ne.symm hne)
    simp [RegionAbs.edgeOutTysFor, hfalse]

theorem buildDagAbsList_edgeOutTysFor_outer_to_pipe {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlenMain : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = nestedInner.length)
    (hndAll : (absIds ++ pipeIds).Nodup)
    (hndReg : regions.Nodup) (hndNi : nestedInner.Nodup)
    (hsub : ∀ ρ ∈ nestedInner, ρ ∈ regions)
    {ρ_out ρ_in : RegionVar} (hρ_out : ρ_out ∈ regions) (hρ_in : ρ_in ∈ nestedInner)
    (hout : ρ_out ∈ outerOf ρ_in)
    {A : RegionAbs}
    (hA : A ∈ buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr)
    (hid : A.absId = (lookupDagAbsId? (absIds.zip regions) ρ_out).getD 0) :
    A.edgeOutTysFor ((lookupDagAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) =
      outerEdgeTys ρ_out ρ_in := by
  have hmain := buildDagAbsList_mem_main
    (pipeVals := pipeVals) (pipeProjs := pipeProjs)
    (mainVals := mainVals) (mainProjs := mainProjs)
    (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys)
    (outlivesEdgeTys := outlivesEdgeTys) (noPureShr := noPureShr)
    (nestedInner := nestedInner) (outerOf := outerOf) (outlives := outlives)
    (absIds := absIds) (pipeIds := pipeIds) hρ_out
  have heq : A = _ := buildDagAbsList_eq_of_absId hlenMain hlenPipe hndAll hndReg hndNi hsub hA hmain hid
  have hndC := buildDagAbsList_consumers_nodup hlenMain hlenPipe hndAll hndReg hndNi hmain
  subst heq
  refine RegionAbs.edgeOutTysFor_eq_of_mem_of_nodup hndC ?_
  apply List.mem_append_left
  rw [List.mem_filterMap]
  obtain ⟨id_pipe, _, hlk⟩ := lookupDagAbsId?_mem hlenPipe hndNi hρ_in
  refine ⟨ρ_in, List.mem_filter.mpr ⟨hρ_in, List.contains_iff_mem.mpr hout⟩, ?_⟩
  simp [hlk]

theorem buildDagAbsList_edgeOutTysFor_outl {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlenMain : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = nestedInner.length)
    (hndAll : (absIds ++ pipeIds).Nodup)
    (hndReg : regions.Nodup) (hndNi : nestedInner.Nodup)
    (hsub : ∀ ρ ∈ nestedInner, ρ ∈ regions)
    {ρ_short ρ_long : RegionVar} (hρ_short : ρ_short ∈ regions) (hρ_long : ρ_long ∈ regions)
    (hchild : ρ_short ∈ outlivesChildrenFor regions nestedInner outerOf outlives ρ_long)
    {A : RegionAbs}
    (hA : A ∈ buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr)
    (hid : A.absId = (lookupDagAbsId? (absIds.zip regions) ρ_short).getD 0) :
    A.edgeOutTysFor ((lookupDagAbsId? (absIds.zip regions) ρ_long).getD 0) =
      outlivesEdgeTys ρ_short ρ_long := by
  have hmain := buildDagAbsList_mem_main
    (pipeVals := pipeVals) (pipeProjs := pipeProjs)
    (mainVals := mainVals) (mainProjs := mainProjs)
    (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys)
    (outlivesEdgeTys := outlivesEdgeTys) (noPureShr := noPureShr)
    (nestedInner := nestedInner) (outerOf := outerOf) (outlives := outlives)
    (absIds := absIds) (pipeIds := pipeIds) hρ_short
  have heq : A = _ := buildDagAbsList_eq_of_absId hlenMain hlenPipe hndAll hndReg hndNi hsub hA hmain hid
  have hndC := buildDagAbsList_consumers_nodup hlenMain hlenPipe hndAll hndReg hndNi hmain
  subst heq
  refine RegionAbs.edgeOutTysFor_eq_of_mem_of_nodup hndC ?_
  apply List.mem_append_right
  rw [List.mem_filterMap]
  obtain ⟨id_long, _, hlk⟩ := lookupDagAbsId?_mem hlenMain hndReg hρ_long
  refine ⟨ρ_long, List.mem_filter.mpr ⟨hρ_long, List.contains_iff_mem.mpr hchild⟩, ?_⟩
  simp [hlk]

theorem buildDagAbsList_consumers_match_waitsOn {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlenMain : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = nestedInner.length)
    (hndAll : (absIds ++ pipeIds).Nodup)
    (hndReg : regions.Nodup) (hndNi : nestedInner.Nodup)
    (hsub : ∀ ρ ∈ nestedInner, ρ ∈ regions) :
    let As := buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    (∀ P ∈ As, ∀ cid ∈ P.consumers, ∃ C ∈ As, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
    (∀ C ∈ As, ∀ w ∈ C.waitsOn, ∃ P ∈ As, P.absId = w ∧ C.absId ∈ P.consumers) ∧
    (∀ P ∈ As, ∀ (cid : AbsId) (tys : List DataTy), (cid, tys) ∈ P.edgeOutTys →
      P.edgeOutTysFor cid = tys) := by
  intro As
  refine ⟨?_, ?_, ?_⟩
  · intro P hP cid hcid
    rw [RegionAbs.consumers, List.mem_map] at hcid
    obtain ⟨⟨cid', tys⟩, he, rfl⟩ := hcid
    rcases buildDagAbsList_mem_cases hP with ⟨ρ, hρ, hni, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · simp only [List.mem_singleton] at he
      injection he with hcid_eq _
      subst hcid_eq
      refine ⟨_, buildDagAbsList_mem_main hρ, rfl, ?_⟩
      dsimp only
      simp only [List.contains_iff_mem.mpr hni, ↓reduceIte]
      exact List.mem_cons_self
    · simp only [List.mem_append, List.mem_filterMap] at he
      rcases he with ⟨r_in, hr_in, hmap⟩ | ⟨r_long, hr_long, hmap⟩
      · rw [List.mem_filter] at hr_in
        cases hlk_in : lookupDagAbsId? (pipeIds.zip nestedInner) r_in with
        | none => simp [hlk_in] at hmap
        | some id_pipe =>
          simp only [hlk_in, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
          obtain ⟨rfl, _⟩ := hmap
          refine ⟨_, buildDagAbsList_mem_pipe (hsub r_in hr_in.1) hr_in.1, ?_, ?_⟩
          · dsimp only; rw [hlk_in]; rfl
          · dsimp only
            rw [List.mem_filterMap]
            obtain ⟨id_main, _, hlk_main⟩ := lookupDagAbsId?_mem hlenMain hndReg hρ
            refine ⟨ρ, List.mem_filter.mpr ⟨List.contains_iff_mem.mp hr_in.2,
              List.contains_iff_mem.mpr hρ⟩, ?_⟩
            simp [hlk_main]
      · rw [List.mem_filter] at hr_long
        cases hlk_long : lookupDagAbsId? (absIds.zip regions) r_long with
        | none => simp [hlk_long] at hmap
        | some id_long =>
          simp only [hlk_long, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
          obtain ⟨rfl, _⟩ := hmap
          refine ⟨_, buildDagAbsList_mem_main hr_long.1, ?_, ?_⟩
          · dsimp only; rw [hlk_long]; rfl
          · dsimp only
            have hmem_outl : (lookupDagAbsId? (absIds.zip regions) ρ).getD 0 ∈
                (outlivesChildrenFor regions nestedInner outerOf outlives r_long).filterMap
                  (lookupDagAbsId? (absIds.zip regions)) := by
              rw [List.mem_filterMap]
              obtain ⟨id_short, _, hlk_short⟩ := lookupDagAbsId?_mem hlenMain hndReg hρ
              refine ⟨ρ, List.contains_iff_mem.mp hr_long.2, ?_⟩
              simp [hlk_short]
            by_cases hni : nestedInner.contains r_long = Bool.true
            · simp only [hni, ↓reduceIte]; exact List.mem_cons_of_mem _ hmem_outl
            · have hnf : nestedInner.contains r_long = Bool.false := Bool.eq_false_iff.mpr hni
              simp only [hnf, Bool.false_eq_true, ↓reduceIte]; exact hmem_outl
  · intro C hC w hw
    rcases buildDagAbsList_mem_cases hC with ⟨ρ, hρ, hni, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · dsimp only at hw
      rw [List.mem_filterMap] at hw
      obtain ⟨ρ', hρ', hlk⟩ := hw
      rw [List.mem_filter] at hρ'
      have hρ'_reg : ρ' ∈ regions := List.contains_iff_mem.mp hρ'.2
      refine ⟨_, buildDagAbsList_mem_main hρ'_reg, ?_, ?_⟩
      · dsimp only; rw [hlk]; rfl
      · rw [RegionAbs.consumers, List.mem_map]
        refine ⟨((lookupDagAbsId? (pipeIds.zip nestedInner) ρ).getD 0, outerEdgeTys ρ' ρ), ?_, rfl⟩
        apply List.mem_append_left
        rw [List.mem_filterMap]
        obtain ⟨id_pipe, _, hlk_p⟩ := lookupDagAbsId?_mem hlenPipe hndNi hni
        refine ⟨ρ, List.mem_filter.mpr ⟨hni, List.contains_iff_mem.mpr hρ'.1⟩, ?_⟩
        simp [hlk_p]
    · dsimp only at hw
      have hfrom_outl : w ∈ (outlivesChildrenFor regions nestedInner outerOf outlives ρ).filterMap
          (lookupDagAbsId? (absIds.zip regions)) →
          ∃ P ∈ As, P.absId = w ∧ ((lookupDagAbsId? (absIds.zip regions) ρ).getD 0) ∈ P.consumers := by
        intro hw_outl
        rw [List.mem_filterMap] at hw_outl
        obtain ⟨r_short, hrs, hlk_s⟩ := hw_outl
        have hrs_reg : r_short ∈ regions := outlivesChildrenFor_mem_regions hrs
        refine ⟨_, buildDagAbsList_mem_main hrs_reg, ?_, ?_⟩
        · dsimp only; rw [hlk_s]; rfl
        · rw [RegionAbs.consumers, List.mem_map]
          refine ⟨((lookupDagAbsId? (absIds.zip regions) ρ).getD 0, outlivesEdgeTys r_short ρ),
            ?_, rfl⟩
          apply List.mem_append_right
          rw [List.mem_filterMap]
          obtain ⟨id_long, _, hlk_l⟩ := lookupDagAbsId?_mem hlenMain hndReg hρ
          refine ⟨ρ, List.mem_filter.mpr ⟨hρ, List.contains_iff_mem.mpr hrs⟩, ?_⟩
          simp [hlk_l]
      by_cases hni : nestedInner.contains ρ = Bool.true
      · simp only [hni, ↓reduceIte, List.mem_cons] at hw
        rcases hw with rfl | htl
        · have hni_mem : ρ ∈ nestedInner := List.contains_iff_mem.mp hni
          refine ⟨_, buildDagAbsList_mem_pipe hρ hni_mem, rfl, ?_⟩
          simp [RegionAbs.consumers]
        · exact hfrom_outl htl
      · have hnf : nestedInner.contains ρ = Bool.false := Bool.eq_false_iff.mpr hni
        simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hw
        exact hfrom_outl hw
  · intro P hP cid tys hmem
    exact RegionAbs.edgeOutTysFor_eq_of_mem_of_nodup
      (buildDagAbsList_consumers_nodup hlenMain hlenPipe hndAll hndReg hndNi hP) hmem

/-! ## 3. `ProjOutputDag`, `InitExternDag`, `ProjInputDag`, & `WellTypedArgDag` Helpers -/

theorem ProjOutputDag.hasOuterLoan_false {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (h : ProjOutputDag Ω τ v_out A_out P_out) :
    v_out.hasOuterLoan = Bool.false := by
  induction h with
  | symbolic _ _ | shared _ _ _ _ _ | sharedUnfold _ _ _ _ _ _
  | «mut» _ _ _ | refMutNested _ _ _ _ _ _ | symProj _ _ _ _ _ => rfl
  | pair _ _ _ ih₀ ih₁ => simp [Val.hasOuterLoan, ih₀, ih₁]

theorem ProjOutputDagList.hasOuterLoan_false {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (h : ProjOutputDagList Ω τs vs A_out P_out) :
    ∀ v ∈ vs, v.hasOuterLoan = Bool.false := by
  induction h with
  | nil => simp
  | cons hh _ _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | htl
    · exact hh.hasOuterLoan_false
    · exact ih v htl

theorem ProjOutputDag.containsLoan_abs_of_val {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (hproj : ProjOutputDag Ω τ v_out A_out P_out) (ℓ : Loan)
    (hval : v_out.containsLoan ℓ = Bool.true) :
    AbsMapDag.containsLoan A_out ℓ ∨ PipeProjMapDag.containsLoan P_out ℓ := by
  induction hproj with
  | symbolic _ _ | symProj _ _ _ _ _ => simp [Val.containsLoan] at hval
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hval
    rcases hval with h₀ | h₁
    · rcases ih₀ h₀ with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
      · exact Or.inl ⟨ρ, Or.inl ⟨w, List.mem_append_left _ hw, hc⟩⟩
      · exact Or.inl ⟨ρ, Or.inr ⟨p, List.mem_append_left _ hp, hc⟩⟩
      · exact Or.inr ⟨ρ, p, List.mem_append_left _ hp, hc⟩
    · rcases ih₁ h₁ with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
      · exact Or.inl ⟨ρ, Or.inl ⟨w, List.mem_append_right _ hw, hc⟩⟩
      · exact Or.inl ⟨ρ, Or.inr ⟨p, List.mem_append_right _ hp, hc⟩⟩
      · exact Or.inr ⟨ρ, p, List.mem_append_right _ hp, hc⟩
  | @shared ρ τ σ ℓ₀ _ _ _ _ _ =>
    refine Or.inl ⟨ρ, Or.inl ⟨.loanShr ℓ₀ (Val.mkSym σ τ), by simp, ?_⟩⟩
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact Or.inl (by simpa [Val.containsLoan] using hval)
  | @sharedUnfold ρ τ ℓ₀ v_in _ _ _ _ _ _ _ =>
    refine Or.inl ⟨ρ, Or.inl ⟨.loanShr ℓ₀ v_in, List.mem_append_left _ (by simp), ?_⟩⟩
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact Or.inl (by simpa [Val.containsLoan] using hval)
  | @«mut» ρ τ σ ℓ₀ _ _ _ =>
    exact Or.inl ⟨ρ, Or.inl ⟨.loanMut ℓ₀ τ, by simp, by simpa [Val.containsLoan] using hval⟩⟩
  | @refMutNested ρ' τ_in ℓ₀ σ _ _ _ _ _ _ =>
    refine Or.inl ⟨ρ', Or.inl ⟨.loanMut ℓ₀ τ_in, by simp, ?_⟩⟩
    simpa [Val.containsLoan] using hval

theorem ProjOutputDag.freshLoan_of_containsLoan_abs {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (hproj : ProjOutputDag Ω τ v_out A_out P_out) (ℓ : Loan)
    (habs : AbsMapDag.containsLoan A_out ℓ ∨ PipeProjMapDag.containsLoan P_out ℓ) :
    Ω.FreshLoan ℓ := by
  induction hproj with
  | symbolic _ _ =>
    rcases habs with ⟨_, ⟨_, hw, _⟩ | ⟨_, hp, _⟩⟩ | ⟨_, _, hp, _⟩ <;> first | simp at hw | simp at hp
  | pair _ _ _ ih₀ ih₁ =>
    rcases habs with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ih₀ (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hc⟩⟩)
      · exact ih₁ (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hc⟩⟩)
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ih₀ (Or.inl ⟨ρ, Or.inr ⟨p, hp₀, hc⟩⟩)
      · exact ih₁ (Or.inl ⟨ρ, Or.inr ⟨p, hp₁, hc⟩⟩)
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ih₀ (Or.inr ⟨ρ, p, hp₀, hc⟩)
      · exact ih₁ (Or.inr ⟨ρ, p, hp₁, hc⟩)
  | @shared ρ τ σ ℓ₀ _ _ hfreshLoan _ _ =>
    rcases habs with ⟨ρ', ⟨w, hw, hc⟩ | ⟨p, hp, _⟩⟩ | ⟨_, _, hp, _⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw
        cases hbor : τ.hasBorrows <;>
          simp [Val.mkSym, hbor, Val.containsLoan] at hc <;>
          subst hc <;> exact hfreshLoan
      · simp [hρ] at hw
    · simp at hp
    · simp at hp
  | @sharedUnfold ρ τ ℓ₀ v_in _ _ _ _ hfreshLoan hinner _ ih =>
    rcases habs with ⟨ρ', ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ', p, hp, hc⟩
    · rcases List.mem_append.mp hw with hw_head | hw_in
      · by_cases hρ : ρ' == ρ
        · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw_head
          subst hw_head
          simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with rfl | hv_in
          · exact hfreshLoan
          · exact ih (ProjOutputDag.containsLoan_abs_of_val hinner ℓ hv_in)
        · simp [hρ] at hw_head
      · exact ih (Or.inl ⟨ρ', Or.inl ⟨w, hw_in, hc⟩⟩)
    · exact ih (Or.inl ⟨ρ', Or.inr ⟨p, hp, hc⟩⟩)
    · exact ih (Or.inr ⟨ρ', p, hp, hc⟩)
  | @«mut» ρ τ σ ℓ₀ _ _ hfreshLoan =>
    rcases habs with ⟨ρ', ⟨w, hw, hc⟩ | ⟨p, hp, _⟩⟩ | ⟨_, _, hp, _⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw
        simp only [Val.containsLoan, beq_iff_eq] at hc
        subst hc; exact hfreshLoan
      · simp [hρ] at hw
    · simp at hp
    · simp at hp
  | @refMutNested ρ' τ_in ℓ₀ σ _ _ _ hfreshLoan _ _ =>
    rcases habs with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
    · dsimp only at hw; split at hw
      · simp only [List.mem_singleton] at hw; subst hw
        simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc; exact hfreshLoan
      · simp at hw
    · dsimp only at hp; split at hp
      · simp only [List.mem_singleton] at hp; subst hp; simp [AbsProj.containsLoan] at hc
      · simp at hp
    · dsimp only at hp; split at hp
      · simp only [List.mem_singleton] at hp; subst hp
        simp only [AbsProj.containsLoan, beq_iff_eq] at hc; subst hc; exact hfreshLoan
      · simp at hp
  | @symProj τ σ _ _ _ _ _ =>
    rcases habs with ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, hc⟩⟩ | ⟨_, _, hp, _⟩
    · dsimp only at hw; split at hw <;> cases hw
    · dsimp only at hp; split at hp
      · simp only [List.mem_singleton] at hp; subst hp; simp [AbsProj.containsLoan] at hc
      · simp at hp
    · simp at hp

theorem ProjOutputDag.freshSym_of_containsSym_val {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (hproj : ProjOutputDag Ω τ v_out A_out P_out) (σ : SymId)
    (hval : v_out.containsSym σ = Bool.true) :
    Ω.FreshSym σ := by
  induction hproj with
  | symbolic _ hfresh =>
    simp only [Val.containsSym, beq_iff_eq] at hval
    subst hval; exact hfresh
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true] at hval
    rcases hval with h₀ | h₁
    · exact ih₀ h₀
    · exact ih₁ h₁
  | shared _ _ _ _ _ | sharedUnfold _ _ _ _ _ _ => simp [Val.containsSym] at hval
  | «mut» _ hfreshSym _ =>
    simp only [Val.containsSym, beq_iff_eq] at hval
    subst hval; exact hfreshSym
  | refMutNested _ _ _ _ hfreshSym _ =>
    simp only [Val.containsSym, beq_iff_eq] at hval
    subst hval; exact hfreshSym
  | symProj _ _ hfresh _ _ =>
    simp only [Val.containsSym, beq_iff_eq] at hval
    subst hval; exact hfresh

theorem ProjOutputDag.freshSym_of_containsSym_abs {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (hproj : ProjOutputDag Ω τ v_out A_out P_out) (σ : SymId)
    (habs : AbsMapDag.containsSym A_out σ ∨ PipeProjMapDag.containsSym P_out σ) :
    Ω.FreshSym σ := by
  induction hproj with
  | symbolic _ _ =>
    rcases habs with ⟨_, ⟨_, hw, _⟩ | ⟨_, hp, _⟩⟩ | ⟨_, _, hp, _⟩ <;> first | simp at hw | simp at hp
  | pair _ _ _ ih₀ ih₁ =>
    rcases habs with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ih₀ (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hc⟩⟩)
      · exact ih₁ (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hc⟩⟩)
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ih₀ (Or.inl ⟨ρ, Or.inr ⟨p, hp₀, hc⟩⟩)
      · exact ih₁ (Or.inl ⟨ρ, Or.inr ⟨p, hp₁, hc⟩⟩)
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ih₀ (Or.inr ⟨ρ, p, hp₀, hc⟩)
      · exact ih₁ (Or.inr ⟨ρ, p, hp₁, hc⟩)
  | @shared ρ τ σ₀ ℓ₀ _ hfreshSym _ _ _ =>
    rcases habs with ⟨ρ', ⟨w, hw, hc⟩ | ⟨p, hp, _⟩⟩ | ⟨_, _, hp, _⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw
        cases hbor : τ.hasBorrows <;>
          simp [Val.mkSym, hbor, Val.containsSym] at hc <;>
          subst hc <;> exact hfreshSym
      · simp [hρ] at hw
    · simp at hp
    · simp at hp
  | @sharedUnfold ρ _ _ _ _ _ _ _ _ hinner _ ih =>
    rcases habs with ⟨ρ', ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ', p, hp, hc⟩
    · rcases List.mem_append.mp hw with hw_head | hw_in
      · by_cases hρ : ρ' == ρ
        · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw_head
          subst hw_head
          simp only [Val.containsSym] at hc
          exact hinner.freshSym_of_containsSym_val σ hc
        · simp [hρ] at hw_head
      · exact ih (Or.inl ⟨ρ', Or.inl ⟨w, hw_in, hc⟩⟩)
    · exact ih (Or.inl ⟨ρ', Or.inr ⟨p, hp, hc⟩⟩)
    · exact ih (Or.inr ⟨ρ', p, hp, hc⟩)
  | «mut» _ _ _ =>
    rcases habs with ⟨ρ', ⟨w, hw, hc⟩ | ⟨p, hp, _⟩⟩ | ⟨_, _, hp, _⟩
    · dsimp only at hw; split at hw
      · simp only [List.mem_singleton] at hw; subst hw; simp [Val.containsSym] at hc
      · simp at hw
    · simp at hp
    · simp at hp
  | refMutNested _ _ _ _ hfreshSym _ =>
    rcases habs with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
    · dsimp only at hw; split at hw
      · simp only [List.mem_singleton] at hw; subst hw; simp [Val.containsSym] at hc
      · simp at hw
    · dsimp only at hp; split at hp
      · simp only [List.mem_singleton] at hp; subst hp
        simp only [AbsProj.containsSym, beq_iff_eq] at hc; subst hc; exact hfreshSym
      · simp at hp
    · dsimp only at hp; split at hp
      · simp only [List.mem_singleton] at hp; subst hp; simp [AbsProj.containsSym] at hc
      · simp at hp
  | symProj _ _ hfresh _ _ =>
    rcases habs with ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, hc⟩⟩ | ⟨_, _, hp, _⟩
    · dsimp only at hw; split at hw <;> cases hw
    · dsimp only at hp; split at hp
      · simp only [List.mem_singleton] at hp; subst hp
        simp only [AbsProj.containsSym, beq_iff_eq] at hc; subst hc; exact hfresh
      · simp at hp
    · simp at hp

theorem ProjOutputDagList.containsLoan_abs_of_val {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (hproj : ProjOutputDagList Ω τs vs A_out P_out) (ℓ : Loan)
    (hval : (vs.any (fun v => v.containsLoan ℓ)) = Bool.true) :
    AbsMapDag.containsLoan A_out ℓ ∨ PipeProjMapDag.containsLoan P_out ℓ := by
  induction hproj with
  | nil => simp at hval
  | cons hh _ _ ih =>
    simp only [List.any_cons, Bool.or_eq_true] at hval
    rcases hval with h₀ | h₁
    · rcases hh.containsLoan_abs_of_val ℓ h₀ with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
      · exact Or.inl ⟨ρ, Or.inl ⟨w, List.mem_append_left _ hw, hc⟩⟩
      · exact Or.inl ⟨ρ, Or.inr ⟨p, List.mem_append_left _ hp, hc⟩⟩
      · exact Or.inr ⟨ρ, p, List.mem_append_left _ hp, hc⟩
    · rcases ih h₁ with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
      · exact Or.inl ⟨ρ, Or.inl ⟨w, List.mem_append_right _ hw, hc⟩⟩
      · exact Or.inl ⟨ρ, Or.inr ⟨p, List.mem_append_right _ hp, hc⟩⟩
      · exact Or.inr ⟨ρ, p, List.mem_append_right _ hp, hc⟩

theorem ProjOutputDagList.freshLoan_of_containsLoan_abs {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (hproj : ProjOutputDagList Ω τs vs A_out P_out) (ℓ : Loan)
    (habs : AbsMapDag.containsLoan A_out ℓ ∨ PipeProjMapDag.containsLoan P_out ℓ) :
    Ω.FreshLoan ℓ := by
  induction hproj with
  | nil =>
    rcases habs with ⟨_, ⟨_, hw, _⟩ | ⟨_, hp, _⟩⟩ | ⟨_, _, hp, _⟩ <;> first | simp at hw | simp at hp
  | cons hh _ _ ih =>
    rcases habs with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact hh.freshLoan_of_containsLoan_abs ℓ (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hc⟩⟩)
      · exact ih (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hc⟩⟩)
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact hh.freshLoan_of_containsLoan_abs ℓ (Or.inl ⟨ρ, Or.inr ⟨p, hp₀, hc⟩⟩)
      · exact ih (Or.inl ⟨ρ, Or.inr ⟨p, hp₁, hc⟩⟩)
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact hh.freshLoan_of_containsLoan_abs ℓ (Or.inr ⟨ρ, p, hp₀, hc⟩)
      · exact ih (Or.inr ⟨ρ, p, hp₁, hc⟩)

theorem ProjOutputDagList.freshSym_of_containsSym_val {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (hproj : ProjOutputDagList Ω τs vs A_out P_out) (σ : SymId)
    (hval : (vs.any (fun v => v.containsSym σ)) = Bool.true) :
    Ω.FreshSym σ := by
  induction hproj with
  | nil => simp at hval
  | cons hh _ _ ih =>
    simp only [List.any_cons, Bool.or_eq_true] at hval
    rcases hval with h₀ | h₁
    · exact hh.freshSym_of_containsSym_val σ h₀
    · exact ih h₁

theorem ProjOutputDagList.freshSym_of_containsSym_abs {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (hproj : ProjOutputDagList Ω τs vs A_out P_out) (σ : SymId)
    (habs : AbsMapDag.containsSym A_out σ ∨ PipeProjMapDag.containsSym P_out σ) :
    Ω.FreshSym σ := by
  induction hproj with
  | nil =>
    rcases habs with ⟨_, ⟨_, hw, _⟩ | ⟨_, hp, _⟩⟩ | ⟨_, _, hp, _⟩ <;> first | simp at hw | simp at hp
  | cons hh _ _ ih =>
    rcases habs with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact hh.freshSym_of_containsSym_abs σ (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hc⟩⟩)
      · exact ih (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hc⟩⟩)
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact hh.freshSym_of_containsSym_abs σ (Or.inl ⟨ρ, Or.inr ⟨p, hp₀, hc⟩⟩)
      · exact ih (Or.inl ⟨ρ, Or.inr ⟨p, hp₁, hc⟩⟩)
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact hh.freshSym_of_containsSym_abs σ (Or.inr ⟨ρ, p, hp₀, hc⟩)
      · exact ih (Or.inr ⟨ρ, p, hp₁, hc⟩)

theorem InitExternDag.pendingProjLoans_only {Ω : State} {τ : Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : InitExternDag Ω τ A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ A_pipe ρ, p.isPendingProjLoans = Bool.true := by
  induction h with
  | symbolic _ | shared _ _ | sharedOpaque _ _ _ _ _ | «mut» _ _ | symProj _ _ _ _ _ => simp
  | sharedUnfold _ _ _ _ _ ih => exact ih
  | pair _ _ _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ih₀ p hp₀
    · exact ih₁ p hp₁
  | refMutNested _ _ _ _ _ _ =>
    intro p hp; dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · simp at hp

theorem InitExternDagList.pendingProjLoans_only {Ω : State} {τs : List Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : InitExternDagList Ω τs A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ A_pipe ρ, p.isPendingProjLoans = Bool.true := by
  induction h with
  | nil => simp
  | cons hh _ _ _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact hh.pendingProjLoans_only ρ p hp₀
    · exact ih p hp₁

theorem InitExternDag.main_no_pending {Ω : State} {τ : Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : InitExternDag Ω τ A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ (A_main ρ).2, p.isPending = Bool.false := by
  induction h with
  | symbolic _ => simp
  | shared _ _ | sharedOpaque _ _ _ _ _ | «mut» _ _ =>
    intro p hp; dsimp only at hp; split at hp <;> cases hp
  | sharedUnfold _ _ _ _ _ ih => exact ih
  | pair _ _ _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ih₀ p h₀
    · exact ih₁ p h₁
  | refMutNested _ _ _ _ _ _ =>
    intro p hp; dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · cases hp
  | symProj _ _ _ _ _ =>
    intro p hp; dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · cases hp

theorem InitExternDagList.main_no_pending {Ω : State} {τs : List Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : InitExternDagList Ω τs A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ (A_main ρ).2, p.isPending = Bool.false := by
  induction h with
  | nil => simp
  | cons hh _ _ _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact hh.main_no_pending ρ p h₀
    · exact ih p h₁

theorem ProjOutputDag.pendingProjBorrows_only {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : ProjOutputDag Ω τ v A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ A_pipe ρ, p.isPendingProjBorrows = Bool.true := by
  induction h with
  | symbolic _ _ | shared _ _ _ _ _ | «mut» _ _ _ | symProj _ _ _ _ _ => simp
  | sharedUnfold _ _ _ _ _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ih₀ p hp₀
    · exact ih₁ p hp₁
  | refMutNested _ _ _ _ _ _ =>
    intro p hp; dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · simp at hp

theorem ProjOutputDagList.pendingProjBorrows_only {Ω : State} {τs : List Ty} {vs : List Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : ProjOutputDagList Ω τs vs A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ A_pipe ρ, p.isPendingProjBorrows = Bool.true := by
  induction h with
  | nil => simp
  | cons hh _ _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact hh.pendingProjBorrows_only ρ p hp₀
    · exact ih p hp₁

theorem ProjOutputDag.main_no_pending {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : ProjOutputDag Ω τ v A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ (A_main ρ).2, p.isPending = Bool.false := by
  induction h with
  | symbolic _ _ | shared _ _ _ _ _ | «mut» _ _ _ => simp
  | sharedUnfold _ _ _ _ _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ih₀ p h₀
    · exact ih₁ p h₁
  | refMutNested _ _ _ _ _ _ =>
    intro p hp; dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · cases hp
  | symProj _ _ _ _ _ =>
    intro p hp; dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · cases hp

theorem ProjOutputDagList.main_no_pending {Ω : State} {τs : List Ty} {vs : List Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : ProjOutputDagList Ω τs vs A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ (A_main ρ).2, p.isPending = Bool.false := by
  induction h with
  | nil => simp
  | cons hh _ _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact hh.main_no_pending ρ p h₀
    · exact ih p h₁

theorem ProjInputDag.no_pending {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω ρ allowAny v τ dirVals nestVals projs pipe) :
    ∀ p ∈ projs, p.isPending = Bool.false := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ => simp
  | sharedNested _ _ _ _ _ ih | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | symProj _ _ _ _ _ | symProjInner _ _ _ _ =>
    simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]
  | pair _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ih₀ p h₀
    · exact ih₁ p h₁
  | mutNested _ _ _ _ ih =>
    intro p hp; split at hp
    · cases hp
    · exact ih p hp

theorem ProjInputsDag.main_no_pending {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {dirVals nestVals : List Val}
    {projs pipe : List AbsProj}
    (h : ProjInputsDag Ω ρ vs τs dirVals nestVals projs pipe) :
    ∀ p ∈ projs, p.isPending = Bool.false := by
  induction h with
  | nil => simp
  | cons hh _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact hh.no_pending p h₀
    · exact ih p h₁

theorem ProjInputDag.pipe_pendingProjLoans_only {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω ρ allowAny v τ dirVals nestVals projs pipe) :
    ∀ p ∈ pipe, p.isPendingProjLoans = Bool.true := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _
  | symProj _ _ _ _ _ | symProjInner _ _ _ _ => simp
  | sharedNested _ _ _ _ _ ih | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ih₀ p h₀
    · exact ih₁ p h₁
  | mutNested _ _ _ _ _ =>
    intro p hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · cases hp

theorem ProjInputsDag.pipe_pendingProjLoans_only {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty}
    {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsDag Ω ρ vs τs dirVals nestVals projs pipe) :
    ∀ p ∈ pipe, p.isPendingProjLoans = Bool.true := by
  induction h with
  | nil => simp
  | cons hh _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact hh.pipe_pendingProjLoans_only p h₀
    · exact ih p h₁

theorem ProjInputDag.pipe_empty_of_hasNoBorrows {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputDag Ω ρ allowAny v τ dirVals nestVals projs pipe)
    (hnb : v.hasNoBorrows = Bool.true) : ∀ p ∈ pipe, False := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _
  | symProj _ _ _ _ _ | symProjInner _ _ _ _ => intro p hp; cases hp
  | sharedNested => simp [Val.hasNoBorrows] at hnb
  | pair _ _ ihl ihr =>
    simp only [Val.hasNoBorrows, Bool.and_eq_true] at hnb
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ihl hnb.1 p h₀
    · exact ihr hnb.2 p h₁
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih hnb
  | mutNested => simp [Val.hasNoBorrows] at hnb

private theorem mem_collectNestedOuterRegionsDag_refMut {ρ ρ' : RegionVar} {τ_in : Ty}
    (hne : ρ' ≠ ρ) (hbor : τ_in.hasBorrows = Bool.true) (hshape : τ_in.nestedMutShapeOk = Bool.true)
    (hreg : τ_in.containsRegion ρ = Bool.true) :
    ρ' ∈ (Ty.refMut ρ' τ_in).collectNestedOuterRegionsDag ρ := by
  simp [Ty.collectNestedOuterRegionsDag, hne, hbor, hshape, hreg]

theorem InitExternDag.pendingProjLoans_witness {Ω : State} {τ : Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hext : InitExternDag Ω τ A_main A_pipe) {ℓ : Loan} {ρ_pipe : RegionVar} {τ_in : Ty}
    {R : List RegionVar} (hp : AbsProj.pendingProjLoans ℓ τ_in R ∈ A_pipe ρ_pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.nestedMutShapeOk = Bool.true ∧
    ∃ ρ' ∈ τ.allRegions, ρ' ∈ τ.collectNestedOuterRegionsDag ρ_pipe ∧
      Val.borrowMut ℓ (.ignored τ_in) ∈ (A_main ρ').1 := by
  induction hext with
  | symbolic _ | shared _ _ | sharedOpaque _ _ _ _ _ | «mut» _ _ | symProj _ _ _ _ _ => cases hp
  | @sharedUnfold ρ_s τ_s _ _ _ _ _ _ hinner _ ih =>
    obtain ⟨hb, hs, ρ', hρ', hcol, hm⟩ := ih hp
    refine ⟨hb, hs, ρ', List.mem_cons_of_mem _ hρ', ?_, List.mem_append_right _ hm⟩
    simp [Ty.collectNestedOuterRegionsDag, hcol]
  | pair _ _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨hb, hs, ρ', hρ', hcol, hm⟩ := ih₀ hp₀
      exact ⟨hb, hs, ρ', List.mem_append_left _ hρ', by
        simp [Ty.collectNestedOuterRegionsDag, List.mem_eraseDups, List.mem_append, hcol],
        List.mem_append_left _ hm⟩
    · obtain ⟨hb, hs, ρ', hρ', hcol, hm⟩ := ih₁ hp₁
      exact ⟨hb, hs, ρ', List.mem_append_right _ hρ', by
        simp [Ty.collectNestedOuterRegionsDag, List.mem_eraseDups, List.mem_append, hcol],
        List.mem_append_right _ hm⟩
  | @refMutNested ρ' τ₀ ℓ₀ _ hbor hshape hnoSelf _ _ _ =>
    dsimp only at hp; split at hp
    · rename_i hreg
      simp only [List.mem_singleton] at hp
      cases hp
      have hne : ρ' ≠ ρ_pipe := fun he => by subst he; rw [hreg] at hnoSelf; cases hnoSelf
      exact ⟨hbor, hshape, ρ', by simp [Ty.allRegions],
        mem_collectNestedOuterRegionsDag_refMut hne hbor hshape hreg, by simp⟩
    · cases hp

theorem InitExternDagList.pendingProjLoans_witness {Ω : State} {ps : List (Var × Ty)}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hext : InitExternDagList Ω (ps.map Prod.snd) A_main A_pipe) {ℓ : Loan}
    {ρ_pipe : RegionVar} {τ_in : Ty} {R : List RegionVar}
    (hp : AbsProj.pendingProjLoans ℓ τ_in R ∈ A_pipe ρ_pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.nestedMutShapeOk = Bool.true ∧
    ∃ p ∈ ps, ∃ ρ' ∈ p.2.allRegions, ρ' ∈ p.2.collectNestedOuterRegionsDag ρ_pipe ∧
      Val.borrowMut ℓ (.ignored τ_in) ∈ (A_main ρ').1 := by
  induction ps generalizing A_main A_pipe with
  | nil => cases hext; cases hp
  | cons p ps ih =>
    cases hext with
    | cons hhd htl _ _ =>
      rcases List.mem_append.mp hp with hp₀ | hp₁
      · obtain ⟨hb, hs, ρ', hρ', hcol, hm⟩ := hhd.pendingProjLoans_witness hp₀
        exact ⟨hb, hs, p, .head _, ρ', hρ', hcol, List.mem_append_left _ hm⟩
      · obtain ⟨hb, hs, q, hq, ρ', hρ', hcol, hm⟩ := ih htl hp₁
        exact ⟨hb, hs, q, .tail _ hq, ρ', hρ', hcol, List.mem_append_right _ hm⟩

theorem ProjOutputDag.pendingProjBorrows_witness {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputDag Ω τ v A_main A_pipe) {ℓ : Loan} {ρ_pipe : RegionVar}
    {τ_in : Ty} {R : List RegionVar}
    (hp : AbsProj.pendingProjBorrows ℓ τ_in R ∈ A_pipe ρ_pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.nestedMutShapeOk = Bool.true ∧
    ∃ ρ' ∈ τ.allRegions, Val.loanMut ℓ τ_in ∈ (A_main ρ').1 := by
  induction hproj with
  | symbolic _ _ | shared _ _ _ _ _ | «mut» _ _ _ | symProj _ _ _ _ _ => cases hp
  | sharedUnfold _ _ _ _ _ ih =>
    obtain ⟨hb, hs, ρ', hρ', hm⟩ := ih hp
    exact ⟨hb, hs, ρ', List.mem_cons_of_mem _ hρ', List.mem_append_right _ hm⟩
  | pair _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨hb, hs, ρ', hρ', hm⟩ := ih₀ hp₀
      exact ⟨hb, hs, ρ', List.mem_append_left _ hρ', List.mem_append_left _ hm⟩
    · obtain ⟨hb, hs, ρ', hρ', hm⟩ := ih₁ hp₁
      exact ⟨hb, hs, ρ', List.mem_append_right _ hρ', List.mem_append_right _ hm⟩
  | @refMutNested ρ' τ₀ ℓ₀ _ hbor hshape _ _ _ _ =>
    dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; cases hp
      exact ⟨hbor, hshape, ρ', by simp [Ty.allRegions], by simp⟩
    · cases hp

theorem ProjOutputDagList.pendingProjBorrows_witness {Ω : State} {ps : List (Var × Ty)}
    {vs : List Val} {A_main : RegionVar → List Val × List AbsProj}
    {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputDagList Ω (ps.map Prod.snd) vs A_main A_pipe) {ℓ : Loan}
    {ρ_pipe : RegionVar} {τ_in : Ty} {R : List RegionVar}
    (hp : AbsProj.pendingProjBorrows ℓ τ_in R ∈ A_pipe ρ_pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.nestedMutShapeOk = Bool.true ∧
    ∃ p ∈ ps, ∃ ρ' ∈ p.2.allRegions, Val.loanMut ℓ τ_in ∈ (A_main ρ').1 := by
  induction ps generalizing vs A_main A_pipe with
  | nil => cases hproj; cases hp
  | cons p ps ih =>
    cases hproj with
    | cons hhd htl =>
      rcases List.mem_append.mp hp with hp₀ | hp₁
      · obtain ⟨hb, hs, ρ', hρ', hm⟩ := hhd.pendingProjBorrows_witness hp₀
        exact ⟨hb, hs, p, .head _, ρ', hρ', List.mem_append_left _ hm⟩
      · obtain ⟨hb, hs, q, hq, ρ', hρ', hm⟩ := ih htl hp₁
        exact ⟨hb, hs, q, .tail _ hq, ρ', hρ', List.mem_append_right _ hm⟩

theorem WellTypedArgsDag.length_eq {Ω : State} {regions : List RegionVar}
    {vs : List Val} {τs : List Ty} (h : WellTypedArgsDag Ω regions vs τs) :
    vs.length = τs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem hasOuterLoan_false_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) : v.hasOuterLoan = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.hasOuterLoan]

theorem WellTypedArgDag.hasOuterLoan_false {Ω : State} {regions : List RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} (h : WellTypedArgDag Ω regions allowAny v τ) :
    v.hasOuterLoan = Bool.false := by
  induction h with
  | symbolic _ hplain _ _ => exact hasOuterLoan_false_of_isPlainVal hplain
  | pair _ _ ih₀ ih₁ => simp [Val.hasOuterLoan, ih₀, ih₁]
  | sumLeft _ _ ih | sumRight _ _ ih => simpa [Val.hasOuterLoan] using ih
  | shared _ _ _ _ _ _ | sharedOpaque _ _ _ _ _ _ _ _ | sharedNested _ _ _ _ _ _
  | «mut» _ _ _ _ _ | mutNested _ _ _ _ _ _ | symProj _ _ _ _ _ _ _
  | symProjInner _ _ _ _ _ _
  | staticShared _ _ _ _ _ _ _ | staticMut _ _ _ _ _ _ _ _ => rfl

@[simp]
theorem Ty.nestedMutShapeOk_pair (τ₀ τ₁ : Ty) :
    (Ty.pair τ₀ τ₁).nestedMutShapeOk = (τ₀.nestedMutShapeOk && τ₁.nestedMutShapeOk) := rfl

@[simp]
theorem Ty.nestedMutShapeOk_sum (τ₀ τ₁ : Ty) :
    (Ty.sum τ₀ τ₁).nestedMutShapeOk = (τ₀.nestedMutShapeOk && τ₁.nestedMutShapeOk) := rfl

@[simp]
theorem Ty.nestedMutShapeOk_refMut (ρ : RegionVar) (τ : Ty) :
    (Ty.refMut ρ τ).nestedMutShapeOk = τ.nestedMutShapeOk := rfl

/-! ## 4. `InstSigDag`, `InitSymDag`, & `FinalSymDag` Extraction Lemmas -/

@[simp]
theorem FunDecl.finalSymState_abs (fd : FunDecl) (v_out : Val) (A_sig : List RegionAbs) :
    (fd.finalSymState v_out A_sig).abs = A_sig := by
  simp [finalSymState, State.pushAbsList, State.set, State.empty]

theorem FunDecl.nestedInnerRegionsDag_sub (fd : FunDecl) :
    ∀ ρ ∈ fd.nestedInnerRegionsDag, ρ ∈ fd.regions := by
  intro ρ hρ
  dsimp only [FunDecl.nestedInnerRegionsDag, nestedInnerRegionsDagOf] at hρ
  exact (List.mem_filter.mp hρ).1

theorem InitSym.noPureShr_eq {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSym fd absIds A_ext paramVals Ω₀) :
    ∀ A ∈ Ω₀.abs, A.noPureShr =
      (if A.isStatic then Bool.false
       else if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
       else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by
  cases h with
  | mk _ _ _ _ _ _ hA_in _ _ hnested _ _ _ hnoStatic _ =>
    subst hA_in
    intro A hA
    rw [FunDecl.initSymState_abs, List.mem_append] at hA
    rcases hA with hA | hAs
    · rw [List.mem_map] at hA
      obtain ⟨⟨id, ρ⟩, hmem, rfl⟩ := hA
      have hρ : ρ ∈ fd.regions := List.of_mem_zip hmem |>.2
      have hne : ρ ≠ staticRegion := fun heq => by
        subst heq; rw [List.contains_iff_mem.mpr hρ] at hnoStatic; cases hnoStatic
      simp [RegionAbs.isStatic, hne, hnested]
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hAs
      simp [RegionAbs.isStatic]
  | mkNested _ _ _ _ _ _ _ _ _ hA_in _ _ _ _ _ hnoStatic _ =>
    subst hA_in
    intro A hA
    rw [FunDecl.initSymState_abs, List.mem_append] at hA
    rcases hA with hA | hAs
    · have his := not_isStatic_of_mem_buildNestedAbsList hnoStatic hA
      have hnested : fd.nestedInnerRegions ≠ [] := by assumption
      have hne : fd.nestedInnerRegions.isEmpty = false := by simp [hnested]
      rw [his, hne]
      exact mem_buildNestedAbsList_noPureShr _ _ _ _ _ _ _ _ _ _ _ _ A hA
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hAs
      simp [RegionAbs.isStatic]

theorem InitSymDag.noPureShr_eq {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSymDag fd absIds A_ext paramVals Ω₀) :
    ∀ A ∈ Ω₀.abs, A.noPureShr =
      (if A.isStatic then Bool.false else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by
  cases h with
  | mk _ _ _ _ _ _ _ _ _ hA_in _ _ _ _ hnoStatic _ =>
    subst hA_in
    intro A hA
    rw [FunDecl.initSymState_abs, List.mem_append] at hA
    rcases hA with hA | hAs
    · rw [not_isStatic_of_mem_buildDagAbsList hnoStatic hA]
      exact mem_buildDagAbsList_noPureShr _ _ _ _ _ _ _ _ _ _ _ _ _ _ A hA
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hAs
      simp [RegionAbs.isStatic]

theorem FinalSym.noPureShr_eq {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω_fin : State}
    (h : FinalSym fd absIds A_ext Ω₀ Ω' Ω_fin) :
    ∀ A ∈ Ω_fin.abs, A.noPureShr =
      (if A.isStatic then Bool.false
       else if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
       else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by
  cases h with
  | mk _ _ hA_sig hnested _ _ hnoStatic _ =>
    subst hA_sig
    intro A hA
    rw [FunDecl.finalSymState_abs, List.mem_append] at hA
    rcases hA with hA | hAs
    · rw [List.mem_map] at hA
      obtain ⟨⟨id, ρ⟩, hmem, rfl⟩ := hA
      have hρ : ρ ∈ fd.regions := List.of_mem_zip hmem |>.2
      have hne : ρ ≠ staticRegion := fun heq => by
        subst heq; rw [List.contains_iff_mem.mpr hρ] at hnoStatic; cases hnoStatic
      simp [RegionAbs.isStatic, hne, hnested]
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hAs
      simp [RegionAbs.isStatic]
  | mkNested _ _ _ _ _ _ _ _ _ _ _ hA_sig _ hnoStatic _ =>
    subst hA_sig
    intro A hA
    rw [FunDecl.finalSymState_abs, List.mem_append] at hA
    rcases hA with hA | hAs
    · have his := not_isStatic_of_mem_buildNestedAbsList hnoStatic hA
      have hnested : fd.nestedInnerRegions ≠ [] := by assumption
      have hne : fd.nestedInnerRegions.isEmpty = false := by simp [hnested]
      rw [his, hne]
      exact mem_buildNestedAbsList_noPureShr _ _ _ _ _ _ _ _ _ _ _ _ A hA
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hAs
      simp [RegionAbs.isStatic]

theorem FinalSymDag.noPureShr_eq {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω_fin : State}
    (h : FinalSymDag fd absIds A_ext Ω₀ Ω' Ω_fin) :
    ∀ A ∈ Ω_fin.abs, A.noPureShr =
      (if A.isStatic then Bool.false else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by
  cases h with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA_sig _ hnoStatic _ =>
    subst hA_sig
    intro A hA
    rw [FunDecl.finalSymState_abs, List.mem_append] at hA
    rcases hA with hA | hAs
    · rw [not_isStatic_of_mem_buildDagAbsList hnoStatic hA]
      exact mem_buildDagAbsList_noPureShr _ _ _ _ _ _ _ _ _ _ _ _ _ _ A hA
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hAs
      simp [RegionAbs.isStatic]

private theorem outerRegionsOfInnerDag_eq_tys (params : List (Var × Ty)) (retTy : Ty) :
    outerRegionsOfInnerDag params retTy = outerRegionsOfInnerDagTys (params.map Prod.snd) retTy := by
  funext ρ
  simp [outerRegionsOfInnerDagTys, outerRegionsOfInnerDag, List.flatMap_map]

private theorem buildDagAbsList_waitsOn_ranked_of_ws
    (regions : List RegionVar) (paramTys : List Ty) (retTy : Ty)
    (absIds pipeIds : List AbsId) (outlives : List (RegionVar × RegionVar))
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool)
    (hndReg : regions.Nodup)
    (hlenMain : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = (nestedInnerRegionsDagOf regions paramTys retTy).length)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hwsDag : wellShapedDagSig regions paramTys retTy outlives = Bool.true)
    (hsub : ∀ ρ ∈ nestedInnerRegionsDagOf regions paramTys retTy, ρ ∈ regions) :
    let As := buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
      (outerRegionsOfInnerDagTys paramTys retTy) outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    (∀ A ∈ As, ∀ w ∈ A.waitsOn, ∃ B ∈ As, B.absId = w) ∧
    (∃ rank : AbsId → Nat, ∀ A ∈ As, ∀ w ∈ A.waitsOn, rank w < rank A.absId) := by
  intro As
  by_cases hne : ¬ (nestedInnerRegionsDagOf regions paramTys retTy = [] ∧ outlives = [])
  · have hacyc := (wellShapedDagSig_unfold_ne hne hwsDag).2.2.2.2.2.2.2
    exact buildDagAbsList_waitsOn_ranked regions (nestedInnerRegionsDagOf regions paramTys retTy)
      absIds pipeIds (outerRegionsOfInnerDagTys paramTys retTy) outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
      hndReg hsub (nestedInnerRegionsDagOf_nodup hndReg paramTys retTy)
      hlenMain hlenPipe hnodupAll hacyc
  · have hemp : nestedInnerRegionsDagOf regions paramTys retTy = [] ∧ outlives = [] :=
      Classical.not_not.mp hne
    have hno_waits : ∀ A ∈ As, A.waitsOn = [] := by
      intro A hA
      rcases buildDagAbsList_mem_cases hA with ⟨ρ, _, hni, rfl⟩ | ⟨ρ, _, rfl⟩
      · rw [hemp.1] at hni; cases hni
      · simp [hemp.1, hemp.2, outlivesChildrenFor]
    exact ⟨(fun A hA w hw => by rw [hno_waits A hA] at hw; cases hw),
      ⟨fun _ => 0, fun A hA w hw => by rw [hno_waits A hA] at hw; cases hw⟩⟩

private theorem dagAbsList_append_static_spec
    {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty}
    {absIds pipeIds : List AbsId} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool} {staticId : AbsId} {staticVals : List Val}
    (hndReg : regions.Nodup)
    (hlenMain : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = (nestedInnerRegionsDagOf regions paramTys retTy).length)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hwsDag : wellShapedDagSig regions paramTys retTy outlives = Bool.true)
    (hstaticDisj : staticId ∉ absIds ++ pipeIds)
    (hnoStaticReg : regions.contains staticRegion = Bool.false) :
    let As₀ := buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
      (outerRegionsOfInnerDagTys paramTys retTy) outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    let As := As₀ ++ mkStaticOutAbs staticId staticVals
    (As.filter (!·.isStatic)).length =
      regions.length + (nestedInnerRegionsDagOf regions paramTys retTy).length ∧
    (As.map RegionAbs.absId).Nodup ∧
    (∀ A ∈ As, A.noPureShr = if A.isStatic then Bool.false else noPureShr) ∧
    (∀ A ∈ As, ∀ w ∈ A.waitsOn, ∃ B ∈ As, B.absId = w) ∧
    (∃ rank : AbsId → Nat, ∀ A ∈ As, ∀ w ∈ A.waitsOn, rank w < rank A.absId) ∧
    (∀ P ∈ As, ∀ cid ∈ P.consumers, ∃ C ∈ As, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
    (∀ C ∈ As, ∀ w ∈ C.waitsOn, ∃ P ∈ As, P.absId = w ∧ C.absId ∈ P.consumers) ∧
    (∀ P ∈ As, ∀ (cid : AbsId) (tys : List DataTy), (cid, tys) ∈ P.edgeOutTys →
      P.edgeOutTysFor cid = tys) := by
  intro As₀ As
  have hndNi : (nestedInnerRegionsDagOf regions paramTys retTy).Nodup :=
    nestedInnerRegionsDagOf_nodup hndReg paramTys retTy
  have hsub : ∀ ρ ∈ nestedInnerRegionsDagOf regions paramTys retTy, ρ ∈ regions :=
    fun _ h => (List.mem_filter.mp h).1
  have hlen₀ := buildDagAbsList_length regions (nestedInnerRegionsDagOf regions paramTys retTy)
    absIds pipeIds (outerRegionsOfInnerDagTys paramTys retTy) outlives
    pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    hndReg hndNi hsub
  have ⟨hnd₀, hmem₀⟩ := buildDagAbsList_nodup_absId regions
    (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
    (outerRegionsOfInnerDagTys paramTys retTy) outlives
    pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    hndReg hsub hndNi hlenMain hlenPipe hnodupAll
  have hrank := buildDagAbsList_waitsOn_ranked_of_ws regions paramTys retTy absIds pipeIds outlives
    pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    hndReg hlenMain hlenPipe hnodupAll hwsDag hsub
  have hmatch := buildDagAbsList_consumers_match_waitsOn
    (outerOf := outerRegionsOfInnerDagTys paramTys retTy) (outlives := outlives)
    (pipeVals := pipeVals) (pipeProjs := pipeProjs) (mainVals := mainVals) (mainProjs := mainProjs)
    (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (outlivesEdgeTys := outlivesEdgeTys)
    (noPureShr := noPureShr) hlenMain hlenPipe hnodupAll hndReg hndNi hsub
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [As, As₀]
    rw [List.filter_append, filter_not_isStatic_buildDagAbsList _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnoStaticReg,
      filter_not_isStatic_mkStaticOutAbs, List.append_nil]
    exact hlen₀
  · dsimp only [As]; rw [List.map_append, List.nodup_append]
    refine ⟨hnd₀, ?_, ?_⟩
    · cases staticVals <;> simp [mkStaticOutAbs]
    · intro id₁ h₁ id₂ h₂ heq; subst heq
      obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨A₂, hA₂, hEq₂⟩ := List.mem_map.mp h₂
      obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA₂
      dsimp only at hEq₂; subst hEq₂
      exact hstaticDisj (hmem₀ A₁ hA₁)
  · intro A hA
    rcases List.mem_append.mp hA with hA₀ | hAs
    · rw [not_isStatic_of_mem_buildDagAbsList hnoStaticReg hA₀]
      exact mem_buildDagAbsList_noPureShr _ _ _ _ _ _ _ _ _ _ _ _ _ _ A hA₀
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hAs; simp [RegionAbs.isStatic]
  · intro A hA w hw
    rcases List.mem_append.mp hA with hA₀ | hAs
    · obtain ⟨B, hB, hBw⟩ := hrank.1 A hA₀ w hw
      exact ⟨B, List.mem_append_left _ hB, hBw⟩
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hAs; cases hw
  · obtain ⟨rk, hrk⟩ := hrank.2
    refine ⟨rk, fun A hA w hw => ?_⟩
    rcases List.mem_append.mp hA with hA₀ | hAs
    · exact hrk A hA₀ w hw
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hAs; cases hw
  · intro P hP cid hcid
    rcases List.mem_append.mp hP with hP₀ | hPs
    · obtain ⟨C, hC, hCeq, hw⟩ := hmatch.1 P hP₀ cid hcid
      exact ⟨C, List.mem_append_left _ hC, hCeq, hw⟩
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hPs; cases hcid
  · intro C hC w hw
    rcases List.mem_append.mp hC with hC₀ | hCs
    · obtain ⟨P, hP, hPeq, hc⟩ := hmatch.2.1 C hC₀ w hw
      exact ⟨P, List.mem_append_left _ hP, hPeq, hc⟩
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hCs; cases hw
  · intro P hP cid tys hmem
    rcases List.mem_append.mp hP with hP₀ | hPs
    · exact hmatch.2.2 P hP₀ cid tys hmem
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hPs; cases hmem

theorem InitSymDag.mk_abs_spec {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {A_in : List RegionAbs} {staticId : AbsId}
    (hlenAbs : absIds.length = fd.regions.length)
    (hlenPipe : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hnodupAbs : (absIds ++ pipeIds).Nodup)
    (hnodupRegions : fd.regions.Nodup)
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true)
    (hstaticDisj : staticId ∉ absIds ++ pipeIds)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hA_in : A_in = buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
      fd.outerRegionsOfInnerDag fd.outlives
      (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1) :
    (A_in.filter (!·.isStatic)).length = fd.regions.length + fd.nestedInnerRegionsDag.length ∧
    (A_in.map RegionAbs.absId).Nodup ∧
    (∀ A ∈ A_in, A.noPureShr =
      if A.isStatic then Bool.false else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) ∧
    (∀ A ∈ A_in, ∀ w ∈ A.waitsOn, ∃ B ∈ A_in, B.absId = w) ∧
    (∃ rank : AbsId → Nat, ∀ A ∈ A_in, ∀ w ∈ A.waitsOn, rank w < rank A.absId) ∧
    (∀ P ∈ A_in, ∀ cid ∈ P.consumers, ∃ C ∈ A_in, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
    (∀ C ∈ A_in, ∀ w ∈ C.waitsOn, ∃ P ∈ A_in, P.absId = w ∧ C.absId ∈ P.consumers) := by
  subst hA_in
  have houter_eq : fd.outerRegionsOfInnerDag = outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy :=
    outerRegionsOfInnerDag_eq_tys fd.params fd.retTy
  have hni_eq : fd.nestedInnerRegionsDag = nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
    simp [FunDecl.nestedInnerRegionsDag, nestedInnerRegionsDagOf, isNestedInnerRegionDag,
      outerRegionsOfInnerDag_eq_tys]
  rw [hni_eq, houter_eq]
  rw [hni_eq] at hlenPipe
  have hsp := dagAbsList_append_static_spec
    (pipeVals := fun _ => []) (pipeProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
    (mainVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
    (mainProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
    (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := fun _ _ => [])
    (noPureShr := (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))
    (staticVals := (A_out_params staticRegion).1)
    hnodupRegions hlenAbs hlenPipe hnodupAbs hwsDag hstaticDisj hnoStaticReg
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1⟩

theorem InitSymDag.abs_spec {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSymDag fd absIds A_ext paramVals Ω₀) :
    (Ω₀.abs.filter (!·.isStatic)).length = fd.regions.length + fd.nestedInnerRegionsDag.length ∧
    (Ω₀.abs.map RegionAbs.absId).Nodup ∧
    (∀ A ∈ Ω₀.abs, A.noPureShr =
      if A.isStatic then Bool.false else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) ∧
    (∀ A ∈ Ω₀.abs, ∀ w ∈ A.waitsOn, ∃ B ∈ Ω₀.abs, B.absId = w) ∧
    (∃ rank : AbsId → Nat, ∀ A ∈ Ω₀.abs, ∀ w ∈ A.waitsOn, rank w < rank A.absId) ∧
    (∀ P ∈ Ω₀.abs, ∀ cid ∈ P.consumers, ∃ C ∈ Ω₀.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
    (∀ C ∈ Ω₀.abs, ∀ w ∈ C.waitsOn, ∃ P ∈ Ω₀.abs, P.absId = w ∧ C.absId ∈ P.consumers) := by
  cases h with
  | mk _ _ hlenAbs hlenPipe hnodupAbs _ _ _ _ hA_in _ hnodupRegions hwsDag hstaticDisj hnoStaticReg _ =>
    rw [FunDecl.initSymState_abs]
    exact InitSymDag.mk_abs_spec hlenAbs hlenPipe hnodupAbs hnodupRegions hwsDag
      hstaticDisj hnoStaticReg hA_in

theorem InstSigDag.mk_abs_spec {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {absIds pipeIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {P_in P_out : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool} {staticId : AbsId}
    (hnodupReg : regions.Nodup)
    (hlen : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = (nestedInnerRegionsDagOf regions paramTys retTy).length)
    (hnodupAbs : (absIds ++ pipeIds).Nodup)
    (hwsDag : wellShapedDagSig regions paramTys retTy outlives = Bool.true)
    (hstaticDisj : staticId ∉ absIds ++ pipeIds)
    (hnoStaticReg : regions.contains staticRegion = Bool.false) :
    let As := buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
      (outerRegionsOfInnerDagTys paramTys retTy) outlives
      (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
      (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
      pipeChildTys outerEdgeTys outlEdgeTys noPureShr ++
      mkStaticOutAbs staticId (A_out staticRegion).1
    (As.filter (!·.isStatic)).length =
      regions.length + (nestedInnerRegionsDagOf regions paramTys retTy).length ∧
    (As.map RegionAbs.absId).Nodup ∧
    (∀ A ∈ As, A.noPureShr = if A.isStatic then Bool.false else noPureShr) ∧
    (∀ A ∈ As, ∀ w ∈ A.waitsOn, ∃ B ∈ As, B.absId = w) ∧
    (∃ rank : AbsId → Nat, ∀ A ∈ As, ∀ w ∈ A.waitsOn, rank w < rank A.absId) ∧
    (∀ P ∈ As, ∀ cid ∈ P.consumers, ∃ C ∈ As, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
    (∀ C ∈ As, ∀ w ∈ C.waitsOn, ∃ P ∈ As, P.absId = w ∧ C.absId ∈ P.consumers) ∧
    (∀ P ∈ As, ∀ (cid : AbsId) (tys : List DataTy), (cid, tys) ∈ P.edgeOutTys →
      P.edgeOutTysFor cid = tys) :=
  dagAbsList_append_static_spec hnodupReg hlen hlenPipe hnodupAbs hwsDag hstaticDisj hnoStaticReg

theorem InstSigDag.abs_spec {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (h : InstSigDag Ω regions paramTys argVals retTy outlives As v_out) :
    (As.filter (!·.isStatic)).length =
      regions.length + (nestedInnerRegionsDagOf regions paramTys retTy).length ∧
    (As.map RegionAbs.absId).Nodup ∧
    (∃ noPureShr : Bool, ∀ A ∈ As, A.noPureShr = if A.isStatic then Bool.false else noPureShr) ∧
    (∀ A ∈ As, ∀ w ∈ A.waitsOn, ∃ B ∈ As, B.absId = w) ∧
    (∃ rank : AbsId → Nat, ∀ A ∈ As, ∀ w ∈ A.waitsOn, rank w < rank A.absId) ∧
    (∀ P ∈ As, ∀ cid ∈ P.consumers, ∃ C ∈ As, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
    (∀ C ∈ As, ∀ w ∈ C.waitsOn, ∃ P ∈ As, P.absId = w ∧ C.absId ∈ P.consumers) ∧
    (∀ P ∈ As, ∀ (cid : AbsId) (tys : List DataTy), (cid, tys) ∈ P.edgeOutTys →
      P.edgeOutTysFor cid = tys) := by
  cases h with
  | @mk A_in A_out _ _ P_in P_out _ _ _ _ _ hnodupReg hlen hlenPipe hnodupAbs
      _ _ _ _ _ _ _ _ _ hwsDag _ pipeChildTys outerEdgeTys outlEdgeTys noPureShr
      staticId hstaticDisj _ hnoStaticReg _ _ =>
    have hsp := InstSigDag.mk_abs_spec (A_in := A_in) (A_out := A_out)
      (P_in := P_in) (P_out := P_out) (pipeChildTys := pipeChildTys)
      (outerEdgeTys := outerEdgeTys) (outlEdgeTys := outlEdgeTys) (noPureShr := noPureShr)
      (staticId := staticId)
      hnodupReg hlen hlenPipe hnodupAbs hwsDag hstaticDisj hnoStaticReg
    exact ⟨hsp.1, hsp.2.1, ⟨noPureShr, hsp.2.2.1⟩, hsp.2.2.2.1, hsp.2.2.2.2.1,
      hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2⟩

theorem FinalSymDag.mk_abs_spec {fd : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {A_ext_pipe : RegionVar → List AbsProj}
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {pipeLinks : RegionVar → List InternalLink}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {A_sig : List RegionAbs} {staticId : AbsId}
    (hlenAbs : absIds.length = fd.regions.length)
    (hlenPipe : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hnodupRegions : fd.regions.Nodup)
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true)
    (hstaticDisj : staticId ∉ absIds ++ pipeIds)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hA_sig : A_sig =
      let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives
      buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
        fd.outerRegionsOfInnerDag fd.outlives
        (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
        (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
        (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++
          (pipeLinks ρ).flatMap InternalLink.mainVals ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
          (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
        (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++
          (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
          (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
      mkStaticOutAbs staticId (A_out_ret_main staticRegion).1) :
    (A_sig.filter (!·.isStatic)).length = fd.regions.length + fd.nestedInnerRegionsDag.length ∧
    (A_sig.map RegionAbs.absId).Nodup ∧
    (∀ A ∈ A_sig, A.noPureShr =
      if A.isStatic then Bool.false else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) ∧
    (∀ A ∈ A_sig, ∀ w ∈ A.waitsOn, ∃ B ∈ A_sig, B.absId = w) ∧
    (∃ rank : AbsId → Nat, ∀ A ∈ A_sig, ∀ w ∈ A.waitsOn, rank w < rank A.absId) ∧
    (∀ P ∈ A_sig, ∀ cid ∈ P.consumers, ∃ C ∈ A_sig, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
    (∀ C ∈ A_sig, ∀ w ∈ C.waitsOn, ∃ P ∈ A_sig, P.absId = w ∧ C.absId ∈ P.consumers) := by
  subst hA_sig
  dsimp only
  have houter_eq : fd.outerRegionsOfInnerDag = outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy :=
    outerRegionsOfInnerDag_eq_tys fd.params fd.retTy
  have hni_eq : fd.nestedInnerRegionsDag = nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
    simp [FunDecl.nestedInnerRegionsDag, nestedInnerRegionsDagOf, isNestedInnerRegionDag,
      outerRegionsOfInnerDag_eq_tys]
  rw [hni_eq, houter_eq]
  rw [hni_eq] at hlenPipe
  refine (fun hsp =>
    ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1⟩)
    (dagAbsList_append_static_spec hnodupRegions hlenAbs hlenPipe hnodupAll hwsDag hstaticDisj hnoStaticReg)

theorem FinalSymDag.abs_spec {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω_fin : State}
    (h : FinalSymDag fd absIds A_ext Ω₀ Ω' Ω_fin)
    (hlenAbs : absIds.length = fd.regions.length)
    (hnodupRegions : fd.regions.Nodup)
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true) :
    (Ω_fin.abs.filter (!·.isStatic)).length = fd.regions.length + fd.nestedInnerRegionsDag.length ∧
    (Ω_fin.abs.map RegionAbs.absId).Nodup ∧
    (∀ A ∈ Ω_fin.abs, A.noPureShr =
      if A.isStatic then Bool.false else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) ∧
    (∀ A ∈ Ω_fin.abs, ∀ w ∈ A.waitsOn, ∃ B ∈ Ω_fin.abs, B.absId = w) ∧
    (∃ rank : AbsId → Nat, ∀ A ∈ Ω_fin.abs, ∀ w ∈ A.waitsOn, rank w < rank A.absId) ∧
    (∀ P ∈ Ω_fin.abs, ∀ cid ∈ P.consumers, ∃ C ∈ Ω_fin.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
    (∀ C ∈ Ω_fin.abs, ∀ w ∈ C.waitsOn, ∃ P ∈ Ω_fin.abs, P.absId = w ∧ C.absId ∈ P.consumers) := by
  cases h with
  | mk _ _ hlenPipe hnodupAll _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA_sig hstaticDisj hnoStaticReg _ =>
    rw [FunDecl.finalSymState_abs]
    exact FinalSymDag.mk_abs_spec hlenAbs hlenPipe hnodupAll hnodupRegions hwsDag
      hstaticDisj hnoStaticReg hA_sig

/-! ## 5. Stage 1b vs. DAG Agreement & Panic-Edge Structural Extraction Lemmas -/

theorem Ty.nestedMutShapeOk_eq_flatMut_of_hasNestedMut_false :
    ∀ {τ : Ty}, τ.hasNestedMut = Bool.false → τ.nestedMutShapeOk = τ.flatMut
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .ref _ _, _ | .unsafeCell _, _ | .adt _, _ => rfl
  | .pair _ _, hn | .sum _ _, hn => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn
    simp [Ty.nestedMutShapeOk, Ty.flatMut,
      Ty.nestedMutShapeOk_eq_flatMut_of_hasNestedMut_false hn.1,
      Ty.nestedMutShapeOk_eq_flatMut_of_hasNestedMut_false hn.2]
  | .refMut _ τ_in, hn => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
    have ih := Ty.nestedMutShapeOk_eq_flatMut_of_hasNestedMut_false hn.2
    dsimp only [Ty.nestedMutShapeOk, Ty.flatMut]; rw [ih]
    rcases hn.1 with hnb | hnf
    · simp [hnb, ← ih, Ty.hasBorrows_false_imp_nestedMutShapeOk hnb]
    · cases hb : τ_in.hasBorrows
      · simp [← ih, Ty.hasBorrows_false_imp_nestedMutShapeOk hb]
      · simp [hnf]

theorem Ty.collectNestedOuterRegions_eq_nil_of_hasNestedMut_false (ρ : RegionVar)
    {τ : Ty} (hn : τ.hasNestedMut = Bool.false) : τ.collectNestedOuterRegions ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn
    simp [Ty.collectNestedOuterRegions, ih₀ hn.1, ih₁ hn.2]
  | ref _ _ ih | unsafeCell _ ih => exact ih hn
  | refMut ρ' τ_in ih =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
    have hc : (ρ' != ρ && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ) = Bool.false := by
      rcases hn.1 with hnb | hnf
      · simp [hnb]
      · simp [hnf]
    simp [Ty.collectNestedOuterRegions, hc, ih hn.2]

theorem Ty.collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false (ρ : RegionVar)
    {τ : Ty} (hn : τ.hasNestedMut = Bool.false) : τ.collectNestedOuterRegionsDag ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn
    simp [Ty.collectNestedOuterRegionsDag, ih₀ hn.1, ih₁ hn.2]
  | ref _ _ ih | unsafeCell _ ih => exact ih hn
  | refMut ρ' τ_in ih =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
    have hc : (ρ' != ρ && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion ρ) = Bool.false := by
      rw [Ty.nestedMutShapeOk_eq_flatMut_of_hasNestedMut_false hn.2]
      rcases hn.1 with hnb | hnf
      · simp [hnb]
      · simp [hnf]
    simp [Ty.collectNestedOuterRegionsDag, hc, ih hn.2]

theorem Ty.collectNestedOuterRegionsDag_eq_of_noNestedMutInSum (ρ : RegionVar) :
    ∀ {τ : Ty}, τ.noNestedMutInSum = Bool.true →
      τ.collectNestedOuterRegionsDag ρ = τ.collectNestedOuterRegions ρ
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair _ _, h => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at h
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions,
      Ty.collectNestedOuterRegionsDag_eq_of_noNestedMutInSum ρ h.1,
      Ty.collectNestedOuterRegionsDag_eq_of_noNestedMutInSum ρ h.2]
  | .sum _ _, h => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions,
      Ty.collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ h.1.1.1,
      Ty.collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ h.1.1.2,
      Ty.collectNestedOuterRegions_eq_nil_of_hasNestedMut_false ρ h.1.1.1,
      Ty.collectNestedOuterRegions_eq_nil_of_hasNestedMut_false ρ h.1.1.2]
  | .ref _ _, h | .unsafeCell _, h => by
    simp only [Ty.noNestedMutInSum, Bool.not_eq_true'] at h
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions,
      Ty.collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ h,
      Ty.collectNestedOuterRegions_eq_nil_of_hasNestedMut_false ρ h]
  | .refMut _ _, h => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions,
      Ty.nestedMutShapeOk_eq_flatMut_of_hasNestedMut_false h.1,
      Ty.collectNestedOuterRegionsDag_eq_of_noNestedMutInSum ρ h.2]

theorem Ty.nestedMutInnerDataTysAtDag_eq_of_noNestedMutInSum (ρ : RegionVar) :
    ∀ {τ : Ty}, τ.noNestedMutInSum = Bool.true →
      τ.nestedMutInnerDataTysAtDag ρ = τ.nestedMutInnerDataTysAt ρ
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _
  | .sum _ _, _ | .ref _ _, _ | .unsafeCell _, _ => rfl
  | .pair _ _, h => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at h
    simp [Ty.nestedMutInnerDataTysAtDag, Ty.nestedMutInnerDataTysAt,
      Ty.nestedMutInnerDataTysAtDag_eq_of_noNestedMutInSum ρ h.1,
      Ty.nestedMutInnerDataTysAtDag_eq_of_noNestedMutInSum ρ h.2]
  | .refMut _ _, h => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [Ty.nestedMutInnerDataTysAtDag, Ty.nestedMutInnerDataTysAt,
      Ty.nestedMutShapeOk_eq_flatMut_of_hasNestedMut_false h.1, giveBackDataTyDag?]

private theorem flatMap_congr_mem {α β : Type _} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, flatMap_congr_mem (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem nestedInnerRegions_eq_of (fd : FunDecl) :
    fd.nestedInnerRegions = nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
  dsimp only [FunDecl.nestedInnerRegions, nestedInnerRegionsOf]; congr 1; funext ρ
  simp [isNestedInnerRegion, outerRegionsOfInner, List.flatMap_map, Function.comp_def]

theorem outerRegionsOfInnerDagTys_eq_of_wellShapedNested2Sig
    {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true) (ρ : RegionVar) :
    outerRegionsOfInnerDagTys paramTys retTy ρ = outerRegionsOfInnerTys paramTys retTy ρ := by
  have hp := wellShapedNested2Sig_params_noNestedMutInSum hne hws
  have hr := wellShapedNested2Sig_ret_noNestedMutInSum hne hws
  simp only [outerRegionsOfInnerDagTys, outerRegionsOfInnerDag,
    outerRegionsOfInnerTys, outerRegionsOfInner, List.flatMap_map]
  congr 1; rw [Ty.collectNestedOuterRegionsDag_eq_of_noNestedMutInSum ρ hr]; congr 1
  exact flatMap_congr_mem (fun τ hτ => Ty.collectNestedOuterRegionsDag_eq_of_noNestedMutInSum ρ (hp τ hτ))

theorem nestedInnerRegionsDagOf_eq_of_wellShapedNested2Sig
    {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true) :
    nestedInnerRegionsDagOf regions paramTys retTy = nestedInnerRegionsOf regions paramTys retTy := by
  dsimp only [nestedInnerRegionsDagOf, nestedInnerRegionsOf]; congr 1; funext ρ
  have heq := outerRegionsOfInnerDagTys_eq_of_wellShapedNested2Sig hne hws ρ
  dsimp only [isNestedInnerRegionDag, isNestedInnerRegion, outerRegionsOfInnerDagTys,
    outerRegionsOfInnerTys] at heq ⊢
  rw [heq]

theorem FunDecl.nestedInnerRegionsDag_eq_of_wellShapedNested2Sig {fd : FunDecl}
    (hne : fd.nestedInnerRegions ≠ [])
    (hws : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true) :
    fd.nestedInnerRegionsDag = fd.nestedInnerRegions := by
  have hni_eq := nestedInnerRegions_eq_of fd
  rw [FunDecl.nestedInnerRegionsDag, hni_eq]
  exact nestedInnerRegionsDagOf_eq_of_wellShapedNested2Sig (hni_eq ▸ hne) hws

theorem FunDecl.remSlotTysPanicFor_eq_stage1b {fd : FunDecl}
    (hne : fd.nestedInnerRegions ≠ [])
    (hws : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (ρ : RegionVar) :
    fd.remSlotTysPanicFor ρ =
      if fd.nestedInnerRegions.contains ρ then
        (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt ρ)
      else [] := by
  have hp := wellShapedNested2Sig_params_noNestedMutInSum (nestedInnerRegions_eq_of fd ▸ hne) hws
  dsimp only [FunDecl.remSlotTysPanicFor]
  rw [FunDecl.nestedInnerRegionsDag_eq_of_wellShapedNested2Sig hne hws]
  split
  · exact flatMap_congr_mem (fun τ hτ => Ty.nestedMutInnerDataTysAtDag_eq_of_noNestedMutInSum ρ (hp τ hτ))
  · rfl

theorem InstSigPanic.not_isStatic {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs}
    (h : InstSigPanic Ω regions paramTys argVals retTy As) :
    ∀ A ∈ As, A.isStatic = Bool.false := by
  cases h with
  | mk _ _ _ _ _ _ _ _ _ _ hnoStatic _ _ =>
    intro A hA; obtain ⟨⟨_, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hA
    have hne : ρ ≠ staticRegion := fun heq => by
      subst heq; rw [List.contains_iff_mem.mpr (List.of_mem_zip hmem).2] at hnoStatic; cases hnoStatic
    simp [RegionAbs.isStatic, hne]
  | mkNested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnoStatic _ _ =>
    exact fun _ hA => not_isStatic_of_mem_buildNestedAbsList hnoStatic hA

theorem InstSigPanic.filter_not_isStatic {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs}
    (h : InstSigPanic Ω regions paramTys argVals retTy As) : As.filter (!·.isStatic) = As :=
  List.filter_eq_self.mpr fun A hA => by simp [h.not_isStatic A hA]

theorem InstSigDagPanic.not_isStatic {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {outlives : List (RegionVar × RegionVar)} {As : List RegionAbs}
    (h : InstSigDagPanic Ω regions paramTys argVals retTy outlives As) :
    ∀ A ∈ As, A.isStatic = Bool.false := by
  cases h with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnoStatic _ _ =>
    exact fun _ hA => not_isStatic_of_mem_buildDagAbsList hnoStatic hA

theorem InstSigDagPanic.filter_not_isStatic {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)} {As : List RegionAbs}
    (h : InstSigDagPanic Ω regions paramTys argVals retTy outlives As) : As.filter (!·.isStatic) = As :=
  List.filter_eq_self.mpr fun A hA => by simp [h.not_isStatic A hA]

theorem FinalSymPanic.not_isStatic {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω_fin : State}
    (h : FinalSymPanic fd absIds A_ext Ω₀ Ω' Ω_fin) : ∀ A ∈ Ω_fin.abs, A.isStatic = Bool.false := by
  cases h with
  | mk hA_sig _ _ hnoStatic _ =>
    subst hA_sig; intro A hA; rw [FunDecl.finalSymState_abs] at hA
    obtain ⟨⟨_, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hA
    have hne : ρ ≠ staticRegion := fun heq => by
      subst heq; rw [List.contains_iff_mem.mpr (List.of_mem_zip hmem).2] at hnoStatic; cases hnoStatic
    simp [RegionAbs.isStatic, hne]
  | mkNested _ _ _ _ _ _ _ _ _ hA_sig hnoStatic _ =>
    subst hA_sig; intro A hA; rw [FunDecl.finalSymState_abs] at hA
    exact not_isStatic_of_mem_buildNestedAbsList hnoStatic hA

theorem FinalSymPanic.noPureShr_eq {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω_fin : State}
    (h : FinalSymPanic fd absIds A_ext Ω₀ Ω' Ω_fin) :
    ∀ A ∈ Ω_fin.abs, A.noPureShr =
      (if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
       else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by
  cases h with
  | mk hA_sig hnested _ _ _ =>
    subst hA_sig; intro A hA; rw [FunDecl.finalSymState_abs, List.mem_map] at hA
    obtain ⟨⟨_, _⟩, _, rfl⟩ := hA; simp [hnested]
  | mkNested hnested _ _ _ _ _ _ _ _ hA_sig _ _ =>
    subst hA_sig; intro A hA; rw [FunDecl.finalSymState_abs] at hA
    have hne : fd.nestedInnerRegions.isEmpty = false := by simp [hnested]
    rw [hne]; exact mem_buildNestedAbsList_noPureShr _ _ _ _ _ _ _ _ _ _ _ _ A hA

theorem FinalSymDagPanic.not_isStatic {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω_fin : State}
    (h : FinalSymDagPanic fd absIds A_ext Ω₀ Ω' Ω_fin) : ∀ A ∈ Ω_fin.abs, A.isStatic = Bool.false := by
  cases h with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA_sig hnoStatic _ =>
    subst hA_sig; intro A hA; rw [FunDecl.finalSymState_abs] at hA
    exact not_isStatic_of_mem_buildDagAbsList hnoStatic hA

theorem FinalSymDagPanic.noPureShr_eq {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω_fin : State}
    (h : FinalSymDagPanic fd absIds A_ext Ω₀ Ω' Ω_fin) :
    ∀ A ∈ Ω_fin.abs, A.noPureShr = (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) := by
  cases h with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA_sig _ _ =>
    subst hA_sig; intro A hA; rw [FunDecl.finalSymState_abs] at hA
    exact mem_buildDagAbsList_noPureShr _ _ _ _ _ _ _ _ _ _ _ _ _ _ A hA

theorem buildDagAbsList_abs_spec
    {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty}
    {absIds pipeIds : List AbsId} {outlives : List (RegionVar × RegionVar)}
    {pipeVals mainVals : RegionVar → List Val} {pipeProjs mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy} {noPureShr : Bool}
    (hndReg : regions.Nodup) (hlenMain : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = (nestedInnerRegionsDagOf regions paramTys retTy).length)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hwsDag : wellShapedDagSig regions paramTys retTy outlives = Bool.true) :
    let As := buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
      (outerRegionsOfInnerDagTys paramTys retTy) outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    As.length = regions.length + (nestedInnerRegionsDagOf regions paramTys retTy).length ∧
    (As.map RegionAbs.absId).Nodup ∧ (∀ A ∈ As, A.noPureShr = noPureShr) ∧
    (∀ A ∈ As, ∀ w ∈ A.waitsOn, ∃ B ∈ As, B.absId = w) ∧
    (∃ rank : AbsId → Nat, ∀ A ∈ As, ∀ w ∈ A.waitsOn, rank w < rank A.absId) ∧
    (∀ P ∈ As, ∀ cid ∈ P.consumers, ∃ C ∈ As, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
    (∀ C ∈ As, ∀ w ∈ C.waitsOn, ∃ P ∈ As, P.absId = w ∧ C.absId ∈ P.consumers) ∧
    (∀ P ∈ As, ∀ (cid : AbsId) (tys : List DataTy), (cid, tys) ∈ P.edgeOutTys →
      P.edgeOutTysFor cid = tys) := by
  have hndNi := nestedInnerRegionsDagOf_nodup hndReg paramTys retTy
  have hsub : ∀ ρ ∈ nestedInnerRegionsDagOf regions paramTys retTy, ρ ∈ regions :=
    fun _ h => (List.mem_filter.mp h).1
  have hlen₀ := buildDagAbsList_length regions (nestedInnerRegionsDagOf regions paramTys retTy)
    absIds pipeIds (outerRegionsOfInnerDagTys paramTys retTy) outlives
    pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    hndReg hndNi hsub
  have ⟨hnd₀, _⟩ := buildDagAbsList_nodup_absId regions
    (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
    (outerRegionsOfInnerDagTys paramTys retTy) outlives
    pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    hndReg hsub hndNi hlenMain hlenPipe hnodupAll
  have hrank := buildDagAbsList_waitsOn_ranked_of_ws regions paramTys retTy absIds pipeIds outlives
    pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr
    hndReg hlenMain hlenPipe hnodupAll hwsDag hsub
  have hmatch := buildDagAbsList_consumers_match_waitsOn
    (outerOf := outerRegionsOfInnerDagTys paramTys retTy) (outlives := outlives)
    (pipeVals := pipeVals) (pipeProjs := pipeProjs) (mainVals := mainVals) (mainProjs := mainProjs)
    (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (outlivesEdgeTys := outlivesEdgeTys)
    (noPureShr := noPureShr) hlenMain hlenPipe hnodupAll hndReg hndNi hsub
  exact ⟨hlen₀, hnd₀, mem_buildDagAbsList_noPureShr _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    hrank.1, hrank.2, hmatch.1, hmatch.2.1, hmatch.2.2⟩

theorem InstSigDagPanic.abs_spec {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {outlives : List (RegionVar × RegionVar)} {As : List RegionAbs}
    (h : InstSigDagPanic Ω regions paramTys argVals retTy outlives As) :
    As.length = regions.length + (nestedInnerRegionsDagOf regions paramTys retTy).length ∧
    (As.map RegionAbs.absId).Nodup ∧ (∃ noPureShr : Bool, ∀ A ∈ As, A.noPureShr = noPureShr) ∧
    (∀ A ∈ As, ∀ w ∈ A.waitsOn, ∃ B ∈ As, B.absId = w) ∧
    (∃ rank : AbsId → Nat, ∀ A ∈ As, ∀ w ∈ A.waitsOn, rank w < rank A.absId) ∧
    (∀ P ∈ As, ∀ cid ∈ P.consumers, ∃ C ∈ As, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
    (∀ C ∈ As, ∀ w ∈ C.waitsOn, ∃ P ∈ As, P.absId = w ∧ C.absId ∈ P.consumers) ∧
    (∀ P ∈ As, ∀ (cid : AbsId) (tys : List DataTy), (cid, tys) ∈ P.edgeOutTys →
      P.edgeOutTysFor cid = tys) := by
  cases h with
  | @mk A_in _ _ P_in _ _ _ _ hnodupReg hlen hlenPipe hnodupAbs
      _ _ _ _ _ _ hwsDag _ pipeChildTys outlEdgeTys noPureShr _ _ _ =>
    have hsp := buildDagAbsList_abs_spec (pipeVals := fun _ => []) (pipeProjs := P_in)
      (mainVals := fun ρ => (A_in ρ).1) (mainProjs := fun ρ => (A_in ρ).2)
      (pipeChildTys := pipeChildTys) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := outlEdgeTys)
      (noPureShr := noPureShr) hnodupReg hlen hlenPipe hnodupAbs hwsDag
    exact ⟨hsp.1, hsp.2.1, ⟨noPureShr, hsp.2.2.1⟩, hsp.2.2.2.1, hsp.2.2.2.2.1,
      hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2⟩

theorem FinalSymDagPanic.abs_spec {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω_fin : State}
    (h : FinalSymDagPanic fd absIds A_ext Ω₀ Ω' Ω_fin) (hlenAbs : absIds.length = fd.regions.length)
    (hnodupRegions : fd.regions.Nodup)
    (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true) :
    Ω_fin.abs.length = fd.regions.length + fd.nestedInnerRegionsDag.length ∧
    (Ω_fin.abs.map RegionAbs.absId).Nodup ∧
    (∀ A ∈ Ω_fin.abs, A.noPureShr = (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) ∧
    (∀ A ∈ Ω_fin.abs, ∀ w ∈ A.waitsOn, ∃ B ∈ Ω_fin.abs, B.absId = w) ∧
    (∃ rank : AbsId → Nat, ∀ A ∈ Ω_fin.abs, ∀ w ∈ A.waitsOn, rank w < rank A.absId) ∧
    (∀ P ∈ Ω_fin.abs, ∀ cid ∈ P.consumers, ∃ C ∈ Ω_fin.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
    (∀ C ∈ Ω_fin.abs, ∀ w ∈ C.waitsOn, ∃ P ∈ Ω_fin.abs, P.absId = w ∧ C.absId ∈ P.consumers) := by
  cases h with
  | mk _ _ hlenPipe hnodupAll _ _ _ _ _ _ _ _ _ _ _ _ hA_sig _ _ =>
    rw [FunDecl.finalSymState_abs]; subst hA_sig; dsimp only
    have houter_eq : fd.outerRegionsOfInnerDag = outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy :=
      outerRegionsOfInnerDag_eq_tys fd.params fd.retTy
    have hni_eq : fd.nestedInnerRegionsDag = nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
      simp [FunDecl.nestedInnerRegionsDag, nestedInnerRegionsDagOf, isNestedInnerRegionDag,
        outerRegionsOfInnerDag_eq_tys]
    rw [hni_eq, houter_eq]; rw [hni_eq] at hlenPipe
    refine (fun hsp =>
      ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1⟩)
      (buildDagAbsList_abs_spec hnodupRegions hlenAbs hlenPipe hnodupAll hwsDag)

end LeanDev.LLBCSharp
