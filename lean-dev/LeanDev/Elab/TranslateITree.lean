import LeanDev.Examples.Utils.BorrowCheck
import LeanDev.Examples.Utils.BorrowCheckDag
import LeanDev.Elab.StateRelITree
import LeanDev.Elab.TranslateITreePanic

namespace LeanDev.LLBCSharp

open LeanDev.ITree (Effect ITree BaseE SumE CallE)

/-! ## Typing & Continuation Assembler Helpers -/

theorem eraseTyData_stripRefs' (τ : Ty) : eraseTyData τ.stripRefs = eraseTyData τ := by
  induction τ <;> simp [Ty.stripRefs, eraseTyData, *]

theorem eraseTyData_eq_of_stripRefs_eq {τ₁ τ₂ : Ty} (h : τ₁.stripRefs = τ₂.stripRefs) :
    eraseTyData τ₁ = eraseTyData τ₂ := by
  rw [← eraseTyData_stripRefs' τ₁, ← eraseTyData_stripRefs' τ₂, h]

abbrev BranchContI (E : Effect) (R : Type) := List (ContITree E R) → Option (ContITree E R)

def singleContI {E : Effect} {R : Type} (K₁ : ContITreeT E R) : BranchContI E R
  | [k] => some (K₁ k)
  | _ => none

def reorgContI {E : Effect} {R : Type} (K_r : ContITreeT E R) (F : BranchContI E R) : BranchContI E R :=
  fun K => (F K).map K_r

def abortContI {E : Effect} {R : Type} : BranchContI E R
  | [] => some (fun _ => ITree.abort)
  | _ => none

theorem abortContI_eq_some {E : Effect} {R : Type}
    {K : List (ContITree E R)} {k_out : ContITree E R}
    (h : abortContI K = some k_out) :
    K = [] ∧ k_out = fun _ => ITree.abort := by
  unfold abortContI at h
  split at h <;> try contradiction
  injection h with hEq
  exact ⟨rfl, hEq.symm⟩

def callWithPanicContI {E : Effect} {R : Type}
    (combine : ContITree E R → ContITree E R → ContITree E R)
    (n_unw : Nat) (F_unw : BranchContI E R) : BranchContI E R
  | k_ok :: K_unw =>
    if K_unw.length == n_unw then
      (F_unw K_unw).map (combine k_ok)
    else none
  | [] => none

theorem callWithPanicContI_eq_some {E : Effect} {R : Type}
    {combine : ContITree E R → ContITree E R → ContITree E R}
    {n_unw : Nat} {F_unw : BranchContI E R}
    {K : List (ContITree E R)} {k_out : ContITree E R}
    (h : callWithPanicContI combine n_unw F_unw K = some k_out) :
    ∃ k_ok K_unw k_unw,
      K = k_ok :: K_unw ∧ K_unw.length = n_unw ∧
      F_unw K_unw = some k_unw ∧ k_out = combine k_ok k_unw := by
  unfold callWithPanicContI at h
  cases K with
  | nil => simp at h
  | cons k_ok K_unw =>
    simp only at h
    split at h <;> try contradiction
    rename_i hlen
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨k_unw, hF, rfl⟩ := h
    exact ⟨k_ok, K_unw, k_unw, rfl, eq_of_beq hlen, hF, rfl⟩

theorem singleContI_eq_some {E : Effect} {R : Type} {K₁ : ContITreeT E R}
    {K : List (ContITree E R)} {k_out : ContITree E R} (h : singleContI K₁ K = some k_out) :
    ∃ k, K = [k] ∧ k_out = K₁ k := by
  unfold singleContI at h
  split at h <;> try contradiction
  rename_i k
  injection h with hEq
  exact ⟨k, rfl, hEq.symm⟩

/-! ## ITree-Tracking Statement Step Helpers -/

def stepAssignITree? {E : Effect} {R : Type} (Ω : State) (p : Place) (rv : Rval) :
    Option (State × ContITreeT E R) :=
  withNat Ω.nextLoan fun ℓ_next =>
  withNat Ω.nextSym fun σ_next =>
  match evalRval? Ω ℓ_next σ_next rv with
  | some (v, Ω') =>
    match resolvePlace? Ω' .mut p with
    | some h =>
      match Ω'.lookup h, Ω'.update h v with
      | some v_p, some Ω'' =>
        withNat Ω''.nextUnnamed fun u =>
        if v_p.canOverwriteInAssign && (Ω'' (.unnamed u)).isNone &&
           decide (v_p.sizeof = p.ty.sizeof) && decide (v.sizeof = p.ty.sizeof) &&
           Ω.envTypesPreserved Ω' && decide (EqUpToRegions (stateValTy Ω' v) p.ty) &&
           checkAssignTyP Ω' v_p h p.ty && checkAssignTyBor h v v_p then
          some (Ω''.set (.unnamed u) v_p, fun k => applyAssignITree Ω p rv v v_p u k)
        else none
      | _, _ => none
    | none => none
  | none => none

theorem symEvalStmtITree_assign_of_stepAssignITree? {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {R : Type} {Ω Ω_out : State} {p : Place} {rv : Rval} {K : ContITreeT E R}
    (hstep : stepAssignITree? Ω p rv = some (Ω_out, K)) (k : ContITree E R) :
    SymEvalStmtITree prog fnEnv Ω (.assign p rv) [(.unit, Ω_out)] [k] (K k) := by
  simp only [stepAssignITree?, withNat_eq] at hstep
  split at hstep <;> try contradiction
  rename_i v Ω' hrv
  split at hstep <;> try contradiction
  rename_i h_hole hres
  split at hstep <;> try contradiction
  rename_i v_p Ω'' hlook hupd
  split at hstep <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hover, hfresh⟩, hsz_p⟩, hsz_v⟩, htys⟩, hty_v⟩, hty_p⟩, hty_bor⟩
  injection hstep with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
  exact .assign (evalRval_of_evalRval? hrv) (resolvePlace_of_resolvePlace? hres) hlook hover hupd
    (Option.isNone_iff_eq_none.mp hfresh) hsz_p hsz_v htys hty_v
    (fun hprem => eraseTyData_eq_of_stripRefs_eq (stripRefs_eq_of_checkAssignTyP hty_p hprem))
    (eqUpToRegions_of_checkAssignTyBor hty_bor)

private theorem nestedInnerRegionsOf_eq_nestedInnerRegions (fd : FunDecl) :
    nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = fd.nestedInnerRegions := by
  simp only [nestedInnerRegionsOf, FunDecl.nestedInnerRegions, isNestedInnerRegion,
    outerRegionsOfInner, List.map_map, List.flatMap_map]
  rfl

private theorem flatCallExpectedChildTys_eq {fd : FunDecl}
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    {absIds : List AbsId} (hlen : absIds.length = fd.regions.length)
    {f : AbsId × RegionVar → RegionAbs} (hf : ∀ p, (f p).childOutTys = []) :
    ((absIds.zip fd.regions).map f).map RegionAbs.childOutTys = fd.callExpectedChildTys := by
  have aux : ∀ (regs : List RegionVar) (ids : List AbsId), ids.length = regs.length →
      ((ids.zip regs).map f).map RegionAbs.childOutTys = regs.flatMap (fun _ => [[]]) := by
    intro regs ids h
    induction regs generalizing ids with
    | nil => simp
    | cons ρ rs ih =>
      cases ids with
      | nil => simp at h
      | cons id ids' =>
        simp only [List.zip_cons_cons, List.map_cons, List.flatMap_cons, List.singleton_append,
          List.cons.injEq, hf, true_and]
        exact ih _ (by simpa using h)
  refine (aux fd.regions absIds hlen).trans ?_
  have hnil : fd.nestedInnerRegions = [] :=
    (nestedInnerRegionsOf_eq_nestedInnerRegions fd).symm.trans hnested
  simp only [FunDecl.callExpectedChildTys, FunDecl.outerChildDataTysAt, hnested, hnil,
    List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil]

private theorem lookupRegionAbsId?_isSome_of_mem {ids : List AbsId} {rs : List RegionVar}
    (hlen : ids.length = rs.length) {r : RegionVar} (hr : r ∈ rs) :
    ∃ id, lookupRegionAbsId? (ids.zip rs) r = some id := by
  induction rs generalizing ids with
  | nil => cases hr
  | cons hd tl ih =>
    cases ids with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, lookupRegionAbsId?, List.findSome?_cons]
      by_cases heq : hd = r
      · subst heq; exact ⟨a, by simp⟩
      · have hmem : r ∈ tl := (List.mem_cons.mp hr).resolve_left (fun h => heq h.symm)
        obtain ⟨id, hid⟩ := ih hlen hmem
        exact ⟨id, by simpa [lookupRegionAbsId?, heq] using hid⟩

private theorem filterMap_edge_flatMap_eq {ids : List AbsId} {rs : List RegionVar}
    (hlen : ids.length = rs.length) (P : RegionVar → Bool) (f : RegionVar → List DataTy) :
    ((rs.filter P).filterMap fun r =>
      (lookupRegionAbsId? (ids.zip rs) r).map fun id => (id, f r)).flatMap Prod.snd =
    (rs.filter P).flatMap f := by
  have aux : ∀ l : List RegionVar, (∀ r ∈ l, r ∈ rs) →
      (l.filterMap fun r => (lookupRegionAbsId? (ids.zip rs) r).map fun id => (id, f r)).flatMap Prod.snd =
      l.flatMap f := by
    intro l hl
    induction l with
    | nil => rfl
    | cons r l' ih =>
      obtain ⟨id, hid⟩ := lookupRegionAbsId?_isSome_of_mem hlen (hl r List.mem_cons_self)
      simp only [List.filterMap_cons, hid, Option.map_some, List.flatMap_cons,
        ih (fun r' hr' => hl r' (List.mem_cons_of_mem _ hr'))]
  exact aux (rs.filter P) (fun r hr => (List.mem_filter.mp hr).1)

private theorem nestedCallExpectedChildTys_eq {fd : FunDecl}
    {absIds pipeIds : List AbsId}
    (hlenPipe : pipeIds.length = (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).length)
    {outerOf : RegionVar → List RegionVar}
    (houter : outerOf = outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
    {pipeVals mainVals : RegionVar → List Val}
    {pipeProjs mainProjs : RegionVar → List AbsProj}
    {noPureShr : Bool} :
    (buildNestedAbsList fd.regions
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy)
      absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      fd.remSlotTysFor fd.outerEdgeDataTysAt noPureShr).map
        RegionAbs.childOutTys = fd.callExpectedChildTys := by
  subst houter
  have hni := nestedInnerRegionsOf_eq_nestedInnerRegions fd
  simp only [buildNestedAbsList, FunDecl.callExpectedChildTys, hni, List.map_flatMap,
    List.contains_iff_mem]
  rw [hni] at hlenPipe
  congr 1; funext ρ
  by_cases hρ : ρ ∈ fd.nestedInnerRegions
  · simp [hρ, RegionAbs.childOutTys]
  · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil,
      List.cons.injEq, and_true, RegionAbs.childOutTys, FunDecl.outerChildDataTysAt,
      FunDecl.outerEdgeDataTysAt, hni]
    exact filterMap_edge_flatMap_eq hlenPipe _ (fun ρ_in => Ty.nestedMutInnerDataTysForOuter ρ ρ_in fd.retTy)

private theorem outerRegionsOfInnerDagTys_eq_funDecl (fd : FunDecl) :
    outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy = fd.outerRegionsOfInnerDag := by
  funext ρ
  simp [outerRegionsOfInnerDagTys, FunDecl.outerRegionsOfInnerDag, outerRegionsOfInnerDag,
    List.flatMap_map]

private theorem lookupDagAbsId?_isSome_of_mem {ids : List AbsId} {rs : List RegionVar}
    (hlen : ids.length = rs.length) {r : RegionVar} (hr : r ∈ rs) :
    ∃ id, lookupDagAbsId? (ids.zip rs) r = some id := by
  induction rs generalizing ids with
  | nil => cases hr
  | cons hd tl ih =>
    cases ids with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, lookupDagAbsId?, List.findSome?_cons]
      by_cases heq : hd = r
      · subst heq; exact ⟨a, by simp⟩
      · have hmem : r ∈ tl := (List.mem_cons.mp hr).resolve_left (fun h => heq h.symm)
        obtain ⟨id, hid⟩ := ih hlen hmem
        exact ⟨id, by simpa [lookupDagAbsId?, heq] using hid⟩

private theorem filterMap_dagEdge_flatMap_eq {ids : List AbsId} {rs : List RegionVar}
    (hlen : ids.length = rs.length) (P : RegionVar → Bool) (f : RegionVar → List DataTy) :
    ((rs.filter P).filterMap fun r =>
      (lookupDagAbsId? (ids.zip rs) r).map fun id => (id, f r)).flatMap Prod.snd =
    (rs.filter P).flatMap f := by
  have aux : ∀ l : List RegionVar, (∀ r ∈ l, r ∈ rs) →
      (l.filterMap fun r => (lookupDagAbsId? (ids.zip rs) r).map fun id => (id, f r)).flatMap Prod.snd =
      l.flatMap f := by
    intro l hl
    induction l with
    | nil => rfl
    | cons r l' ih =>
      obtain ⟨id, hid⟩ := lookupDagAbsId?_isSome_of_mem hlen (hl r List.mem_cons_self)
      simp only [List.filterMap_cons, hid, Option.map_some, List.flatMap_cons,
        ih (fun r' hr' => hl r' (List.mem_cons_of_mem _ hr'))]
  exact aux (rs.filter P) (fun r hr => (List.mem_filter.mp hr).1)

private theorem dagCallExpectedChildTys_eq {fd : FunDecl}
    {absIds pipeIds : List AbsId}
    (hlenAbs : absIds.length = fd.regions.length)
    (hlenPipe : pipeIds.length = (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy).length)
    {outerOf : RegionVar → List RegionVar}
    (houter : outerOf = outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy)
    {pipeVals mainVals : RegionVar → List Val}
    {pipeProjs mainProjs : RegionVar → List AbsProj}
    {noPureShr : Bool} :
    (buildDagAbsList fd.regions
      (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy)
      absIds pipeIds outerOf fd.outlives
      pipeVals pipeProjs mainVals mainProjs
      fd.remSlotTysFor fd.dagOuterEdgeDataTysAt fd.dagOutlivesEdgeDataTysAt noPureShr).map
        RegionAbs.childOutTys = fd.callExpectedChildTysDag := by
  have hni : nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy =
      fd.nestedInnerRegionsDag := rfl
  have houter' : outerOf = fd.outerRegionsOfInnerDag :=
    houter.trans (outerRegionsOfInnerDagTys_eq_funDecl fd)
  subst houter'
  rw [hni] at hlenPipe
  change (buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
      fd.outerRegionsOfInnerDag fd.outlives pipeVals pipeProjs mainVals mainProjs
      fd.remSlotTysFor fd.dagOuterEdgeDataTysAt fd.dagOutlivesEdgeDataTysAt noPureShr).map
      RegionAbs.childOutTys = fd.callExpectedChildTysDag
  simp only [buildDagAbsList, FunDecl.callExpectedChildTysDag, List.map_flatMap,
    List.contains_iff_mem]
  congr 1; funext ρ
  have hEdge :
      ((fd.nestedInnerRegionsDag.filter (fun r_in => (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap
        (fun r_in => (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r_in).map
          (fun id_pipe => (id_pipe, fd.dagOuterEdgeDataTysAt ρ r_in))) ++
       (fd.regions.filter (fun r_long =>
         (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains ρ)).filterMap
        (fun r_long => (lookupDagAbsId? (absIds.zip fd.regions) r_long).map
          (fun id_long => (id_long, fd.dagOutlivesEdgeDataTysAt ρ r_long)))).flatMap Prod.snd =
      fd.outerChildDataTysDagAt ρ := by
    rw [List.flatMap_append]
    rw [filterMap_dagEdge_flatMap_eq hlenPipe _ (fun r_in => fd.dagOuterEdgeDataTysAt ρ r_in)]
    rw [filterMap_dagEdge_flatMap_eq hlenAbs _ (fun r_long => fd.dagOutlivesEdgeDataTysAt ρ r_long)]
    simp [FunDecl.outerChildDataTysDagAt, FunDecl.dagOuterEdgeDataTysAt,
      FunDecl.dagOutlivesEdgeDataTysAt, hni, ← outerRegionsOfInnerDagTys_eq_funDecl fd]
  by_cases hρ : ρ ∈ fd.nestedInnerRegionsDag
  · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true,
      true_and, RegionAbs.childOutTys, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hEdge
  · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true,
      RegionAbs.childOutTys]
    exact hEdge

private theorem filterMap_dagEdge_map_eq {ids : List AbsId} {rs : List RegionVar}
    (hlen : ids.length = rs.length) (P : RegionVar → Bool) (f : RegionVar → List DataTy) :
    ((rs.filter P).filterMap fun r =>
      (lookupDagAbsId? (ids.zip rs) r).map fun id => (id, f r)).map Prod.snd =
    (rs.filter P).map f := by
  have aux : ∀ l : List RegionVar, (∀ r ∈ l, r ∈ rs) →
      (l.filterMap fun r => (lookupDagAbsId? (ids.zip rs) r).map fun id => (id, f r)).map Prod.snd =
      l.map f := by
    intro l hl
    induction l with
    | nil => rfl
    | cons r l' ih =>
      obtain ⟨id, hid⟩ := lookupDagAbsId?_isSome_of_mem hlen (hl r List.mem_cons_self)
      simp only [List.filterMap_cons, hid, Option.map_some, List.map_cons,
        ih (fun r' hr' => hl r' (List.mem_cons_of_mem _ hr'))]
  exact aux (rs.filter P) (fun r hr => (List.mem_filter.mp hr).1)

private theorem dagCallExpectedEdgeTys_eq {fd : FunDecl}
    {absIds pipeIds : List AbsId}
    (hlenAbs : absIds.length = fd.regions.length)
    (hlenPipe : pipeIds.length = (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy).length)
    {outerOf : RegionVar → List RegionVar}
    (houter : outerOf = outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy)
    {pipeVals mainVals : RegionVar → List Val}
    {pipeProjs mainProjs : RegionVar → List AbsProj}
    {noPureShr : Bool} :
    (buildDagAbsList fd.regions
      (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy)
      absIds pipeIds outerOf fd.outlives
      pipeVals pipeProjs mainVals mainProjs
      fd.remSlotTysFor fd.dagOuterEdgeDataTysAt fd.dagOutlivesEdgeDataTysAt noPureShr).map
        (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDag := by
  have hni : nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy =
      fd.nestedInnerRegionsDag := rfl
  have houter' : outerOf = fd.outerRegionsOfInnerDag :=
    houter.trans (outerRegionsOfInnerDagTys_eq_funDecl fd)
  subst houter'
  rw [hni] at hlenPipe
  change (buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
      fd.outerRegionsOfInnerDag fd.outlives pipeVals pipeProjs mainVals mainProjs
      fd.remSlotTysFor fd.dagOuterEdgeDataTysAt fd.dagOutlivesEdgeDataTysAt noPureShr).map
      (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDag
  simp only [buildDagAbsList, FunDecl.callExpectedEdgeTysDag, List.map_flatMap,
    List.contains_iff_mem, hni, outerRegionsOfInnerDagTys_eq_funDecl fd]
  congr 1; funext ρ
  have hEdge :
      (((fd.nestedInnerRegionsDag.filter (fun r_in => (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap
        (fun r_in => (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r_in).map
          (fun id_pipe => (id_pipe, fd.dagOuterEdgeDataTysAt ρ r_in))) ++
       (fd.regions.filter (fun r_long =>
         (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains ρ)).filterMap
        (fun r_long => (lookupDagAbsId? (absIds.zip fd.regions) r_long).map
          (fun id_long => (id_long, fd.dagOutlivesEdgeDataTysAt ρ r_long)))).map Prod.snd) =
      (fd.nestedInnerRegionsDag.filter (fun r_in => (fd.outerRegionsOfInnerDag r_in).contains ρ)).map
        (fun r_in => fd.dagOuterEdgeDataTysAt ρ r_in) ++
      (fd.regions.filter (fun r_long =>
        (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long).contains ρ)).map
        (fun r_long => fd.remEdgeSlotTysFor ρ r_long) := by
    rw [List.map_append]
    rw [filterMap_dagEdge_map_eq hlenPipe _ (fun r_in => fd.dagOuterEdgeDataTysAt ρ r_in)]
    rw [filterMap_dagEdge_map_eq hlenAbs _ (fun r_long => fd.dagOutlivesEdgeDataTysAt ρ r_long)]
    simp [FunDecl.dagOutlivesEdgeDataTysAt]
  by_cases hρ : ρ ∈ fd.nestedInnerRegionsDag
  · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true, true_and]
    exact hEdge
  · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact hEdge

def projStateIfNeeded (paramTys : List Ty) (Ω : State) : State :=
  if paramTys.any Ty.hasUnfoldableRef then Ω else State.empty

def withStateIf (b : Bool) (Ω : State) {α : Type} (k : State → α) : α :=
  match b with
  | true => k Ω
  | false => k State.empty

private theorem withStateIf_eq (paramTys : List Ty) (Ω : State) {α : Type} (k : State → α) :
    withStateIf (paramTys.any Ty.hasUnfoldableRef) Ω k = k (projStateIfNeeded paramTys Ω) := by
  cases h : paramTys.any Ty.hasUnfoldableRef <;> simp [withStateIf, projStateIfNeeded, h]

structure CallOkInfo where
  isDag   : Bool
  fd      : FunDecl
  argVals : List Val
  Ω_n     : State
  As_ok   : List RegionAbs
  v_out   : Val
  h_hole  : Hole
  v_p     : Val
  u       : Unnamed
  Ω'      : State

def stepCallOkInfo? (prog : Prog) (Ω₀ : State)
    (dest : Place) (fnName : FunName) (args : List Operand) :
    Option CallOkInfo :=
  match prog.findFun? fnName with
  | some fd =>
    match evalArgs? Ω₀ args with
    | some (argVals, Ω_n) =>
      let paramTys := fd.params.map Prod.snd
      let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
      let nestedInnerDag := nestedInnerRegionsDagOf fd.regions paramTys fd.retTy
      withNat Ω_n.nextAbsId fun baseAbsId =>
      withNat Ω_n.nextSym fun σ₀ =>
      withNat (argVals.foldr (fun v acc => max v.nextLoanBound acc) Ω_n.nextLoan) fun ℓ₀ =>
      let absIds := List.range' baseAbsId fd.regions.length
      withStateIf (paramTys.any Ty.hasUnfoldableRef) Ω_n fun Ω_proj =>
      if nestedInner.isEmpty && nestedInnerDag.isEmpty && fd.outlives.isEmpty then
        withNat (baseAbsId + fd.regions.length) fun staticCallId =>
        match projOutputVal? Ω_n σ₀ ℓ₀ fd.retTy with
        | some v_out =>
          let A_in := projInputsMap Ω_proj argVals paramTys
          let A_out := projOutputAbs σ₀ ℓ₀ fd.retTy
          let As₀ : List RegionAbs := (absIds.zip fd.regions).map (fun (id, ρ) =>
            { absId := id
              regions := [ρ]
              vals := (A_in ρ).1 ++ (A_out ρ).1
              projs := (A_in ρ).2 ++ (A_out ρ).2
              noPureShr := !fd.isPureShrCallee })
          let As : List RegionAbs := As₀ ++ mkStaticOutAbs staticCallId (A_out staticRegion).1
          let Ω_abs := Ω_n.pushAbsList As
          if !hasSelfNestedMutTys paramTys fd.retTy &&
             absIds.all (fun id => !Ω_n.hasAbsId id) &&
             !Ω_n.hasAbsId staticCallId &&
             !absIds.contains staticCallId &&
             !fd.regions.contains staticRegion &&
             paramTys.all Ty.staticShapeOk &&
             fd.retTy.staticShapeOk &&
             wellTypedArgs? Ω_n fd.regions argVals paramTys &&
             fd.regions.all (fun ρ => (projInputs? Ω_proj ρ argVals paramTys).isSome) &&
             argVals.all (fun v => v.allBorrowShrResHaveLoan Ω_n) &&
             argVals.all (fun v => v_out.disjointLoans v) &&
             Ω₀.envTypesPreserved Ω_n &&
             fd.retTy.nonStaticRegions.all (fun ρ => fd.regions.contains ρ) &&
             InstSig.projPartitionOk Ω_n (fd.regions.flatMap (fun ρ => (A_in ρ).2)) &&
             opaqueSharedRetOk argVals paramTys fd.retTy then
            match resolvePlace? Ω_abs .mut dest with
            | some h =>
              match Ω_abs.lookup h, Ω_abs.update h v_out with
              | some v_p, some Ω' =>
                withNat Ω'.nextUnnamed fun u =>
                if v_p.canOverwriteInAssign && (Ω' (.unnamed u)).isNone &&
                   decide (v_p.sizeof = dest.ty.sizeof) && decide (v_out.sizeof = dest.ty.sizeof) &&
                   decide (EqUpToRegions (stateValTy Ω_abs v_out) dest.ty) &&
                   checkAssignTyP Ω_abs v_p h dest.ty && checkAssignTyBor h v_out v_p then
                  some ⟨Bool.false, fd, argVals, Ω_n, As, v_out, h, v_p, u, Ω'⟩
                else none
              | _, _ => none
            | none => none
          else none
        | none => none
      else if !nestedInner.isEmpty && fd.outlives.isEmpty &&
              wellShapedNested2Sig fd.regions paramTys fd.retTy &&
              nestedInnerDag == nestedInner then
        let pipeIds := List.range' (baseAbsId + fd.regions.length) nestedInner.length
        withNat (baseAbsId + fd.regions.length + nestedInner.length) fun staticCallId =>
        match projOutputNestedVal? Ω_n σ₀ ℓ₀ fd.retTy with
        | some v_out =>
          let A_in := projInputsNestedMain Ω_proj argVals paramTys
          let P_in := projInputsNestedPipe Ω_proj argVals paramTys
          let A_out := projOutputNestedAbs σ₀ ℓ₀ fd.retTy
          let P_out := projOutputNestedPipe ℓ₀ fd.retTy
          let As₀ : List RegionAbs := buildNestedAbsList fd.regions nestedInner absIds pipeIds
            (outerRegionsOfInnerTys paramTys fd.retTy)
            (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
            (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
            fd.remSlotTysFor fd.outerEdgeDataTysAt (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
          let As : List RegionAbs := As₀ ++ mkStaticOutAbs staticCallId (A_out staticRegion).1
          let Ω_abs := Ω_n.pushAbsList As
          if !hasSelfNestedMutTys paramTys fd.retTy &&
             decide fd.regions.Nodup &&
             decide ((absIds ++ pipeIds).Nodup) &&
             (absIds ++ pipeIds).all (fun id => !Ω_n.hasAbsId id) &&
             !Ω_n.hasAbsId staticCallId &&
             !(absIds ++ pipeIds).contains staticCallId &&
             !fd.regions.contains staticRegion &&
             paramTys.all Ty.staticShapeOk &&
             fd.retTy.staticShapeOk &&
             wellTypedArgsNested? Ω_n fd.regions argVals paramTys &&
             fd.regions.all (fun ρ => (projInputsNested? Ω_proj ρ argVals paramTys).isSome) &&
             argVals.all (fun v => v.allBorrowShrResHaveLoan Ω_n) &&
             argVals.all (fun v => v_out.disjointLoans v) &&
             Ω₀.envTypesPreserved Ω_n &&
             fd.retTy.nonStaticRegions.all (fun ρ => fd.regions.contains ρ) &&
             InstSig.projPartitionOk Ω_n (fd.regions.flatMap (fun ρ => (A_in ρ).2)) &&
             opaqueSharedRetOk argVals paramTys fd.retTy &&
             wellShapedNested2Sig fd.regions paramTys fd.retTy &&
             nestedArgMutOrderOk fd.regions argVals paramTys then
            match resolvePlace? Ω_abs .mut dest with
            | some h =>
              match Ω_abs.lookup h, Ω_abs.update h v_out with
              | some v_p, some Ω' =>
                withNat Ω'.nextUnnamed fun u =>
                if v_p.canOverwriteInAssign && (Ω' (.unnamed u)).isNone &&
                   decide (v_p.sizeof = dest.ty.sizeof) && decide (v_out.sizeof = dest.ty.sizeof) &&
                   decide (EqUpToRegions (stateValTy Ω_abs v_out) dest.ty) &&
                   checkAssignTyP Ω_abs v_p h dest.ty && checkAssignTyBor h v_out v_p then
                  some ⟨Bool.false, fd, argVals, Ω_n, As, v_out, h, v_p, u, Ω'⟩
                else none
              | _, _ => none
            | none => none
          else none
        | none => none
      else
        let pipeIds := List.range' (baseAbsId + fd.regions.length) nestedInnerDag.length
        withNat (baseAbsId + fd.regions.length + nestedInnerDag.length) fun staticCallId =>
        match projOutputDagVal? Ω_n σ₀ ℓ₀ fd.retTy with
        | some v_out =>
          let A_in := projInputsDagMain Ω_proj argVals paramTys
          let P_in := projInputsDagPipe Ω_proj argVals paramTys
          let A_out := projOutputDagAbs σ₀ ℓ₀ fd.retTy
          let P_out := projOutputDagPipe ℓ₀ fd.retTy
          let As₀ : List RegionAbs := buildDagAbsList fd.regions nestedInnerDag absIds pipeIds
            (outerRegionsOfInnerDagTys paramTys fd.retTy) fd.outlives
            (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
            (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
            fd.remSlotTysFor fd.dagOuterEdgeDataTysAt fd.dagOutlivesEdgeDataTysAt (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
          let As : List RegionAbs := As₀ ++ mkStaticOutAbs staticCallId (A_out staticRegion).1
          let Ω_abs := Ω_n.pushAbsList As
          if !(nestedInnerDag.isEmpty && fd.outlives.isEmpty) &&
             !hasSelfNestedMutTys paramTys fd.retTy &&
             decide fd.regions.Nodup &&
             decide ((absIds ++ pipeIds).Nodup) &&
             (absIds ++ pipeIds).all (fun id => !Ω_n.hasAbsId id) &&
             !Ω_n.hasAbsId staticCallId &&
             !(absIds ++ pipeIds).contains staticCallId &&
             !fd.regions.contains staticRegion &&
             paramTys.all Ty.staticShapeOk &&
             fd.retTy.staticShapeOk &&
             wellTypedArgsDag? Ω_n fd.regions argVals paramTys &&
             fd.regions.all (fun ρ => (projInputsDag? Ω_proj ρ argVals paramTys).isSome) &&
             argVals.all (fun v => v.allBorrowShrResHaveLoan Ω_n) &&
             argVals.all (fun v => v_out.disjointLoans v) &&
             Ω₀.envTypesPreserved Ω_n &&
             fd.retTy.nonStaticRegions.all (fun ρ => fd.regions.contains ρ) &&
             InstSig.projPartitionOk Ω_n (fd.regions.flatMap (fun ρ => (A_in ρ).2)) &&
             opaqueSharedRetOk argVals paramTys fd.retTy &&
             wellShapedDagSig fd.regions paramTys fd.retTy fd.outlives &&
             nestedArgMutOrderOkDag fd.regions argVals paramTys then
            match resolvePlace? Ω_abs .mut dest with
            | some h =>
              match Ω_abs.lookup h, Ω_abs.update h v_out with
              | some v_p, some Ω' =>
                withNat Ω'.nextUnnamed fun u =>
                if v_p.canOverwriteInAssign && (Ω' (.unnamed u)).isNone &&
                   decide (v_p.sizeof = dest.ty.sizeof) && decide (v_out.sizeof = dest.ty.sizeof) &&
                   decide (EqUpToRegions (stateValTy Ω_abs v_out) dest.ty) &&
                   checkAssignTyP Ω_abs v_p h dest.ty && checkAssignTyBor h v_out v_p then
                  some ⟨Bool.true, fd, argVals, Ω_n, As, v_out, h, v_p, u, Ω'⟩
                else none
              | _, _ => none
            | none => none
          else none
        | none => none
    | none => none
  | none => none

def stepCallITree? {E : Effect} {R : Type} (prog : Prog) (fnEnv : FnEnv E) (Ω₀ : State)
    (dest : Place) (fnName : FunName) (args : List Operand) :
    Option (State × ContITreeT E R) :=
  (stepCallOkInfo? prog Ω₀ dest fnName args).map fun i =>
    (i.Ω'.set (.unnamed i.u) i.v_p,
      fun k =>
        if i.isDag then
          applyCallSymbolicDagITree fnEnv Ω₀ dest fnName args i.fd i.As_ok i.v_out i.v_p i.u k
        else
          applyCallSymbolicITree fnEnv Ω₀ dest fnName args i.fd i.As_ok i.v_out i.v_p i.u k)

private theorem val_lt_nextLoanBound_of_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.true) : (ℓ : Nat) < v.nextLoanBound := by
  induction v with
  | loanMut ℓ' _ | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [Val.containsLoan, beq_iff_eq] at h; subst h; simp [Val.nextLoanBound]
  | borrowMut ℓ' v ih | loanShr ℓ' v ih =>
    simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hv
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih hv) (Nat.le_max_right _ _)
  | left _ _ ih | right _ _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · exact Nat.lt_of_lt_of_le (ih₀ h₀) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih₁ h₁) (Nat.le_max_right _ _)
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsLoan] at h

private theorem le_foldr_nextLoanBound {vs : List Val} {init : Nat} {v : Val} (hv : v ∈ vs) :
    v.nextLoanBound ≤ vs.foldr (fun v acc => max v.nextLoanBound acc) init := by
  induction vs with
  | nil => cases hv
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hv with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private def CallOkInfo.Cert (prog : Prog) (Ω₀ : State) (dest : Place)
    (fnName : FunName) (args : List Operand) (i : CallOkInfo) : Prop :=
  let Ω_abs := i.Ω_n.pushAbsList i.As_ok
  prog.findFun? fnName = some i.fd ∧
  EvalArgs .llbcSharp Ω₀ args i.argVals i.Ω_n ∧
  ResolvePlace Ω_abs .mut dest i.h_hole ∧
  Ω_abs.lookup i.h_hole = some i.v_p ∧
  i.v_p.canOverwriteInAssign = Bool.true ∧
  Ω_abs.update i.h_hole i.v_out = some i.Ω' ∧
  i.Ω' (.unnamed i.u) = none ∧
  i.v_p.sizeof = dest.ty.sizeof ∧
  i.v_out.sizeof = dest.ty.sizeof ∧
  Ω₀.envTypesPreserved i.Ω_n = Bool.true ∧
  (∀ ρ ∈ i.fd.retTy.nonStaticRegions, ρ ∈ i.fd.regions) ∧
  EqUpToRegions (stateValTy Ω_abs i.v_out) dest.ty ∧
  ((i.v_p.isBot = Bool.false ∨ ∀ id, i.h_hole ≠ .id id) →
    eraseTyData (stateValTy Ω_abs i.v_p) = eraseTyData dest.ty) ∧
  (i.h_hole.insideBorrowedValue = Bool.true → EqUpToRegions i.v_out.ty i.v_p.ty) ∧
  if i.isDag then
    InstSigDag i.Ω_n i.fd.regions (i.fd.params.map Prod.snd) i.argVals i.fd.retTy i.fd.outlives i.As_ok i.v_out ∧
    (i.As_ok.filter (!·.isStatic)).map RegionAbs.childOutTys = i.fd.callExpectedChildTysDag ∧
    (i.As_ok.filter (!·.isStatic)).map (fun A => A.edgeOutTys.map Prod.snd) = i.fd.callExpectedEdgeTysDag ∧
    (∀ A ∈ i.As_ok, A.noPureShr =
      (if A.isStatic then Bool.false else (i.fd.hasNonStaticMutSignature || !i.fd.isPureShrCallee)))
  else
    InstSig i.Ω_n i.fd.regions (i.fd.params.map Prod.snd) i.argVals i.fd.retTy i.As_ok i.v_out ∧
    (i.As_ok.filter (!·.isStatic)).map RegionAbs.childOutTys = i.fd.callExpectedChildTys ∧
    (∀ A ∈ i.As_ok, A.noPureShr =
      (if A.isStatic then Bool.false
       else if i.fd.nestedInnerRegions.isEmpty then !i.fd.isPureShrCallee
       else (i.fd.hasNonStaticMutSignature || !i.fd.isPureShrCallee))) ∧
    i.fd.outlives = []

private theorem stepCallOkInfo?_spec {prog : Prog} {Ω₀ : State}
    {dest : Place} {fnName : FunName} {args : List Operand} {info : CallOkInfo}
    (hstep : stepCallOkInfo? prog Ω₀ dest fnName args = some info) :
    info.Cert prog Ω₀ dest fnName args := by
  simp only [stepCallOkInfo?, withNat_eq, withStateIf_eq] at hstep
  split at hstep <;> try contradiction
  rename_i fd hfd
  split at hstep <;> try contradiction
  rename_i argVals Ω_n hargs
  split at hstep
  · rename_i hEmpty
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hEmpty
    split at hstep <;> try contradiction
    rename_i v_out hout
    split at hstep <;> try contradiction
    rename_i hcond₁
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.contains_eq_mem] at hcond₁
    rcases hcond₁ with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hself, hfAbs⟩, hfSt⟩, hdisjSt⟩, hnoStReg⟩, hpShape⟩, hrShape⟩, htyped⟩, hinSome⟩, hshrOk⟩, hdisjOut⟩, htys_args⟩, hret_regs⟩, hprojPart⟩, hopaqueRet⟩
    have hdisjSt' : Ω_n.nextAbsId + fd.regions.length ∉ List.range' Ω_n.nextAbsId fd.regions.length :=
      decide_eq_false_iff_not.mp hdisjSt
    have hpShape' : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true :=
      List.all_eq_true.mpr hpShape
    split at hstep <;> try contradiction
    rename_i h_hole hres
    split at hstep <;> try contradiction
    rename_i v_p Ω' hlook hupd
    split at hstep <;> try contradiction
    rename_i hcond₂
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond₂
    rcases hcond₂ with ⟨⟨⟨⟨⟨⟨hover, hfreshAnon⟩, hsz_p⟩, hsz_v⟩, hty_out⟩, hty_p⟩, hty_bor⟩
    injection hstep with hEq; subst hEq
    refine ⟨hfd, evalArgs_of_evalArgs? hargs, resolvePlace_of_resolvePlace? hres, hlook, hover, hupd,
      Option.isNone_iff_eq_none.mp hfreshAnon, hsz_p, hsz_v, htys_args,
      fun ρ hρ => of_decide_eq_true (hret_regs ρ hρ), hty_out,
      fun hprem => eraseTyData_eq_of_stripRefs_eq (stripRefs_eq_of_checkAssignTyP hty_p hprem),
      eqUpToRegions_of_checkAssignTyBor hty_bor, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, hEmpty.2⟩
    · refine .mk List.length_range' List.nodup_range'
        (fun id hid => State.freshAbsId_of_hasAbsId_false (hfAbs id hid))
        (wellTypedArgs_of_wellTypedArgs? htyped) (fun ρ hρ => ?_)
        (projOutput_of_projOutputVal? hout)
        (fun v hv ℓ hbor => Val.lookup_loanShr_of_allBorrowShrResHaveLoan (hshrOk v hv) hbor)
        (fun v hv ℓ hdisj => by
          cases hc : v.containsLoan ℓ with
          | false => rfl
          | true =>
            have hlt := val_lt_nextLoanBound_of_containsLoan hc
            have hle_ℓ₀ := le_foldr_nextLoanBound (init := Ω_n.nextLoan) hv
            have hge := ((projOutputVal?_spec hout).2.2 ℓ hdisj).1
            exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hle_ℓ₀ hge) hlt))
        hprojPart hopaqueRet hEmpty.1.1 hself (!fd.isPureShrCallee)
        (Ω_n.nextAbsId + fd.regions.length) hdisjSt'
        (State.freshAbsId_of_hasAbsId_false hfSt)
        (by simpa [List.contains_eq_mem] using hnoStReg) hpShape' hrShape
      obtain ⟨⟨vals', projs'⟩, hvs'⟩ := Option.isSome_iff_exists.mp (hinSome ρ hρ)
      have hvs_n : projInputs? Ω_n ρ argVals (fd.params.map Prod.snd) = some (vals', projs') := by
        by_cases hu : (fd.params.map Prod.snd).any Ty.hasUnfoldableRef = Bool.true
        · simpa [projStateIfNeeded, hu] using hvs'
        · have huf : (fd.params.map Prod.snd).any Ty.hasUnfoldableRef = Bool.false :=
            Bool.eq_false_iff.mpr hu
          have hproj_eq : projInputs? Ω_n ρ argVals (fd.params.map Prod.snd) =
              projInputs? (projStateIfNeeded (fd.params.map Prod.snd) Ω_n)
                ρ argVals (fd.params.map Prod.snd) := by
            simp only [projStateIfNeeded, huf, Bool.false_eq_true, ↓reduceIte]
            exact projInputs?_eq_of_any_hasUnfoldableRef_false huf
          exact hproj_eq.trans hvs'
      change ProjInputs Ω_n ρ argVals (fd.params.map Prod.snd)
        ((projInputs? _ ρ argVals (fd.params.map Prod.snd)).getD ([], [])).1
        ((projInputs? _ ρ argVals (fd.params.map Prod.snd)).getD ([], [])).2
      rw [hvs']
      exact projInputs_of_projInputs? hvs_n
    · rw [List.filter_append, filter_not_isStatic_mkStaticOutAbs, List.append_nil,
        List.filter_eq_self.mpr]
      · exact flatCallExpectedChildTys_eq hEmpty.1.1 List.length_range' (fun _ => rfl)
      · intro A hA
        obtain ⟨⟨id, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hA
        have hρ : ρ ∈ fd.regions := (List.of_mem_zip hmem).2
        have hne : ρ ≠ staticRegion := fun heq => by
          subst heq; exact decide_eq_false_iff_not.mp hnoStReg hρ
        simp [RegionAbs.isStatic, hne]
    · intro A hA
      rcases List.mem_append.mp hA with hA₀ | hAs
      · obtain ⟨⟨id, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hA₀
        have hρ : ρ ∈ fd.regions := (List.of_mem_zip hmem).2
        have hne : ρ ≠ staticRegion := fun heq => by
          subst heq; exact decide_eq_false_iff_not.mp hnoStReg hρ
        have he : fd.nestedInnerRegions.isEmpty = Bool.true := by
          rw [← nestedInnerRegionsOf_eq_nestedInnerRegions fd]; exact List.isEmpty_iff.mpr hEmpty.1.1
        simp [RegionAbs.isStatic, hne, he]
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hAs
        simp [RegionAbs.isStatic]
  · split at hstep
    · rename_i hnestedCond
      have hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] := by
        intro hnil
        simp [hnil] at hnestedCond
      have houtlives : fd.outlives = [] := by
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hnestedCond
        exact hnestedCond.1.1.2
      split at hstep <;> try contradiction
      rename_i v_out hout
      split at hstep <;> try contradiction
      rename_i hcond₁
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.contains_eq_mem,
        decide_eq_true_eq] at hcond₁
      rcases hcond₁ with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hself, hnodupReg⟩, hnodupAll⟩, hfAbs⟩, hfSt⟩, hdisjSt⟩, hnoStReg⟩, hpShape⟩, hrShape⟩, htyped⟩, hinSome⟩, hshrOk⟩, hdisjOut⟩, htys_args⟩, hret_regs⟩, hprojPart⟩, hopaqueRet⟩, hws2⟩, hord⟩
      have hdisjSt' : Ω_n.nextAbsId + fd.regions.length +
          (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).length ∉
          List.range' Ω_n.nextAbsId fd.regions.length ++
          List.range' (Ω_n.nextAbsId + fd.regions.length)
            (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).length :=
        of_decide_eq_false hdisjSt
      have hnoStReg' : fd.regions.contains staticRegion = Bool.false := by
        simpa [List.contains_eq_mem] using hnoStReg
      have hpShape' : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true :=
        List.all_eq_true.mpr hpShape
      split at hstep <;> try contradiction
      rename_i h_hole hres
      split at hstep <;> try contradiction
      rename_i v_p Ω' hlook hupd
      split at hstep <;> try contradiction
      rename_i hcond₂
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond₂
      rcases hcond₂ with ⟨⟨⟨⟨⟨⟨hover, hfreshAnon⟩, hsz_p⟩, hsz_v⟩, hty_out⟩, hty_p⟩, hty_bor⟩
      injection hstep with hEq; subst hEq
      refine ⟨hfd, evalArgs_of_evalArgs? hargs, resolvePlace_of_resolvePlace? hres, hlook, hover, hupd,
        Option.isNone_iff_eq_none.mp hfreshAnon, hsz_p, hsz_v, htys_args,
        hret_regs, hty_out,
        fun hprem => eraseTyData_eq_of_stripRefs_eq (stripRefs_eq_of_checkAssignTyP hty_p hprem),
        eqUpToRegions_of_checkAssignTyBor hty_bor, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_, houtlives⟩
      · refine .mkNested
          (A_in_dir := projInputsNestedDir
            (projStateIfNeeded (fd.params.map Prod.snd) Ω_n)
            argVals (fd.params.map Prod.snd))
          (A_in_nest := projInputsNestedNest
            (projStateIfNeeded (fd.params.map Prod.snd) Ω_n)
            argVals (fd.params.map Prod.snd))
          hnested hself hnodupReg List.length_range' List.length_range' hnodupAll
          (fun id hid => State.freshAbsId_of_hasAbsId_false (hfAbs id hid))
          (wellTypedArgsNested_of_wellTypedArgsNested? htyped) (fun ρ hρ => ?_)
          (fun ρ _ => by
            unfold projInputsNestedMain projInputsNestedDir projInputsNestedNest
            cases projInputsNested? _ ρ argVals (fd.params.map Prod.snd) <;> rfl)
          (projOutputNestedVal?_spec hout).1
          (fun v hv ℓ hbor => Val.lookup_loanShr_of_allBorrowShrResHaveLoan (hshrOk v hv) hbor)
          (fun v hv ℓ hdisj => by
            cases hc : v.containsLoan ℓ with
            | false => rfl
            | true =>
              have hlt := val_lt_nextLoanBound_of_containsLoan hc
              have hle_ℓ₀ := le_foldr_nextLoanBound (init := Ω_n.nextLoan) hv
              have hge := ((projOutputNestedVal?_spec hout).2.2 ℓ
                (hdisj.elim Or.inl (fun h => Or.inr (Or.inl h)))).1
              exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hle_ℓ₀ hge) hlt))
          hprojPart hopaqueRet hws2 hord
          fd.remSlotTysFor fd.outerEdgeDataTysAt (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
          _ hdisjSt' (State.freshAbsId_of_hasAbsId_false hfSt) hnoStReg' hpShape' hrShape
        obtain ⟨⟨dir', nest', projs', pipe'⟩, hvs'⟩ := Option.isSome_iff_exists.mp (hinSome ρ hρ)
        have hvs_n : projInputsNested? Ω_n ρ argVals (fd.params.map Prod.snd) =
            some (dir', nest', projs', pipe') := by
          by_cases hu : (fd.params.map Prod.snd).any Ty.hasUnfoldableRef = Bool.true
          · simpa [projStateIfNeeded, hu] using hvs'
          · have huf : (fd.params.map Prod.snd).any Ty.hasUnfoldableRef = Bool.false :=
              Bool.eq_false_iff.mpr hu
            have hproj_eq : projInputsNested? Ω_n ρ argVals (fd.params.map Prod.snd) =
                projInputsNested? (projStateIfNeeded (fd.params.map Prod.snd) Ω_n)
                  ρ argVals (fd.params.map Prod.snd) := by
              simp only [projStateIfNeeded, huf, Bool.false_eq_true, ↓reduceIte]
              exact projInputsNested?_eq_of_any_hasUnfoldableRef_false huf
            exact hproj_eq.trans hvs'
        change ProjInputsNested Ω_n ρ argVals (fd.params.map Prod.snd)
          (projInputsNestedDir _ argVals (fd.params.map Prod.snd) ρ)
          (projInputsNestedNest _ argVals (fd.params.map Prod.snd) ρ)
          (projInputsNestedMain _ argVals (fd.params.map Prod.snd) ρ).2
          (projInputsNestedPipe _ argVals (fd.params.map Prod.snd) ρ)
        simp only [projInputsNestedDir, projInputsNestedNest, projInputsNestedMain, projInputsNestedPipe, hvs']
        exact projInputsNested_of_projInputsNested? hvs_n
      · rw [List.filter_append, filter_not_isStatic_buildNestedAbsList _ _ _ _ _ _ _ _ _ _ _ _ hnoStReg',
          filter_not_isStatic_mkStaticOutAbs, List.append_nil]
        exact nestedCallExpectedChildTys_eq List.length_range' rfl
      · intro A hA
        rcases List.mem_append.mp hA with hA₀ | hAs
        · rw [not_isStatic_of_mem_buildNestedAbsList hnoStReg' hA₀]
          have hne : fd.nestedInnerRegions.isEmpty = Bool.false := by
            rw [← nestedInnerRegionsOf_eq_nestedInnerRegions fd]
            exact Bool.eq_false_iff.mpr (mt List.isEmpty_iff.mp hnested)
          rw [hne]
          exact mem_buildNestedAbsList_noPureShr _ _ _ _ _ _ _ _ _ _ _ (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) A hA₀
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hAs
          simp [RegionAbs.isStatic]
    · rename_i hnotNestedCond
      split at hstep <;> try contradiction
      rename_i v_out hout
      split at hstep <;> try contradiction
      rename_i hcond₁
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.contains_eq_mem,
        decide_eq_true_eq] at hcond₁
      rcases hcond₁ with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdag, hself⟩, hnodupReg⟩, hnodupAll⟩, hfAbs⟩, hfSt⟩, hdisjSt⟩, hnoStReg⟩, hpShape⟩, hrShape⟩, htyped⟩, hinSome⟩, hshrOk⟩, hdisjOut⟩, htys_args⟩, hret_regs⟩, hprojPart⟩, hopaqueRet⟩, hwsDag⟩, hord⟩
      have hdisjSt' : Ω_n.nextAbsId + fd.regions.length +
          (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy).length ∉
          List.range' Ω_n.nextAbsId fd.regions.length ++
          List.range' (Ω_n.nextAbsId + fd.regions.length)
            (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy).length :=
        of_decide_eq_false hdisjSt
      have hnoStReg' : fd.regions.contains staticRegion = Bool.false := by
        simpa [List.contains_eq_mem] using hnoStReg
      have hpShape' : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true :=
        List.all_eq_true.mpr hpShape
      split at hstep <;> try contradiction
      rename_i h_hole hres
      split at hstep <;> try contradiction
      rename_i v_p Ω' hlook hupd
      split at hstep <;> try contradiction
      rename_i hcond₂
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond₂
      rcases hcond₂ with ⟨⟨⟨⟨⟨⟨hover, hfreshAnon⟩, hsz_p⟩, hsz_v⟩, hty_out⟩, hty_p⟩, hty_bor⟩
      injection hstep with hEq; subst hEq
      have hdag' : ¬ (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧
          fd.outlives = []) := by
        rintro ⟨h1, h2⟩
        simp [h1, h2] at hdag
      refine ⟨hfd, evalArgs_of_evalArgs? hargs, resolvePlace_of_resolvePlace? hres, hlook, hover, hupd,
        Option.isNone_iff_eq_none.mp hfreshAnon, hsz_p, hsz_v, htys_args,
        hret_regs, hty_out,
        fun hprem => eraseTyData_eq_of_stripRefs_eq (stripRefs_eq_of_checkAssignTyP hty_p hprem),
        eqUpToRegions_of_checkAssignTyBor hty_bor, ?_⟩
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine .mk
          (A_in_dir := projInputsDagDir
            (projStateIfNeeded (fd.params.map Prod.snd) Ω_n)
            argVals (fd.params.map Prod.snd))
          (A_in_nest := projInputsDagNest
            (projStateIfNeeded (fd.params.map Prod.snd) Ω_n)
            argVals (fd.params.map Prod.snd))
          hdag' hself hnodupReg List.length_range' List.length_range' hnodupAll
          (fun id hid => State.freshAbsId_of_hasAbsId_false (hfAbs id hid))
          (wellTypedArgsDag_of_wellTypedArgsDag? htyped) (fun ρ hρ => ?_)
          (fun ρ _ => by
            unfold projInputsDagMain projInputsDagDir projInputsDagNest
            cases projInputsDag? _ ρ argVals (fd.params.map Prod.snd) <;> rfl)
          (projOutputDagVal?_spec hout).1
          (fun v hv ℓ hbor => Val.lookup_loanShr_of_allBorrowShrResHaveLoan (hshrOk v hv) hbor)
          (fun v hv ℓ hdisj => by
            cases hc : v.containsLoan ℓ with
            | false => rfl
            | true =>
              have hlt := val_lt_nextLoanBound_of_containsLoan hc
              have hle_ℓ₀ := le_foldr_nextLoanBound (init := Ω_n.nextLoan) hv
              have hge := ((projOutputDagVal?_spec hout).2.2 ℓ hdisj).1
              exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hle_ℓ₀ hge) hlt))
          hprojPart hopaqueRet hwsDag hord
          fd.remSlotTysFor fd.dagOuterEdgeDataTysAt fd.dagOutlivesEdgeDataTysAt (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
          _ hdisjSt' (State.freshAbsId_of_hasAbsId_false hfSt) hnoStReg' hpShape' hrShape
        obtain ⟨⟨dir', nest', projs', pipe'⟩, hvs'⟩ := Option.isSome_iff_exists.mp (hinSome ρ hρ)
        have hvs_n : projInputsDag? Ω_n ρ argVals (fd.params.map Prod.snd) =
            some (dir', nest', projs', pipe') := by
          by_cases hu : (fd.params.map Prod.snd).any Ty.hasUnfoldableRef = Bool.true
          · simpa [projStateIfNeeded, hu] using hvs'
          · have huf : (fd.params.map Prod.snd).any Ty.hasUnfoldableRef = Bool.false :=
              Bool.eq_false_iff.mpr hu
            have hproj_eq : projInputsDag? Ω_n ρ argVals (fd.params.map Prod.snd) =
                projInputsDag? (projStateIfNeeded (fd.params.map Prod.snd) Ω_n)
                  ρ argVals (fd.params.map Prod.snd) := by
              simp only [projStateIfNeeded, huf, Bool.false_eq_true, ↓reduceIte]
              exact projInputsDag?_eq_of_any_hasUnfoldableRef_false huf
            exact hproj_eq.trans hvs'
        change ProjInputsDag Ω_n ρ argVals (fd.params.map Prod.snd)
          (projInputsDagDir _ argVals (fd.params.map Prod.snd) ρ)
          (projInputsDagNest _ argVals (fd.params.map Prod.snd) ρ)
          (projInputsDagMain _ argVals (fd.params.map Prod.snd) ρ).2
          (projInputsDagPipe _ argVals (fd.params.map Prod.snd) ρ)
        simp only [projInputsDagDir, projInputsDagNest, projInputsDagMain, projInputsDagPipe, hvs']
        exact projInputsDag_of_projInputsDag? hvs_n
      · rw [List.filter_append, filter_not_isStatic_buildDagAbsList _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnoStReg',
          filter_not_isStatic_mkStaticOutAbs, List.append_nil]
        exact dagCallExpectedChildTys_eq List.length_range' List.length_range' rfl
      · rw [List.filter_append, filter_not_isStatic_buildDagAbsList _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnoStReg',
          filter_not_isStatic_mkStaticOutAbs, List.append_nil]
        exact dagCallExpectedEdgeTys_eq List.length_range' List.length_range' rfl
      · intro A hA
        rcases List.mem_append.mp hA with hA₀ | hAs
        · rw [not_isStatic_of_mem_buildDagAbsList hnoStReg' hA₀]
          exact mem_buildDagAbsList_noPureShr _ _ _ _ _ _ _ _ _ _ _ _ _
            (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) A hA₀
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hAs
          simp [RegionAbs.isStatic]

theorem symEvalStmtITree_call_of_stepCallITree? {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {R : Type} {Ω₀ Ω_out : State} {dest : Place} {fnName : FunName} {args : List Operand}
    {onUnwind : Stmt} {K : ContITreeT E R}
    (hstep : stepCallITree? prog fnEnv Ω₀ dest fnName args = some (Ω_out, K))
    (k : ContITree E R) :
    SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args onUnwind) [(.unit, Ω_out)] [k] (K k) := by
  simp only [stepCallITree?, Option.map_eq_some_iff, Prod.mk.injEq] at hstep
  obtain ⟨i, hi, rfl, rfl⟩ := hstep
  obtain ⟨hfd, hargs, hres, hlook, hover, hupd, hfresh, hsz_p, hsz_v, htys, hret_regs,
    hty_out, hty_p, hty_bor, hrest⟩ := stepCallOkInfo?_spec hi
  cases hd : i.isDag
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
    rcases hrest with ⟨hinst, hchild, hnp, houtl⟩
    exact .callSymbolic hfd hargs hinst rfl hres hlook hover hupd hfresh hsz_p hsz_v htys
      hret_regs hty_out hty_p hty_bor hchild hnp houtl
  · simp only [hd, ↓reduceIte] at hrest ⊢
    rcases hrest with ⟨hinst, hchild, hedge, hnp⟩
    exact .callSymbolicDag hfd hargs hinst rfl hres hlook hover hupd hfresh hsz_p hsz_v htys
      hret_regs hty_out hty_p hty_bor hchild hedge hnp

/-! ## Post-Call Split-Projector Helpers (`SymEvalStmtITree.join`) -/

/-- Execute one certified `splitProjBorrows` or `splitProjLoans` step on `Ω` when direct
    projector cancellation is blocked by a strict-submask (or strict-overlap) mismatch. -/
def splitProjPostCallStep? {E : Effect} {R : Type} (Ω : State) :
    Option (State × ContITreeT E R) :=
  (trySplitProjBorrowsStep? Ω).orElse fun _ =>
    trySplitProjLoansStep? Ω

theorem stateRelITree_of_splitProjPostCallStep? {E : Effect} {R : Type}
    {Ω Ω' : State} {K : ContITreeT E R}
    (h : splitProjPostCallStep? Ω = some (Ω', K)) (k : ContITree E R) :
    StateRelITree Ω Ω' k (K k) := by
  unfold splitProjPostCallStep? at h
  cases h₁ : trySplitProjBorrowsStep? (E := E) (R := R) Ω with
  | some res =>
    rw [h₁] at h; simp only [Option.orElse, Option.some.injEq] at h; subst h
    exact stateRelITree_of_trySplitProjBorrowsStep? h₁ k
  | none =>
    rw [h₁] at h; simp only [Option.orElse] at h
    exact stateRelITree_of_trySplitProjLoansStep? h k

/-- Bounded post-call loop applying split-projector steps until no more apply. -/
def splitProjPostCallLoopITree? {E : Effect} {R : Type} :
    Nat → State → State × ContITreeT E R
  | 0, Ω => (Ω, fun k => k)
  | fuel + 1, Ω =>
    match splitProjPostCallStep? (E := E) (R := R) Ω with
    | some (Ω₁, K₁) =>
      let (Ω₂, K₂) := splitProjPostCallLoopITree? fuel Ω₁
      (Ω₂, fun k => K₁ (K₂ k))
    | none => (Ω, fun k => k)

theorem stateRelITree_of_splitProjPostCallLoopITree? {E : Effect} {R : Type}
    (fuel : Nat) (Ω : State) (k : ContITree E R) :
    StateRelITree Ω (splitProjPostCallLoopITree? (E := E) (R := R) fuel Ω).1 k
      ((splitProjPostCallLoopITree? fuel Ω).2 k) := by
  induction fuel generalizing Ω with
  | zero => exact .refl Ω k
  | succ fuel ih =>
    simp only [splitProjPostCallLoopITree?]
    cases h : splitProjPostCallStep? (E := E) (R := R) Ω with
    | none => exact .refl Ω k
    | some res =>
      exact .trans (stateRelITree_of_splitProjPostCallStep? h _) (ih res.1)

/-- Post-call split-projector pass returning `none` immediately when 0 split steps apply
    (so ordinary calls emit no `.join`), or `some (Ω_split, K_split)` with ≤ 8 steps. -/
def splitProjPostCallITree? {E : Effect} {R : Type} (Ω : State) :
    Option (State × ContITreeT E R) :=
  match splitProjPostCallStep? (E := E) (R := R) Ω with
  | some (Ω₁, K₁) =>
    let (Ω₂, K₂) := splitProjPostCallLoopITree? 7 Ω₁
    some (Ω₂, fun k => K₁ (K₂ k))
  | none => none

theorem stateRelITree_of_splitProjPostCallITree? {E : Effect} {R : Type}
    {Ω Ω' : State} {K : ContITreeT E R}
    (h : splitProjPostCallITree? Ω = some (Ω', K)) (k : ContITree E R) :
    StateRelITree Ω Ω' k (K k) := by
  simp only [splitProjPostCallITree?] at h
  split at h <;> try contradiction
  rename_i Ω₁ K₁ h₁
  injection h with hEq; injection hEq with hΩ hK; subst hΩ; subst hK
  exact .trans (stateRelITree_of_splitProjPostCallStep? h₁ _)
    (stateRelITree_of_splitProjPostCallLoopITree? 7 Ω₁ k)

theorem symEvalStmtITree_call_postSplit {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {Ω₀ Ω_post Ω_split : State} {dest : Place} {fnName : FunName} {args : List Operand}
    {onUnwind : Stmt} {R : Type} {K_c K_s : ContITreeT E R} {k : ContITree E R}
    (hcall : SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args onUnwind) [(.unit, Ω_post)] [K_s k] (K_c (K_s k)))
    (hsplit : StateRelITree Ω_post Ω_split k (K_s k)) :
    SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args onUnwind) [(.unit, Ω_split)] [k] (K_c (K_s k)) := by
  refine .join hcall rfl rfl ?_ ?_
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact ⟨0, by simp, rfl, hsplit⟩
  · intro r Ω₁ hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨Ω_post, k, K_s k, by simp, hsplit⟩

theorem symEvalStmtITree_callWithPanic_postSplit {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {Ω₀ Ω_post Ω_split : State} {dest : Place} {fnName : FunName} {args : List Operand}
    {onUnwind : Stmt} {S_unw : List (Outcome × State)} {R : Type}
    {K_s : ContITreeT E R} {k_ok k_all : ContITree E R} {K_unw : List (ContITree E R)}
    (hcall : SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args onUnwind)
      ((.unit, Ω_post) :: S_unw) (K_s k_ok :: K_unw) k_all)
    (hlen : S_unw.length = K_unw.length)
    (hsplit : StateRelITree Ω_post Ω_split k_ok (K_s k_ok)) :
    SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args onUnwind)
      ((.unit, Ω_split) :: S_unw) (k_ok :: K_unw) k_all := by
  refine .join hcall (by simp [hlen]) (by simp [hlen]) ?_ ?_
  · intro i hi
    cases i with
    | zero => exact ⟨0, by simp, rfl, hsplit⟩
    | succ i' =>
      refine ⟨i' + 1, by simpa using hi, rfl, .refl _ _⟩
  · intro r Ω₁ hmem
    rcases List.mem_cons.mp hmem with hhd | htl
    · rcases Prod.mk.inj hhd with ⟨rfl, rfl⟩
      exact ⟨Ω_post, k_ok, K_s k_ok, List.mem_cons_self, hsplit⟩
    · exact ⟨Ω₁, k_ok, k_ok, List.mem_cons_of_mem _ htl, .refl Ω₁ k_ok⟩

/-- `stepCallITree?` composed with `splitProjPostCallITree?` (no-op when 0 splits apply). -/
def stepCallWithSplitProjITree? {E : Effect} {R : Type} (prog : Prog) (fnEnv : FnEnv E)
    (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand) :
    Option (State × ContITreeT E R) :=
  match stepCallITree? prog fnEnv Ω₀ dest fnName args with
  | some (Ω_post, K_c) =>
    match splitProjPostCallITree? (E := E) (R := R) Ω_post with
    | some (Ω_split, K_s) => some (Ω_split, fun k => K_c (K_s k))
    | none => some (Ω_post, K_c)
  | none => none

theorem symEvalStmtITree_call_of_stepCallWithSplitProjITree? {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {R : Type} {Ω₀ Ω_out : State} {dest : Place} {fnName : FunName} {args : List Operand}
    {onUnwind : Stmt} {K : ContITreeT E R}
    (hstep : stepCallWithSplitProjITree? prog fnEnv Ω₀ dest fnName args = some (Ω_out, K))
    (k : ContITree E R) :
    SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args onUnwind) [(.unit, Ω_out)] [k] (K k) := by
  simp only [stepCallWithSplitProjITree?] at hstep
  split at hstep <;> try contradiction
  rename_i Ω_post K_c hcall
  split at hstep
  · rename_i Ω_split K_s hsplit
    injection hstep with hEq; rcases hEq with ⟨rfl, rfl⟩
    exact symEvalStmtITree_call_postSplit
      (symEvalStmtITree_call_of_stepCallITree? hcall (K_s k))
      (stateRelITree_of_splitProjPostCallITree? hsplit k)
  · injection hstep with hEq; rcases hEq with ⟨rfl, rfl⟩
    exact symEvalStmtITree_call_of_stepCallITree? hcall k

/-- Unwind-aware call stepper (`SymEvalStmtITree.callSymbolic{,Dag}WithPanic` + post-call split-projectors). -/
def stepCallWithPanicCoreITree? {E : Effect} {R : Type} (prog : Prog) (fnEnv : FnEnv E)
    (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand) :
    Option (State × State × (ContITree E R → ContITree E R → ContITree E R)) :=
  match stepCallOkInfo? prog Ω₀ dest fnName args with
  | some i =>
    let pan? :=
      if i.isDag then instSigDagPanicAuto? i.fd i.Ω_n i.argVals
      else instSigPanicAuto? i.fd i.Ω_n i.argVals
    match pan? with
    | some As_panic =>
      let Ω_post := i.Ω'.set (.unnamed i.u) i.v_p
      let Ω_unw := i.Ω_n.pushAbsList As_panic
      let mkCall := fun (k_ok k_unw : ContITree E R) =>
        if i.isDag then
          applyCallSymbolicDagWithPanicITree fnEnv Ω₀ dest fnName args i.fd i.As_ok As_panic i.v_out i.v_p i.u k_ok k_unw
        else
          applyCallSymbolicWithPanicITree fnEnv Ω₀ dest fnName args i.fd i.As_ok As_panic i.v_out i.v_p i.u k_ok k_unw
      match splitProjPostCallITree? (E := E) (R := R) Ω_post with
      | some (Ω_split, K_s) => some (Ω_split, Ω_unw, fun k_ok k_unw => mkCall (K_s k_ok) k_unw)
      | none => some (Ω_post, Ω_unw, mkCall)
    | none => none
  | none => none

theorem symEvalStmtITree_callWithPanic_of_stepCallWithPanicCoreITree?
    {E : Effect} {prog : Prog} {fnEnv : FnEnv E} {R : Type}
    {Ω₀ Ω_ok Ω_unw : State} {dest : Place} {fnName : FunName} {args : List Operand}
    {onUnwind : Stmt}
    {combine : ContITree E R → ContITree E R → ContITree E R}
    {S_unw : List (Outcome × State)} {K_unw : List (ContITree E R)}
    {k_ok k_unw : ContITree E R}
    (hstep : stepCallWithPanicCoreITree? prog fnEnv Ω₀ dest fnName args =
      some (Ω_ok, Ω_unw, combine))
    (hunw : SymEvalStmtITree prog fnEnv Ω_unw onUnwind S_unw K_unw k_unw)
    (hlen : S_unw.length = K_unw.length) :
    SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args onUnwind)
      ((.unit, Ω_ok) :: S_unw) (k_ok :: K_unw) (combine k_ok k_unw) := by
  simp only [stepCallWithPanicCoreITree?] at hstep
  split at hstep <;> try contradiction
  rename_i i hi
  obtain ⟨hfd, hargs, hres, hlook, hover, hupd, hfresh, hsz_p, hsz_v, htys, hret_regs,
    hty_out, hty_p, hty_bor, hrest⟩ := stepCallOkInfo?_spec hi
  split at hstep <;> try contradiction
  rename_i As_panic hpan
  have hraw : ∀ (k_ok' : ContITree E R)
      (hunw' : SymEvalStmtITree prog fnEnv (i.Ω_n.pushAbsList As_panic) onUnwind S_unw K_unw k_unw),
      SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args onUnwind)
        ((.unit, i.Ω'.set (.unnamed i.u) i.v_p) :: S_unw) (k_ok' :: K_unw)
        (if i.isDag then
          applyCallSymbolicDagWithPanicITree fnEnv Ω₀ dest fnName args i.fd i.As_ok As_panic i.v_out i.v_p i.u k_ok' k_unw
         else
          applyCallSymbolicWithPanicITree fnEnv Ω₀ dest fnName args i.fd i.As_ok As_panic i.v_out i.v_p i.u k_ok' k_unw) := by
    intro k_ok' hunw'
    cases hd : i.isDag
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrest hpan ⊢
      rcases hrest with ⟨hinst, hchild, hnp, houtl⟩
      obtain ⟨hinst_p, hchild_p, hnp_p⟩ := instSigPanic_of_instSigPanicAuto? hpan
      exact .callSymbolicWithPanic hfd hargs hinst rfl hres hlook hover hupd hfresh hsz_p hsz_v htys
        hret_regs hty_out hty_p hty_bor hchild hnp houtl hinst_p hchild_p hnp_p hunw'
    · simp only [hd, ↓reduceIte] at hrest hpan ⊢
      rcases hrest with ⟨hinst, hchild, hedge, hnp⟩
      obtain ⟨hinst_p, hchild_p, hedge_p, hnp_p⟩ := instSigDagPanic_of_instSigDagPanicAuto? hpan
      exact .callSymbolicDagWithPanic hfd hargs hinst rfl hres hlook hover hupd hfresh hsz_p hsz_v htys
        hret_regs hty_out hty_p hty_bor hchild hedge hnp hinst_p hchild_p hedge_p hnp_p hunw'
  split at hstep
  · rename_i Ω_split K_s hsplit
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl, rfl⟩
    exact symEvalStmtITree_callWithPanic_postSplit (hraw (K_s k_ok) hunw) hlen
      (stateRelITree_of_splitProjPostCallITree? hsplit k_ok)
  · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl, rfl⟩
    exact hraw k_ok hunw

/-! ## Sequential and Loop Continuation Helpers -/

def evalContAutoITree? {E : Effect} {R : Type}
    (eval : State → Option (List (Outcome × State) × BranchContI E R)) :
    List (Outcome × State) →
      Option (List (Outcome × State) × (List (ContITree E R) → Option (List (ContITree E R))))
  | [] => some ([], fun K => match K with | [] => some [] | _ => none)
  | (r, Ω) :: rest =>
    if r == .unit then
      match eval Ω, evalContAutoITree? eval rest with
      | some (S₁, F₁), some (S_rest, F_rest) =>
        some (S₁ ++ S_rest, fun K =>
          match F₁ (K.take S₁.length) with
          | some k_unit =>
            match F_rest (K.drop S₁.length) with
            | some K₀_rest => some (k_unit :: K₀_rest)
            | none => none
          | none => none)
      | _, _ => none
    else
      match evalContAutoITree? eval rest with
      | some (S_rest, F_rest) =>
        some ((r, Ω) :: S_rest, fun K =>
          match K with
          | k :: ks => (F_rest ks).map (fun K₀_rest => k :: K₀_rest)
          | [] => none)
      | none => none

theorem symEvalContITree_of_evalContAutoITree? {E : Effect} {R : Type} {prog : Prog} {fnEnv : FnEnv E}
    {eval : State → Option (List (Outcome × State) × BranchContI E R)} {s₁ : Stmt}
    (heval : ∀ Ω S₁ F₁ K₁ k, eval Ω = some (S₁, F₁) → F₁ K₁ = some k →
      SymEvalStmtITree prog fnEnv Ω s₁ S₁ K₁ k)
    {S₀ S : List (Outcome × State)}
    {F : List (ContITree E R) → Option (List (ContITree E R))} {K K₀ : List (ContITree E R)}
    (h : evalContAutoITree? eval S₀ = some (S, F)) (hF : F K = some K₀) :
    SymEvalContITree prog fnEnv S₀ s₁ S K K₀ := by
  induction S₀ generalizing S F K K₀ with
  | nil =>
    simp only [evalContAutoITree?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases K with
    | nil => injection hF with hEq; subst hEq; exact .nil s₁
    | cons _ _ => simp at hF
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    simp only [evalContAutoITree?] at h
    split at h
    · rename_i hr
      have hr_eq : r = .unit := eq_of_beq hr; subst hr_eq
      split at h <;> try contradiction
      rename_i S₁ F₁ S_rest F_rest h₁ hrest
      injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
      simp only at hF
      split at hF <;> try contradiction
      rename_i k_unit hk
      split at hF <;> try contradiction
      rename_i K₀_rest hK₀
      injection hF with hEq; subst hEq
      have hK : K = (K.take S₁.length) ++ (K.drop S₁.length) := (List.take_append_drop S₁.length K).symm
      rw [hK]
      exact .consUnit (heval Ω S₁ F₁ _ k_unit h₁ hk) (ih hrest hK₀)
    · rename_i hr
      have hr_ne : r ≠ .unit := fun hEq => by subst hEq; simp at hr
      split at h <;> try contradiction
      rename_i S_rest F_rest hrest
      injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
      cases K with
      | nil => simp at hF
      | cons k ks =>
        simp only [Option.map_eq_some_iff] at hF
        obtain ⟨K₀_rest, hK₀, rfl⟩ := hF
        exact .consNonUnit hr_ne (ih hrest hK₀)

theorem symEvalLoopContITree_of_evalLoopContAuto? {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {R : Type} {S_exit S : List (Outcome × State)} {s : Stmt} {K : List (ContITree E R)}
    (h : evalLoopContAuto? S_exit = some S) (hlen : K.length = S_exit.length) :
    SymEvalLoopContITree prog fnEnv S_exit s S K K := by
  induction S_exit generalizing S K with
  | nil =>
    cases K with
    | nil => simp only [evalLoopContAuto?, Option.some.injEq] at h; subst h; exact .nil s
    | cons _ _ => simp at hlen
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    cases K with
    | nil => simp at hlen
    | cons k ks =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases r with
      | brk i =>
        cases i with
        | zero =>
          simp only [evalLoopContAuto?] at h; split at h <;> try contradiction
          rename_i S_rest hrest; injection h with hEq; subst hEq; exact .consBreakInner (ih hrest hlen)
        | succ i =>
          simp only [evalLoopContAuto?] at h; split at h <;> try contradiction
          rename_i S_rest hrest; injection h with hEq; subst hEq; exact .consBreakOuter (ih hrest hlen)
      | cont i =>
        cases i with
        | zero => simp [evalLoopContAuto?] at h
        | succ i =>
          simp only [evalLoopContAuto?] at h; split at h <;> try contradiction
          rename_i S_rest hrest; injection h with hEq; subst hEq; exact .consContinueOuter (ih hrest hlen)
      | panic =>
        simp only [evalLoopContAuto?] at h; split at h <;> try contradiction
        rename_i S_rest hrest; injection h with hEq; subst hEq; exact .consPanic (ih hrest hlen)
      | ret =>
        simp only [evalLoopContAuto?] at h; split at h <;> try contradiction
        rename_i S_rest hrest; injection h with hEq; subst hEq; exact .consReturn (ih hrest hlen)
      | unit => simp [evalLoopContAuto?] at h

/-! ## Post-Reorganization & Loop Body Helpers -/

theorem symEvalStmtITree_postReorg_map {E : Effect} {prog : Prog} {fnEnv : FnEnv E} {Ω : State}
    {s : Stmt} {S₀ : List (Outcome × State)} {R : Type} {g : Outcome → State → State × ContITreeT E R}
    (hg : ∀ r Ω k, ReorgITree Ω (g r Ω).1 k ((g r Ω).2 k))
    {K : List (ContITree E R)} {k : ContITree E R} (hlenK : K.length = S₀.length)
    (heval : SymEvalStmtITree prog fnEnv Ω s S₀
      (List.zipWith (fun (p : Outcome × State) k => (g p.1 p.2).2 k) S₀ K) k) :
    SymEvalStmtITree prog fnEnv Ω s (S₀.map (fun p => (p.1, (g p.1 p.2).1))) K k := by
  have hlen₀ : S₀.length = (List.zipWith (fun (p : Outcome × State) k => (g p.1 p.2).2 k) S₀ K).length := by
    simp [List.length_zipWith, hlenK]
  refine .postReorg heval hlen₀ (by simp [hlenK]) ?_ ?_
  · intro i hi
    refine ⟨i, by simpa using hi, by simp, ?_⟩
    simp only [List.getElem_map, List.getElem_zipWith]
    exact hg _ _ _
  · intro r Ω₁ hmem
    obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hmem
    rcases p with ⟨r', Ω₀'⟩
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact ⟨Ω₀', fun _ => .ub, _, hp, hg r' Ω₀' (fun _ => .ub)⟩

def postReorgPanicBranchITree {E : Effect} {R : Type} (fixedAbs : List AbsId)
    (r : Outcome) (Ω : State) : State × ContITreeT E R :=
  if r == Outcome.panic then
    runPostReorgLoopITree (fun Ω_cur => pickReorgForStmt? fixedAbs Ω_cur .panic "" []) 24 Ω
  else (Ω, fun k => k)

theorem reorgITree_postReorgPanicBranchITree {E : Effect} {R : Type} (fixedAbs : List AbsId)
    (r : Outcome) (Ω : State) (k : ContITree E R) :
    ReorgITree Ω (postReorgPanicBranchITree (E := E) (R := R) fixedAbs r Ω).1 k
      ((postReorgPanicBranchITree fixedAbs r Ω).2 k) := by
  unfold postReorgPanicBranchITree
  split
  · exact reorgITree_of_runPostReorgLoopITree _ 24 Ω k
  · exact .none

def postReorgPanicBranchesITree {E : Effect} {R : Type} (fixedAbs : List AbsId)
    (S : List (Outcome × State)) (F : BranchContI E R) :
    List (Outcome × State) × BranchContI E R :=
  let g := postReorgPanicBranchITree (E := E) (R := R) fixedAbs
  (S.map (fun p => (p.1, (g p.1 p.2).1)),
   fun K =>
     if K.length == S.length then
       F (List.zipWith (fun (p : Outcome × State) k => (g p.1 p.2).2 k) S K)
     else none)

theorem symEvalStmtITree_of_postReorgPanicBranchesITree {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {fixedAbs : List AbsId} {Ω : State} {s : Stmt} {S : List (Outcome × State)} {R : Type}
    {F : BranchContI E R} {K : List (ContITree E R)} {k_out : ContITree E R}
    (heval : ∀ K₀ k₀, F K₀ = some k₀ → SymEvalStmtITree prog fnEnv Ω s S K₀ k₀)
    (hF : (postReorgPanicBranchesITree fixedAbs S F).2 K = some k_out) :
    SymEvalStmtITree prog fnEnv Ω s (postReorgPanicBranchesITree fixedAbs S F).1 K k_out := by
  unfold postReorgPanicBranchesITree at hF ⊢
  simp only at hF
  split at hF <;> try contradiction
  rename_i hlen
  exact symEvalStmtITree_postReorg_map (reorgITree_postReorgPanicBranchITree fixedAbs)
    (eq_of_beq hlen) (heval _ k_out hF)

theorem list_zipWith_apply_map {α β γ : Type _} (f : α → β → γ) (xs : List α) (ys : List β) :
    List.zipWith (fun g y => g y) (xs.map f) ys = List.zipWith f xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys <;> simp [ih]

def postReorgLoopBranchCoreITree {E : Effect} {R : Type} (fixedAbs : List AbsId)
    (botVars : List Var) (keepLoans : List Loan) (r : Outcome) (Ω : State) :
    State × ContITreeT E R :=
  if r == Outcome.cont 0 then
    runPostReorgLoopITree (pickPostReorgStep? fixedAbs botVars keepLoans) 10 Ω
  else if r == Outcome.brk 0 then
    runPostReorgLoopITree (pickBrkPostReorgStep? fixedAbs keepLoans) 16 Ω
  else (Ω, fun k => k)

theorem reorgITree_postReorgLoopBranchCoreITree {E : Effect} {R : Type} (fixedAbs : List AbsId)
    (botVars : List Var) (keepLoans : List Loan) (r : Outcome) (Ω : State) (k : ContITree E R) :
    ReorgITree Ω (postReorgLoopBranchCoreITree (E := E) (R := R) fixedAbs botVars keepLoans r Ω).1 k
      ((postReorgLoopBranchCoreITree fixedAbs botVars keepLoans r Ω).2 k) := by
  unfold postReorgLoopBranchCoreITree
  split
  · exact reorgITree_of_runPostReorgLoopITree _ 10 Ω k
  · split
    · exact reorgITree_of_runPostReorgLoopITree _ 16 Ω k
    · exact .none

def postReorgLoopBranchITree {E : Effect} {R : Type} (fixedAbs : List AbsId) (Ω₀ : State)
    (r : Outcome) (Ω : State) : State × ContITreeT E R :=
  postReorgLoopBranchCoreITree fixedAbs Ω₀.botVars
    (Ω₀.allLoansInNamedVars.filter (fun ℓ => !Ω₀.hasBorrowShrRes ℓ)) r Ω

theorem reorgITree_postReorgLoopBranchITree {E : Effect} {R : Type} (fixedAbs : List AbsId)
    (Ω₀ : State) (r : Outcome) (Ω : State)
    (k : ContITree E R) :
    ReorgITree Ω (postReorgLoopBranchITree (E := E) (R := R) fixedAbs Ω₀ r Ω).1 k
      ((postReorgLoopBranchITree fixedAbs Ω₀ r Ω).2 k) :=
  reorgITree_postReorgLoopBranchCoreITree fixedAbs _ _ r Ω k

def isExitBranch (p : Outcome × State) : Bool := p.1 != Outcome.cont 0

def loopBodyContsITree {E : Effect} (Ω_inv : State)
    (relCont : State → Option (ContITreeT E (SemEnv E ⊕ (Nat × SemEnv E)))) :
    List (Outcome × State) → Nat → Option (List (ContITree E (SemEnv E ⊕ (Nat × SemEnv E))))
  | [], _ => some []
  | (r, Ω_b) :: rest, j =>
    if r == Outcome.cont 0 then
      match relCont Ω_b, loopBodyContsITree Ω_inv relCont rest j with
      | some K_c, some ks => some (K_c (fun ρ => .ret (.inl (ρ.restrictToState Ω_inv))) :: ks)
      | _, _ => none
    else
      (loopBodyContsITree Ω_inv relCont rest (j + 1)).map
        (fun ks => (fun ρ => .ret (.inr (j, ρ.restrictToState Ω_b))) :: ks)

theorem loopBodyContsITree_length {E : Effect} {Ω_inv : State}
    {relCont : State → Option (ContITreeT E (SemEnv E ⊕ (Nat × SemEnv E)))}
    {S_body : List (Outcome × State)} {j : Nat}
    {K_body : List (ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))}
    (h : loopBodyContsITree Ω_inv relCont S_body j = some K_body) :
    K_body.length = S_body.length := by
  induction S_body generalizing j K_body with
  | nil => simp only [loopBodyContsITree, Option.some.injEq] at h; subst h; rfl
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω_b⟩
    simp only [loopBodyContsITree] at h
    split at h
    · split at h <;> try contradiction
      rename_i K_c ks _ hrest; injection h with hEq; subst hEq; simp [ih hrest]
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨ks, hrest, rfl⟩ := h; simp [ih hrest]

theorem loopBodyContsITree_spec {E : Effect} {Ω_inv : State}
    {relCont : State → Option (ContITreeT E (SemEnv E ⊕ (Nat × SemEnv E)))}
    (hrel : ∀ Ω_b K_c, relCont Ω_b = some K_c → ∀ k, StateRelITree Ω_b Ω_inv k (K_c k))
    {S_body : List (Outcome × State)} {j : Nat}
    {K_body : List (ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))}
    (h : loopBodyContsITree Ω_inv relCont S_body j = some K_body)
    (pre : List (Outcome × State)) (hpre : pre.length = j)
    (S_exit : List (Outcome × State)) (hS_exit : S_exit = pre ++ S_body.filter isExitBranch) :
    ∀ (i : Nat) (hi : i < S_body.length),
      ((S_body[i]'hi).1 = .cont 0 ∧
        StateRelITree (S_body[i]'hi).2 Ω_inv (fun ρ => .ret (.inl (ρ.restrictToState Ω_inv)))
          (K_body[i]'(by rw [loopBodyContsITree_length h]; exact hi))) ∨
      (∃ (j' : Nat) (hj' : j' < S_exit.length),
        S_body[i]'hi = S_exit[j']'hj' ∧
        K_body[i]'(by rw [loopBodyContsITree_length h]; exact hi) =
          fun ρ => .ret (.inr (j', ρ.restrictToState (S_exit[j']'hj').2))) := by
  induction S_body generalizing j K_body pre S_exit with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω_b⟩
    simp only [loopBodyContsITree] at h
    split at h
    · rename_i hr
      have hr_eq : r = .cont 0 := eq_of_beq hr
      split at h <;> try contradiction
      rename_i K_c ks hKc hrest; injection h with hEq; subst hEq
      have hfilt : ((r, Ω_b) :: rest).filter isExitBranch = rest.filter isExitBranch :=
        List.filter_cons_of_neg (by simp [isExitBranch, hr_eq])
      rw [hfilt] at hS_exit
      intro i hi
      cases i with
      | zero => exact Or.inl ⟨hr_eq, hrel Ω_b K_c hKc _⟩
      | succ i' => simpa using ih hrest pre hpre S_exit hS_exit i' (by simpa using hi)
    · rename_i hr
      simp only [Option.map_eq_some_iff] at h; obtain ⟨ks, hrest, rfl⟩ := h
      have hexit : isExitBranch (r, Ω_b) = Bool.true := by
        simp only [isExitBranch, bne_iff_ne, ne_eq]; intro hEq; subst hEq; simp at hr
      have hfilt : ((r, Ω_b) :: rest).filter isExitBranch = (r, Ω_b) :: rest.filter isExitBranch :=
        List.filter_cons_of_pos hexit
      rw [hfilt] at hS_exit; subst hS_exit
      intro i hi
      cases i with
      | zero =>
        refine Or.inr ⟨pre.length, by simp, ?_, ?_⟩
        · rw [List.getElem_append_right (Nat.le_refl _)]; simp
        · simp only [List.getElem_cons_zero]; rw [List.getElem_append_right (Nat.le_refl _)]; simp [hpre]
      | succ i' =>
        simpa using ih hrest (pre ++ [(r, Ω_b)]) (by simp [hpre])
          (pre ++ (r, Ω_b) :: rest.filter isExitBranch) (by simp) i' (by simpa using hi)

/-! ## Branch Joins with ITree Tracking (`SymEvalStmtITree.join`) -/

def hasEarlyExitOrJump (S : List (Outcome × State)) : Bool :=
  S.any (fun (r, _) => match r with | .brk _ | .cont _ | .ret => Bool.true | _ => Bool.false)

def isNonUnitBranch (p : Outcome × State) : Bool := p.1 != Outcome.unit

def joinBotVars (S : List (Outcome × State)) : List Var :=
  (S.filter (fun p => p.1 == Outcome.unit)).flatMap (fun p => p.2.botVars)

def joinKeepLoans (S : List (Outcome × State)) : List Loan :=
  let uStates := (S.filter (fun p => p.1 == Outcome.unit)).map Prod.snd
  let firstLoans := match uStates with | Ω₀ :: _ => Ω₀.allLoansInNamedVars | [] => []
  firstLoans.filter (fun ℓ => uStates.all (fun Ω_u => Ω_u.hasLoan ℓ && !Ω_u.hasBorrowShrRes ℓ))

def postReorgJoinBranchCoreITree {E : Effect} {R : Type} (fixedAbs : List AbsId)
    (botVars : List Var) (keepLoans : List Loan) (r : Outcome) (Ω : State) :
    State × ContITreeT E R :=
  if r == Outcome.unit then
    runPostReorgLoopITree (pickPostReorgStep? fixedAbs botVars keepLoans) 10 Ω
  else (Ω, fun k => k)

theorem reorgITree_postReorgJoinBranchCoreITree {E : Effect} {R : Type} (fixedAbs : List AbsId)
    (botVars : List Var) (keepLoans : List Loan) (r : Outcome) (Ω : State) (k : ContITree E R) :
    ReorgITree Ω (postReorgJoinBranchCoreITree (E := E) (R := R) fixedAbs botVars keepLoans r Ω).1 k
      ((postReorgJoinBranchCoreITree fixedAbs botVars keepLoans r Ω).2 k) := by
  unfold postReorgJoinBranchCoreITree
  split
  · exact reorgITree_of_runPostReorgLoopITree _ 10 Ω k
  · exact .none

def postReorgJoinBranchITree {E : Effect} {R : Type} (fixedAbs : List AbsId)
    (S : List (Outcome × State)) (r : Outcome) (Ω : State) : State × ContITreeT E R :=
  postReorgJoinBranchCoreITree fixedAbs (joinBotVars S) (joinKeepLoans S) r Ω

theorem reorgITree_postReorgJoinBranchITree {E : Effect} {R : Type} (fixedAbs : List AbsId)
    (S : List (Outcome × State)) (r : Outcome) (Ω : State) (k : ContITree E R) :
    ReorgITree Ω (postReorgJoinBranchITree (E := E) (R := R) fixedAbs S r Ω).1 k
      ((postReorgJoinBranchITree fixedAbs S r Ω).2 k) :=
  reorgITree_postReorgJoinBranchCoreITree fixedAbs _ _ r Ω k

def postReorgJoinBranchesITree {E : Effect} {R : Type} (fixedAbs : List AbsId)
    (S : List (Outcome × State)) :
    List (Outcome × State) :=
  S.map (fun p => (p.1, (postReorgJoinBranchITree (E := E) (R := R) fixedAbs S p.1 p.2).1))

def stateRelWithJoinITree? {E : Effect} {R : Type} (Ω Ω_target : State) :
    Option (ContITreeT E R) :=
  (stateRelToTargetITree? Ω (solveStateRelSteps Ω Ω_target) Ω_target).orElse fun _ =>
    stateRelToTargetITree? Ω (clearVarsToTargetBotSteps Ω_target Ω ++
      solveStateRelSteps (clearVarsToTargetBot Ω_target Ω) Ω_target) Ω_target

theorem stateRelITree_of_stateRelWithJoinITree? {E : Effect} {R : Type} {Ω Ω_target : State}
    {K : ContITreeT E R}
    (h : stateRelWithJoinITree? Ω Ω_target = some K) (k : ContITree E R) :
    StateRelITree Ω Ω_target k (K k) := by
  unfold stateRelWithJoinITree? at h
  cases h₁ : stateRelToTargetITree? (E := E) (R := R) Ω (solveStateRelSteps Ω Ω_target) Ω_target with
  | some K' => rw [h₁] at h; simp only [Option.orElse, Option.some.injEq] at h; subst h; exact stateRelITree_of_stateRelToTargetITree? h₁ k
  | none => rw [h₁] at h; simp only [Option.orElse] at h; exact stateRelITree_of_stateRelToTargetITree? h k

def unitStates (S : List (Outcome × State)) : List State :=
  S.filterMap (fun p => if p.1 == Outcome.unit then some p.2 else none)

theorem mem_of_mem_unitStates {S : List (Outcome × State)} {Ω : State} (h : Ω ∈ unitStates S) :
    (Outcome.unit, Ω) ∈ S := by
  unfold unitStates at h
  obtain ⟨⟨r, Ω'⟩, hmem, hEq⟩ := List.mem_filterMap.mp h
  simp only at hEq
  split at hEq
  · rename_i hr; injection hEq with hEq; subst hEq; rw [eq_of_beq hr] at hmem; exact hmem
  · contradiction

def joinRelContsITree? {E : Effect} {R : Type} (Ω_J : State) :
    List (Outcome × State) → Option (List (ContITreeT E R))
  | [] => some []
  | (r, Ω) :: rest =>
    if r == Outcome.unit then
      match stateRelWithJoinITree? Ω Ω_J, joinRelContsITree? Ω_J rest with
      | some K, some Ks => some (K :: Ks)
      | _, _ => none
    else (joinRelContsITree? Ω_J rest).map (fun Ks => (fun k => k) :: Ks)

theorem joinRelContsITree?_spec {E : Effect} {R : Type} {Ω_J : State}
    {S : List (Outcome × State)} {Ks : List (ContITreeT E R)}
    (h : joinRelContsITree? Ω_J S = some Ks) :
    ∃ (hlen : Ks.length = S.length), ∀ (i : Nat) (hi : i < S.length), (S[i]'hi).1 = .unit →
      ∀ k, StateRelITree (S[i]'hi).2 Ω_J k ((Ks[i]'(by omega)) k) := by
  induction S generalizing Ks with
  | nil => simp only [joinRelContsITree?, Option.some.injEq] at h; subst h; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    simp only [joinRelContsITree?] at h
    split at h
    · split at h <;> try contradiction
      rename_i K Ks' hK hKs'; injection h with hEq; subst hEq
      obtain ⟨hlen, hrest⟩ := ih hKs'
      refine ⟨by simp [hlen], fun i hi hu k => ?_⟩
      cases i with
      | zero => exact stateRelITree_of_stateRelWithJoinITree? hK k
      | succ i' => exact hrest i' (by simpa using hi) hu k
    · rename_i hr
      simp only [Option.map_eq_some_iff] at h; obtain ⟨Ks', hKs', rfl⟩ := h
      obtain ⟨hlen, hrest⟩ := ih hKs'
      refine ⟨by simp [hlen], fun i hi hu k => ?_⟩
      cases i with
      | zero => simp only [List.getElem_cons_zero] at hu; subst hu; simp at hr
      | succ i' => exact hrest i' (by simpa using hi) hu k

def assembleJoinContsITree {E : Effect} {R : Type} (k : ContITree E R) :
    List (Outcome × State) → List (ContITreeT E R) → List (ContITree E R) →
      Option (List (ContITree E R))
  | [], [], [] => some []
  | (r, _) :: S, K_i :: Ks, ks =>
    if r == Outcome.unit then
      (assembleJoinContsITree k S Ks ks).map (fun K₀ => K_i k :: K₀)
    else
      match ks with
      | k' :: ks' => (assembleJoinContsITree k S Ks ks').map (fun K₀ => k' :: K₀)
      | [] => none
  | _, _, _ => none

theorem assembleJoinContsITree_length {E : Effect} {R : Type} {k : ContITree E R}
    {S : List (Outcome × State)} {Ks : List (ContITreeT E R)}
    {ks K₀ : List (ContITree E R)} (h : assembleJoinContsITree k S Ks ks = some K₀) :
    K₀.length = S.length ∧ Ks.length = S.length ∧ ks.length = (S.filter isNonUnitBranch).length := by
  induction S generalizing Ks ks K₀ with
  | nil =>
    cases Ks with
    | cons _ _ => simp [assembleJoinContsITree] at h
    | nil =>
      cases ks with
      | cons _ _ => simp [assembleJoinContsITree] at h
      | nil => simp only [assembleJoinContsITree, Option.some.injEq] at h; subst h; simp
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    cases Ks with
    | nil => simp [assembleJoinContsITree] at h
    | cons K_i Ks =>
      simp only [assembleJoinContsITree] at h
      split at h
      · rename_i hr; simp only [Option.map_eq_some_iff] at h; obtain ⟨K₀', h', rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := ih h'
        have hf : ((r, Ω) :: rest).filter isNonUnitBranch = rest.filter isNonUnitBranch :=
          List.filter_cons_of_neg (by simp [isNonUnitBranch, eq_of_beq hr])
        exact ⟨by simp [h1], by simp [h2], by rw [hf]; exact h3⟩
      · rename_i hr
        cases ks with
        | nil => simp at h
        | cons k' ks' =>
          simp only [Option.map_eq_some_iff] at h; obtain ⟨K₀', h', rfl⟩ := h
          obtain ⟨h1, h2, h3⟩ := ih h'
          have hf : ((r, Ω) :: rest).filter isNonUnitBranch = (r, Ω) :: rest.filter isNonUnitBranch :=
            List.filter_cons_of_pos (by simpa [isNonUnitBranch] using hr)
          exact ⟨by simp [h1], by simp [h2], by rw [hf]; simp [h3]⟩

theorem assembleJoinContsITree_spec {E : Effect} {R : Type} {k : ContITree E R}
    {S : List (Outcome × State)} {Ks : List (ContITreeT E R)}
    {ks K₀ : List (ContITree E R)} (h : assembleJoinContsITree k S Ks ks = some K₀)
    (preS : List (Outcome × State)) (preK : List (ContITree E R)) (hpre : preS.length = preK.length) :
    ∀ (i : Nat) (hi : i < S.length) (hi₀ : i < K₀.length) (hiK : i < Ks.length),
      ((S[i]'hi).1 = .unit ∧ K₀[i]'hi₀ = (Ks[i]'hiK) k) ∨
      (∃ (j : Nat) (hj : j < (preS ++ S.filter isNonUnitBranch).length) (hj' : j < (preK ++ ks).length),
        S[i]'hi = (preS ++ S.filter isNonUnitBranch)[j]'hj ∧ K₀[i]'hi₀ = (preK ++ ks)[j]'hj') := by
  induction S generalizing Ks ks K₀ preS preK with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    cases Ks with
    | nil => simp [assembleJoinContsITree] at h
    | cons K_i Ks =>
      simp only [assembleJoinContsITree] at h
      split at h
      · rename_i hr; simp only [Option.map_eq_some_iff] at h; obtain ⟨K₀', h', rfl⟩ := h
        have hf : ((r, Ω) :: rest).filter isNonUnitBranch = rest.filter isNonUnitBranch :=
          List.filter_cons_of_neg (by simp [isNonUnitBranch, eq_of_beq hr])
        intro i hi hi₀ hiK
        cases i with
        | zero => exact Or.inl ⟨eq_of_beq hr, rfl⟩
        | succ i' => simpa [hf] using ih h' preS preK hpre i' (by simpa using hi) (by simpa using hi₀) (by simpa using hiK)
      · rename_i hr
        cases ks with
        | nil => simp at h
        | cons k' ks' =>
          simp only [Option.map_eq_some_iff] at h; obtain ⟨K₀', h', rfl⟩ := h
          have hf : ((r, Ω) :: rest).filter isNonUnitBranch = (r, Ω) :: rest.filter isNonUnitBranch :=
            List.filter_cons_of_pos (by simpa [isNonUnitBranch] using hr)
          intro i hi hi₀ hiK
          cases i with
          | zero =>
            refine Or.inr ⟨preS.length, by simp [hf], by simp [hpre], ?_, ?_⟩
            · simp only [hf]; rw [List.getElem_append_right (Nat.le_refl _)]; simp
            · rw [List.getElem_append_right (by omega)]; simp [hpre]
          | succ i' =>
            simpa [hf] using ih h' (preS ++ [(r, Ω)]) (preK ++ [k']) (by simp [hpre]) i'
              (by simpa using hi) (by simpa using hi₀) (by simpa using hiK)

theorem symEvalStmtITree_join_of_assembleJoinContsITree {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {Ω : State} {s : Stmt} {S₀ : List (Outcome × State)} {R : Type}
    {K₀ : List (ContITree E R)} {k_out : ContITree E R} {Ω_J : State}
    {Ks : List (ContITreeT E R)} {k : ContITree E R} {ks : List (ContITree E R)}
    (heval : SymEvalStmtITree prog fnEnv Ω s S₀ K₀ k_out)
    (hKs : joinRelContsITree? Ω_J S₀ = some Ks)
    (hasm : assembleJoinContsITree k S₀ Ks ks = some K₀)
    (hunit : ∃ Ω_u, (Outcome.unit, Ω_u) ∈ S₀) :
    SymEvalStmtITree prog fnEnv Ω s ((.unit, Ω_J) :: S₀.filter isNonUnitBranch) (k :: ks) k_out := by
  obtain ⟨hlenKs, hrel⟩ := joinRelContsITree?_spec hKs
  obtain ⟨hlen₀, -, hlenks⟩ := assembleJoinContsITree_length hasm
  have hspec := assembleJoinContsITree_spec hasm [(.unit, Ω_J)] [k] rfl
  refine .join heval hlen₀.symm (by simp [hlenks]) ?_ ?_
  · intro i hi
    rcases hspec i hi (by omega) (by omega) with ⟨hu, hK⟩ | ⟨j, hj, hj', hS, hK⟩
    · refine ⟨0, by simp, by simp [hu], ?_⟩
      simp only [List.getElem_cons_zero]; rw [hK]; exact hrel i hi hu k
    · have hj₁ : j < ((Outcome.unit, Ω_J) :: S₀.filter isNonUnitBranch).length := hj
      have e₁ : ((Outcome.unit, Ω_J) :: S₀.filter isNonUnitBranch)[j]'hj₁ = S₀[i]'hi := by rw [hS]; rfl
      have e₂ : (k :: ks)[j]'(by simpa using hj') = K₀[i]'(by omega) := by rw [hK]; rfl
      refine ⟨j, hj₁, by rw [e₁], ?_⟩; rw [e₁, e₂]; exact .refl _ _
  · intro r Ω₁ hmem
    rcases List.mem_cons.mp hmem with hhd | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhd
      obtain ⟨Ω_u, hu⟩ := hunit; obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem hu
      have hr := hrel i hi (by rw [hiEq]) k; rw [hiEq] at hr; exact ⟨Ω_u, k, _, hu, hr⟩
    · exact ⟨Ω₁, k, k, (List.mem_filter.mp htl).1, .refl Ω₁ k⟩

def joinPlanITree? {E : Effect} {R : Type} (S : List (Outcome × State)) :
    Option (State × List (ContITreeT E R)) :=
  match unitStates S with
  | Ω₀ :: Ω₁ :: rest =>
    match joinStateList? Ω₀ (Ω₁ :: rest) with
    | some Ω_J => (joinRelContsITree? Ω_J S).map (fun Ks => (Ω_J, Ks))
    | none => none
  | _ => none

theorem joinPlanITree?_spec {E : Effect} {R : Type} {S : List (Outcome × State)} {Ω_J : State}
    {Ks : List (ContITreeT E R)}
    (h : joinPlanITree? S = some (Ω_J, Ks)) :
    joinRelContsITree? Ω_J S = some Ks ∧ ∃ Ω_u, (Outcome.unit, Ω_u) ∈ S := by
  unfold joinPlanITree? at h
  split at h <;> try contradiction
  rename_i Ω₀ Ω₁ rest hu
  split at h <;> try contradiction
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨Ks', hKs', rfl, rfl⟩ := h
  exact ⟨hKs', Ω₀, mem_of_mem_unitStates (by rw [hu]; exact List.mem_cons_self)⟩

def joinBranchesITree {E : Effect} {R : Type} (fixedAbs : List AbsId)
    (S : List (Outcome × State)) (F : BranchContI E R) :
    List (Outcome × State) × BranchContI E R :=
  if hasEarlyExitOrJump S then (S, F)
  else
    let S_p := postReorgJoinBranchesITree (E := E) (R := R) fixedAbs S
    match joinPlanITree? (E := E) (R := R) S_p with
    | some (Ω_J, Ks) =>
      ((.unit, Ω_J) :: S_p.filter isNonUnitBranch, fun K =>
        match K with
        | k :: ks =>
          match assembleJoinContsITree k S_p Ks ks with
          | some K₀ =>
            F (List.zipWith (fun (p : Outcome × State) k => (postReorgJoinBranchITree fixedAbs S p.1 p.2).2 k) S K₀)
          | none => none
        | [] => none)
    | none => (S, F)

theorem symEvalStmtITree_of_joinBranchesITree {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {fixedAbs : List AbsId} {Ω : State} {s : Stmt} {S : List (Outcome × State)} {R : Type}
    {F : BranchContI E R}
    {K : List (ContITree E R)} {k_out : ContITree E R}
    (heval : ∀ K k, F K = some k → SymEvalStmtITree prog fnEnv Ω s S K k)
    (hF : (joinBranchesITree fixedAbs S F).2 K = some k_out) :
    SymEvalStmtITree prog fnEnv Ω s (joinBranchesITree fixedAbs S F).1 K k_out := by
  unfold joinBranchesITree at hF ⊢
  by_cases hx : hasEarlyExitOrJump S = Bool.true
  · simp only [hx, ↓reduceIte] at hF ⊢; exact heval K k_out hF
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hF ⊢
    cases hp : joinPlanITree? (E := E) (R := R) (postReorgJoinBranchesITree (E := E) (R := R) fixedAbs S) with
    | none => simp only [hp] at hF ⊢; exact heval K k_out hF
    | some plan =>
      obtain ⟨Ω_J, Ks⟩ := plan; simp only [hp] at hF ⊢
      obtain ⟨hKs, hunit⟩ := joinPlanITree?_spec hp
      cases K with
      | nil => simp at hF
      | cons k ks =>
        simp only at hF; split at hF <;> try contradiction
        rename_i K₀ hasm
        have hlen := (assembleJoinContsITree_length hasm).1
        have h₂ := symEvalStmtITree_postReorg_map (prog := prog) (fnEnv := fnEnv)
          (reorgITree_postReorgJoinBranchITree fixedAbs S)
          (by rw [hlen]; simp [postReorgJoinBranchesITree]) (heval _ k_out hF)
        exact symEvalStmtITree_join_of_assembleJoinContsITree h₂ hKs hasm hunit

/-! ## Soundness Helpers for Multi-Path Evaluation -/

theorem symEvalStmtITree_reorgCont {E : Effect} {prog : Prog} {fnEnv : FnEnv E} {Ω Ω₁ : State}
    {R : Type} {K_r : ContITreeT E R} {s : Stmt} {S : List (Outcome × State)}
    {F' : BranchContI E R} {K : List (ContITree E R)} {k_out : ContITree E R}
    (hreorg : ∀ k, ReorgITree Ω Ω₁ k (K_r k))
    (heval : ∀ k', F' K = some k' → SymEvalStmtITree prog fnEnv Ω₁ s S K k')
    (hF : reorgContI K_r F' K = some k_out) :
    SymEvalStmtITree prog fnEnv Ω s S K k_out := by
  simp only [reorgContI, Option.map_eq_some_iff] at hF
  obtain ⟨k', hk', rfl⟩ := hF
  exact .reorg (hreorg k') (heval k' hk')

theorem symEvalStmtITree_output_of_stepOutput? {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {R : Type} {Ω Ω' : State} {p : Place} (h : stepOutput? Ω p = some Ω') (k : ContITree E R) :
    SymEvalStmtITree prog fnEnv Ω (.output p) [(.unit, Ω')] [k] k := by
  simp only [stepOutput?, withNat_eq] at h
  split at h <;> try contradiction
  rename_i v hrd
  split at h <;> try contradiction
  rename_i v' hcopy
  injection h with hEq; subst hEq
  exact .output (readPlace_of_readPlace? hrd) (copyVal_of_copyVal? hcopy)

theorem symEvalStmtITree_ite_symbolic {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt}
    {S₀ S₁ : List (Outcome × State)} {R : Type} {K : List (ContITree E R)} {k₀ k₁ : ContITree E R}
    {n : Nat} (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
    (heval₀ : SymEvalStmtITree prog fnEnv (Ω'.substSym σ .true) s₀ S₀ (K.take n) k₀)
    (heval₁ : SymEvalStmtITree prog fnEnv (Ω'.substSym σ .false) s₁ S₁ (K.drop n) k₁)
    (htys : Ω.envTypesPreserved Ω' = Bool.true) :
    SymEvalStmtITree prog fnEnv Ω (.ite op s₀ s₁) (S₀ ++ S₁) K
      (fun ρ => ITree.bind (translateOperandITree Ω op ρ) fun
        | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub) := by
  rw [(List.take_append_drop n K).symm]; exact .ifSymbolic hcond hsym heval₀ heval₁ htys

theorem symEvalStmtITree_matchSum_symbolic {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
    {S₀ S₁ : List (Outcome × State)} {R : Type} {K : List (ContITree E R)} {k₀ k₁ : ContITree E R}
    {n : Nat} (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (heval₀ : SymEvalStmtITree prog fnEnv (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ (K.take n) k₀)
    (heval₁ : SymEvalStmtITree prog fnEnv (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ (K.drop n) k₁) :
    SymEvalStmtITree prog fnEnv Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) K
      (fun ρ => ITree.bind (translatePlaceITree Ω p ρ) fun
        | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv) | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv) | _ => ITree.ub) := by
  rw [(List.take_append_drop n K).symm]; exact .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁

private def stripImmHole (Ω : State) (h₀ : Hole) : Hole :=
  match Ω.lookup h₀ with
  | some v₀ => stripSharedLoans Ω .imm h₀ v₀
  | none => h₀

private def expandSymSumInfo? (Ω : State) (p : Place) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) :
    Option (Hole × State × State × State × State) :=
  match resolvePlace? Ω .imm p with
  | some h₀ =>
    let h := stripImmHole Ω h₀
    match Ω.lookup h, Ω.update h (.left (Val.mkSym σ₀ τ₀) τ₁),
          Ω.update h (.right (Val.mkSym σ₁ τ₁) τ₀) with
    | some (.symB σ' (.sum τ₀' τ₁')), some Ω_mid₀, some Ω_mid₁ =>
      if σ' == σ && τ₀' == τ₀ && τ₁' == τ₁ &&
         !Ω.hasSym σ₀ && !Ω.hasSym σ₁ && decide (h.UniqueAbsIn Ω) &&
         (!h.insideAbs || h.insideSharedValue) then
        let Ω₀' := Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀
        let Ω₁' := Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁
        match readPlace? Ω₀' .imm p, readPlace? Ω₁' .imm p with
        | some v_l, some v_r =>
          match v_l.stripLoans, v_r.stripLoans with
          | .left _ _, .right _ _ => some (h, Ω_mid₀, Ω_mid₁, Ω₀', Ω₁')
          | _, _ => none
        | _, _ => none
      else none
    | _, _, _ => none
  | none => none

private theorem symEvalStmtITree_matchSum_symB {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {Ω Ω_mid₀ Ω_mid₁ Ω₀' Ω₁' : State} {h : Hole} {p : Place} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)} {R : Type}
    {K : List (ContITree E R)} {k₀ k₁ : ContITree E R} {n : Nat}
    (hinfo : expandSymSumInfo? Ω p σ σ₀ σ₁ τ₀ τ₁ = some (h, Ω_mid₀, Ω_mid₁, Ω₀', Ω₁'))
    (heval₀ : SymEvalStmtITree prog fnEnv Ω₀' s₀ S₀ (K.take n) k₀)
    (heval₁ : SymEvalStmtITree prog fnEnv Ω₁' s₁ S₁ (K.drop n) k₁) :
    SymEvalStmtITree prog fnEnv Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) K
      (applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁) := by
  simp only [expandSymSumInfo?] at hinfo
  split at hinfo <;> try contradiction
  split at hinfo <;> try contradiction
  rename_i σ' τ₀' τ₁' Ωm₀ Ωm₁ hlook hupd₀ hupd₁
  split at hinfo <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨hσ, hτ₀⟩, hτ₁⟩, hf₀⟩, hf₁⟩, huniq⟩, habsShr⟩
  subst hσ hτ₀ hτ₁
  split at hinfo <;> try contradiction
  rename_i v_l v_r hrd₀ hrd₁
  split at hinfo <;> try contradiction
  rename_i w₀ τ₁_l w₁ τ₀_r hstrip₀ hstrip₁
  injection hinfo with hEq
  have hh : _ = h := congrArg Prod.fst hEq
  have hm₀ : Ωm₀ = Ω_mid₀ := congrArg (fun x => x.2.1) hEq
  have hm₁ : Ωm₁ = Ω_mid₁ := congrArg (fun x => x.2.2.1) hEq
  have h0' : _ = Ω₀' := congrArg (fun x => x.2.2.2.1) hEq
  have h1' : _ = Ω₁' := congrArg (fun x => x.2.2.2.2) hEq
  subst hh hm₀ hm₁ h0' h1'
  rw [(List.take_append_drop n K).symm]
  exact .expandSymSum hlook (State.freshSym_of_hasSym_false hf₀)
    (State.freshSym_of_hasSym_false hf₁) hupd₀ hupd₁ huniq
    (.matchSum (readPlace_of_readPlace? hrd₀) (Or.inl ⟨w₀, τ₁_l, hstrip₀, rfl⟩) heval₀)
    (.matchSum (readPlace_of_readPlace? hrd₁) (Or.inr ⟨w₁, τ₀_r, hstrip₁, rfl⟩) heval₁)
    (fun habs => by
      rcases habsShr with hna | hsh
      · simp [hna] at habs
      · exact hsh)

private def expandSymSumAtHoleInfo? (Ω : State) (h : Hole) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) :
    Option (State × State × State × State) :=
  match Ω.lookup h, Ω.update h (.left (Val.mkSym σ₀ τ₀) τ₁),
        Ω.update h (.right (Val.mkSym σ₁ τ₁) τ₀) with
  | some (.symB σ' (.sum τ₀' τ₁')), some Ω_mid₀, some Ω_mid₁ =>
    if σ' == σ && τ₀' == τ₀ && τ₁' == τ₁ &&
       !Ω.hasSym σ₀ && !Ω.hasSym σ₁ && decide (h.UniqueAbsIn Ω) &&
       (!h.insideAbs || h.insideSharedValue) then
      some (Ω_mid₀, Ω_mid₁,
        Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀,
        Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁)
    else none
  | _, _, _ => none

private def holeRootIsRetVar (retVar : Var) : Hole → Bool
  | .id (.var x) => x == retVar
  | .step h _ => holeRootIsRetVar retVar h
  | _ => Bool.false

private def Val.hasSymBSum : Val → Bool
  | .symB _ (.sum _ _) => Bool.true
  | .pair v₀ v₁ => v₀.hasSymBSum || v₁.hasSymBSum
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.hasSymBSum
  | .symB _ _ | .lit _ | .rawPtr _ _ _ | .sym _ _ | .bot _ | .loanMut _ _
  | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => Bool.false

private def hasNonRetOuterEnvLoan (Ω : State) (retVar : Var) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any
    (fun (id, v) => id != .var retVar && (v.hasOuterLoan || v.hasSymBSum))

private def findBlockingSymSumInfo? (fixedAbs : List AbsId) (Ω : State)
    (skipRetVar? : Option Var := none) :
    Option (Hole × SymId × SymId × SymId × Ty × Ty × State × State × State × State) :=
  let blockingSyms := Ω.abs.flatMap fun A =>
    if !fixedAbs.contains A.absId then
      A.projs.filterMap fun p => if p.isProjLoans then some p.symId else none
    else []
  Ω.allHoles.findSome? fun h =>
    if skipRetVar?.any (fun rv => holeRootIsRetVar rv h) then none else
    match Ω.lookup h with
    | some (.symB σ (.sum τ₀ τ₁)) =>
      if blockingSyms.contains σ then
        withNat σ fun σ => withNat Ω.nextSym fun σ₀ => withNat (σ₀ + 1) fun σ₁ =>
        (expandSymSumAtHoleInfo? Ω h σ σ₀ σ₁ τ₀ τ₁).map fun (Ω_mid₀, Ω_mid₁, Ω₀', Ω₁') =>
          (h, σ, σ₀, σ₁, τ₀, τ₁, Ω_mid₀, Ω_mid₁, Ω₀', Ω₁')
      else none
    | _ => none

private theorem findBlockingSymSumInfo?_spec {fixedAbs : List AbsId} {Ω : State}
    {skipRetVar? : Option Var}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {Ω_mid₀ Ω_mid₁ Ω₀' Ω₁' : State}
    (hfind : findBlockingSymSumInfo? fixedAbs Ω skipRetVar? = some (h, σ, σ₀, σ₁, τ₀, τ₁, Ω_mid₀, Ω_mid₁, Ω₀', Ω₁')) :
    expandSymSumAtHoleInfo? Ω h σ σ₀ σ₁ τ₀ τ₁ = some (Ω_mid₀, Ω_mid₁, Ω₀', Ω₁') := by
  simp only [findBlockingSymSumInfo?] at hfind
  obtain ⟨_, w, _, _, hres, _⟩ := List.findSome?_eq_some_iff.mp hfind
  split at hres <;> try contradiction
  split at hres <;> try contradiction
  split at hres <;> try contradiction
  simp only [withNat_eq, Option.map_eq_some_iff] at hres
  obtain ⟨⟨m₀, m₁, o₀, o₁⟩, hinfo, hEq⟩ := hres
  have h1 : w = h := congrArg Prod.fst hEq
  have h2 : _ = σ := congrArg (fun x => x.2.1) hEq
  have h3 : _ = σ₀ := congrArg (fun x => x.2.2.1) hEq
  have h4 : _ = σ₁ := congrArg (fun x => x.2.2.2.1) hEq
  have h5 : _ = τ₀ := congrArg (fun x => x.2.2.2.2.1) hEq
  have h6 : _ = τ₁ := congrArg (fun x => x.2.2.2.2.2.1) hEq
  have h7 : m₀ = Ω_mid₀ := congrArg (fun x => x.2.2.2.2.2.2.1) hEq
  have h8 : m₁ = Ω_mid₁ := congrArg (fun x => x.2.2.2.2.2.2.2.1) hEq
  have h9 : o₀ = Ω₀' := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hEq
  have h10 : o₁ = Ω₁' := congrArg (fun x => x.2.2.2.2.2.2.2.2.2) hEq
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact hinfo

private theorem symEvalStmtITree_expandSymSum_atHole {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {Ω Ω_mid₀ Ω_mid₁ Ω₀' Ω₁' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {s : Stmt} {S₀ S₁ : List (Outcome × State)} {R : Type}
    {K : List (ContITree E R)} {k₀ k₁ : ContITree E R} {n : Nat}
    (hinfo : expandSymSumAtHoleInfo? Ω h σ σ₀ σ₁ τ₀ τ₁ = some (Ω_mid₀, Ω_mid₁, Ω₀', Ω₁'))
    (heval₀ : SymEvalStmtITree prog fnEnv Ω₀' s S₀ (K.take n) k₀)
    (heval₁ : SymEvalStmtITree prog fnEnv Ω₁' s S₁ (K.drop n) k₁) :
    SymEvalStmtITree prog fnEnv Ω s (S₀ ++ S₁) K
      (applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁) := by
  simp only [expandSymSumAtHoleInfo?] at hinfo
  split at hinfo <;> try contradiction
  rename_i σ' τ₀' τ₁' Ωm₀ Ωm₁ hlook hupd₀ hupd₁
  split at hinfo <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨hσ, hτ₀⟩, hτ₁⟩, hf₀⟩, hf₁⟩, huniq⟩, habsShr⟩
  subst hσ hτ₀ hτ₁
  injection hinfo with hEq
  have hm₀ : Ωm₀ = Ω_mid₀ := congrArg Prod.fst hEq
  have hm₁ : Ωm₁ = Ω_mid₁ := congrArg (fun x => x.2.1) hEq
  have h0' : _ = Ω₀' := congrArg (fun x => x.2.2.1) hEq
  have h1' : _ = Ω₁' := congrArg (fun x => x.2.2.2) hEq
  subst hm₀ hm₁ h0' h1'
  rw [(List.take_append_drop n K).symm]
  exact .expandSymSum hlook (State.freshSym_of_hasSym_false hf₀)
    (State.freshSym_of_hasSym_false hf₁) hupd₀ hupd₁ huniq heval₀ heval₁
    (fun habs => by
      rcases habsShr with hna | hsh
      · simp [hna] at habs
      · exact hsh)

private def expandSymSumFallbackITree? {E : Effect} {R : Type}
    (fixedAbs : List AbsId) (Ω : State)
    (next : State → Option (List (Outcome × State) × BranchContI E R))
    (skipRetVar? : Option Var := none) :
    Option (List (Outcome × State) × BranchContI E R) :=
  match findBlockingSymSumInfo? fixedAbs Ω skipRetVar? with
  | some (h_hole, σ, σ₀, σ₁, τ₀, τ₁, _Ω_mid₀, _Ω_mid₁, Ω₀', Ω₁') =>
    match next Ω₀', next Ω₁' with
    | some (S₀, F₀), some (S₁, F₁) =>
      some (joinBranchesITree fixedAbs (S₀ ++ S₁) (fun K =>
        match F₀ (K.take S₀.length), F₁ (K.drop S₀.length) with
        | some k₀, some k₁ => some (applyExpandSymSumITree Ω h_hole σ σ₀ σ₁ τ₀ τ₁ k₀ k₁)
        | _, _ => none))
    | _, _ => none
  | none => none

private theorem symEvalStmtITree_expandSymSumFallback {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {fixedAbs : List AbsId} {Ω : State} {s : Stmt} {R : Type}
    {next : State → Option (List (Outcome × State) × BranchContI E R)}
    {skipRetVar? : Option Var}
    {S : List (Outcome × State)} {F : BranchContI E R} {K : List (ContITree E R)} {k_out : ContITree E R}
    (hnext : ∀ Ω' S' F' K' k', next Ω' = some (S', F') → F' K' = some k' →
      SymEvalStmtITree prog fnEnv Ω' s S' K' k')
    (h : expandSymSumFallbackITree? fixedAbs Ω next skipRetVar? = some (S, F)) (hF : F K = some k_out) :
    SymEvalStmtITree prog fnEnv Ω s S K k_out := by
  simp only [expandSymSumFallbackITree?] at h
  split at h <;> try contradiction
  rename_i h_hole σ σ₀ σ₁ τ₀ τ₁ Ω_mid₀ Ω_mid₁ Ω₀' Ω₁' hfind
  split at h <;> try contradiction
  rename_i S₀ F₀ S₁ F₁ h₀ h₁
  injection h with hEq
  obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
  refine symEvalStmtITree_of_joinBranchesITree (fun K k hF => ?_) hF
  split at hF <;> try contradiction
  rename_i k₀ k₁ hk₀ hk₁
  injection hF with hEq; subst hEq
  exact symEvalStmtITree_expandSymSum_atHole (findBlockingSymSumInfo?_spec hfind)
    (hnext Ω₀' S₀ F₀ _ k₀ h₀ hk₀) (hnext Ω₁' S₁ F₁ _ k₁ h₁ hk₁)

def tryReorgStmtITree? {E : Effect} {R : Type}
    (policy : State → Stmt → Option (List ReorgStep))
    (fixedAbs : List AbsId) (Ω : State) (s : Stmt) (retVar : Var)
    (prog : Prog := []) :
    Option (State × ContITreeT E R) :=
  match policy Ω s with
  | some steps =>
    if steps.isEmpty then reorgAutoITree? fixedAbs Ω s retVar prog
    else (reorgStepsITree? Ω steps).orElse (fun _ => reorgAutoITree? fixedAbs Ω s retVar prog)
  | none => reorgAutoITree? fixedAbs Ω s retVar prog

theorem reorgITree_of_tryReorgStmtITree? {E : Effect} {R : Type}
    {policy : State → Stmt → Option (List ReorgStep)} {fixedAbs : List AbsId}
    {Ω Ω' : State} {s : Stmt} {retVar : Var} {prog : Prog} {K : ContITreeT E R}
    (h : tryReorgStmtITree? policy fixedAbs Ω s retVar prog = some (Ω', K)) (k : ContITree E R) :
    ReorgITree Ω Ω' k (K k) := by
  unfold tryReorgStmtITree? at h
  cases hp : policy Ω s with
  | none => rw [hp] at h; exact reorgITree_of_reorgAutoITree? h k
  | some steps =>
    rw [hp] at h
    by_cases hemp : steps.isEmpty = Bool.true
    · simp only [hemp, ↓reduceIte] at h; exact reorgITree_of_reorgAutoITree? h k
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : reorgStepsITree? (E := E) (R := R) Ω steps with
      | some p => rw [hs] at h; simp only [Option.orElse, Option.some.injEq] at h; subst h; exact reorgITree_of_reorgStepsITree? hs k
      | none => rw [hs] at h; simp only [Option.orElse] at h; exact reorgITree_of_reorgAutoITree? h k

def reorgRetryITree? {E : Effect} {R : Type}
    (policy : State → Stmt → Option (List ReorgStep))
    (fixedAbs : List AbsId) (Ω : State) (s : Stmt) (retVar : Var)
    (next : State → Option (List (Outcome × State) × BranchContI E R))
    (prog : Prog := []) :
    Option (List (Outcome × State) × BranchContI E R) :=
  match tryReorgStmtITree? (E := E) (R := R) policy fixedAbs Ω s retVar prog with
  | some (Ω₁, K_r) => (next Ω₁).map (fun (S', F') => (S', reorgContI K_r F'))
  | none => none

theorem symEvalStmtITree_reorgRetry {E : Effect} {prog p_reorg : Prog} {fnEnv : FnEnv E}
    {policy : State → Stmt → Option (List ReorgStep)} {fixedAbs : List AbsId}
    {Ω : State} {s : Stmt} {retVar : Var} {R : Type}
    {next : State → Option (List (Outcome × State) × BranchContI E R)}
    {S : List (Outcome × State)} {F : BranchContI E R} {K : List (ContITree E R)} {k_out : ContITree E R}
    (hnext : ∀ Ω₁ S' F', next Ω₁ = some (S', F') → ∀ k', F' K = some k' →
      SymEvalStmtITree prog fnEnv Ω₁ s S' K k')
    (h : reorgRetryITree? policy fixedAbs Ω s retVar next p_reorg = some (S, F))
    (hF : F K = some k_out) :
    SymEvalStmtITree prog fnEnv Ω s S K k_out := by
  simp only [reorgRetryITree?] at h
  split at h <;> try contradiction
  rename_i Ω₁ K_r hreorg
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨S', F'⟩, hS', rfl, rfl⟩ := h
  exact symEvalStmtITree_reorgCont (reorgITree_of_tryReorgStmtITree? hreorg) (hnext Ω₁ S' F' hS') hF

def evalStmtWithPolicyITree? {E : Effect}
    (policy : State → Stmt → Option (List ReorgStep)) (fixedAbs : List AbsId) :
    (fuel : Nat) → Prog → FnEnv E → ∀ {R : Type}, State → Stmt → Var →
      (calleeMayUnwind : FunName → Bool := fun _ => Bool.false) →
      Option (List (Outcome × State) × BranchContI E R)
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, prog, fnEnv, R, Ω, s, retVar, calleeMayUnwind =>
    match s with
    | .skip => some ([(.unit, Ω)], singleContI (fun k => k))
    | .abort => some ([], abortContI)
    | .panic =>
      match tryReorgStmtITree? policy fixedAbs Ω .panic retVar with
      | some (Ω₁, K_r) =>
        (evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω₁ .panic retVar calleeMayUnwind).map
          fun (S', F') => (S', reorgContI K_r F')
      | none =>
        (if hasNonRetOuterEnvLoan Ω "" then
          expandSymSumFallbackITree? fixedAbs Ω (fun Ω' =>
            evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω' .panic retVar calleeMayUnwind)
            (skipRetVar? := none)
         else none).orElse fun _ =>
          some ([(.panic, Ω)], singleContI (fun k => k))
    | .brk i => some ([(.brk i, Ω)], singleContI (fun k => k))
    | .cont i => some ([(.cont i, Ω)], singleContI (fun k => k))
    | .ret =>
      match tryReorgStmtITree? policy fixedAbs Ω .ret retVar with
      | some (Ω₁, K_r) =>
        (evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω₁ .ret retVar calleeMayUnwind).map
          fun (S', F') => (S', reorgContI K_r F')
      | none =>
        (if hasNonRetOuterEnvLoan Ω retVar then
          expandSymSumFallbackITree? fixedAbs Ω (fun Ω' =>
            evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω' .ret retVar calleeMayUnwind)
            (skipRetVar? := some retVar)
         else none).orElse fun _ =>
          some ([(.ret, Ω)], singleContI (fun k => k))
    | .seq s₀ s₁ =>
      match evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω s₀ retVar calleeMayUnwind with
      | some (S₀, F₀) =>
        (evalContAutoITree?
          (fun Ω' => evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω' s₁ retVar calleeMayUnwind)
          S₀).map
          fun (S, Fc) => (S, fun K => (Fc K).bind F₀)
      | none => none
    | .assign p rv =>
      match stepAssignITree? Ω p rv with
      | some (Ω', K_a) => some ([(.unit, Ω')], singleContI K_a)
      | none =>
        match reorgRetryITree? policy fixedAbs Ω (.assign p rv) retVar fun Ω₁ =>
            evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω₁ (.assign p rv) retVar calleeMayUnwind with
        | some res => some res
        | none => expandSymSumFallbackITree? fixedAbs Ω fun Ω' =>
            evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω' (.assign p rv) retVar calleeMayUnwind
    | .output p =>
      match stepOutput? Ω p with
      | some Ω' => some ([(.unit, Ω')], singleContI (fun k => k))
      | none =>
        match reorgRetryITree? policy fixedAbs Ω (.output p) retVar fun Ω₁ =>
            evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω₁ (.output p) retVar calleeMayUnwind with
        | some res => some res
        | none => expandSymSumFallbackITree? fixedAbs Ω fun Ω' =>
            evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω' (.output p) retVar calleeMayUnwind
    | .call dest fnName args onUnwind =>
      let sCall := Stmt.call dest fnName args onUnwind
      if calleeMayUnwind fnName then
        match stepCallWithPanicCoreITree? prog fnEnv Ω dest fnName args with
        | some (Ω_ok, Ω_unw, combine) =>
          let unwRetVar := if onUnwind.mayReturn then retVar else ""
          match evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω_unw onUnwind unwRetVar calleeMayUnwind with
          | some (S_unw, F_unw) =>
            let S_raw := (.unit, Ω_ok) :: S_unw
            let F_raw := callWithPanicContI combine S_unw.length F_unw
            some (if S_unw.any (fun p => p.1 == .unit) then joinBranchesITree fixedAbs S_raw F_raw else (S_raw, F_raw))
          | none => none
        | none =>
          match reorgRetryITree? policy fixedAbs Ω sCall retVar
              (fun Ω₁ => evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω₁ sCall retVar calleeMayUnwind)
              prog with
          | some res => some res
          | none => expandSymSumFallbackITree? fixedAbs Ω fun Ω' =>
              evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω' sCall retVar calleeMayUnwind
      else
        match stepCallWithSplitProjITree? prog fnEnv Ω dest fnName args with
        | some (Ω', K_c) => some ([(.unit, Ω')], singleContI K_c)
        | none =>
          match reorgRetryITree? policy fixedAbs Ω sCall retVar
              (fun Ω₁ => evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω₁ sCall retVar calleeMayUnwind)
              prog with
          | some res => some res
          | none => expandSymSumFallbackITree? fixedAbs Ω fun Ω' =>
              evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω' sCall retVar calleeMayUnwind
    | .ite cond s₀ s₁ =>
      withNat Ω.nextSym fun σ_next =>
      match evalOp? Ω σ_next cond with
      | some (v, Ω') =>
        if Ω.envTypesPreserved Ω' then
          match v with
          | .lit (.bool Bool.true) =>
            evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω' s₀ retVar calleeMayUnwind
          | .lit (.bool Bool.false) =>
            evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω' s₁ retVar calleeMayUnwind
          | _ =>
            match v.stripLoans with
            | .sym σ .bool =>
              withNat σ fun σ =>
              match evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) (Ω'.substSymFast σ .true) s₀ retVar calleeMayUnwind,
                    evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) (Ω'.substSymFast σ .false) s₁ retVar calleeMayUnwind with
              | some (S₀, F₀), some (S₁, F₁) =>
                some (joinBranchesITree fixedAbs (S₀ ++ S₁) (fun K =>
                  match F₀ (K.take S₀.length), F₁ (K.drop S₀.length) with
                  | some k₀, some k₁ =>
                    some (fun ρ => ITree.bind (translateOperandITree Ω cond ρ) fun
                      | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub)
                  | _, _ => none))
              | _, _ => none
            | _ => none
        else none
      | none => reorgRetryITree? policy fixedAbs Ω (.ite cond s₀ s₁) retVar fun Ω₁ =>
          evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω₁ (.ite cond s₀ s₁) retVar calleeMayUnwind
    | .matchSum p s₀ s₁ =>
      match readPlace? Ω .imm p with
      | some v =>
        match v.stripLoans with
        | .left _ _ => evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω s₀ retVar calleeMayUnwind
        | .right _ _ => evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω s₁ retVar calleeMayUnwind
        | .sym σ (.sum τ₀ τ₁) =>
          withNat σ fun σ => withNat Ω.nextSym fun σ₀ => withNat (σ₀ + 1) fun σ₁ =>
          if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ then
            match evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) (Ω.substSymFast σ (.left (.sym σ₀ τ₀) τ₁)) s₀ retVar calleeMayUnwind,
                  evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) (Ω.substSymFast σ (.right (.sym σ₁ τ₁) τ₀)) s₁ retVar calleeMayUnwind with
            | some (S₀, F₀), some (S₁, F₁) =>
              some (joinBranchesITree fixedAbs (S₀ ++ S₁) (fun K =>
                match F₀ (K.take S₀.length), F₁ (K.drop S₀.length) with
                | some k₀, some k₁ =>
                  some (fun ρ => ITree.bind (translatePlaceITree Ω p ρ) fun
                    | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv) | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv) | _ => ITree.ub)
                | _, _ => none))
            | _, _ => none
          else none
        | .symB σ (.sum τ₀ τ₁) =>
          withNat σ fun σ => withNat Ω.nextSym fun σ₀ => withNat (σ₀ + 1) fun σ₁ =>
          match expandSymSumInfo? Ω p σ σ₀ σ₁ τ₀ τ₁ with
          | some (h_hole, _Ω_mid₀, _Ω_mid₁, Ω₀', Ω₁') =>
            match evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω₀' s₀ retVar calleeMayUnwind,
                  evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω₁' s₁ retVar calleeMayUnwind with
            | some (S₀, F₀), some (S₁, F₁) =>
              some (joinBranchesITree fixedAbs (S₀ ++ S₁) (fun K =>
                match F₀ (K.take S₀.length), F₁ (K.drop S₀.length) with
                | some k₀, some k₁ => some (applyExpandSymSumITree Ω h_hole σ σ₀ σ₁ τ₀ τ₁ k₀ k₁)
                | _, _ => none))
            | _, _ => none
          | none => none
        | _ => reorgRetryITree? policy fixedAbs Ω (.matchSum p s₀ s₁) retVar fun Ω₁ =>
            evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω₁ (.matchSum p s₀ s₁) retVar calleeMayUnwind
      | none => reorgRetryITree? policy fixedAbs Ω (.matchSum p s₀ s₁) retVar fun Ω₁ =>
          evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω₁ (.matchSum p s₀ s₁) retVar calleeMayUnwind
    | .loop body =>
      let R_loop := SemEnv E ⊕ (Nat × SemEnv E)
      match synthesizeLoopInvariant? fixedAbs
              (fun Ω_c => (evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R_loop) Ω_c body retVar calleeMayUnwind).map
                (fun (S_b, _) => S_b.map (fun p => (p.1, (postReorgLoopBranchITree (E := E) (R := R_loop) fixedAbs Ω p.1 p.2).1)))) Ω with
      | some (Ω_inv, steps_init) =>
        match stateRelToTargetITree? Ω steps_init Ω_inv with
        | some K_init =>
          match evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R_loop) Ω_inv body retVar calleeMayUnwind with
          | some (S_body_raw, F_body) =>
            let botVars := Ω.botVars
            let keepLoans := Ω.allLoansInNamedVars.filter (fun ℓ => !Ω.hasBorrowShrRes ℓ)
            let g := fun r Ω' => postReorgLoopBranchCoreITree (E := E) (R := R_loop) fixedAbs botVars keepLoans r Ω'
            let S_reorg := S_body_raw.map (fun p => (p.1, g p.1 p.2))
            let S_body := S_reorg.map (fun q => (q.1, q.2.1))
            let K_reorg := S_reorg.map (fun q => q.2.2)
            let exit_branches := S_body.filter isExitBranch
            let relCont : State → Option (ContITreeT E R_loop) := fun Ω_body =>
              (stateRelToTargetITree? Ω_body
                (solveLoopContSteps Ω_inv Ω_body (fastLoopContSteps fixedAbs Ω Ω_inv Ω_body)) Ω_inv).orElse
                fun _ => stateRelWithJoinITree? Ω_body Ω_inv
            match loopBodyContsITree Ω_inv relCont S_body 0, evalLoopContAuto? exit_branches with
            | some K_body, some S =>
              some (S, fun K =>
                if K.length == exit_branches.length then
                  (F_body (List.zipWith (fun Kr k => Kr k) K_reorg K_body)).map fun k_body =>
                    K_init (fun ρ => buildLoopITree k_body K (ρ.restrictToState Ω_inv))
                else none)
            | _, _ => none
          | none => none
        | none => none
      | none => none

def evalStmtAutoITree? {E : Effect} (fixedAbs : List AbsId) (fuel : Nat) (prog : Prog)
    (fnEnv : FnEnv E) {R : Type} (Ω : State) (s : Stmt) (retVar : Var)
    (calleeMayUnwind : FunName → Bool := fun _ => Bool.false) :
    Option (List (Outcome × State) × BranchContI E R) :=
  evalStmtWithPolicyITree? (fun _ _ => none) fixedAbs fuel prog fnEnv Ω s retVar calleeMayUnwind

theorem symEvalStmtITree_of_evalStmtWithPolicyITree? {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {fixedAbs : List AbsId}
    {fuel : Nat} {prog : Prog} {fnEnv : FnEnv E} {retVar : Var}
    {calleeMayUnwind : FunName → Bool} {R : Type}
    {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} {F : BranchContI E R}
    {K : List (ContITree E R)} {k_out : ContITree E R}
    (h : evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv Ω s retVar calleeMayUnwind = some (S, F))
    (hF : F K = some k_out) :
    SymEvalStmtITree prog fnEnv Ω s S K k_out := by
  induction fuel generalizing R retVar Ω s S F K k_out with
  | zero => simp [evalStmtWithPolicyITree?] at h
  | succ fuel ih =>
    cases s with
    | skip =>
      simp only [evalStmtWithPolicyITree?] at h; injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact .skip Ω k
    | abort =>
      simp only [evalStmtWithPolicyITree?] at h; injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := abortContI_eq_some hF; exact .abort Ω
    | panic =>
      simp only [evalStmtWithPolicyITree?] at h
      split at h
      · rename_i Ω₁ K_r hreorg
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨S', F'⟩, hnext, rfl, rfl⟩ := h
        exact symEvalStmtITree_reorgCont (reorgITree_of_tryReorgStmtITree? hreorg) (fun _ hk' => ih hnext hk') hF
      · cases hfb : (if hasNonRetOuterEnvLoan Ω "" then
            expandSymSumFallbackITree? fixedAbs Ω (fun Ω' =>
              evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω' .panic retVar calleeMayUnwind)
              (skipRetVar? := none)
          else none) with
        | some p =>
          rw [hfb] at h
          simp only [Option.orElse, Option.some.injEq] at h
          subst h
          split at hfb
          · exact symEvalStmtITree_expandSymSumFallback (fun _ _ _ _ _ hnext hk' => ih hnext hk') hfb hF
          · cases hfb
        | none =>
          rw [hfb] at h
          simp only [Option.orElse] at h
          injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
          obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact .panic Ω k
    | brk i =>
      simp only [evalStmtWithPolicyITree?] at h; injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact .brk Ω i k
    | cont i =>
      simp only [evalStmtWithPolicyITree?] at h; injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact .cont Ω i k
    | ret =>
      simp only [evalStmtWithPolicyITree?] at h
      split at h
      · rename_i Ω₁ K_r hreorg
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨S', F'⟩, hnext, rfl, rfl⟩ := h
        exact symEvalStmtITree_reorgCont (reorgITree_of_tryReorgStmtITree? hreorg) (fun _ hk' => ih hnext hk') hF
      · cases hfb : (if hasNonRetOuterEnvLoan Ω retVar then
            expandSymSumFallbackITree? fixedAbs Ω (fun Ω' =>
              evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := R) Ω' .ret retVar calleeMayUnwind)
              (skipRetVar? := some retVar)
          else none) with
        | some p =>
          rw [hfb] at h
          simp only [Option.orElse, Option.some.injEq] at h
          subst h
          split at hfb
          · exact symEvalStmtITree_expandSymSumFallback (fun _ _ _ _ _ hnext hk' => ih hnext hk') hfb hF
          · cases hfb
        | none =>
          rw [hfb] at h
          simp only [Option.orElse] at h
          injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
          obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact .ret Ω k
    | seq s₀ s₁ =>
      simp only [evalStmtWithPolicyITree?] at h
      split at h <;> try contradiction
      rename_i S₀ F₀ hs₀
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨S', Fc⟩, hcont, rfl, rfl⟩ := h
      simp only [Option.bind_eq_some_iff] at hF
      obtain ⟨K₀, hK₀, hF₀⟩ := hF
      exact .seq (ih hs₀ hF₀)
        (symEvalContITree_of_evalContAutoITree? (fun _ _ _ _ _ h₁ hk => ih h₁ hk) hcont hK₀)
    | assign p rv =>
      simp only [evalStmtWithPolicyITree?] at h
      split at h
      · rename_i Ω' K_a hstep
        injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
        obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact symEvalStmtITree_assign_of_stepAssignITree? hstep k
      · split at h
        · injection h with hEq; subst hEq
          rename_i hreorg
          exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') hreorg hF
        · exact symEvalStmtITree_expandSymSumFallback (fun _ _ _ _ _ hnext hk' => ih hnext hk') h hF
    | output p =>
      simp only [evalStmtWithPolicyITree?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
        obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact symEvalStmtITree_output_of_stepOutput? hstep k
      · split at h
        · injection h with hEq; subst hEq
          rename_i hreorg
          exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') hreorg hF
        · exact symEvalStmtITree_expandSymSumFallback (fun _ _ _ _ _ hnext hk' => ih hnext hk') h hF
    | callUnwind dest fnName args onUnwind =>
      simp only [evalStmtWithPolicyITree?] at h
      split at h
      · split at h
        · rename_i _ Ω_ok Ω_unw combine hstep
          split at h <;> try contradiction
          rename_i S_unw F_unw hunw
          injection h with hEq
          have hraw : ∀ K' k',
              callWithPanicContI combine S_unw.length F_unw K' = some k' →
              SymEvalStmtITree prog fnEnv Ω (.call dest fnName args onUnwind)
                ((.unit, Ω_ok) :: S_unw) K' k' := by
            intro K' k' hk'
            obtain ⟨k_ok, K_unw, k_unw, rfl, hlen_unw, hF_unw, rfl⟩ := callWithPanicContI_eq_some hk'
            exact symEvalStmtITree_callWithPanic_of_stepCallWithPanicCoreITree?
              hstep (ih hunw hF_unw) hlen_unw.symm
          split at hEq
          · obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
            exact symEvalStmtITree_of_joinBranchesITree hraw hF
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq.symm
            exact hraw K k_out hF
        · split at h
          · injection h with hEq; subst hEq
            rename_i hreorg
            exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') hreorg hF
          · exact symEvalStmtITree_expandSymSumFallback (fun _ _ _ _ _ hnext hk' => ih hnext hk') h hF
      · split at h
        · rename_i _ Ω' K_c hstep
          injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
          obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]
          exact symEvalStmtITree_call_of_stepCallWithSplitProjITree? hstep k
        · split at h
          · injection h with hEq; subst hEq
            rename_i hreorg
            exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') hreorg hF
          · exact symEvalStmtITree_expandSymSumFallback (fun _ _ _ _ _ hnext hk' => ih hnext hk') h hF
    | ite cond s₀ s₁ =>
      simp only [evalStmtWithPolicyITree?, withNat_eq] at h
      split at h
      · rename_i v Ω' hcond
        split at h <;> try contradiction
        rename_i htys
        split at h
        · exact .ifTrue (evalOp_of_evalOp? hcond) (ih h hF) htys
        · exact .ifFalse (evalOp_of_evalOp? hcond) (ih h hF) htys
        · split at h <;> try contradiction
          rename_i σ hstrip
          split at h <;> try contradiction
          rename_i S₀ F₀ S₁ F₁ hs₀ hs₁
          injection h with hEq
          obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
          refine symEvalStmtITree_of_joinBranchesITree (fun K k hF => ?_) hF
          split at hF <;> try contradiction
          rename_i k₀ k₁ hk₀ hk₁
          injection hF with hEq; subst hEq
          have hs₀' := ih hs₀ hk₀; have hs₁' := ih hs₁ hk₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact symEvalStmtITree_ite_symbolic (evalOp_of_evalOp? hcond) hstrip hs₀' hs₁' htys
      · exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') h hF
    | matchSum p s₀ s₁ =>
      simp only [evalStmtWithPolicyITree?, withNat_eq] at h
      split at h
      · rename_i v hrd
        split at h
        · rename_i v' τ₁ hstrip
          exact .matchSum (readPlace_of_readPlace? hrd) (Or.inl ⟨v', τ₁, hstrip, rfl⟩) (ih h hF)
        · rename_i v' τ₀ hstrip
          exact .matchSum (readPlace_of_readPlace? hrd) (Or.inr ⟨v', τ₀, hstrip, rfl⟩) (ih h hF)
        · rename_i σ τ₀ τ₁ hstrip
          split at h <;> try contradiction
          rename_i hfresh
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfresh
          split at h <;> try contradiction
          rename_i S₀ F₀ S₁ F₁ hs₀ hs₁
          injection h with hEq
          obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
          refine symEvalStmtITree_of_joinBranchesITree (fun K k hF => ?_) hF
          split at hF <;> try contradiction
          rename_i k₀ k₁ hk₀ hk₁
          injection hF with hEq; subst hEq
          have hs₀' := ih hs₀ hk₀; have hs₁' := ih hs₁ hk₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact symEvalStmtITree_matchSum_symbolic (readPlace_of_readPlace? hrd) hstrip
            (State.freshSym_of_hasSym_false hfresh.1) (State.freshSym_of_hasSym_false hfresh.2) hs₀' hs₁'
        · rename_i σ τ₀ τ₁ hstrip
          split at h <;> try contradiction
          rename_i h_hole Ω_mid₀ Ω_mid₁ Ω₀' Ω₁' hinfo
          split at h <;> try contradiction
          rename_i S₀ F₀ S₁ F₁ hs₀ hs₁
          injection h with hEq
          obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
          refine symEvalStmtITree_of_joinBranchesITree (fun K k hF => ?_) hF
          split at hF <;> try contradiction
          rename_i k₀ k₁ hk₀ hk₁
          injection hF with hEq; subst hEq
          exact symEvalStmtITree_matchSum_symB hinfo (ih hs₀ hk₀) (ih hs₁ hk₁)
        · exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') h hF
      · exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') h hF
    | loop body =>
      simp only [evalStmtWithPolicyITree?] at h
      split at h <;> try contradiction
      rename_i Ω_inv steps_init _
      split at h <;> try contradiction
      rename_i K_init hinit
      split at h <;> try contradiction
      rename_i S_body_raw F_body hbody
      have hSb : (S_body_raw.map (fun p => (p.1, postReorgLoopBranchCoreITree (E := E) (R := SemEnv E ⊕ (Nat × SemEnv E))
            fixedAbs Ω.botVars (Ω.allLoansInNamedVars.filter (fun ℓ => !Ω.hasBorrowShrRes ℓ)) p.1 p.2))).map
            (fun q => (q.1, q.2.1)) =
          S_body_raw.map (fun p => (p.1, (postReorgLoopBranchCoreITree (E := E) (R := SemEnv E ⊕ (Nat × SemEnv E))
            fixedAbs Ω.botVars (Ω.allLoansInNamedVars.filter (fun ℓ => !Ω.hasBorrowShrRes ℓ)) p.1 p.2).1)) := by
        simp [List.map_map, Function.comp_def]
      have hKr : (S_body_raw.map (fun p => (p.1, postReorgLoopBranchCoreITree (E := E) (R := SemEnv E ⊕ (Nat × SemEnv E))
            fixedAbs Ω.botVars (Ω.allLoansInNamedVars.filter (fun ℓ => !Ω.hasBorrowShrRes ℓ)) p.1 p.2))).map
            (fun q => q.2.2) =
          S_body_raw.map (fun p => (postReorgLoopBranchCoreITree (E := E) (R := SemEnv E ⊕ (Nat × SemEnv E))
            fixedAbs Ω.botVars (Ω.allLoansInNamedVars.filter (fun ℓ => !Ω.hasBorrowShrRes ℓ)) p.1 p.2).2) := by
        simp [List.map_map, Function.comp_def]
      rw [hSb] at h
      split at h <;> try contradiction
      rename_i K_body S_out hK_body hloopCont
      injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      simp only at hF
      split at hF <;> try contradiction
      rename_i hlenK
      simp only [Option.map_eq_some_iff] at hF
      obtain ⟨k_body, hk_body, rfl⟩ := hF
      simp only [beq_iff_eq] at hlenK
      rw [hKr, list_zipWith_apply_map] at hk_body
      have hbody' := symEvalStmtITree_postReorg_map (prog := prog) (fnEnv := fnEnv)
        (reorgITree_postReorgLoopBranchCoreITree fixedAbs Ω.botVars
          (Ω.allLoansInNamedVars.filter (fun ℓ => !Ω.hasBorrowShrRes ℓ)))
        (by rw [loopBodyContsITree_length hK_body, List.length_map]) (ih hbody hk_body)
      refine .loopFixpoint (stateRelITree_of_stateRelToTargetITree? hinit _) hbody'
        (loopBodyContsITree_length hK_body).symm ?_ (fun _ _ hmem => (List.mem_filter.mp hmem).1)
        (symEvalLoopContITree_of_evalLoopContAuto? hloopCont hlenK)
      exact loopBodyContsITree_spec (fun Ω_b K_c hc k => by
        cases h₁ : stateRelToTargetITree? (E := E) (R := SemEnv E ⊕ (Nat × SemEnv E)) Ω_b
            (solveLoopContSteps Ω_inv Ω_b (fastLoopContSteps fixedAbs Ω Ω_inv Ω_b)) Ω_inv with
        | some K' => rw [h₁] at hc; simp only [Option.orElse, Option.some.injEq] at hc; subst hc; exact stateRelITree_of_stateRelToTargetITree? h₁ k
        | none => rw [h₁] at hc; simp only [Option.orElse] at hc; exact stateRelITree_of_stateRelWithJoinITree? hc k)
        hK_body [] rfl _ rfl

theorem symEvalStmtITree_of_evalStmtAutoITree? {E : Effect} {fixedAbs : List AbsId}
    {fuel : Nat} {prog : Prog} {fnEnv : FnEnv E} {retVar : Var} {R : Type}
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {F : BranchContI E R}
    {K : List (ContITree E R)} {k_out : ContITree E R}
    (h : evalStmtAutoITree? fixedAbs fuel prog fnEnv Ω s retVar = some (S, F))
    (hF : F K = some k_out) :
    SymEvalStmtITree prog fnEnv Ω s S K k_out :=
  symEvalStmtITree_of_evalStmtWithPolicyITree? h hF

/-! ## Function-Level Translation (`BorrowChecksSem` & `BorrowChecksITree`) -/

/-- Compute the flat Stage-1a target symbolic state `(v_out, Ω₁)` for a `.ret` branch `Ω'`. -/
def finalFlatStateAuto? (fd : FunDecl) (Ω₀ Ω' : State) : Option (Val × State) :=
  if fd.nestedInnerRegions.isEmpty && !fd.regions.contains staticRegion &&
     fd.retTy.staticShapeOk then
    withNat (max Ω₀.nextSym Ω'.nextSym) fun σ₀ =>
    withNat (max Ω₀.nextLoan Ω'.nextLoan) fun ℓ₀ =>
    match projOutputVal? Ω₀ σ₀ ℓ₀ fd.retTy, projOutputVal? Ω' σ₀ ℓ₀ fd.retTy with
    | some v_out, some v_out' =>
      if v_out == v_out' then
        let A_out_ret := projOutputAbs σ₀ ℓ₀ fd.retTy
        let staticOutId := pickStaticOutId fd.regions Ω'
        let A_sig : List RegionAbs :=
          (fd.regions.zip fd.regions).map (fun (id, ρ) =>
            { absId := id
              regions := [ρ]
              vals := (A_out_ret ρ).1 ++ (fd.extAbs ρ).1
              projs := (A_out_ret ρ).2 ++ (fd.extAbs ρ).2
              noPureShr := !fd.isPureShrCallee }) ++
          mkStaticOutAbs staticOutId (A_out_ret staticRegion).1
        some (v_out, fd.finalSymState v_out A_sig)
      else none
    | _, _ => none
  else none

theorem finalSym_of_finalFlatStateAuto? {fd : FunDecl} {Ω₀ Ω' : State} {v_out : Val} {Ω₁ : State}
    (h : finalFlatStateAuto? fd Ω₀ Ω' = some (v_out, Ω₁))
    (houtlives : fd.outlives = [] := by decide) :
    FinalSym fd fd.regions fd.extAbs Ω₀ Ω' Ω₁ := by
  simp only [finalFlatStateAuto?, withNat_eq] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hcond
  rcases hcond with ⟨⟨hnested, hnoSt⟩, hretShape⟩
  split at h <;> try contradiction
  rename_i v₀ v₁ hout₀ hout'
  split at h <;> try contradiction
  rename_i hbeq
  have hv_eq : v₀ = v₁ := eq_of_beq hbeq
  subst hv_eq
  injection h with hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  exact .mk (projOutput_of_projOutputVal? hout₀) (projOutput_of_projOutputVal? hout') rfl
    hnested houtlives (pickStaticOutId_not_mem fd.regions Ω') hnoSt hretShape

def checkBranchITree? {E : Effect} (fd : FunDecl) (Ω₀ : State) :
    Outcome × State → Option (ContITree E (FnOutcome E))
  | (.panic, Ω') =>
    match finalFlatPanicStateAuto? fd Ω₀ Ω' with
    | some Ω₁_p =>
      (stateRelWithJoinITree? Ω' Ω₁_p).map fun K =>
        K (finalContPanicITree fd fd.regions)
    | none => none
  | (.ret, Ω') =>
    match finalFlatStateAuto? fd Ω₀ Ω' with
    | some (_, Ω₁) =>
      (stateRelWithJoinITree? Ω' Ω₁).map fun K =>
        K (finalContITree fd fd.regions)
    | none => none
  | _ => none

theorem branch_ok_of_checkBranchITree? {E : Effect} {fd : FunDecl} {Ω₀ : State}
    {res : Outcome × State}
    {k : ContITree E (FnOutcome E)}
    (h : checkBranchITree? fd Ω₀ res = some k)
    (houtlives : fd.outlives = [] := by decide) :
    (∃ Ω' Ω₁_p, res = (.panic, Ω') ∧ FinalSymPanic fd fd.regions fd.extAbs Ω₀ Ω' Ω₁_p ∧
      StateRelITree Ω' Ω₁_p (finalContPanicITree fd fd.regions) k) ∨
    (∃ Ω' Ω₁, res = (.ret, Ω') ∧ FinalSym fd fd.regions fd.extAbs Ω₀ Ω' Ω₁ ∧
      StateRelITree Ω' Ω₁ (finalContITree fd fd.regions) k) := by
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchITree?] at h
  | panic =>
    simp only [checkBranchITree?] at h
    split at h <;> try contradiction
    rename_i Ω₁_p hfin
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨K, hrel, rfl⟩ := h
    exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymPanic_of_finalFlatPanicStateAuto? hfin,
      stateRelITree_of_stateRelWithJoinITree? hrel _⟩
  | ret =>
    simp only [checkBranchITree?] at h
    split at h <;> try contradiction
    rename_i v_out Ω₁ hfin
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨K, hrel, rfl⟩ := h
    exact Or.inr ⟨Ω', Ω₁, rfl, finalSym_of_finalFlatStateAuto? hfin houtlives,
      stateRelITree_of_stateRelWithJoinITree? hrel _⟩

def finalContsITree? {E : Effect} (fd : FunDecl) (Ω₀ : State) :
    List (Outcome × State) → Option (List (ContITree E (FnOutcome E)))
  | [] => some []
  | res :: rest =>
    match checkBranchITree? fd Ω₀ res, finalContsITree? fd Ω₀ rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none

theorem finalContsITree?_spec {E : Effect} {fd : FunDecl} {Ω₀ : State}
    {S : List (Outcome × State)} {K : List (ContITree E (FnOutcome E))}
    (h : finalContsITree? fd Ω₀ S = some K)
    (houtlives : fd.outlives = [] := by decide) :
    ∃ (hlen : S.length = K.length),
      ∀ (i : Nat) (hi : i < S.length),
        (∃ Ω' Ω₁_p, S[i]'hi = (.panic, Ω') ∧
          FinalSymPanic fd fd.regions fd.extAbs Ω₀ Ω' Ω₁_p ∧
          StateRelITree Ω' Ω₁_p (finalContPanicITree fd fd.regions) (K[i]'(by omega))) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSym fd fd.regions fd.extAbs Ω₀ Ω' Ω₁ ∧
          StateRelITree Ω' Ω₁ (finalContITree fd fd.regions) (K[i]'(by omega))) := by
  induction S generalizing K with
  | nil => simp only [finalContsITree?, Option.some.injEq] at h; subst h; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons res rest ih =>
    simp only [finalContsITree?] at h
    split at h <;> try contradiction
    rename_i k ks hk hks
    injection h with hEq; subst hEq
    obtain ⟨hlen, hrest⟩ := ih hks
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => exact branch_ok_of_checkBranchITree? hk houtlives
    | succ i' => simpa using hrest i' (by simpa using hi)

def synthesizeFunSemITree? {E : Effect}
    (policy : State → Stmt → Option (List ReorgStep))
    (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl) (fuel : Nat := 200)
    (externMayUnwind : FunName → Bool := fun _ => Bool.false) :
    Option (FnSem E) :=
  match fd.initStateAuto? with
  | some (paramVals, Ω₀) =>
    if fd.regionsStaticWF then
      let allAbsIds := Ω₀.abs.map RegionAbs.absId
      let calleeMay := prog.mayUnwind externMayUnwind
      match evalStmtWithPolicyITree? policy fd.regions fuel prog fnEnv Ω₀ fd.body fd.retVar calleeMay with
      | some (S_raw, F_raw) =>
        let (S, F) := postReorgPanicBranchesITree fd.regions S_raw F_raw
        match finalContsITree? fd Ω₀ S with
        | some K => (F K).map (initSymWrapITree fd allAbsIds paramVals Ω₀.abs)
        | none => none
      | none => none
    else none
  | none => none

private theorem nestedInnerRegions_eq_nil_of_initStateAuto? {fd : FunDecl}
    {paramVals : List Val} {Ω₀ : State} (h : fd.initStateAuto? = some (paramVals, Ω₀)) :
    fd.nestedInnerRegions = [] := by
  simp only [FunDecl.initStateAuto?] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
  exact hcond.1.1.1.1.1.1

private theorem outlives_eq_nil_of_initStateAuto? {fd : FunDecl}
    {paramVals : List Val} {Ω₀ : State} (h : fd.initStateAuto? = some (paramVals, Ω₀)) :
    fd.outlives = [] := by
  simp only [FunDecl.initStateAuto?] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
  exact hcond.2.2

theorem borrowChecksSem_of_synthesizeFunSemITree? {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    (h : synthesizeFunSemITree? policy prog fnEnv fd fuel externMayUnwind = some fnSem) :
    BorrowChecksSem prog fnEnv fd fnSem := by
  simp only [synthesizeFunSemITree?] at h
  split at h <;> try contradiction
  rename_i paramVals Ω₀ hinit
  split at h <;> try contradiction
  rename_i hregs
  split at h <;> try contradiction
  rename_i S_raw F_raw heval
  split at h <;> try contradiction
  rename_i K hK
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨e_body, hF, rfl⟩ := h
  obtain ⟨hlen, hbranches⟩ := finalContsITree?_spec hK (outlives_eq_nil_of_initStateAuto? hinit)
  exact ⟨fd.regions, fd.extAbs, paramVals, Ω₀,
    (postReorgPanicBranchesITree fd.regions S_raw F_raw).1, K, e_body,
    initSym_of_initStateAuto? hinit,
    symEvalStmtITree_of_postReorgPanicBranchesITree
      (fun _ _ hk₀ => symEvalStmtITree_of_evalStmtWithPolicyITree? heval hk₀) hF,
    hlen, hregs, fun _ => rfl, hbranches,
    nestedInnerRegions_eq_nil_of_initStateAuto? hinit⟩

theorem borrowChecksITree_of_synthesizeFunSemITree? {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLean E fd}
    (hsynth : synthesizeFunSemITree? policy prog fnEnv fd fuel externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSem fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITree prog fnEnv fd f_lean := by
  rcases borrowChecksSem_of_synthesizeFunSemITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr, hflat⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr, hflat⟩

theorem borrowChecksITree_of_isSome {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLean E fd}
    (hsome : (synthesizeFunSemITree? policy prog fnEnv fd fuel externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSem fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeFunSemITree? policy prog fnEnv fd fuel externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITree prog fnEnv fd f_lean :=
  borrowChecksITree_of_synthesizeFunSemITree? (Option.some_get hsome).symm heq

theorem borrowChecksITreePanic_of_synthesizeFunSemITree? {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanPanic E fd}
    (hsynth : synthesizeFunSemITree? policy prog fnEnv fd fuel externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanic fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanic prog fnEnv fd f_lean := by
  rcases borrowChecksSem_of_synthesizeFunSemITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr, hflat⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr, hflat⟩

theorem borrowChecksITreePanic_of_isSome {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanPanic E fd}
    (hsome : (synthesizeFunSemITree? policy prog fnEnv fd fuel externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanic fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeFunSemITree? policy prog fnEnv fd fuel externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanic prog fnEnv fd f_lean :=
  borrowChecksITreePanic_of_synthesizeFunSemITree? (Option.some_get hsome).symm heq

/-! ### Stage 1b Nested Function-Level Translation (`BorrowChecksSemNested` & `BorrowChecksITreeNested`) -/

def checkBranchNestedITree? {E : Effect} (fd : FunDecl) (Ω₀ : State) :
    Outcome × State → Option (ContITree E (FnOutcome E))
  | (.panic, Ω') =>
    match fd.finalNestedPanicStateAuto? Ω₀ Ω' with
    | some Ω₁_p =>
      (stateRelWithJoinITree? Ω' Ω₁_p).map fun K =>
        K (finalContNestedPanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p)
    | none => none
  | (.ret, Ω') =>
    match fd.finalNestedStateAuto? Ω₀ Ω' with
    | some (_, Ω₁) =>
      (stateRelWithJoinITree? Ω' Ω₁).map fun K =>
        K (finalContNestedITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁)
    | none => none
  | _ => none

theorem branch_ok_of_checkBranchNestedITree? {E : Effect} {fd : FunDecl} {Ω₀ : State}
    {res : Outcome × State}
    {k : ContITree E (FnOutcome E)}
    (h : checkBranchNestedITree? fd Ω₀ res = some k) :
    (∃ Ω' Ω₁_p, res = (.panic, Ω') ∧ FinalSymPanic fd fd.regions fd.extAbsNested Ω₀ Ω' Ω₁_p ∧
      StateRelITree Ω' Ω₁_p
        (finalContNestedPanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p) k) ∨
    (∃ Ω' Ω₁, res = (.ret, Ω') ∧ FinalSym fd fd.regions fd.extAbsNested Ω₀ Ω' Ω₁ ∧
      StateRelITree Ω' Ω₁
        (finalContNestedITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁) k) := by
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchNestedITree?] at h
  | panic =>
    simp only [checkBranchNestedITree?] at h
    split at h <;> try contradiction
    rename_i Ω₁_p hfin
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨K, hrel, rfl⟩ := h
    exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymPanic_of_finalNestedPanicStateAuto? hfin,
      stateRelITree_of_stateRelWithJoinITree? hrel _⟩
  | ret =>
    simp only [checkBranchNestedITree?] at h
    split at h <;> try contradiction
    rename_i v_out Ω₁ hfin
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨K, hrel, rfl⟩ := h
    exact Or.inr ⟨Ω', Ω₁, rfl, finalSym_of_finalNestedStateAuto? hfin,
      stateRelITree_of_stateRelWithJoinITree? hrel _⟩

def finalContsNestedITree? {E : Effect} (fd : FunDecl) (Ω₀ : State) :
    List (Outcome × State) → Option (List (ContITree E (FnOutcome E)))
  | [] => some []
  | res :: rest =>
    match checkBranchNestedITree? fd Ω₀ res, finalContsNestedITree? fd Ω₀ rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none

theorem finalContsNestedITree?_spec {E : Effect} {fd : FunDecl} {Ω₀ : State}
    {S : List (Outcome × State)} {K : List (ContITree E (FnOutcome E))}
    (h : finalContsNestedITree? fd Ω₀ S = some K) :
    ∃ (hlen : S.length = K.length),
      ∀ (i : Nat) (hi : i < S.length),
        (∃ Ω' Ω₁_p, S[i]'hi = (.panic, Ω') ∧
          FinalSymPanic fd fd.regions fd.extAbsNested Ω₀ Ω' Ω₁_p ∧
          StateRelITree Ω' Ω₁_p
            (finalContNestedPanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p)
            (K[i]'(by omega))) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSym fd fd.regions fd.extAbsNested Ω₀ Ω' Ω₁ ∧
          StateRelITree Ω' Ω₁
            (finalContNestedITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁)
            (K[i]'(by omega))) := by
  induction S generalizing K with
  | nil => simp only [finalContsNestedITree?, Option.some.injEq] at h; subst h; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons res rest ih =>
    simp only [finalContsNestedITree?] at h
    split at h <;> try contradiction
    rename_i k ks hk hks
    injection h with hEq; subst hEq
    obtain ⟨hlen, hrest⟩ := ih hks
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => exact branch_ok_of_checkBranchNestedITree? hk
    | succ i' => simpa using hrest i' (by simpa using hi)

def synthesizeFunSemNestedITree? {E : Effect}
    (policy : State → Stmt → Option (List ReorgStep))
    (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl) (fuel : Nat := 200)
    (externMayUnwind : FunName → Bool := fun _ => Bool.false) :
    Option (FnSem E) :=
  match fd.initStateAutoNested? with
  | some (paramVals, Ω₀) =>
    if fd.regionsStaticWF then
      let allAbsIds := Ω₀.abs.map RegionAbs.absId
      let calleeMay := prog.mayUnwind externMayUnwind
      match evalStmtWithPolicyITree? policy allAbsIds fuel prog fnEnv Ω₀ fd.body fd.retVar calleeMay with
      | some (S_raw, F_raw) =>
        let (S, F) := postReorgPanicBranchesITree allAbsIds S_raw F_raw
        match finalContsNestedITree? fd Ω₀ S with
        | some K => (F K).map (initSymWrapITree fd allAbsIds paramVals Ω₀.abs)
        | none => none
      | none => none
    else none
  | none => none

theorem borrowChecksSemNested_of_synthesizeFunSemNestedITree? {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    (h : synthesizeFunSemNestedITree? policy prog fnEnv fd fuel externMayUnwind = some fnSem) :
    BorrowChecksSemNested prog fnEnv fd fnSem := by
  simp only [synthesizeFunSemNestedITree?] at h
  split at h <;> try contradiction
  rename_i paramVals Ω₀ hinit
  split at h <;> try contradiction
  rename_i hregs
  split at h <;> try contradiction
  rename_i S_raw F_raw heval
  split at h <;> try contradiction
  rename_i K hK
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨e_body, hF, rfl⟩ := h
  obtain ⟨hlen, hbranches⟩ := finalContsNestedITree?_spec hK
  exact ⟨fd.regions, fd.extAbsNested, paramVals, Ω₀,
    (postReorgPanicBranchesITree (Ω₀.abs.map RegionAbs.absId) S_raw F_raw).1, K, e_body,
    initSym_of_initStateAutoNested? hinit,
    symEvalStmtITree_of_postReorgPanicBranchesITree
      (fun _ _ hk₀ => symEvalStmtITree_of_evalStmtWithPolicyITree? heval hk₀) hF,
    hlen, hregs, fun _ => rfl, hbranches⟩

theorem borrowChecksITreeNested_of_synthesizeFunSemNestedITree? {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanNested E fd}
    (hsynth : synthesizeFunSemNestedITree? policy prog fnEnv fd fuel externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreeNested prog fnEnv fd f_lean := by
  rcases borrowChecksSemNested_of_synthesizeFunSemNestedITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr⟩

theorem borrowChecksITreeNested_of_isSome {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanNested E fd}
    (hsome : (synthesizeFunSemNestedITree? policy prog fnEnv fd fuel externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeFunSemNestedITree? policy prog fnEnv fd fuel externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreeNested prog fnEnv fd f_lean :=
  borrowChecksITreeNested_of_synthesizeFunSemNestedITree? (Option.some_get hsome).symm heq

theorem borrowChecksITreePanicNested_of_synthesizeFunSemNestedITree? {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanPanicNested E fd}
    (hsynth : synthesizeFunSemNestedITree? policy prog fnEnv fd fuel externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanicNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanicNested prog fnEnv fd f_lean := by
  rcases borrowChecksSemNested_of_synthesizeFunSemNestedITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr⟩

theorem borrowChecksITreePanicNested_of_isSome {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanPanicNested E fd}
    (hsome : (synthesizeFunSemNestedITree? policy prog fnEnv fd fuel externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanicNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeFunSemNestedITree? policy prog fnEnv fd fuel externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanicNested prog fnEnv fd f_lean :=
  borrowChecksITreePanicNested_of_synthesizeFunSemNestedITree? (Option.some_get hsome).symm heq

/-! ## Manual-Reorg Synthesis (`evalStmtManualITree?` & `synthesizeManualITree?`) -/

def evalStmtManualITree? {E : Effect}
    (policy : Stmt → List ReorgStep) (fixedAbs : List AbsId)
    (prog : Prog) (fnEnv : FnEnv E) {R : Type} (Ω : State) :
    Stmt → (calleeMayUnwind : FunName → Bool := fun _ => Bool.false) →
      Option (List (Outcome × State) × BranchContI E R)
  | .skip, _ => some ([(.unit, Ω)], singleContI (fun k => k))
  | .abort, _ =>
    (reorgStepsITree? (E := E) (R := R) Ω (policy .abort)).map fun (_, K_r) =>
      ([], reorgContI K_r abortContI)
  | .panic, _ =>
    (reorgStepsITree? (E := E) (R := R) Ω (policy .panic)).map fun (Ω₁, K_r) =>
      ([(.panic, Ω₁)], singleContI K_r)
  | .brk i, _ => some ([(.brk i, Ω)], singleContI (fun k => k))
  | .cont i, _ => some ([(.cont i, Ω)], singleContI (fun k => k))
  | .ret, _ =>
    (reorgStepsITree? (E := E) (R := R) Ω (policy .ret)).map fun (Ω₁, K_r) =>
      ([(.ret, Ω₁)], singleContI K_r)
  | .seq s₀ s₁, calleeMayUnwind =>
    match evalStmtManualITree? policy fixedAbs prog fnEnv (R := R) Ω s₀ calleeMayUnwind with
    | some (S₀, F₀) =>
      (evalContAutoITree? (fun Ω' => evalStmtManualITree? policy fixedAbs prog fnEnv (R := R) Ω' s₁ calleeMayUnwind) S₀).map
        fun (S, Fc) => (S, fun K => (Fc K).bind F₀)
    | none => none
  | .assign p rv, _ =>
    match reorgStepsITree? (E := E) (R := R) Ω (policy (.assign p rv)) with
    | some (Ω₁, K_r) =>
      (stepAssignITree? Ω₁ p rv).map fun (Ω', K_a) =>
        ([(.unit, Ω')], reorgContI K_r (singleContI K_a))
    | none => none
  | .output p, _ =>
    match reorgStepsITree? (E := E) (R := R) Ω (policy (.output p)) with
    | some (Ω₁, K_r) =>
      (stepOutput? Ω₁ p).map fun Ω' =>
        ([(.unit, Ω')], reorgContI K_r (singleContI (fun k => k)))
    | none => none
  | .call dest fnName args onUnwind, calleeMayUnwind =>
    match reorgStepsITree? (E := E) (R := R) Ω (policy (.call dest fnName args onUnwind)) with
    | some (Ω₁, K_r) =>
      if calleeMayUnwind fnName then
        match stepCallWithPanicCoreITree? prog fnEnv Ω₁ dest fnName args with
        | some (Ω_ok, Ω_unw, combine) =>
          (evalStmtManualITree? policy fixedAbs prog fnEnv (R := R) Ω_unw onUnwind calleeMayUnwind).map
            fun (S_unw, F_unw) =>
              let raw := ((.unit, Ω_ok) :: S_unw, callWithPanicContI combine S_unw.length F_unw)
              let res := if S_unw.any (fun p => p.1 == .unit) then joinBranchesITree fixedAbs raw.1 raw.2 else raw
              (res.1, reorgContI K_r res.2)
        | none => none
      else
        (stepCallWithSplitProjITree? prog fnEnv Ω₁ dest fnName args).map fun (Ω', K_c) =>
          ([(.unit, Ω')], reorgContI K_r (singleContI K_c))
    | none => none
  | .ite cond s₀ s₁, calleeMayUnwind =>
    match reorgStepsITree? (E := E) (R := R) Ω (policy (.ite cond s₀ s₁)) with
    | some (Ω₁, K_r) =>
      withNat Ω₁.nextSym fun σ_next =>
      match evalOp? Ω₁ σ_next cond with
      | some (v, Ω') =>
        if Ω₁.envTypesPreserved Ω' then
          match v with
          | .lit (.bool Bool.true) =>
            (evalStmtManualITree? policy fixedAbs prog fnEnv (R := R) Ω' s₀ calleeMayUnwind).map fun (S', F') =>
              (S', reorgContI K_r F')
          | .lit (.bool Bool.false) =>
            (evalStmtManualITree? policy fixedAbs prog fnEnv (R := R) Ω' s₁ calleeMayUnwind).map fun (S', F') =>
              (S', reorgContI K_r F')
          | _ =>
            match v.stripLoans with
            | .sym σ .bool =>
              withNat σ fun σ =>
              match evalStmtManualITree? policy fixedAbs prog fnEnv (R := R) (Ω'.substSymFast σ .true) s₀ calleeMayUnwind,
                    evalStmtManualITree? policy fixedAbs prog fnEnv (R := R) (Ω'.substSymFast σ .false) s₁ calleeMayUnwind with
              | some (S₀, F₀), some (S₁, F₁) =>
                let res := joinBranchesITree fixedAbs (S₀ ++ S₁) fun K =>
                  match F₀ (K.take S₀.length), F₁ (K.drop S₀.length) with
                  | some k₀, some k₁ =>
                    some (fun ρ => ITree.bind (translateOperandITree Ω₁ cond ρ) fun
                      | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub)
                  | _, _ => none
                some (res.1, reorgContI K_r res.2)
              | _, _ => none
            | _ => none
        else none
      | none => none
    | none => none
  | .matchSum p s₀ s₁, calleeMayUnwind =>
    match reorgStepsITree? (E := E) (R := R) Ω (policy (.matchSum p s₀ s₁)) with
    | some (Ω₁, K_r) =>
      match readPlace? Ω₁ .imm p with
      | some v =>
        match v.stripLoans with
        | .left _ _ =>
          (evalStmtManualITree? policy fixedAbs prog fnEnv (R := R) Ω₁ s₀ calleeMayUnwind).map fun (S', F') =>
            (S', reorgContI K_r F')
        | .right _ _ =>
          (evalStmtManualITree? policy fixedAbs prog fnEnv (R := R) Ω₁ s₁ calleeMayUnwind).map fun (S', F') =>
            (S', reorgContI K_r F')
        | .sym σ (.sum τ₀ τ₁) =>
          withNat σ fun σ => withNat Ω₁.nextSym fun σ₀ => withNat (σ₀ + 1) fun σ₁ =>
          if !Ω₁.hasSym σ₀ && !Ω₁.hasSym σ₁ then
            match evalStmtManualITree? policy fixedAbs prog fnEnv (R := R) (Ω₁.substSymFast σ (.left (.sym σ₀ τ₀) τ₁)) s₀ calleeMayUnwind,
                  evalStmtManualITree? policy fixedAbs prog fnEnv (R := R) (Ω₁.substSymFast σ (.right (.sym σ₁ τ₁) τ₀)) s₁ calleeMayUnwind with
            | some (S₀, F₀), some (S₁, F₁) =>
              let res := joinBranchesITree fixedAbs (S₀ ++ S₁) fun K =>
                match F₀ (K.take S₀.length), F₁ (K.drop S₀.length) with
                | some k₀, some k₁ =>
                  some (fun ρ => ITree.bind (translatePlaceITree Ω₁ p ρ) fun
                    | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv) | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv) | _ => ITree.ub)
                | _, _ => none
              some (res.1, reorgContI K_r res.2)
            | _, _ => none
          else none
        | _ => none
      | none => none
    | none => none
  | .loop _, _ => none

theorem symEvalStmtITree_of_evalStmtManualITree? {E : Effect}
    {policy : Stmt → List ReorgStep} {fixedAbs : List AbsId}
    {prog : Prog} {fnEnv : FnEnv E} {calleeMayUnwind : FunName → Bool} {R : Type}
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {F : BranchContI E R}
    {K : List (ContITree E R)} {k_out : ContITree E R}
    (h : evalStmtManualITree? policy fixedAbs prog fnEnv Ω s calleeMayUnwind = some (S, F))
    (hF : F K = some k_out) :
    SymEvalStmtITree prog fnEnv Ω s S K k_out := by
  induction s generalizing R Ω S F K k_out with
  | skip =>
    simp only [evalStmtManualITree?] at h; injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
    obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact .skip Ω k
  | abort =>
    simp only [evalStmtManualITree?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨Ω₁, K_r⟩, hreorg, rfl, rfl⟩ := h
    exact symEvalStmtITree_reorgCont (reorgITree_of_reorgStepsITree? hreorg)
      (fun _ hk' => by obtain ⟨rfl, rfl⟩ := abortContI_eq_some hk'; exact .abort Ω₁) hF
  | panic =>
    simp only [evalStmtManualITree?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨Ω₁, K_r⟩, hreorg, rfl, rfl⟩ := h
    obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]
    exact .reorg (reorgITree_of_reorgStepsITree? hreorg k) (.panic Ω₁ k)
  | brk i =>
    simp only [evalStmtManualITree?] at h; injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
    obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact .brk Ω i k
  | cont i =>
    simp only [evalStmtManualITree?] at h; injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
    obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact .cont Ω i k
  | ret =>
    simp only [evalStmtManualITree?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨Ω₁, K_r⟩, hreorg, rfl, rfl⟩ := h
    obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]
    exact .reorg (reorgITree_of_reorgStepsITree? hreorg k) (.ret Ω₁ k)
  | seq s₀ s₁ ih₀ ih₁ =>
    simp only [evalStmtManualITree?] at h
    split at h <;> try contradiction
    rename_i S₀ F₀ hs₀
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨S', Fc⟩, hcont, rfl, rfl⟩ := h
    simp only [Option.bind_eq_some_iff] at hF
    obtain ⟨K₀, hK₀, hF₀⟩ := hF
    exact .seq (ih₀ hs₀ hF₀)
      (symEvalContITree_of_evalContAutoITree? (fun _ _ _ _ _ h₁ hk => ih₁ h₁ hk) hcont hK₀)
  | assign p rv =>
    simp only [evalStmtManualITree?] at h
    split at h <;> try contradiction
    rename_i Ω₁ K_r hreorg
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨Ω', K_a⟩, hstep, rfl, rfl⟩ := h
    exact symEvalStmtITree_reorgCont (reorgITree_of_reorgStepsITree? hreorg)
      (fun _ hk' => by obtain ⟨k, rfl, rfl⟩ := singleContI_eq_some hk'; exact symEvalStmtITree_assign_of_stepAssignITree? hstep k) hF
  | output p =>
    simp only [evalStmtManualITree?] at h
    split at h <;> try contradiction
    rename_i Ω₁ K_r hreorg
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨Ω', hstep, rfl, rfl⟩ := h
    exact symEvalStmtITree_reorgCont (reorgITree_of_reorgStepsITree? hreorg)
      (fun _ hk' => by obtain ⟨k, rfl, hkEq⟩ := singleContI_eq_some hk'; rw [hkEq]; exact symEvalStmtITree_output_of_stepOutput? hstep k) hF
  | callUnwind dest fnName args onUnwind ih_unw =>
    simp only [evalStmtManualITree?] at h
    split at h <;> try contradiction
    rename_i Ω₁ K_r hreorg
    split at h
    · split at h <;> try contradiction
      rename_i _ Ω_ok Ω_unw combine hstep
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨S_unw, F_unw⟩, hunw, hEq⟩ := h
      have hraw : ∀ K' k',
          callWithPanicContI combine S_unw.length F_unw K' = some k' →
          SymEvalStmtITree prog fnEnv Ω₁ (.call dest fnName args onUnwind)
            ((.unit, Ω_ok) :: S_unw) K' k' := by
        intro K' k' hk'
        obtain ⟨k_ok, K_unw, k_unw, rfl, hlen_unw, hF_unw, rfl⟩ := callWithPanicContI_eq_some hk'
        exact symEvalStmtITree_callWithPanic_of_stepCallWithPanicCoreITree?
          hstep (ih_unw hunw hF_unw) hlen_unw.symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq.symm
      refine symEvalStmtITree_reorgCont (reorgITree_of_reorgStepsITree? hreorg) (fun _ hk' => ?_) hF
      by_cases h_any : S_unw.any (fun p => p.1 == .unit) = Bool.true
      · simp only [h_any, ↓reduceIte] at hk' ⊢
        exact symEvalStmtITree_of_joinBranchesITree hraw hk'
      · simp only [h_any, Bool.false_eq_true, ↓reduceIte] at hk' ⊢
        exact hraw K _ hk'
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨Ω', K_c⟩, hstep, rfl, rfl⟩ := h
      exact symEvalStmtITree_reorgCont (reorgITree_of_reorgStepsITree? hreorg)
        (fun _ hk' => by obtain ⟨k, rfl, rfl⟩ := singleContI_eq_some hk'; exact symEvalStmtITree_call_of_stepCallWithSplitProjITree? hstep k) hF
  | ite cond s₀ s₁ ih₀ ih₁ =>
    simp only [evalStmtManualITree?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i Ω₁ K_r hreorg
    split at h <;> try contradiction
    rename_i v Ω' hcond
    split at h <;> try contradiction
    rename_i htys
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨S', F'⟩, hs, rfl, rfl⟩ := h
      exact symEvalStmtITree_reorgCont (reorgITree_of_reorgStepsITree? hreorg)
        (fun _ hk' => .ifTrue (evalOp_of_evalOp? hcond) (ih₀ hs hk') htys) hF
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨S', F'⟩, hs, rfl, rfl⟩ := h
      exact symEvalStmtITree_reorgCont (reorgITree_of_reorgStepsITree? hreorg)
        (fun _ hk' => .ifFalse (evalOp_of_evalOp? hcond) (ih₁ hs hk') htys) hF
    · split at h <;> try contradiction
      rename_i σ hstrip
      split at h <;> try contradiction
      rename_i S₀ F₀ S₁ F₁ hs₀ hs₁
      injection h with hEq
      obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
      refine symEvalStmtITree_reorgCont (reorgITree_of_reorgStepsITree? hreorg) (fun _ hk' => ?_) hF
      refine symEvalStmtITree_of_joinBranchesITree (fun K₁ k₁ hF₁ => ?_) hk'
      split at hF₁ <;> try contradiction
      rename_i k₀ k₁' hk₀ hk₁
      injection hF₁ with hEq; subst hEq
      have hs₀' := ih₀ hs₀ hk₀; have hs₁' := ih₁ hs₁ hk₁
      rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
      exact symEvalStmtITree_ite_symbolic (evalOp_of_evalOp? hcond) hstrip hs₀' hs₁' htys
  | matchSum p s₀ s₁ ih₀ ih₁ =>
    simp only [evalStmtManualITree?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i Ω₁ K_r hreorg
    split at h <;> try contradiction
    rename_i v hrd
    split at h <;> try contradiction
    · rename_i v' τ₁ hstrip
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨S', F'⟩, hs, hEq⟩ := h
      obtain ⟨rfl, rfl⟩ : S = S' ∧ F = reorgContI K_r F' :=
        ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
      exact symEvalStmtITree_reorgCont (reorgITree_of_reorgStepsITree? hreorg)
        (fun _ hk' => .matchSum (readPlace_of_readPlace? hrd) (Or.inl ⟨v', τ₁, hstrip, rfl⟩) (ih₀ hs hk')) hF
    · rename_i v' τ₀ hstrip
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨S', F'⟩, hs, hEq⟩ := h
      obtain ⟨rfl, rfl⟩ : S = S' ∧ F = reorgContI K_r F' :=
        ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
      exact symEvalStmtITree_reorgCont (reorgITree_of_reorgStepsITree? hreorg)
        (fun _ hk' => .matchSum (readPlace_of_readPlace? hrd) (Or.inr ⟨v', τ₀, hstrip, rfl⟩) (ih₁ hs hk')) hF
    · rename_i σ τ₀ τ₁ hstrip
      split at h <;> try contradiction
      rename_i hfresh
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfresh
      split at h <;> try contradiction
      rename_i S₀ F₀ S₁ F₁ hs₀ hs₁
      injection h with hEq
      obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
      refine symEvalStmtITree_reorgCont (reorgITree_of_reorgStepsITree? hreorg) (fun _ hk' => ?_) hF
      refine symEvalStmtITree_of_joinBranchesITree (fun K₁ k₁ hF₁ => ?_) hk'
      split at hF₁ <;> try contradiction
      rename_i k₀ k₁' hk₀ hk₁
      injection hF₁ with hEq; subst hEq
      have hs₀' := ih₀ hs₀ hk₀; have hs₁' := ih₁ hs₁ hk₁
      rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
      exact symEvalStmtITree_matchSum_symbolic (readPlace_of_readPlace? hrd) hstrip
        (State.freshSym_of_hasSym_false hfresh.1) (State.freshSym_of_hasSym_false hfresh.2) hs₀' hs₁'
  | loop _ => simp [evalStmtManualITree?] at h

def synthesizeManualITree? {E : Effect}
    (policy : Stmt → List ReorgStep)
    (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl)
    (externMayUnwind : FunName → Bool := fun _ => Bool.false) :
    Option (FnSem E) :=
  match fd.initStateAuto? with
  | some (paramVals, Ω₀) =>
    if fd.regionsStaticWF then
      let allAbsIds := Ω₀.abs.map RegionAbs.absId
      let calleeMay := prog.mayUnwind externMayUnwind
      match evalStmtManualITree? policy fd.regions prog fnEnv Ω₀ fd.body calleeMay with
      | some (S_raw, F_raw) =>
        let (S, F) := postReorgPanicBranchesITree fd.regions S_raw F_raw
        match finalContsITree? fd Ω₀ S with
        | some K => (F K).map (initSymWrapITree fd allAbsIds paramVals Ω₀.abs)
        | none => none
      | none => none
    else none
  | none => none

theorem borrowChecksSem_of_synthesizeManualITree? {E : Effect}
    {policy : Stmt → List ReorgStep} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {externMayUnwind : FunName → Bool}
    (h : synthesizeManualITree? policy prog fnEnv fd externMayUnwind = some fnSem) :
    BorrowChecksSem prog fnEnv fd fnSem := by
  simp only [synthesizeManualITree?] at h
  split at h <;> try contradiction
  rename_i paramVals Ω₀ hinit
  split at h <;> try contradiction
  rename_i hregs
  split at h <;> try contradiction
  rename_i S_raw F_raw heval
  split at h <;> try contradiction
  rename_i K hK
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨e_body, hF, rfl⟩ := h
  obtain ⟨hlen, hbranches⟩ := finalContsITree?_spec hK (outlives_eq_nil_of_initStateAuto? hinit)
  exact ⟨fd.regions, fd.extAbs, paramVals, Ω₀,
    (postReorgPanicBranchesITree fd.regions S_raw F_raw).1, K, e_body,
    initSym_of_initStateAuto? hinit,
    symEvalStmtITree_of_postReorgPanicBranchesITree
      (fun _ _ hk₀ => symEvalStmtITree_of_evalStmtManualITree? heval hk₀) hF,
    hlen, hregs, fun _ => rfl, hbranches,
    nestedInnerRegions_eq_nil_of_initStateAuto? hinit⟩

theorem borrowChecksITree_of_synthesizeManualITree? {E : Effect}
    {policy : Stmt → List ReorgStep} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {externMayUnwind : FunName → Bool}
    {f_lean : FnLean E fd}
    (hsynth : synthesizeManualITree? policy prog fnEnv fd externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSem fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITree prog fnEnv fd f_lean := by
  rcases borrowChecksSem_of_synthesizeManualITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr, hflat⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr, hflat⟩

theorem borrowChecksITree_of_manualIsSome {E : Effect}
    {policy : Stmt → List ReorgStep} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {externMayUnwind : FunName → Bool} {f_lean : FnLean E fd}
    (hsome : (synthesizeManualITree? policy prog fnEnv fd externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSem fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeManualITree? policy prog fnEnv fd externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITree prog fnEnv fd f_lean :=
  borrowChecksITree_of_synthesizeManualITree? (Option.some_get hsome).symm heq

theorem borrowChecksITreePanic_of_synthesizeManualITree? {E : Effect}
    {policy : Stmt → List ReorgStep} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanPanic E fd}
    (hsynth : synthesizeManualITree? policy prog fnEnv fd externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanic fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanic prog fnEnv fd f_lean := by
  rcases borrowChecksSem_of_synthesizeManualITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr, hflat⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr, hflat⟩

theorem borrowChecksITreePanic_of_manualIsSome {E : Effect}
    {policy : Stmt → List ReorgStep} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {externMayUnwind : FunName → Bool} {f_lean : FnLeanPanic E fd}
    (hsome : (synthesizeManualITree? policy prog fnEnv fd externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanic fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeManualITree? policy prog fnEnv fd externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanic prog fnEnv fd f_lean :=
  borrowChecksITreePanic_of_synthesizeManualITree? (Option.some_get hsome).symm heq

/-! ## `ITree.mrec` (`CallE`) Simplification Helpers for Recursive Compilation -/

theorem later_bind_assoc {E : Effect} {R S T : Type}
    (t : ITree E R) (f : R → ITree E S) (g : S → ITree E T) :
    ITree.bind (ITree.later (ITree.bind t f)) g =
      ITree.bind (ITree.later t) (fun r => ITree.bind (f r) g) := by
  rw [LeanDev.ITree.bind_later, LeanDev.ITree.bind_assoc, ← LeanDev.ITree.bind_later]

@[simp]
theorem mrec_ub {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    {R : Type} :
    ITree.mrec D (ITree.ub : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R) = ITree.ub := by
  have hu : (ITree.ub : ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) R) =
      ITree.vis (Sum.inr (Sum.inl BaseE.I.ub)) PEmpty.elim := rfl
  erw [hu, LeanDev.ITree.mrec_vis_inr]
  rw [LeanDev.ITree.ub_sumE]
  exact congrArg (ITree.vis (E := BaseE ⊕ₑ E) (Sum.inl BaseE.I.ub)) (funext fun o => PEmpty.elim o)

@[simp]
theorem mrec_translate_inr {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {R : Type} (t : ITree E R) :
    ITree.mrec D (ITree.translate (inferInstance : E -< (CallE F Args Ret ⊕ₑ E)) t) = t := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [← LeanDev.ITree.ITree.fold_unfold t]
    cases t.unfold with
    | ret r => simp
    | later t' => simp [LeanDev.ITree.later_approx_succ, ih]
    | vis i k =>
      erw [LeanDev.ITree.fold_vis, LeanDev.ITree.translate_vis, LeanDev.ITree.mrec_vis_inr]
      simp [LeanDev.ITree.vis_approx_succ, ih]

theorem loopAux_bind {E : Effect} {A B C : Type} (body : A → ITree E (A ⊕ B))
    (t : ITree E C) (k : C → ITree E (A ⊕ B)) :
    ITree.loopAux body (ITree.bind t k) = ITree.bind t (fun c => ITree.loopAux body (k c)) := by
  simp only [LeanDev.ITree.loopAux_eq_bind, LeanDev.ITree.bind_assoc]

theorem mrec_loopAux {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {A B : Type} (body : A → ITree (CallE F Args Ret ⊕ₑ E) (A ⊕ B))
    (t : ITree (CallE F Args Ret ⊕ₑ E) (A ⊕ B)) :
    ITree.mrec D (ITree.loopAux body t) =
      ITree.loopAux (fun a => ITree.mrec D (body a)) (ITree.mrec D t) := by
  ext n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [← LeanDev.ITree.ITree.fold_unfold t]
    cases t.unfold with
    | ret r =>
      cases r with
      | inl a => simp [ITree.loop, LeanDev.ITree.later_approx_succ, ih]
      | inr b => simp
    | later t' => simp [LeanDev.ITree.later_approx_succ, ih]
    | vis i k =>
      rcases i with ⟨fn, x⟩ | i
      · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.loopAux_vis,
          LeanDev.ITree.mrec_vis_inl, LeanDev.ITree.mrec_vis_inl, LeanDev.ITree.loopAux_later]
        simp only [LeanDev.ITree.later_approx_succ]
        erw [← loopAux_bind body (D fn x) k]
        exact congrArg LeanDev.ITree.ITreeF.later (ih _)
      · erw [LeanDev.ITree.fold_vis, LeanDev.ITree.loopAux_vis,
          LeanDev.ITree.mrec_vis_inr, LeanDev.ITree.mrec_vis_inr, LeanDev.ITree.loopAux_vis]
        simp [LeanDev.ITree.vis_approx_succ, ih]

@[simp]
theorem mrec_loop {F : Type} {Args Ret : F → Type} {E : Effect}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ E) (Ret fn))
    {A B : Type} (body : A → ITree (CallE F Args Ret ⊕ₑ E) (A ⊕ B)) (a : A) :
    ITree.mrec D (ITree.loop body a) = ITree.loop (fun x => ITree.mrec D (body x)) a :=
  mrec_loopAux D body (body a)

/-! ## Oracle-Guided Certified Synthesis (`JoinCert`, `synthesizeFunSemWithCertITree?`) -/

inductive JoinCert where
  | skip
  | join (target : State) (steps : List (List StateRelStep))
  | loop (inv : State) (stepsInit : List StateRelStep) (contSteps : List (Option (List StateRelStep)))
  deriving Inhabited

def loopBodyContsWithCertITree {E : Effect} (Ω_inv : State)
    (relCont : Option (List StateRelStep) → State → Option (ContITreeT E (SemEnv E ⊕ (Nat × SemEnv E)))) :
    List (Option (List StateRelStep)) → List (Outcome × State) → Nat →
      Option (List (ContITree E (SemEnv E ⊕ (Nat × SemEnv E))))
  | _, [], _ => some []
  | stepsList, (r, Ω_b) :: rest, j =>
    let st? := stepsList.head?.join
    let restSt := stepsList.tail
    if r == Outcome.cont 0 then
      match relCont st? Ω_b, loopBodyContsWithCertITree Ω_inv relCont restSt rest j with
      | some K_c, some ks => some (K_c (fun ρ => .ret (.inl (ρ.restrictToState Ω_inv))) :: ks)
      | _, _ => none
    else
      (loopBodyContsWithCertITree Ω_inv relCont restSt rest (j + 1)).map
        (fun ks => (fun ρ => .ret (.inr (j, ρ.restrictToState Ω_b))) :: ks)

theorem loopBodyContsWithCertITree_length {E : Effect} {Ω_inv : State}
    {relCont : Option (List StateRelStep) → State → Option (ContITreeT E (SemEnv E ⊕ (Nat × SemEnv E)))}
    {stepsList : List (Option (List StateRelStep))} {S_body : List (Outcome × State)} {j : Nat}
    {K_body : List (ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))}
    (h : loopBodyContsWithCertITree Ω_inv relCont stepsList S_body j = some K_body) :
    K_body.length = S_body.length := by
  induction S_body generalizing stepsList j K_body with
  | nil => simp only [loopBodyContsWithCertITree, Option.some.injEq] at h; subst h; rfl
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω_b⟩
    simp only [loopBodyContsWithCertITree] at h
    split at h
    · split at h <;> try contradiction
      rename_i K_c ks _ hrest; injection h with hEq; subst hEq; simp [ih hrest]
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨ks, hrest, rfl⟩ := h; simp [ih hrest]

theorem loopBodyContsWithCertITree_spec {E : Effect} {Ω_inv : State}
    {relCont : Option (List StateRelStep) → State → Option (ContITreeT E (SemEnv E ⊕ (Nat × SemEnv E)))}
    (hrel : ∀ st? Ω_b K_c, relCont st? Ω_b = some K_c → ∀ k, StateRelITree Ω_b Ω_inv k (K_c k))
    {stepsList : List (Option (List StateRelStep))} {S_body : List (Outcome × State)} {j : Nat}
    {K_body : List (ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))}
    (h : loopBodyContsWithCertITree Ω_inv relCont stepsList S_body j = some K_body)
    (pre : List (Outcome × State)) (hpre : pre.length = j)
    (S_exit : List (Outcome × State)) (hS_exit : S_exit = pre ++ S_body.filter isExitBranch) :
    ∀ (i : Nat) (hi : i < S_body.length),
      ((S_body[i]'hi).1 = .cont 0 ∧
        StateRelITree (S_body[i]'hi).2 Ω_inv (fun ρ => .ret (.inl (ρ.restrictToState Ω_inv)))
          (K_body[i]'(by rw [loopBodyContsWithCertITree_length h]; exact hi))) ∨
      (∃ (j' : Nat) (hj' : j' < S_exit.length),
        S_body[i]'hi = S_exit[j']'hj' ∧
        K_body[i]'(by rw [loopBodyContsWithCertITree_length h]; exact hi) =
          fun ρ => .ret (.inr (j', ρ.restrictToState (S_exit[j']'hj').2))) := by
  induction S_body generalizing stepsList j K_body pre S_exit with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω_b⟩
    simp only [loopBodyContsWithCertITree] at h
    split at h
    · rename_i hr
      have hr_eq : r = .cont 0 := eq_of_beq hr
      split at h <;> try contradiction
      rename_i K_c ks hKc hrest; injection h with hEq; subst hEq
      have hfilt : ((r, Ω_b) :: rest).filter isExitBranch = rest.filter isExitBranch :=
        List.filter_cons_of_neg (by simp [isExitBranch, hr_eq])
      rw [hfilt] at hS_exit
      intro i hi
      cases i with
      | zero => exact Or.inl ⟨hr_eq, hrel _ Ω_b K_c hKc _⟩
      | succ i' => simpa using ih hrest pre hpre S_exit hS_exit i' (by simpa using hi)
    · rename_i hr
      simp only [Option.map_eq_some_iff] at h; obtain ⟨ks, hrest, rfl⟩ := h
      have hexit : isExitBranch (r, Ω_b) = Bool.true := by
        simp only [isExitBranch, bne_iff_ne, ne_eq]; intro hEq; subst hEq; simp at hr
      have hfilt : ((r, Ω_b) :: rest).filter isExitBranch = (r, Ω_b) :: rest.filter isExitBranch :=
        List.filter_cons_of_pos hexit
      rw [hfilt] at hS_exit; subst hS_exit
      intro i hi
      cases i with
      | zero =>
        refine Or.inr ⟨pre.length, by simp, ?_, ?_⟩
        · rw [List.getElem_append_right (Nat.le_refl _)]; simp
        · simp only [List.getElem_cons_zero]; rw [List.getElem_append_right (Nat.le_refl _)]; simp [hpre]
      | succ i' =>
        simpa using ih hrest (pre ++ [(r, Ω_b)]) (by simp [hpre])
          (pre ++ (r, Ω_b) :: rest.filter isExitBranch) (by simp) i' (by simpa using hi)

def resolveLoopInv? (fixedAbs : List AbsId) (cert? : Option JoinCert)
    (evalBodyS : State → Option (List (Outcome × State))) (Ω : State) :
    Option (State × List StateRelStep × List (Option (List StateRelStep))) :=
  match cert? with
  | some (.loop Ω_inv steps_init contSteps) => some (Ω_inv, steps_init, contSteps)
  | _ => (synthesizeLoopInvariant? fixedAbs evalBodyS Ω).map fun (Ω_inv, steps_init) => (Ω_inv, steps_init, [])

abbrev JoinOracle := List Nat → Option JoinCert

def lookupJoinOracle (entries : List (List Nat × JoinCert)) : JoinOracle :=
  fun path => (entries.find? (fun p => p.1 == path)).map Prod.snd

def joinRelContsWithStepsITree? {E : Effect} {R : Type} (Ω_J : State) :
    List (Outcome × State) → List (List StateRelStep) → Option (List (ContITreeT E R))
  | [], [] => some []
  | (r, Ω) :: rest, steps :: restSteps =>
    if r == Outcome.unit then
      match stateRelToTargetITree? Ω steps Ω_J, joinRelContsWithStepsITree? Ω_J rest restSteps with
      | some K, some Ks => some (K :: Ks)
      | _, _ => none
    else
      (joinRelContsWithStepsITree? Ω_J rest restSteps).map (fun Ks => (fun k => k) :: Ks)
  | _, _ => none

theorem joinRelContsWithStepsITree?_spec {E : Effect} {R : Type} {Ω_J : State}
    {S : List (Outcome × State)} {stepsList : List (List StateRelStep)}
    {Ks : List (ContITreeT E R)}
    (h : joinRelContsWithStepsITree? Ω_J S stepsList = some Ks) :
    ∃ (hlen : Ks.length = S.length), ∀ (i : Nat) (hi : i < S.length), (S[i]'hi).1 = .unit →
      ∀ k, StateRelITree (S[i]'hi).2 Ω_J k ((Ks[i]'(by omega)) k) := by
  induction S generalizing stepsList Ks with
  | nil =>
    cases stepsList with
    | nil => simp only [joinRelContsWithStepsITree?, Option.some.injEq] at h; subst h; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | cons _ _ => simp [joinRelContsWithStepsITree?] at h
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    cases stepsList with
    | nil => simp [joinRelContsWithStepsITree?] at h
    | cons steps restSteps =>
      simp only [joinRelContsWithStepsITree?] at h
      split at h
      · split at h <;> try contradiction
        rename_i K Ks' hK hKs'; injection h with hEq; subst hEq
        obtain ⟨hlen, hrest⟩ := ih hKs'
        refine ⟨by simp [hlen], fun i hi hu k => ?_⟩
        cases i with
        | zero => exact stateRelITree_of_stateRelToTargetITree? hK k
        | succ i' => exact hrest i' (by simpa using hi) hu k
      · rename_i hr
        simp only [Option.map_eq_some_iff] at h; obtain ⟨Ks', hKs', rfl⟩ := h
        obtain ⟨hlen, hrest⟩ := ih hKs'
        refine ⟨by simp [hlen], fun i hi hu k => ?_⟩
        cases i with
        | zero => simp only [List.getElem_cons_zero] at hu; subst hu; simp at hr
        | succ i' => exact hrest i' (by simpa using hi) hu k

theorem symEvalStmtITree_join_of_joinRelSpec {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {Ω : State} {s : Stmt} {S₀ : List (Outcome × State)} {R : Type}
    {K₀ : List (ContITree E R)} {k_out : ContITree E R} {Ω_J : State}
    {Ks : List (ContITreeT E R)} {k : ContITree E R} {ks : List (ContITree E R)}
    (heval : SymEvalStmtITree prog fnEnv Ω s S₀ K₀ k_out)
    (hlenKs : Ks.length = S₀.length)
    (hrel : ∀ (i : Nat) (hi : i < S₀.length), (S₀[i]'hi).1 = .unit →
      ∀ k', StateRelITree (S₀[i]'hi).2 Ω_J k' ((Ks[i]'(by omega)) k'))
    (hasm : assembleJoinContsITree k S₀ Ks ks = some K₀)
    (hunit : ∃ Ω_u, (Outcome.unit, Ω_u) ∈ S₀) :
    SymEvalStmtITree prog fnEnv Ω s ((.unit, Ω_J) :: S₀.filter isNonUnitBranch) (k :: ks) k_out := by
  obtain ⟨hlen₀, -, hlenks⟩ := assembleJoinContsITree_length hasm
  have hspec := assembleJoinContsITree_spec hasm [(.unit, Ω_J)] [k] rfl
  refine .join heval hlen₀.symm (by simp [hlenks]) ?_ ?_
  · intro i hi
    rcases hspec i hi (by omega) (by omega) with ⟨hu, hK⟩ | ⟨j, hj, hj', hS, hK⟩
    · refine ⟨0, by simp, by simp [hu], ?_⟩
      simp only [List.getElem_cons_zero]; rw [hK]; exact hrel i hi hu k
    · have hj₁ : j < ((Outcome.unit, Ω_J) :: S₀.filter isNonUnitBranch).length := hj
      have e₁ : ((Outcome.unit, Ω_J) :: S₀.filter isNonUnitBranch)[j]'hj₁ = S₀[i]'hi := by rw [hS]; rfl
      have e₂ : (k :: ks)[j]'(by simpa using hj') = K₀[i]'(by omega) := by rw [hK]; rfl
      refine ⟨j, hj₁, by rw [e₁], ?_⟩; rw [e₁, e₂]; exact .refl _ _
  · intro r Ω₁ hmem
    rcases List.mem_cons.mp hmem with hhd | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhd
      obtain ⟨Ω_u, hu⟩ := hunit; obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem hu
      have hr := hrel i hi (by rw [hiEq]) k; rw [hiEq] at hr; exact ⟨Ω_u, k, _, hu, hr⟩
    · exact ⟨Ω₁, k, k, (List.mem_filter.mp htl).1, .refl Ω₁ k⟩

def joinBranchesWithCertITree {E : Effect} {R : Type} (fixedAbs : List AbsId)
    (cert? : Option JoinCert) (S : List (Outcome × State)) (F : BranchContI E R) :
    List (Outcome × State) × BranchContI E R :=
  match cert? with
  | none => joinBranchesITree fixedAbs S F
  | some .skip | some (.loop _ _ _) => (S, F)
  | some (.join Ω_J steps) =>
    if hasEarlyExitOrJump S then (S, F)
    else
      let botVars := joinBotVars S
      let keepLoans := joinKeepLoans S
      let g := fun r Ω' => postReorgJoinBranchCoreITree (E := E) (R := R) fixedAbs botVars keepLoans r Ω'
      let S_reorg := S.map (fun p => (p.1, g p.1 p.2))
      let S_p := S_reorg.map (fun q => (q.1, q.2.1))
      let K_reorg := S_reorg.map (fun q => q.2.2)
      match unitStates S_p with
      | _ :: _ :: _ =>
        match joinRelContsWithStepsITree? Ω_J S_p steps with
        | some Ks =>
          ((.unit, Ω_J) :: S_p.filter isNonUnitBranch, fun K =>
            match K with
            | k :: ks =>
              match assembleJoinContsITree k S_p Ks ks with
              | some K₀ => F (List.zipWith (fun Kr k => Kr k) K_reorg K₀)
              | none => none
            | [] => none)
        | none => (S, F)
      | _ => (S, F)

theorem symEvalStmtITree_of_joinBranchesWithCertITree {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {fixedAbs : List AbsId} {cert? : Option JoinCert} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} {R : Type} {F : BranchContI E R}
    {K : List (ContITree E R)} {k_out : ContITree E R}
    (heval : ∀ K k, F K = some k → SymEvalStmtITree prog fnEnv Ω s S K k)
    (hF : (joinBranchesWithCertITree fixedAbs cert? S F).2 K = some k_out) :
    SymEvalStmtITree prog fnEnv Ω s (joinBranchesWithCertITree fixedAbs cert? S F).1 K k_out := by
  cases cert? with
  | none => exact symEvalStmtITree_of_joinBranchesITree heval hF
  | some c =>
    cases c with
    | skip | loop _ _ _ => exact heval K k_out hF
    | join Ω_J steps =>
      unfold joinBranchesWithCertITree at hF ⊢
      by_cases hx : hasEarlyExitOrJump S = Bool.true
      · simp only [hx, ↓reduceIte] at hF ⊢; exact heval K k_out hF
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def] at hF ⊢
        cases hu : unitStates (S.map (fun p => (p.1, (postReorgJoinBranchCoreITree (E := E) (R := R) fixedAbs (joinBotVars S) (joinKeepLoans S) p.1 p.2).1))) with
        | nil => simp only [hu] at hF ⊢; exact heval K k_out hF
        | cons Ω₀ rest =>
          cases rest with
          | nil => simp only [hu] at hF ⊢; exact heval K k_out hF
          | cons Ω₁ rest' =>
            simp only [hu] at hF ⊢
            cases hKs : joinRelContsWithStepsITree? (E := E) (R := R) Ω_J
                (S.map (fun p => (p.1, (postReorgJoinBranchCoreITree (E := E) (R := R) fixedAbs (joinBotVars S) (joinKeepLoans S) p.1 p.2).1))) steps with
            | none => simp only [hKs] at hF ⊢; exact heval K k_out hF
            | some Ks =>
              simp only [hKs] at hF ⊢
              obtain ⟨hlenKs, hrelKs⟩ := joinRelContsWithStepsITree?_spec hKs
              have hunit : ∃ Ω_u, (Outcome.unit, Ω_u) ∈ S.map (fun p => (p.1, (postReorgJoinBranchCoreITree (E := E) (R := R) fixedAbs (joinBotVars S) (joinKeepLoans S) p.1 p.2).1)) :=
                ⟨Ω₀, mem_of_mem_unitStates (by rw [hu]; exact List.mem_cons_self)⟩
              cases K with
              | nil => simp at hF
              | cons k ks =>
                simp only at hF; split at hF <;> try contradiction
                rename_i K₀ hasm
                rw [list_zipWith_apply_map] at hF
                have hlen := (assembleJoinContsITree_length hasm).1
                have h₂ := symEvalStmtITree_postReorg_map (prog := prog) (fnEnv := fnEnv)
                  (reorgITree_postReorgJoinBranchCoreITree fixedAbs (joinBotVars S) (joinKeepLoans S))
                  (by rw [hlen]; simp) (heval _ k_out hF)
                exact symEvalStmtITree_join_of_joinRelSpec h₂ hlenKs hrelKs hasm hunit

private def expandSymSumFallbackWithCertITree? {E : Effect} {R : Type}
    (fixedAbs : List AbsId) (cert? : Option JoinCert) (Ω : State)
    (next0 next1 : State → Option (List (Outcome × State) × BranchContI E R))
    (skipRetVar? : Option Var := none) :
    Option (List (Outcome × State) × BranchContI E R) :=
  match findBlockingSymSumInfo? fixedAbs Ω skipRetVar? with
  | some (h_hole, σ, σ₀, σ₁, τ₀, τ₁, _Ω_mid₀, _Ω_mid₁, Ω₀', Ω₁') =>
    match next0 Ω₀', next1 Ω₁' with
    | some (S₀, F₀), some (S₁, F₁) =>
      some (joinBranchesWithCertITree fixedAbs cert? (S₀ ++ S₁) (fun K =>
        match F₀ (K.take S₀.length), F₁ (K.drop S₀.length) with
        | some k₀, some k₁ => some (applyExpandSymSumITree Ω h_hole σ σ₀ σ₁ τ₀ τ₁ k₀ k₁)
        | _, _ => none))
    | _, _ => none
  | none => none

private theorem symEvalStmtITree_expandSymSumFallbackWithCert {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {fixedAbs : List AbsId} {cert? : Option JoinCert} {Ω : State} {s : Stmt} {R : Type}
    {next0 next1 : State → Option (List (Outcome × State) × BranchContI E R)}
    {skipRetVar? : Option Var}
    {S : List (Outcome × State)} {F : BranchContI E R} {K : List (ContITree E R)} {k_out : ContITree E R}
    (hnext0 : ∀ Ω' S' F' K' k', next0 Ω' = some (S', F') → F' K' = some k' →
      SymEvalStmtITree prog fnEnv Ω' s S' K' k')
    (hnext1 : ∀ Ω' S' F' K' k', next1 Ω' = some (S', F') → F' K' = some k' →
      SymEvalStmtITree prog fnEnv Ω' s S' K' k')
    (h : expandSymSumFallbackWithCertITree? fixedAbs cert? Ω next0 next1 skipRetVar? = some (S, F))
    (hF : F K = some k_out) :
    SymEvalStmtITree prog fnEnv Ω s S K k_out := by
  simp only [expandSymSumFallbackWithCertITree?] at h
  split at h <;> try contradiction
  rename_i h_hole σ σ₀ σ₁ τ₀ τ₁ Ω_mid₀ Ω_mid₁ Ω₀' Ω₁' hfind
  split at h <;> try contradiction
  rename_i S₀ F₀ S₁ F₁ h₀ h₁
  injection h with hEq
  obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
  refine symEvalStmtITree_of_joinBranchesWithCertITree (fun K k hF => ?_) hF
  split at hF <;> try contradiction
  rename_i k₀ k₁ hk₀ hk₁
  injection hF with hEq; subst hEq
  exact symEvalStmtITree_expandSymSum_atHole (findBlockingSymSumInfo?_spec hfind)
    (hnext0 Ω₀' S₀ F₀ _ k₀ h₀ hk₀) (hnext1 Ω₁' S₁ F₁ _ k₁ h₁ hk₁)

def evalContAutoWithCertITree? {E : Effect} {R : Type} (path : List Nat)
    (eval : List Nat → State → Option (List (Outcome × State) × BranchContI E R)) :
    Nat → List (Outcome × State) →
      Option (List (Outcome × State) × (List (ContITree E R) → Option (List (ContITree E R))))
  | _, [] => some ([], fun K => match K with | [] => some [] | _ => none)
  | idx, (r, Ω) :: rest =>
    if r == .unit then
      match eval ((idx + 1) :: path) Ω, evalContAutoWithCertITree? path eval (idx + 1) rest with
      | some (S₁, F₁), some (S_rest, F_rest) =>
        some (S₁ ++ S_rest, fun K =>
          match F₁ (K.take S₁.length) with
          | some k_unit =>
            match F_rest (K.drop S₁.length) with
            | some K₀_rest => some (k_unit :: K₀_rest)
            | none => none
          | none => none)
      | _, _ => none
    else
      match evalContAutoWithCertITree? path eval (idx + 1) rest with
      | some (S_rest, F_rest) =>
        some ((r, Ω) :: S_rest, fun K =>
          match K with
          | k :: ks => (F_rest ks).map (fun K₀_rest => k :: K₀_rest)
          | [] => none)
      | none => none

theorem symEvalContITree_of_evalContAutoWithCertITree? {E : Effect} {R : Type} {prog : Prog} {fnEnv : FnEnv E}
    {path : List Nat}
    {eval : List Nat → State → Option (List (Outcome × State) × BranchContI E R)} {s₁ : Stmt}
    (heval : ∀ p Ω S₁ F₁ K₁ k, eval p Ω = some (S₁, F₁) → F₁ K₁ = some k →
      SymEvalStmtITree prog fnEnv Ω s₁ S₁ K₁ k)
    {idx : Nat} {S₀ S : List (Outcome × State)}
    {F : List (ContITree E R) → Option (List (ContITree E R))} {K K₀ : List (ContITree E R)}
    (h : evalContAutoWithCertITree? path eval idx S₀ = some (S, F)) (hF : F K = some K₀) :
    SymEvalContITree prog fnEnv S₀ s₁ S K K₀ := by
  induction S₀ generalizing idx S F K K₀ with
  | nil =>
    simp only [evalContAutoWithCertITree?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases K with
    | nil => injection hF with hEq; subst hEq; exact .nil s₁
    | cons _ _ => simp at hF
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    simp only [evalContAutoWithCertITree?] at h
    split at h
    · rename_i hr
      have hr_eq : r = .unit := eq_of_beq hr; subst hr_eq
      split at h <;> try contradiction
      rename_i S₁ F₁ S_rest F_rest h₁ hrest
      injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
      simp only at hF
      split at hF <;> try contradiction
      rename_i k_unit hk
      split at hF <;> try contradiction
      rename_i K₀_rest hK₀
      injection hF with hEq; subst hEq
      have hK : K = (K.take S₁.length) ++ (K.drop S₁.length) := (List.take_append_drop S₁.length K).symm
      rw [hK]
      exact .consUnit (heval _ Ω S₁ F₁ _ k_unit h₁ hk) (ih hrest hK₀)
    · rename_i hr
      have hr_ne : r ≠ .unit := fun hEq => by subst hEq; simp at hr
      split at h <;> try contradiction
      rename_i S_rest F_rest hrest
      injection h with hEq; injection hEq with hS hF'; subst hS; subst hF'
      cases K with
      | nil => simp at hF
      | cons k ks =>
        simp only [Option.map_eq_some_iff] at hF
        obtain ⟨K₀_rest, hK₀, rfl⟩ := hF
        exact .consNonUnit hr_ne (ih hrest hK₀)

def evalStmtWithCertITree? {E : Effect} (joinOracle : JoinOracle)
    (policy : State → Stmt → Option (List ReorgStep)) (fixedAbs : List AbsId) :
    (fuel : Nat) → Prog → FnEnv E → ∀ {R : Type}, List Nat → State → Stmt → Var →
      (calleeMayUnwind : FunName → Bool := fun _ => Bool.false) →
      Option (List (Outcome × State) × BranchContI E R)
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, prog, fnEnv, R, path, Ω, s, retVar, calleeMayUnwind =>
    match s with
    | .skip => some ([(.unit, Ω)], singleContI (fun k => k))
    | .abort => some ([], abortContI)
    | .panic =>
      match tryReorgStmtITree? policy fixedAbs Ω .panic retVar with
      | some (Ω₁, K_r) =>
        (evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) path Ω₁ .panic retVar calleeMayUnwind).map
          fun (S', F') => (S', reorgContI K_r F')
      | none =>
        (if hasNonRetOuterEnvLoan Ω "" then
          expandSymSumFallbackWithCertITree? fixedAbs (joinOracle path) Ω
            (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) Ω' .panic retVar calleeMayUnwind)
            (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (1 :: path) Ω' .panic retVar calleeMayUnwind)
            (skipRetVar? := none)
         else none).orElse fun _ =>
          some ([(.panic, Ω)], singleContI (fun k => k))
    | .brk i => some ([(.brk i, Ω)], singleContI (fun k => k))
    | .cont i => some ([(.cont i, Ω)], singleContI (fun k => k))
    | .ret =>
      match tryReorgStmtITree? policy fixedAbs Ω .ret retVar with
      | some (Ω₁, K_r) =>
        (evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) path Ω₁ .ret retVar calleeMayUnwind).map
          fun (S', F') => (S', reorgContI K_r F')
      | none =>
        (if hasNonRetOuterEnvLoan Ω retVar then
          expandSymSumFallbackWithCertITree? fixedAbs (joinOracle path) Ω
            (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) Ω' .ret retVar calleeMayUnwind)
            (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (1 :: path) Ω' .ret retVar calleeMayUnwind)
            (skipRetVar? := some retVar)
         else none).orElse fun _ =>
          some ([(.ret, Ω)], singleContI (fun k => k))
    | .seq s₀ s₁ =>
      match evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) Ω s₀ retVar calleeMayUnwind with
      | some (S₀, F₀) =>
        (evalContAutoWithCertITree? path
          (fun p Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) p Ω' s₁ retVar calleeMayUnwind)
          0 S₀).map fun (S, Fc) => (S, fun K => (Fc K).bind F₀)
      | none => none
    | .assign p rv =>
      match stepAssignITree? Ω p rv with
      | some (Ω', K_a) => some ([(.unit, Ω')], singleContI K_a)
      | none =>
        match reorgRetryITree? policy fixedAbs Ω (.assign p rv) retVar fun Ω₁ =>
            evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) path Ω₁ (.assign p rv) retVar calleeMayUnwind with
        | some res => some res
        | none => expandSymSumFallbackWithCertITree? fixedAbs (joinOracle path) Ω
            (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) Ω' (.assign p rv) retVar calleeMayUnwind)
            (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (1 :: path) Ω' (.assign p rv) retVar calleeMayUnwind)
    | .output p =>
      match stepOutput? Ω p with
      | some Ω' => some ([(.unit, Ω')], singleContI (fun k => k))
      | none =>
        match reorgRetryITree? policy fixedAbs Ω (.output p) retVar fun Ω₁ =>
            evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) path Ω₁ (.output p) retVar calleeMayUnwind with
        | some res => some res
        | none => expandSymSumFallbackWithCertITree? fixedAbs (joinOracle path) Ω
            (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) Ω' (.output p) retVar calleeMayUnwind)
            (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (1 :: path) Ω' (.output p) retVar calleeMayUnwind)
    | .call dest fnName args onUnwind =>
      let sCall := Stmt.call dest fnName args onUnwind
      if calleeMayUnwind fnName then
        match stepCallWithPanicCoreITree? prog fnEnv Ω dest fnName args with
        | some (Ω_ok, Ω_unw, combine) =>
          let unwRetVar := if onUnwind.mayReturn then retVar else ""
          match evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (2 :: path) Ω_unw onUnwind unwRetVar calleeMayUnwind with
          | some (S_unw, F_unw) =>
            let S_raw := (.unit, Ω_ok) :: S_unw
            let F_raw := callWithPanicContI combine S_unw.length F_unw
            some (if S_unw.any (fun p => p.1 == .unit) then
              joinBranchesWithCertITree fixedAbs (joinOracle path) S_raw F_raw
            else (S_raw, F_raw))
          | none => none
        | none =>
          match reorgRetryITree? policy fixedAbs Ω sCall retVar
              (fun Ω₁ => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) path Ω₁ sCall retVar calleeMayUnwind)
              prog with
          | some res => some res
          | none => expandSymSumFallbackWithCertITree? fixedAbs (joinOracle path) Ω
              (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) Ω' sCall retVar calleeMayUnwind)
              (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (1 :: path) Ω' sCall retVar calleeMayUnwind)
      else
        match stepCallWithSplitProjITree? prog fnEnv Ω dest fnName args with
        | some (Ω', K_c) => some ([(.unit, Ω')], singleContI K_c)
        | none =>
          match reorgRetryITree? policy fixedAbs Ω sCall retVar
              (fun Ω₁ => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) path Ω₁ sCall retVar calleeMayUnwind)
              prog with
          | some res => some res
          | none => expandSymSumFallbackWithCertITree? fixedAbs (joinOracle path) Ω
              (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) Ω' sCall retVar calleeMayUnwind)
              (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (1 :: path) Ω' sCall retVar calleeMayUnwind)
    | .ite cond s₀ s₁ =>
      withNat Ω.nextSym fun σ_next =>
      match evalOp? Ω σ_next cond with
      | some (v, Ω') =>
        if Ω.envTypesPreserved Ω' then
          match v with
          | .lit (.bool Bool.true) =>
            evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) Ω' s₀ retVar calleeMayUnwind
          | .lit (.bool Bool.false) =>
            evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (1 :: path) Ω' s₁ retVar calleeMayUnwind
          | _ =>
            match v.stripLoans with
            | .sym σ .bool =>
              withNat σ fun σ =>
              match evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) (Ω'.substSymFast σ .true) s₀ retVar calleeMayUnwind,
                    evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (1 :: path) (Ω'.substSymFast σ .false) s₁ retVar calleeMayUnwind with
              | some (S₀, F₀), some (S₁, F₁) =>
                some (joinBranchesWithCertITree fixedAbs (joinOracle path) (S₀ ++ S₁) (fun K =>
                  match F₀ (K.take S₀.length), F₁ (K.drop S₀.length) with
                  | some k₀, some k₁ =>
                    some (fun ρ => ITree.bind (translateOperandITree Ω cond ρ) fun
                      | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub)
                  | _, _ => none))
              | _, _ => none
            | _ => none
        else none
      | none => reorgRetryITree? policy fixedAbs Ω (.ite cond s₀ s₁) retVar fun Ω₁ =>
          evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) path Ω₁ (.ite cond s₀ s₁) retVar calleeMayUnwind
    | .matchSum p s₀ s₁ =>
      match readPlace? Ω .imm p with
      | some v =>
        match v.stripLoans with
        | .left _ _ => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) Ω s₀ retVar calleeMayUnwind
        | .right _ _ => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (1 :: path) Ω s₁ retVar calleeMayUnwind
        | .sym σ (.sum τ₀ τ₁) =>
          withNat σ fun σ => withNat Ω.nextSym fun σ₀ => withNat (σ₀ + 1) fun σ₁ =>
          if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ then
            match evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) (Ω.substSymFast σ (.left (.sym σ₀ τ₀) τ₁)) s₀ retVar calleeMayUnwind,
                  evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (1 :: path) (Ω.substSymFast σ (.right (.sym σ₁ τ₁) τ₀)) s₁ retVar calleeMayUnwind with
            | some (S₀, F₀), some (S₁, F₁) =>
              some (joinBranchesWithCertITree fixedAbs (joinOracle path) (S₀ ++ S₁) (fun K =>
                match F₀ (K.take S₀.length), F₁ (K.drop S₀.length) with
                | some k₀, some k₁ =>
                  some (fun ρ => ITree.bind (translatePlaceITree Ω p ρ) fun
                    | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv) | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv) | _ => ITree.ub)
                | _, _ => none))
            | _, _ => none
          else none
        | .symB σ (.sum τ₀ τ₁) =>
          withNat σ fun σ => withNat Ω.nextSym fun σ₀ => withNat (σ₀ + 1) fun σ₁ =>
          match expandSymSumInfo? Ω p σ σ₀ σ₁ τ₀ τ₁ with
          | some (h_hole, _Ω_mid₀, _Ω_mid₁, Ω₀', Ω₁') =>
            match evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) Ω₀' s₀ retVar calleeMayUnwind,
                  evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (1 :: path) Ω₁' s₁ retVar calleeMayUnwind with
            | some (S₀, F₀), some (S₁, F₁) =>
              some (joinBranchesWithCertITree fixedAbs (joinOracle path) (S₀ ++ S₁) (fun K =>
                match F₀ (K.take S₀.length), F₁ (K.drop S₀.length) with
                | some k₀, some k₁ => some (applyExpandSymSumITree Ω h_hole σ σ₀ σ₁ τ₀ τ₁ k₀ k₁)
                | _, _ => none))
            | _, _ => none
          | none => none
        | _ => reorgRetryITree? policy fixedAbs Ω (.matchSum p s₀ s₁) retVar fun Ω₁ =>
            evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) path Ω₁ (.matchSum p s₀ s₁) retVar calleeMayUnwind
      | none => reorgRetryITree? policy fixedAbs Ω (.matchSum p s₀ s₁) retVar fun Ω₁ =>
          evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) path Ω₁ (.matchSum p s₀ s₁) retVar calleeMayUnwind
    | .loop body =>
      let R_loop := SemEnv E ⊕ (Nat × SemEnv E)
      let evalBodyS : State → Option (List (Outcome × State)) := fun Ω_c =>
        (evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R_loop) (0 :: path) Ω_c body retVar calleeMayUnwind).map
          (fun (S_b, _) => S_b.map (fun p => (p.1, (postReorgLoopBranchITree (E := E) (R := R_loop) fixedAbs Ω p.1 p.2).1)))
      match resolveLoopInv? fixedAbs (joinOracle path) evalBodyS Ω with
      | some (Ω_inv, steps_init, contSteps) =>
        match stateRelToTargetITree? Ω steps_init Ω_inv with
        | some K_init =>
          match evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R_loop) (0 :: path) Ω_inv body retVar calleeMayUnwind with
          | some (S_body_raw, F_body) =>
            let botVars := Ω.botVars
            let keepLoans := Ω.allLoansInNamedVars.filter (fun ℓ => !Ω.hasBorrowShrRes ℓ)
            let g := fun r Ω' => postReorgLoopBranchCoreITree (E := E) (R := R_loop) fixedAbs botVars keepLoans r Ω'
            let S_reorg := S_body_raw.map (fun p => (p.1, g p.1 p.2))
            let S_body := S_reorg.map (fun q => (q.1, q.2.1))
            let K_reorg := S_reorg.map (fun q => q.2.2)
            let exit_branches := S_body.filter isExitBranch
            let relCont : Option (List StateRelStep) → State → Option (ContITreeT E R_loop) := fun st? Ω_body =>
              match st? with
              | some steps => stateRelToTargetITree? Ω_body steps Ω_inv
              | none =>
                (stateRelToTargetITree? Ω_body
                  (solveLoopContSteps Ω_inv Ω_body (fastLoopContSteps fixedAbs Ω Ω_inv Ω_body)) Ω_inv).orElse
                  fun _ => stateRelWithJoinITree? Ω_body Ω_inv
            match loopBodyContsWithCertITree Ω_inv relCont contSteps S_body 0, evalLoopContAuto? exit_branches with
            | some K_body, some S =>
              some (S, fun K =>
                if K.length == exit_branches.length then
                  (F_body (List.zipWith (fun Kr k => Kr k) K_reorg K_body)).map fun k_body =>
                    K_init (fun ρ => buildLoopITree k_body K (ρ.restrictToState Ω_inv))
                else none)
            | _, _ => none
          | none => none
        | none => none
      | none => none

theorem symEvalStmtITree_of_evalStmtWithCertITree? {E : Effect} {joinOracle : JoinOracle}
    {policy : State → Stmt → Option (List ReorgStep)} {fixedAbs : List AbsId}
    {fuel : Nat} {prog : Prog} {fnEnv : FnEnv E} {retVar : Var}
    {calleeMayUnwind : FunName → Bool} {R : Type}
    {path : List Nat} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} {F : BranchContI E R}
    {K : List (ContITree E R)} {k_out : ContITree E R}
    (h : evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv path Ω s retVar calleeMayUnwind = some (S, F))
    (hF : F K = some k_out) :
    SymEvalStmtITree prog fnEnv Ω s S K k_out := by
  induction fuel generalizing R retVar path Ω s S F K k_out with
  | zero => simp [evalStmtWithCertITree?] at h
  | succ fuel ih =>
    cases s with
    | skip =>
      simp only [evalStmtWithCertITree?] at h; injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact .skip Ω k
    | abort =>
      simp only [evalStmtWithCertITree?] at h; injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := abortContI_eq_some hF; exact .abort Ω
    | panic =>
      simp only [evalStmtWithCertITree?] at h
      split at h
      · rename_i Ω₁ K_r hreorg
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨S', F'⟩, hnext, rfl, rfl⟩ := h
        exact symEvalStmtITree_reorgCont (reorgITree_of_tryReorgStmtITree? hreorg) (fun _ hk' => ih hnext hk') hF
      · cases hfb : (if hasNonRetOuterEnvLoan Ω "" then
            expandSymSumFallbackWithCertITree? fixedAbs (joinOracle path) Ω
              (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) Ω' .panic retVar calleeMayUnwind)
              (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (1 :: path) Ω' .panic retVar calleeMayUnwind)
              (skipRetVar? := none)
          else none) with
        | some p =>
          rw [hfb] at h
          simp only [Option.orElse, Option.some.injEq] at h
          subst h
          split at hfb
          · exact symEvalStmtITree_expandSymSumFallbackWithCert
              (fun _ _ _ _ _ hnext hk' => ih hnext hk') (fun _ _ _ _ _ hnext hk' => ih hnext hk') hfb hF
          · cases hfb
        | none =>
          rw [hfb] at h
          simp only [Option.orElse] at h
          injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
          obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact .panic Ω k
    | brk i =>
      simp only [evalStmtWithCertITree?] at h; injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact .brk Ω i k
    | cont i =>
      simp only [evalStmtWithCertITree?] at h; injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact .cont Ω i k
    | ret =>
      simp only [evalStmtWithCertITree?] at h
      split at h
      · rename_i Ω₁ K_r hreorg
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨S', F'⟩, hnext, rfl, rfl⟩ := h
        exact symEvalStmtITree_reorgCont (reorgITree_of_tryReorgStmtITree? hreorg) (fun _ hk' => ih hnext hk') hF
      · cases hfb : (if hasNonRetOuterEnvLoan Ω retVar then
            expandSymSumFallbackWithCertITree? fixedAbs (joinOracle path) Ω
              (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (0 :: path) Ω' .ret retVar calleeMayUnwind)
              (fun Ω' => evalStmtWithCertITree? joinOracle policy fixedAbs fuel prog fnEnv (R := R) (1 :: path) Ω' .ret retVar calleeMayUnwind)
              (skipRetVar? := some retVar)
          else none) with
        | some p =>
          rw [hfb] at h
          simp only [Option.orElse, Option.some.injEq] at h
          subst h
          split at hfb
          · exact symEvalStmtITree_expandSymSumFallbackWithCert
              (fun _ _ _ _ _ hnext hk' => ih hnext hk') (fun _ _ _ _ _ hnext hk' => ih hnext hk') hfb hF
          · cases hfb
        | none =>
          rw [hfb] at h
          simp only [Option.orElse] at h
          injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
          obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact .ret Ω k
    | seq s₀ s₁ =>
      simp only [evalStmtWithCertITree?] at h; split at h <;> try contradiction
      rename_i S₀ F₀ hs₀; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨S', Fc⟩, hcont, rfl, rfl⟩ := h; simp only [Option.bind_eq_some_iff] at hF
      obtain ⟨K₀, hK₀, hF₀⟩ := hF
      exact .seq (ih hs₀ hF₀)
        (symEvalContITree_of_evalContAutoWithCertITree? (fun _ _ _ _ _ _ h₁ hk => ih h₁ hk) hcont hK₀)
    | assign p rv =>
      simp only [evalStmtWithCertITree?] at h
      split at h
      · rename_i Ω' K_a hstep; injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
        obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact symEvalStmtITree_assign_of_stepAssignITree? hstep k
      · split at h
        · injection h with hEq; subst hEq; rename_i hreorg
          exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') hreorg hF
        · exact symEvalStmtITree_expandSymSumFallbackWithCert
            (fun _ _ _ _ _ hnext hk' => ih hnext hk') (fun _ _ _ _ _ hnext hk' => ih hnext hk') h hF
    | output p =>
      simp only [evalStmtWithCertITree?] at h
      split at h
      · rename_i Ω' hstep; injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
        obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]; exact symEvalStmtITree_output_of_stepOutput? hstep k
      · split at h
        · injection h with hEq; subst hEq; rename_i hreorg
          exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') hreorg hF
        · exact symEvalStmtITree_expandSymSumFallbackWithCert
            (fun _ _ _ _ _ hnext hk' => ih hnext hk') (fun _ _ _ _ _ hnext hk' => ih hnext hk') h hF
    | callUnwind dest fnName args onUnwind =>
      simp only [evalStmtWithCertITree?] at h
      split at h
      · split at h
        · rename_i _ Ω_ok Ω_unw combine hstep
          split at h <;> try contradiction
          rename_i S_unw F_unw hunw
          injection h with hEq
          have hraw : ∀ K' k',
              callWithPanicContI combine S_unw.length F_unw K' = some k' →
              SymEvalStmtITree prog fnEnv Ω (.call dest fnName args onUnwind)
                ((.unit, Ω_ok) :: S_unw) K' k' := by
            intro K' k' hk'
            obtain ⟨k_ok, K_unw, k_unw, rfl, hlen_unw, hF_unw, rfl⟩ := callWithPanicContI_eq_some hk'
            exact symEvalStmtITree_callWithPanic_of_stepCallWithPanicCoreITree?
              hstep (ih hunw hF_unw) hlen_unw.symm
          split at hEq
          · obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
            exact symEvalStmtITree_of_joinBranchesWithCertITree hraw hF
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq.symm
            exact hraw K k_out hF
        · split at h
          · injection h with hEq; subst hEq; rename_i hreorg
            exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') hreorg hF
          · exact symEvalStmtITree_expandSymSumFallbackWithCert
              (fun _ _ _ _ _ hnext hk' => ih hnext hk') (fun _ _ _ _ _ hnext hk' => ih hnext hk') h hF
      · split at h
        · rename_i _ Ω' K_c hstep; injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
          obtain ⟨k, rfl, hEq⟩ := singleContI_eq_some hF; rw [hEq]
          exact symEvalStmtITree_call_of_stepCallWithSplitProjITree? hstep k
        · split at h
          · injection h with hEq; subst hEq; rename_i hreorg
            exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') hreorg hF
          · exact symEvalStmtITree_expandSymSumFallbackWithCert
              (fun _ _ _ _ _ hnext hk' => ih hnext hk') (fun _ _ _ _ _ hnext hk' => ih hnext hk') h hF
    | ite cond s₀ s₁ =>
      simp only [evalStmtWithCertITree?, withNat_eq] at h
      split at h
      · rename_i v Ω' hcond; split at h <;> try contradiction
        rename_i htys
        split at h
        · exact .ifTrue (evalOp_of_evalOp? hcond) (ih h hF) htys
        · exact .ifFalse (evalOp_of_evalOp? hcond) (ih h hF) htys
        · split at h <;> try contradiction
          rename_i σ hstrip
          split at h <;> try contradiction
          rename_i S₀ F₀ S₁ F₁ hs₀ hs₁
          injection h with hEq
          obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
          refine symEvalStmtITree_of_joinBranchesWithCertITree (fun K k hF => ?_) hF
          split at hF <;> try contradiction
          rename_i k₀ k₁ hk₀ hk₁
          injection hF with hEq; subst hEq; have hs₀' := ih hs₀ hk₀; have hs₁' := ih hs₁ hk₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact symEvalStmtITree_ite_symbolic (evalOp_of_evalOp? hcond) hstrip hs₀' hs₁' htys
      · exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') h hF
    | matchSum p s₀ s₁ =>
      simp only [evalStmtWithCertITree?, withNat_eq] at h
      split at h
      · rename_i v hrd
        split at h
        · rename_i v' τ₁ hstrip; exact .matchSum (readPlace_of_readPlace? hrd) (Or.inl ⟨v', τ₁, hstrip, rfl⟩) (ih h hF)
        · rename_i v' τ₀ hstrip; exact .matchSum (readPlace_of_readPlace? hrd) (Or.inr ⟨v', τ₀, hstrip, rfl⟩) (ih h hF)
        · rename_i σ τ₀ τ₁ hstrip
          split at h <;> try contradiction
          rename_i hfresh; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfresh
          split at h <;> try contradiction
          rename_i S₀ F₀ S₁ F₁ hs₀ hs₁
          injection h with hEq
          obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
          refine symEvalStmtITree_of_joinBranchesWithCertITree (fun K k hF => ?_) hF
          split at hF <;> try contradiction
          rename_i k₀ k₁ hk₀ hk₁
          injection hF with hEq; subst hEq; have hs₀' := ih hs₀ hk₀; have hs₁' := ih hs₁ hk₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact symEvalStmtITree_matchSum_symbolic (readPlace_of_readPlace? hrd) hstrip
            (State.freshSym_of_hasSym_false hfresh.1) (State.freshSym_of_hasSym_false hfresh.2) hs₀' hs₁'
        · rename_i σ τ₀ τ₁ hstrip
          split at h <;> try contradiction
          rename_i h_hole Ω_mid₀ Ω_mid₁ Ω₀' Ω₁' hinfo
          split at h <;> try contradiction
          rename_i S₀ F₀ S₁ F₁ hs₀ hs₁
          injection h with hEq
          obtain ⟨rfl, rfl⟩ : S = _ ∧ F = _ := ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
          refine symEvalStmtITree_of_joinBranchesWithCertITree (fun K k hF => ?_) hF
          split at hF <;> try contradiction
          rename_i k₀ k₁ hk₀ hk₁
          injection hF with hEq; subst hEq
          exact symEvalStmtITree_matchSum_symB hinfo (ih hs₀ hk₀) (ih hs₁ hk₁)
        · exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') h hF
      · exact symEvalStmtITree_reorgRetry (fun _ _ _ hnext _ hk' => ih hnext hk') h hF
    | loop body =>
      simp only [evalStmtWithCertITree?] at h
      split at h <;> try contradiction
      rename_i Ω_inv steps_init contSteps _
      split at h <;> try contradiction
      rename_i K_init hinit
      split at h <;> try contradiction
      rename_i S_body_raw F_body hbody
      have hSb : (S_body_raw.map (fun p => (p.1, postReorgLoopBranchCoreITree (E := E) (R := SemEnv E ⊕ (Nat × SemEnv E))
            fixedAbs Ω.botVars (Ω.allLoansInNamedVars.filter (fun ℓ => !Ω.hasBorrowShrRes ℓ)) p.1 p.2))).map
            (fun q => (q.1, q.2.1)) =
          S_body_raw.map (fun p => (p.1, (postReorgLoopBranchCoreITree (E := E) (R := SemEnv E ⊕ (Nat × SemEnv E))
            fixedAbs Ω.botVars (Ω.allLoansInNamedVars.filter (fun ℓ => !Ω.hasBorrowShrRes ℓ)) p.1 p.2).1)) := by
        simp [List.map_map, Function.comp_def]
      have hKr : (S_body_raw.map (fun p => (p.1, postReorgLoopBranchCoreITree (E := E) (R := SemEnv E ⊕ (Nat × SemEnv E))
            fixedAbs Ω.botVars (Ω.allLoansInNamedVars.filter (fun ℓ => !Ω.hasBorrowShrRes ℓ)) p.1 p.2))).map
            (fun q => q.2.2) =
          S_body_raw.map (fun p => (postReorgLoopBranchCoreITree (E := E) (R := SemEnv E ⊕ (Nat × SemEnv E))
            fixedAbs Ω.botVars (Ω.allLoansInNamedVars.filter (fun ℓ => !Ω.hasBorrowShrRes ℓ)) p.1 p.2).2) := by
        simp [List.map_map, Function.comp_def]
      rw [hSb] at h
      split at h <;> try contradiction
      rename_i K_body S_out hK_body hloopCont
      injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      simp only at hF
      split at hF <;> try contradiction
      rename_i hlenK
      simp only [Option.map_eq_some_iff] at hF
      obtain ⟨k_body, hk_body, rfl⟩ := hF
      simp only [beq_iff_eq] at hlenK
      rw [hKr, list_zipWith_apply_map] at hk_body
      let hbody' := symEvalStmtITree_postReorg_map (prog := prog) (fnEnv := fnEnv)
        (reorgITree_postReorgLoopBranchCoreITree fixedAbs Ω.botVars
          (Ω.allLoansInNamedVars.filter (fun ℓ => !Ω.hasBorrowShrRes ℓ)))
        (by rw [loopBodyContsWithCertITree_length hK_body, List.length_map]) (ih hbody hk_body)
      refine .loopFixpoint (stateRelITree_of_stateRelToTargetITree? hinit _) hbody'
        (loopBodyContsWithCertITree_length hK_body).symm ?_ (fun _ _ hmem => (List.mem_filter.mp hmem).1)
        (symEvalLoopContITree_of_evalLoopContAuto? hloopCont hlenK)
      exact loopBodyContsWithCertITree_spec (fun st? Ω_b K_c hc k => by
        cases st? with
        | some steps => exact stateRelITree_of_stateRelToTargetITree? hc k
        | none =>
          cases h₁ : stateRelToTargetITree? (E := E) (R := SemEnv E ⊕ (Nat × SemEnv E)) Ω_b
              (solveLoopContSteps Ω_inv Ω_b (fastLoopContSteps fixedAbs Ω Ω_inv Ω_b)) Ω_inv with
          | some K' => rw [h₁] at hc; simp only [Option.orElse, Option.some.injEq] at hc; subst hc; exact stateRelITree_of_stateRelToTargetITree? h₁ k
          | none => rw [h₁] at hc; simp only [Option.orElse] at hc; exact stateRelITree_of_stateRelWithJoinITree? hc k)
        hK_body [] rfl _ rfl

def checkBranchWithCertITree? {E : Effect} (fd : FunDecl) (Ω₀ : State)
    (steps? : Option (List StateRelStep)) :
    Outcome × State → Option (ContITree E (FnOutcome E))
  | (.panic, Ω') =>
    match finalFlatPanicStateAuto? fd Ω₀ Ω' with
    | some Ω₁_p =>
      let rel? :=
        match steps? with
        | some st => stateRelToTargetITree? Ω' st Ω₁_p
        | none => stateRelWithJoinITree? Ω' Ω₁_p
      rel?.map fun K =>
        K (finalContPanicITree fd fd.regions)
    | none => none
  | (.ret, Ω') =>
    match finalFlatStateAuto? fd Ω₀ Ω' with
    | some (_, Ω₁) =>
      let rel? :=
        match steps? with
        | some st => stateRelToTargetITree? Ω' st Ω₁
        | none => stateRelWithJoinITree? Ω' Ω₁
      rel?.map fun K =>
        K (finalContITree fd fd.regions)
    | none => none
  | _ => none

theorem branch_ok_of_checkBranchWithCertITree? {E : Effect} {fd : FunDecl} {Ω₀ : State}
    {steps? : Option (List StateRelStep)}
    {res : Outcome × State} {k : ContITree E (FnOutcome E)}
    (h : checkBranchWithCertITree? fd Ω₀ steps? res = some k)
    (houtlives : fd.outlives = [] := by decide) :
    (∃ Ω' Ω₁_p, res = (.panic, Ω') ∧ FinalSymPanic fd fd.regions fd.extAbs Ω₀ Ω' Ω₁_p ∧
      StateRelITree Ω' Ω₁_p (finalContPanicITree fd fd.regions) k) ∨
    (∃ Ω' Ω₁, res = (.ret, Ω') ∧ FinalSym fd fd.regions fd.extAbs Ω₀ Ω' Ω₁ ∧
      StateRelITree Ω' Ω₁ (finalContITree fd fd.regions) k) := by
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchWithCertITree?] at h
  | panic =>
    simp only [checkBranchWithCertITree?] at h
    split at h <;> try contradiction
    rename_i Ω₁_p hfin
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨K, hrel, rfl⟩ := h
    cases steps? with
    | some st =>
      exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymPanic_of_finalFlatPanicStateAuto? hfin,
        stateRelITree_of_stateRelToTargetITree? hrel _⟩
    | none =>
      exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymPanic_of_finalFlatPanicStateAuto? hfin,
        stateRelITree_of_stateRelWithJoinITree? hrel _⟩
  | ret =>
    simp only [checkBranchWithCertITree?] at h
    split at h <;> try contradiction
    rename_i v_out Ω₁ hfin
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨K, hrel, rfl⟩ := h
    cases steps? with
    | some st =>
      exact Or.inr ⟨Ω', Ω₁, rfl, finalSym_of_finalFlatStateAuto? hfin houtlives,
        stateRelITree_of_stateRelToTargetITree? hrel _⟩
    | none =>
      exact Or.inr ⟨Ω', Ω₁, rfl, finalSym_of_finalFlatStateAuto? hfin houtlives,
        stateRelITree_of_stateRelWithJoinITree? hrel _⟩

def finalContsWithCertITree? {E : Effect} (fd : FunDecl) (Ω₀ : State) :
    List (Option (List StateRelStep)) → List (Outcome × State) →
      Option (List (ContITree E (FnOutcome E)))
  | _, [] => some []
  | st? :: restSt, res :: rest =>
    match checkBranchWithCertITree? fd Ω₀ st? res, finalContsWithCertITree? fd Ω₀ restSt rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none
  | [], res :: rest =>
    match checkBranchWithCertITree? fd Ω₀ none res, finalContsWithCertITree? fd Ω₀ [] rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none

theorem finalContsWithCertITree?_spec {E : Effect} {fd : FunDecl} {Ω₀ : State}
    {stepsList : List (Option (List StateRelStep))} {S : List (Outcome × State)}
    {K : List (ContITree E (FnOutcome E))}
    (h : finalContsWithCertITree? fd Ω₀ stepsList S = some K)
    (houtlives : fd.outlives = [] := by decide) :
    ∃ (hlen : S.length = K.length),
      ∀ (i : Nat) (hi : i < S.length),
        (∃ Ω' Ω₁_p, S[i]'hi = (.panic, Ω') ∧
          FinalSymPanic fd fd.regions fd.extAbs Ω₀ Ω' Ω₁_p ∧
          StateRelITree Ω' Ω₁_p (finalContPanicITree fd fd.regions) (K[i]'(by omega))) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSym fd fd.regions fd.extAbs Ω₀ Ω' Ω₁ ∧
          StateRelITree Ω' Ω₁ (finalContITree fd fd.regions) (K[i]'(by omega))) := by
  induction S generalizing stepsList K with
  | nil => simp only [finalContsWithCertITree?, Option.some.injEq] at h; subst h; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons res rest ih =>
    cases stepsList with
    | nil =>
      simp only [finalContsWithCertITree?] at h; split at h <;> try contradiction
      rename_i k ks hk hks; injection h with hEq; subst hEq
      obtain ⟨hlen, hrest⟩ := ih hks; refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => exact branch_ok_of_checkBranchWithCertITree? hk houtlives
      | succ i' => simpa using hrest i' (by simpa using hi)
    | cons st? restSt =>
      simp only [finalContsWithCertITree?] at h; split at h <;> try contradiction
      rename_i k ks hk hks; injection h with hEq; subst hEq
      obtain ⟨hlen, hrest⟩ := ih hks; refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => exact branch_ok_of_checkBranchWithCertITree? hk houtlives
      | succ i' => simpa using hrest i' (by simpa using hi)

def synthesizeFunSemWithCertITree? {E : Effect}
    (joinEntries : List (List Nat × JoinCert)) (finalSteps : List (Option (List StateRelStep)))
    (policy : State → Stmt → Option (List ReorgStep))
    (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl) (fuel : Nat := 200)
    (externMayUnwind : FunName → Bool := fun _ => Bool.false) :
    Option (FnSem E) :=
  match fd.initStateAuto? with
  | some (paramVals, Ω₀) =>
    if fd.regionsStaticWF then
      let allAbsIds := Ω₀.abs.map RegionAbs.absId
      let calleeMay := prog.mayUnwind externMayUnwind
      match evalStmtWithCertITree? (lookupJoinOracle joinEntries) policy fd.regions fuel prog fnEnv [] Ω₀ fd.body fd.retVar calleeMay with
      | some (S_raw, F_raw) =>
        let (S, F) := postReorgPanicBranchesITree fd.regions S_raw F_raw
        match finalContsWithCertITree? fd Ω₀ finalSteps S with
        | some K => (F K).map (initSymWrapITree fd allAbsIds paramVals Ω₀.abs)
        | none => none
      | none => none
    else none
  | none => none

theorem borrowChecksSem_of_synthesizeFunSemWithCertITree? {E : Effect}
    {joinEntries : List (List Nat × JoinCert)} {finalSteps : List (Option (List StateRelStep))}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    (h : synthesizeFunSemWithCertITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind = some fnSem) :
    BorrowChecksSem prog fnEnv fd fnSem := by
  simp only [synthesizeFunSemWithCertITree?] at h
  split at h <;> try contradiction
  rename_i paramVals Ω₀ hinit
  split at h <;> try contradiction
  rename_i hregs
  split at h <;> try contradiction
  rename_i S_raw F_raw heval
  split at h <;> try contradiction
  rename_i K hK
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨e_body, hF, rfl⟩ := h
  obtain ⟨hlen, hbranches⟩ := finalContsWithCertITree?_spec hK (outlives_eq_nil_of_initStateAuto? hinit)
  exact ⟨fd.regions, fd.extAbs, paramVals, Ω₀,
    (postReorgPanicBranchesITree fd.regions S_raw F_raw).1, K, e_body,
    initSym_of_initStateAuto? hinit,
    symEvalStmtITree_of_postReorgPanicBranchesITree
      (fun _ _ hk₀ => symEvalStmtITree_of_evalStmtWithCertITree? heval hk₀) hF,
    hlen, hregs, fun _ => rfl, hbranches,
    nestedInnerRegions_eq_nil_of_initStateAuto? hinit⟩

theorem borrowChecksITree_of_synthesizeFunSemWithCertITree? {E : Effect}
    {joinEntries : List (List Nat × JoinCert)} {finalSteps : List (Option (List StateRelStep))}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLean E fd}
    (hsynth : synthesizeFunSemWithCertITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSem fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITree prog fnEnv fd f_lean := by
  rcases borrowChecksSem_of_synthesizeFunSemWithCertITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr, hflat⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr, hflat⟩

theorem borrowChecksITree_of_certIsSome {E : Effect}
    (joinEntries : List (List Nat × JoinCert)) (finalSteps : List (Option (List StateRelStep)))
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLean E fd}
    (hsome : (synthesizeFunSemWithCertITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSem fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeFunSemWithCertITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITree prog fnEnv fd f_lean :=
  borrowChecksITree_of_synthesizeFunSemWithCertITree? (Option.some_get hsome).symm heq

theorem borrowChecksITreePanic_of_synthesizeFunSemWithCertITree? {E : Effect}
    {joinEntries : List (List Nat × JoinCert)} {finalSteps : List (Option (List StateRelStep))}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanPanic E fd}
    (hsynth : synthesizeFunSemWithCertITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanic fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanic prog fnEnv fd f_lean := by
  rcases borrowChecksSem_of_synthesizeFunSemWithCertITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr, hflat⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr, hflat⟩

theorem borrowChecksITreePanic_of_certIsSome {E : Effect}
    (joinEntries : List (List Nat × JoinCert)) (finalSteps : List (Option (List StateRelStep)))
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanPanic E fd}
    (hsome : (synthesizeFunSemWithCertITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanic fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeFunSemWithCertITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanic prog fnEnv fd f_lean :=
  borrowChecksITreePanic_of_synthesizeFunSemWithCertITree? (Option.some_get hsome).symm heq

/-! ### Stage 1b Nested Certified Synthesis (`BorrowChecksSemNested` & `BorrowChecksITreeNested`) -/

def checkBranchWithCertNestedITree? {E : Effect} (fd : FunDecl) (Ω₀ : State)
    (steps? : Option (List StateRelStep)) :
    Outcome × State → Option (ContITree E (FnOutcome E))
  | (.panic, Ω') =>
    match fd.finalNestedPanicStateAuto? Ω₀ Ω' with
    | some Ω₁_p =>
      let rel? :=
        match steps? with
        | some st => stateRelToTargetITree? Ω' st Ω₁_p
        | none => stateRelWithJoinITree? Ω' Ω₁_p
      rel?.map fun K =>
        K (finalContNestedPanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p)
    | none => none
  | (.ret, Ω') =>
    match fd.finalNestedStateAuto? Ω₀ Ω' with
    | some (_, Ω₁) =>
      let rel? :=
        match steps? with
        | some st => stateRelToTargetITree? Ω' st Ω₁
        | none => stateRelWithJoinITree? Ω' Ω₁
      rel?.map fun K =>
        K (finalContNestedITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁)
    | none => none
  | _ => none

theorem branch_ok_of_checkBranchWithCertNestedITree? {E : Effect} {fd : FunDecl} {Ω₀ : State}
    {steps? : Option (List StateRelStep)}
    {res : Outcome × State} {k : ContITree E (FnOutcome E)}
    (h : checkBranchWithCertNestedITree? fd Ω₀ steps? res = some k) :
    (∃ Ω' Ω₁_p, res = (.panic, Ω') ∧ FinalSymPanic fd fd.regions fd.extAbsNested Ω₀ Ω' Ω₁_p ∧
      StateRelITree Ω' Ω₁_p
        (finalContNestedPanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p) k) ∨
    (∃ Ω' Ω₁, res = (.ret, Ω') ∧ FinalSym fd fd.regions fd.extAbsNested Ω₀ Ω' Ω₁ ∧
      StateRelITree Ω' Ω₁
        (finalContNestedITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁) k) := by
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchWithCertNestedITree?] at h
  | panic =>
    simp only [checkBranchWithCertNestedITree?] at h
    split at h <;> try contradiction
    rename_i Ω₁_p hfin
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨K, hrel, rfl⟩ := h
    cases steps? with
    | some st =>
      exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymPanic_of_finalNestedPanicStateAuto? hfin,
        stateRelITree_of_stateRelToTargetITree? hrel _⟩
    | none =>
      exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymPanic_of_finalNestedPanicStateAuto? hfin,
        stateRelITree_of_stateRelWithJoinITree? hrel _⟩
  | ret =>
    simp only [checkBranchWithCertNestedITree?] at h
    split at h <;> try contradiction
    rename_i v_out Ω₁ hfin
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨K, hrel, rfl⟩ := h
    cases steps? with
    | some st =>
      exact Or.inr ⟨Ω', Ω₁, rfl, finalSym_of_finalNestedStateAuto? hfin,
        stateRelITree_of_stateRelToTargetITree? hrel _⟩
    | none =>
      exact Or.inr ⟨Ω', Ω₁, rfl, finalSym_of_finalNestedStateAuto? hfin,
        stateRelITree_of_stateRelWithJoinITree? hrel _⟩

def finalContsWithCertNestedITree? {E : Effect} (fd : FunDecl) (Ω₀ : State) :
    List (Option (List StateRelStep)) → List (Outcome × State) →
      Option (List (ContITree E (FnOutcome E)))
  | _, [] => some []
  | st? :: restSt, res :: rest =>
    match checkBranchWithCertNestedITree? fd Ω₀ st? res,
          finalContsWithCertNestedITree? fd Ω₀ restSt rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none
  | [], res :: rest =>
    match checkBranchWithCertNestedITree? fd Ω₀ none res,
          finalContsWithCertNestedITree? fd Ω₀ [] rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none

theorem finalContsWithCertNestedITree?_spec {E : Effect} {fd : FunDecl} {Ω₀ : State}
    {stepsList : List (Option (List StateRelStep))} {S : List (Outcome × State)}
    {K : List (ContITree E (FnOutcome E))}
    (h : finalContsWithCertNestedITree? fd Ω₀ stepsList S = some K) :
    ∃ (hlen : S.length = K.length),
      ∀ (i : Nat) (hi : i < S.length),
        (∃ Ω' Ω₁_p, S[i]'hi = (.panic, Ω') ∧
          FinalSymPanic fd fd.regions fd.extAbsNested Ω₀ Ω' Ω₁_p ∧
          StateRelITree Ω' Ω₁_p
            (finalContNestedPanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p)
            (K[i]'(by omega))) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSym fd fd.regions fd.extAbsNested Ω₀ Ω' Ω₁ ∧
          StateRelITree Ω' Ω₁
            (finalContNestedITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁)
            (K[i]'(by omega))) := by
  induction S generalizing stepsList K with
  | nil => simp only [finalContsWithCertNestedITree?, Option.some.injEq] at h; subst h; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons res rest ih =>
    cases stepsList with
    | nil =>
      simp only [finalContsWithCertNestedITree?] at h; split at h <;> try contradiction
      rename_i k ks hk hks; injection h with hEq; subst hEq
      obtain ⟨hlen, hrest⟩ := ih hks; refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => exact branch_ok_of_checkBranchWithCertNestedITree? hk
      | succ i' => simpa using hrest i' (by simpa using hi)
    | cons st? restSt =>
      simp only [finalContsWithCertNestedITree?] at h; split at h <;> try contradiction
      rename_i k ks hk hks; injection h with hEq; subst hEq
      obtain ⟨hlen, hrest⟩ := ih hks; refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => exact branch_ok_of_checkBranchWithCertNestedITree? hk
      | succ i' => simpa using hrest i' (by simpa using hi)

def synthesizeFunSemWithCertNestedITree? {E : Effect}
    (joinEntries : List (List Nat × JoinCert)) (finalSteps : List (Option (List StateRelStep)))
    (policy : State → Stmt → Option (List ReorgStep))
    (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl) (fuel : Nat := 200)
    (externMayUnwind : FunName → Bool := fun _ => Bool.false) :
    Option (FnSem E) :=
  match fd.initStateAutoNested? with
  | some (paramVals, Ω₀) =>
    if fd.regionsStaticWF then
      let allAbsIds := Ω₀.abs.map RegionAbs.absId
      let calleeMay := prog.mayUnwind externMayUnwind
      match evalStmtWithCertITree? (lookupJoinOracle joinEntries) policy allAbsIds fuel prog fnEnv [] Ω₀ fd.body fd.retVar calleeMay with
      | some (S_raw, F_raw) =>
        let (S, F) := postReorgPanicBranchesITree allAbsIds S_raw F_raw
        match finalContsWithCertNestedITree? fd Ω₀ finalSteps S with
        | some K => (F K).map (initSymWrapITree fd allAbsIds paramVals Ω₀.abs)
        | none => none
      | none => none
    else none
  | none => none

theorem borrowChecksSemNested_of_synthesizeFunSemWithCertNestedITree? {E : Effect}
    {joinEntries : List (List Nat × JoinCert)} {finalSteps : List (Option (List StateRelStep))}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    (h : synthesizeFunSemWithCertNestedITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind = some fnSem) :
    BorrowChecksSemNested prog fnEnv fd fnSem := by
  simp only [synthesizeFunSemWithCertNestedITree?] at h
  split at h <;> try contradiction
  rename_i paramVals Ω₀ hinit
  split at h <;> try contradiction
  rename_i hregs
  split at h <;> try contradiction
  rename_i S_raw F_raw heval
  split at h <;> try contradiction
  rename_i K hK
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨e_body, hF, rfl⟩ := h
  obtain ⟨hlen, hbranches⟩ := finalContsWithCertNestedITree?_spec hK
  exact ⟨fd.regions, fd.extAbsNested, paramVals, Ω₀,
    (postReorgPanicBranchesITree (Ω₀.abs.map RegionAbs.absId) S_raw F_raw).1, K, e_body,
    initSym_of_initStateAutoNested? hinit,
    symEvalStmtITree_of_postReorgPanicBranchesITree
      (fun _ _ hk₀ => symEvalStmtITree_of_evalStmtWithCertITree? heval hk₀) hF,
    hlen, hregs, fun _ => rfl, hbranches⟩

theorem borrowChecksITreeNested_of_synthesizeFunSemWithCertNestedITree? {E : Effect}
    {joinEntries : List (List Nat × JoinCert)} {finalSteps : List (Option (List StateRelStep))}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanNested E fd}
    (hsynth : synthesizeFunSemWithCertNestedITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreeNested prog fnEnv fd f_lean := by
  rcases borrowChecksSemNested_of_synthesizeFunSemWithCertNestedITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr⟩

theorem borrowChecksITreeNested_of_certIsSome {E : Effect}
    (joinEntries : List (List Nat × JoinCert)) (finalSteps : List (Option (List StateRelStep)))
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanNested E fd}
    (hsome : (synthesizeFunSemWithCertNestedITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeFunSemWithCertNestedITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreeNested prog fnEnv fd f_lean :=
  borrowChecksITreeNested_of_synthesizeFunSemWithCertNestedITree? (Option.some_get hsome).symm heq

theorem borrowChecksITreePanicNested_of_synthesizeFunSemWithCertNestedITree? {E : Effect}
    {joinEntries : List (List Nat × JoinCert)} {finalSteps : List (Option (List StateRelStep))}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanPanicNested E fd}
    (hsynth : synthesizeFunSemWithCertNestedITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanicNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanicNested prog fnEnv fd f_lean := by
  rcases borrowChecksSemNested_of_synthesizeFunSemWithCertNestedITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr⟩

theorem borrowChecksITreePanicNested_of_certIsSome {E : Effect}
    (joinEntries : List (List Nat × JoinCert)) (finalSteps : List (Option (List StateRelStep)))
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanPanicNested E fd}
    (hsome : (synthesizeFunSemWithCertNestedITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanicNested fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeFunSemWithCertNestedITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanicNested prog fnEnv fd f_lean :=
  borrowChecksITreePanicNested_of_synthesizeFunSemWithCertNestedITree? (Option.some_get hsome).symm heq

def traceJoinBranches {E : Effect} (fixedAbs : List AbsId) (path : List Nat)
    (S : List (Outcome × State)) (certs : List (List Nat × JoinCert)) :
    List (Outcome × State) × List (List Nat × JoinCert) :=
  if hasEarlyExitOrJump S then (S, (path, .skip) :: certs)
  else
    let S_p := postReorgJoinBranchesITree (E := E) (R := Unit) fixedAbs S
    match joinPlanITree? (E := E) (R := Unit) S_p with
    | some (Ω_J, _) =>
      let stepsList := S_p.map fun (r, Ω) =>
        if r == Outcome.unit then
          match stateRelToTargetITree? (E := E) (R := Unit) Ω (solveStateRelSteps Ω Ω_J) Ω_J with
          | some _ => solveStateRelSteps Ω Ω_J
          | none => clearVarsToTargetBotSteps Ω_J Ω ++ solveStateRelSteps (clearVarsToTargetBot Ω_J Ω) Ω_J
        else []
      ((.unit, Ω_J) :: S_p.filter isNonUnitBranch, (path, .join Ω_J stepsList) :: certs)
    | none => (S, (path, .skip) :: certs)

def solveFinalBranchSteps? (Ω' Ω₁ : State) : Option (List StateRelStep) :=
  let st1 := solveStateRelSteps Ω' Ω₁
  match stateRelToTargetITree? (E := LeanDev.ITree.EmptyE) (R := Unit) Ω' st1 Ω₁ with
  | some _ => some st1
  | none =>
    let st2 := clearVarsToTargetBotSteps Ω₁ Ω' ++ solveStateRelSteps (clearVarsToTargetBot Ω₁ Ω') Ω₁
    (stateRelToTargetITree? (E := LeanDev.ITree.EmptyE) (R := Unit) Ω' st2 Ω₁).map fun _ => st2

def collectFinalSteps? (fd : FunDecl) (Ω₀ : State) :
    List (Outcome × State) → Option (List (Option (List StateRelStep)))
  | [] => some []
  | (.panic, Ω') :: rest =>
    match finalFlatPanicStateAuto? fd Ω₀ Ω' with
    | some Ω₁_p =>
      match solveFinalBranchSteps? Ω' Ω₁_p with
      | some steps => (collectFinalSteps? fd Ω₀ rest).map (some steps :: ·)
      | none => none
    | none => none
  | (.ret, Ω') :: rest =>
    match finalFlatStateAuto? fd Ω₀ Ω' with
    | some (_, Ω₁) =>
      match solveFinalBranchSteps? Ω' Ω₁ with
      | some steps => (collectFinalSteps? fd Ω₀ rest).map (some steps :: ·)
      | none => none
    | none => none
  | _ :: _ => none

def collectFinalStepsNested? (fd : FunDecl) (Ω₀ : State) :
    List (Outcome × State) → Option (List (Option (List StateRelStep)))
  | [] => some []
  | (.panic, Ω') :: rest =>
    match fd.finalNestedPanicStateAuto? Ω₀ Ω' with
    | some Ω₁_p =>
      match solveFinalBranchSteps? Ω' Ω₁_p with
      | some steps => (collectFinalStepsNested? fd Ω₀ rest).map (some steps :: ·)
      | none => none
    | none => none
  | (.ret, Ω') :: rest =>
    match fd.finalNestedStateAuto? Ω₀ Ω' with
    | some (_, Ω₁) =>
      match solveFinalBranchSteps? Ω' Ω₁ with
      | some steps => (collectFinalStepsNested? fd Ω₀ rest).map (some steps :: ·)
      | none => none
    | none => none
  | _ :: _ => none

def evalContTraceCerts? (path : List Nat)
    (eval : List Nat → State →
      Option (List (Outcome × State) × List (List Nat × JoinCert))) :
    Nat → List (Outcome × State) →
      Option (List (Outcome × State) × List (List Nat × JoinCert))
  | _, [] => some ([], [])
  | idx, (r, Ω) :: rest =>
    if r == .unit then
      match eval ((idx + 1) :: path) Ω, evalContTraceCerts? path eval (idx + 1) rest with
      | some (S₁, j₁), some (S_rest, j_rest) =>
        some (S₁ ++ S_rest, j₁ ++ j_rest)
      | _, _ => none
    else
      match evalContTraceCerts? path eval (idx + 1) rest with
      | some (S_rest, j_rest) => some ((r, Ω) :: S_rest, j_rest)
      | none => none

private def expandSymSumFallbackTraceCerts? {E : Effect}
    (fixedAbs : List AbsId) (path : List Nat) (Ω : State)
    (next : List Nat → State →
      Option (List (Outcome × State) × List (List Nat × JoinCert)))
    (skipRetVar? : Option Var := none) :
    Option (List (Outcome × State) × List (List Nat × JoinCert)) :=
  match findBlockingSymSumInfo? fixedAbs Ω skipRetVar? with
  | some (_, _, _, _, _, _, _, _, Ω₀', Ω₁') =>
    match next (0 :: path) Ω₀', next (1 :: path) Ω₁' with
    | some (S₀, j₀), some (S₁, j₁) =>
      some (traceJoinBranches (E := E) fixedAbs path (S₀ ++ S₁) (j₀ ++ j₁))
    | _, _ => none
  | none => none

def evalStmtTraceCerts? {E : Effect}
    (policy : State → Stmt → Option (List ReorgStep)) (fixedAbs : List AbsId) :
    Nat → Prog → FnEnv E → List Nat → State → Stmt → Var →
      (calleeMayUnwind : FunName → Bool := fun _ => Bool.false) →
      Option (List (Outcome × State) × List (List Nat × JoinCert))
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, prog, fnEnv, path, Ω, s, retVar, calleeMayUnwind =>
    match s with
    | .skip => some ([(.unit, Ω)], [])
    | .abort => some ([], [])
    | .panic =>
      match tryReorgStmtITree? (E := E) (R := Unit) policy fixedAbs Ω .panic retVar with
      | some (Ω₁, _) => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv path Ω₁ .panic retVar calleeMayUnwind
      | none =>
        (if hasNonRetOuterEnvLoan Ω "" then
          expandSymSumFallbackTraceCerts? (E := E) fixedAbs path Ω (fun p' Ω' =>
            evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv p' Ω' .panic retVar calleeMayUnwind)
            (skipRetVar? := none)
         else none).orElse fun _ =>
          some ([(.panic, Ω)], [])
    | .brk i => some ([(.brk i, Ω)], [])
    | .cont i => some ([(.cont i, Ω)], [])
    | .ret =>
      match tryReorgStmtITree? (E := E) (R := Unit) policy fixedAbs Ω .ret retVar with
      | some (Ω₁, _) => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv path Ω₁ .ret retVar calleeMayUnwind
      | none =>
        (if hasNonRetOuterEnvLoan Ω retVar then
          expandSymSumFallbackTraceCerts? (E := E) fixedAbs path Ω (fun p' Ω' =>
            evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv p' Ω' .ret retVar calleeMayUnwind)
            (skipRetVar? := some retVar)
         else none).orElse fun _ =>
          some ([(.ret, Ω)], [])
    | .seq s₀ s₁ =>
      match evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv (0 :: path) Ω s₀ retVar calleeMayUnwind with
      | some (S₀, j₀) =>
        (evalContTraceCerts? path
          (fun p Ω' => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv p Ω' s₁ retVar calleeMayUnwind)
          0 S₀).map fun (S, j₁) => (S, j₀ ++ j₁)
      | none => none
    | .assign p rv =>
      match stepAssignITree? (E := E) (R := Unit) Ω p rv with
      | some (Ω', _) => some ([(.unit, Ω')], [])
      | none =>
        let r? := match tryReorgStmtITree? (E := E) (R := Unit) policy fixedAbs Ω (.assign p rv) retVar with
          | some (Ω₁, _) => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv path Ω₁ (.assign p rv) retVar calleeMayUnwind
          | none => none
        r?.orElse fun _ => expandSymSumFallbackTraceCerts? (E := E) fixedAbs path Ω fun p' Ω' =>
          evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv p' Ω' (.assign p rv) retVar calleeMayUnwind
    | .output p =>
      match stepOutput? Ω p with
      | some Ω' => some ([(.unit, Ω')], [])
      | none =>
        let r? := match tryReorgStmtITree? (E := E) (R := Unit) policy fixedAbs Ω (.output p) retVar with
          | some (Ω₁, _) => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv path Ω₁ (.output p) retVar calleeMayUnwind
          | none => none
        r?.orElse fun _ => expandSymSumFallbackTraceCerts? (E := E) fixedAbs path Ω fun p' Ω' =>
          evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv p' Ω' (.output p) retVar calleeMayUnwind
    | .call dest fnName args onUnwind =>
      let sCall := Stmt.call dest fnName args onUnwind
      if calleeMayUnwind fnName then
        match stepCallWithPanicCoreITree? (E := E) (R := Unit) prog fnEnv Ω dest fnName args with
        | some (Ω_ok, Ω_unw, _) =>
          let unwRetVar := if onUnwind.mayReturn then retVar else ""
          match evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv (2 :: path) Ω_unw onUnwind unwRetVar calleeMayUnwind with
          | some (S_unw, j_unw) =>
            let S_raw := (.unit, Ω_ok) :: S_unw
            some (if S_unw.any (fun p => p.1 == .unit) then
              traceJoinBranches (E := E) fixedAbs path S_raw j_unw
            else (S_raw, j_unw))
          | none => none
        | none =>
          let r? := match tryReorgStmtITree? (E := E) (R := Unit) policy fixedAbs Ω sCall retVar prog with
            | some (Ω₁, _) => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv path Ω₁ sCall retVar calleeMayUnwind
            | none => none
          r?.orElse fun _ => expandSymSumFallbackTraceCerts? (E := E) fixedAbs path Ω fun p' Ω' =>
            evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv p' Ω' sCall retVar calleeMayUnwind
      else
        match stepCallWithSplitProjITree? (E := E) (R := Unit) prog fnEnv Ω dest fnName args with
        | some (Ω', _) => some ([(.unit, Ω')], [])
        | none =>
          let r? := match tryReorgStmtITree? (E := E) (R := Unit) policy fixedAbs Ω sCall retVar prog with
            | some (Ω₁, _) => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv path Ω₁ sCall retVar calleeMayUnwind
            | none => none
          r?.orElse fun _ => expandSymSumFallbackTraceCerts? (E := E) fixedAbs path Ω fun p' Ω' =>
            evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv p' Ω' sCall retVar calleeMayUnwind
    | .ite cond s₀ s₁ =>
      withNat Ω.nextSym fun σ_next =>
      match evalOp? Ω σ_next cond with
      | some (v, Ω') =>
        if Ω.envTypesPreserved Ω' then
          match v with
          | .lit (.bool Bool.true) => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv (0 :: path) Ω' s₀ retVar calleeMayUnwind
          | .lit (.bool Bool.false) => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv (1 :: path) Ω' s₁ retVar calleeMayUnwind
          | _ =>
            match v.stripLoans with
            | .sym σ .bool =>
              withNat σ fun σ =>
              match evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv (0 :: path) (Ω'.substSymFast σ .true) s₀ retVar calleeMayUnwind,
                    evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv (1 :: path) (Ω'.substSymFast σ .false) s₁ retVar calleeMayUnwind with
              | some (S₀, j₀), some (S₁, j₁) =>
                some (traceJoinBranches (E := E) fixedAbs path (S₀ ++ S₁) (j₀ ++ j₁))
              | _, _ => none
            | _ => none
        else none
      | none =>
        match tryReorgStmtITree? (E := E) (R := Unit) policy fixedAbs Ω (.ite cond s₀ s₁) retVar with
        | some (Ω₁, _) => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv path Ω₁ (.ite cond s₀ s₁) retVar calleeMayUnwind
        | none => none
    | .matchSum p s₀ s₁ =>
      match readPlace? Ω .imm p with
      | some v =>
        match v.stripLoans with
        | .left _ _ => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv (0 :: path) Ω s₀ retVar calleeMayUnwind
        | .right _ _ => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv (1 :: path) Ω s₁ retVar calleeMayUnwind
        | .sym σ (.sum τ₀ τ₁) =>
          withNat σ fun σ => withNat Ω.nextSym fun σ₀ => withNat (σ₀ + 1) fun σ₁ =>
          if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ then
            match evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv (0 :: path) (Ω.substSymFast σ (.left (.sym σ₀ τ₀) τ₁)) s₀ retVar calleeMayUnwind,
                  evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv (1 :: path) (Ω.substSymFast σ (.right (.sym σ₁ τ₁) τ₀)) s₁ retVar calleeMayUnwind with
            | some (S₀, j₀), some (S₁, j₁) =>
              some (traceJoinBranches (E := E) fixedAbs path (S₀ ++ S₁) (j₀ ++ j₁))
            | _, _ => none
          else none
        | .symB σ (.sum τ₀ τ₁) =>
          withNat σ fun σ => withNat Ω.nextSym fun σ₀ => withNat (σ₀ + 1) fun σ₁ =>
          match expandSymSumInfo? Ω p σ σ₀ σ₁ τ₀ τ₁ with
          | some (_h_hole, _Ω_mid₀, _Ω_mid₁, Ω₀', Ω₁') =>
            match evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv (0 :: path) Ω₀' s₀ retVar calleeMayUnwind,
                  evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv (1 :: path) Ω₁' s₁ retVar calleeMayUnwind with
            | some (S₀, j₀), some (S₁, j₁) =>
              some (traceJoinBranches (E := E) fixedAbs path (S₀ ++ S₁) (j₀ ++ j₁))
            | _, _ => none
          | none => none
        | _ =>
          match tryReorgStmtITree? (E := E) (R := Unit) policy fixedAbs Ω (.matchSum p s₀ s₁) retVar with
          | some (Ω₁, _) => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv path Ω₁ (.matchSum p s₀ s₁) retVar calleeMayUnwind
          | none => none
      | none =>
        match tryReorgStmtITree? (E := E) (R := Unit) policy fixedAbs Ω (.matchSum p s₀ s₁) retVar with
        | some (Ω₁, _) => evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv path Ω₁ (.matchSum p s₀ s₁) retVar calleeMayUnwind
        | none => none
    | .loop body =>
      let evalBodyS : State → Option (List (Outcome × State)) := fun Ω_c =>
        (evalStmtWithPolicyITree? policy fixedAbs fuel prog fnEnv (R := Unit) Ω_c body retVar calleeMayUnwind).map
          (fun (S_b, _) => S_b.map (fun p => (p.1, (postReorgLoopBranchITree (E := E) (R := Unit) fixedAbs Ω p.1 p.2).1)))
      match synthesizeLoopInvariant? fixedAbs evalBodyS Ω with
      | some (Ω_inv, steps_init) =>
        match evalStmtTraceCerts? policy fixedAbs fuel prog fnEnv (0 :: path) Ω_inv body retVar calleeMayUnwind with
        | some (S_body_raw, j_body) =>
          let S_body := S_body_raw.map (fun p => (p.1, (postReorgLoopBranchITree (E := E) (R := Unit) fixedAbs Ω p.1 p.2).1))
          let exit_branches := S_body.filter isExitBranch
          let contSteps : List (Option (List StateRelStep)) := S_body.map fun (r, Ω_b) =>
            if r == Outcome.cont 0 then
              let fast := solveLoopContSteps Ω_inv Ω_b (fastLoopContSteps fixedAbs Ω Ω_inv Ω_b)
              match stateRelToTargetITree? (E := E) (R := Unit) Ω_b fast Ω_inv with
              | some _ => some fast
              | none =>
                let s1 := solveStateRelSteps Ω_b Ω_inv
                match stateRelToTargetITree? (E := E) (R := Unit) Ω_b s1 Ω_inv with
                | some _ => some s1
                | none =>
                  let s2 := clearVarsToTargetBotSteps Ω_inv Ω_b ++ solveStateRelSteps (clearVarsToTargetBot Ω_inv Ω_b) Ω_inv
                  match stateRelToTargetITree? (E := E) (R := Unit) Ω_b s2 Ω_inv with
                  | some _ => some s2
                  | none => none
            else none
          match evalLoopContAuto? exit_branches with
          | some S => some (S, (path, .loop Ω_inv steps_init contSteps) :: j_body)
          | none => none
        | none => none
      | none => none

def extractSynthCerts? {E : Effect}
    (policy : State → Stmt → Option (List ReorgStep))
    (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl) (fuel : Nat := 200)
    (externMayUnwind : FunName → Bool := fun _ => Bool.false) :
    Option (List (List Nat × JoinCert) × List (Option (List StateRelStep))) :=
  match fd.initStateAuto? with
  | some (_, Ω₀) =>
    if fd.regionsStaticWF then
      let calleeMay := prog.mayUnwind externMayUnwind
      match evalStmtTraceCerts? policy fd.regions fuel prog fnEnv [] Ω₀ fd.body fd.retVar calleeMay with
      | some (S_raw, joins) =>
        let S := S_raw.map (fun p => (p.1, (postReorgPanicBranchITree (E := E) (R := Unit) fd.regions p.1 p.2).1))
        (collectFinalSteps? fd Ω₀ S).map (fun finals => (joins, finals))
      | none => none
    else none
  | none => none

def extractSynthCertsNested? {E : Effect}
    (policy : State → Stmt → Option (List ReorgStep))
    (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl) (fuel : Nat := 200)
    (externMayUnwind : FunName → Bool := fun _ => Bool.false) :
    Option (List (List Nat × JoinCert) × List (Option (List StateRelStep))) :=
  match fd.initStateAutoNested? with
  | some (_, Ω₀) =>
    if fd.regionsStaticWF then
      let allAbsIds := Ω₀.abs.map RegionAbs.absId
      let calleeMay := prog.mayUnwind externMayUnwind
      match evalStmtTraceCerts? policy allAbsIds fuel prog fnEnv [] Ω₀ fd.body fd.retVar calleeMay with
      | some (S_raw, joins) =>
        let S := S_raw.map (fun p => (p.1, (postReorgPanicBranchITree (E := E) (R := Unit) allAbsIds p.1 p.2).1))
        (collectFinalStepsNested? fd Ω₀ S).map (fun finals => (joins, finals))
      | none => none
    else none
  | none => none

end LeanDev.LLBCSharp