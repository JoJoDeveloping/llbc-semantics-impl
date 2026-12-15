import LeanDev.Examples.Utils.EvalStmt

namespace LeanDev.LLBCSharp

/-! ## Universal `InitSym`, `FinalSym`, and `BorrowChecks` Verifier -/

/-- Parameter types of a function declaration `fd`. -/
def FunDecl.paramTys (fd : FunDecl) : List Ty :=
  fd.params.map Prod.snd

/-- Number of external symbolic IDs allocated by `InitExternList` for `fd.params`. -/
def FunDecl.extSymCount (fd : FunDecl) : Nat :=
  initExternSymCountList fd.paramTys

/-- Number of external borrow loans allocated by `InitExternList` for `fd.params`. -/
def FunDecl.extLoanCount (fd : FunDecl) : Nat :=
  projLoanCountList fd.paramTys

/-- External borrow & projector abstraction map `A_ext` for `fd.params` using
    symbolic IDs `[0, fd.extSymCount)` and loans `[0, fd.extLoanCount)`. -/
def FunDecl.extAbs (fd : FunDecl) : RegionVar → List Val × List AbsProj :=
  initExternListAbs 0 0 fd.paramTys

/-- Input parameter loan & projector abstraction map `A_out_params` for `fd.params` using
    symbolic IDs `[fd.extSymCount, ...)` and loans `[fd.extLoanCount, 2 * fd.extLoanCount)`. -/
def FunDecl.outParamAbs (fd : FunDecl) : RegionVar → List Val × List AbsProj :=
  projOutputListAbs fd.extSymCount fd.extLoanCount fd.paramTys

private theorem le_foldl_max_init (init : Nat) (xs : List Nat) :
    init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init x) (ih (max init x))

private theorem mem_le_foldl_max {xs : List Nat} {y : Nat} (hy : y ∈ xs) (init : Nat) :
    y ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases hy
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right init y) (le_foldl_max_init (max init y) xs)
    · exact ih htl (max init x)

theorem foldl_max_add_one_not_mem (xs : List AbsId) :
    xs.foldl max 0 + 1 ∉ xs := by
  intro hmem
  have hle := mem_le_foldl_max hmem 0
  omega

/-- Pick `staticOutId ∉ usedIds` for `FinalSym*`, reusing any surviving `A_s.absId ∈ Ω'.abs`
    with `A_s.isStatic && !usedIds.contains A_s.absId` and falling back to
    `(usedIds.foldl max 0) + 1`. -/
def pickStaticOutId (usedIds : List AbsId) (Ω' : State) : AbsId :=
  match Ω'.abs.find? (fun A => A.isStatic && !usedIds.contains A.absId) with
  | some A_s => A_s.absId
  | none => (usedIds.foldl max 0) + 1

theorem pickStaticOutId_not_mem (usedIds : List AbsId) (Ω' : State) :
    pickStaticOutId usedIds Ω' ∉ usedIds := by
  dsimp only [pickStaticOutId]
  split
  · rename_i A_s hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hp
    exact hp.2
  · exact foldl_max_add_one_not_mem usedIds

/-- Canonical `staticId` allocated for `InitSym.mk`. -/
def FunDecl.staticInId (fd : FunDecl) : AbsId :=
  (fd.regions.foldl max 0) + 1

/-- Initial signature region abstractions `A_in` for `fd`. -/
def FunDecl.initAbs (fd : FunDecl) : List RegionAbs :=
  (fd.regions.zip fd.regions).map (fun (id, ρ) =>
    { absId := id
      regions := [ρ]
      vals := (fd.extAbs ρ).1 ++ (fd.outParamAbs ρ).1
      projs := (fd.extAbs ρ).2 ++ (fd.outParamAbs ρ).2
      noPureShr := !fd.isPureShrCallee }) ++
  mkStaticOutAbs fd.staticInId (fd.outParamAbs staticRegion).1

/-- Construct the canonical initial symbolic parameter values and state `(paramVals, Ω₀)` for any `fd`. -/
def FunDecl.initStateAuto? (fd : FunDecl) : Option (List Val × State) :=
  if fd.nestedInnerRegions.isEmpty &&
     !hasSelfNestedMut fd.params fd.retTy &&
     decide fd.regions.Nodup &&
     decide ((fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup) &&
     !fd.regions.contains staticRegion &&
     fd.paramTys.all Ty.staticShapeOk &&
     (initExternListCheck State.empty 0 0 fd.paramTys && fd.outlives.isEmpty) then
    match projOutputListVal? State.empty fd.extSymCount fd.extLoanCount fd.paramTys with
    | some paramVals =>
      some (paramVals, fd.initSymState paramVals fd.initAbs)
    | none => none
  else none

theorem initSym_of_initStateAuto? {fd : FunDecl} {paramVals : List Val} {Ω₀ : State}
    (h : fd.initStateAuto? = some (paramVals, Ω₀)) :
    InitSym fd fd.regions fd.extAbs paramVals Ω₀ := by
  simp only [FunDecl.initStateAuto?] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨hnested, hself⟩, hnodupReg⟩, hnodupVars⟩, hnoSt⟩, hpShape⟩, hext_chk, houtlives⟩
  split at h <;> try contradiction
  rename_i paramVals' hproj_val
  injection h with hEq
  injection hEq with hvs hΩ₀
  subst hvs; subst hΩ₀
  have hext_spec := initExternListCheck_spec hext_chk
  have hproj_spec := projOutputListVal?_spec hproj_val
  refine .mk rfl hnodupReg hext_spec.1 hproj_spec.1 ?_ ?_ rfl hnodupVars hnodupReg
    hnested hself houtlives (foldl_max_add_one_not_mem fd.regions) hnoSt hpShape
  · intro ℓ hℓ_ext
    have hℓ_lt : (ℓ : Nat) < fd.extLoanCount := by
      have hb := (hext_spec.2.2 ℓ hℓ_ext).2
      simpa [FunDecl.extLoanCount] using hb
    refine ⟨?_, ?_⟩
    · cases h_any : paramVals'.any (fun v => v.containsLoan ℓ) with
      | false => rfl
      | true =>
        have hge := (hproj_spec.2.2 ℓ (Or.inl h_any)).1
        exact False.elim (Nat.not_le_of_gt hℓ_lt hge)
    · intro h_abs
      have hge := (hproj_spec.2.2 ℓ (Or.inr h_abs)).1
      exact Nat.not_le_of_gt hℓ_lt hge
  · intro σ hσ_ext
    have hσ_lt : (σ : Nat) < fd.extSymCount := by
      have hb := (hext_spec.2.1 σ hσ_ext).2
      simpa [FunDecl.extSymCount] using hb
    refine ⟨?_, ?_⟩
    · cases h_any : paramVals'.any (fun v => v.containsSym σ) with
      | false => rfl
      | true =>
        have hge := (hproj_spec.2.1 σ (Or.inl h_any)).1
        exact False.elim (Nat.not_le_of_gt hσ_lt hge)
    · intro h_abs
      have hge := (hproj_spec.2.1 σ (Or.inr h_abs)).1
      exact Nat.not_le_of_gt hσ_lt hge

/-! ### Stage 1b Nested `InitSym.mkNested` and `FinalSym.mkNested` Verifier -/

/-- Number of external symbolic IDs allocated by `InitExternNestedList` for `fd.params`. -/
def FunDecl.extSymCountNested (fd : FunDecl) : Nat :=
  initExternNestedSymCountList fd.paramTys

/-- Main external borrow & projector abstraction map `A_ext` for Stage 1b nested signatures. -/
def FunDecl.extAbsNested (fd : FunDecl) : RegionVar → List Val × List AbsProj :=
  initExternNestedListAbs 0 0 fd.paramTys

/-- Pipe external pending-loan projector map `P_ext` for Stage 1b nested signatures. -/
def FunDecl.extPipeNested (fd : FunDecl) : RegionVar → List AbsProj :=
  initExternNestedListPipe 0 fd.paramTys

/-- Input parameter main abstraction map `A_out_params` for Stage 1b nested signatures. -/
def FunDecl.outParamAbsNested (fd : FunDecl) : RegionVar → List Val × List AbsProj :=
  projOutputNestedListAbs fd.extSymCountNested fd.extLoanCount fd.paramTys

/-- Input parameter pipe projector map `P_out_params` for Stage 1b nested signatures. -/
def FunDecl.outParamPipeNested (fd : FunDecl) : RegionVar → List AbsProj :=
  projOutputNestedListPipe fd.extLoanCount fd.paramTys

/-- Canonical `AbsId`s allocated for `pipe_ρ` abstractions (`ρ ∈ fd.nestedInnerRegions`). -/
def FunDecl.pipeIds (fd : FunDecl) : List AbsId :=
  let base := (fd.regions.foldl max 0) + 1
  (List.range fd.nestedInnerRegions.length).map (fun i => base + i)

theorem FunDecl.pipeIds_length (fd : FunDecl) :
    fd.pipeIds.length = fd.nestedInnerRegions.length := by
  simp [FunDecl.pipeIds]

/-- Canonical `staticId` allocated for Stage 1b `InitSym.mkNested`. -/
def FunDecl.staticInIdNested (fd : FunDecl) : AbsId :=
  ((fd.regions ++ fd.pipeIds).foldl max 0) + 1

/-- Initial signature region abstractions `A_in` for Stage 1b nested signatures. -/
def FunDecl.initAbsNested (fd : FunDecl) : List RegionAbs :=
  buildNestedAbsList fd.regions fd.nestedInnerRegions fd.regions fd.pipeIds
    fd.outerRegionsOfInner
    (fun _ => [])
    (fun ρ => fd.extPipeNested ρ ++ fd.outParamPipeNested ρ)
    (fun ρ => (fd.extAbsNested ρ).1 ++ (fd.outParamAbsNested ρ).1)
    (fun ρ => (fd.extAbsNested ρ).2 ++ (fd.outParamAbsNested ρ).2)
    (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
  mkStaticOutAbs fd.staticInIdNested (fd.outParamAbsNested staticRegion).1

/-- Construct the canonical initial symbolic parameter values and state `(paramVals, Ω₀)`
    for a Stage 1b nested signature (`fd.nestedInnerRegions ≠ []`). -/
def FunDecl.initStateAutoNested? (fd : FunDecl) : Option (List Val × State) :=
  if !fd.nestedInnerRegions.isEmpty &&
     !hasSelfNestedMut fd.params fd.retTy &&
     decide ((fd.regions ++ fd.pipeIds).Nodup) &&
     decide fd.regions.Nodup &&
     decide ((fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup) &&
     !fd.regions.contains staticRegion &&
     fd.paramTys.all Ty.staticShapeOk &&
     initExternNestedListCheck State.empty 0 0 fd.paramTys &&
     wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy &&
     fd.outlives.isEmpty then
    match projOutputNestedListVal? State.empty fd.extSymCountNested fd.extLoanCount fd.paramTys with
    | some paramVals =>
      some (paramVals, fd.initSymState paramVals fd.initAbsNested)
    | none => none
  else none

theorem initSym_of_initStateAutoNested? {fd : FunDecl} {paramVals : List Val} {Ω₀ : State}
    (h : fd.initStateAutoNested? = some (paramVals, Ω₀)) :
    InitSym fd fd.regions fd.extAbsNested paramVals Ω₀ := by
  simp only [FunDecl.initStateAutoNested?] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnested, hself⟩, hnodupAll⟩, hnodupReg⟩, hnodupVars⟩, hnoSt⟩, hpShape⟩, hext_chk⟩, hws2⟩, houtlives⟩
  split at h <;> try contradiction
  rename_i paramVals' hproj_val
  injection h with hEq
  injection hEq with hvs hΩ₀
  subst hvs; subst hΩ₀
  have hext_spec := initExternNestedListCheck_spec hext_chk
  have hproj_spec := projOutputNestedListVal?_spec hproj_val
  refine .mkNested (fun hne => by simp [hne] at hnested) hself rfl fd.pipeIds_length
    hnodupAll hext_spec.1 hproj_spec.1 ?_ ?_ rfl hnodupVars hnodupReg hws2 houtlives
    (foldl_max_add_one_not_mem (fd.regions ++ fd.pipeIds)) hnoSt hpShape
  · intro ℓ hℓ_ext
    have hℓ_lt : (ℓ : Nat) < fd.extLoanCount := by
      have hb := (hext_spec.2.2 ℓ hℓ_ext).2
      simpa [FunDecl.extLoanCount] using hb
    refine ⟨?_, ?_, ?_⟩
    · cases h_any : paramVals'.any (fun v => v.containsLoan ℓ) with
      | false => rfl
      | true =>
        have hge := (hproj_spec.2.2 ℓ (Or.inl h_any)).1
        exact False.elim (Nat.not_le_of_gt hℓ_lt hge)
    · intro h_abs
      have hge := (hproj_spec.2.2 ℓ (Or.inr (Or.inl h_abs))).1
      exact Nat.not_le_of_gt hℓ_lt hge
    · intro h_pipe
      have hge := (hproj_spec.2.2 ℓ (Or.inr (Or.inr h_pipe))).1
      exact Nat.not_le_of_gt hℓ_lt hge
  · intro σ hσ_ext
    have hσ_lt : (σ : Nat) < fd.extSymCountNested := by
      have hb := (hext_spec.2.1 σ hσ_ext).2
      simpa [FunDecl.extSymCountNested] using hb
    refine ⟨?_, ?_, ?_⟩
    · cases h_any : paramVals'.any (fun v => v.containsSym σ) with
      | false => rfl
      | true =>
        have hge := (hproj_spec.2.1 σ (Or.inl h_any)).1
        exact False.elim (Nat.not_le_of_gt hσ_lt hge)
    · intro h_abs
      have hge := (hproj_spec.2.1 σ (Or.inr (Or.inl h_abs))).1
      exact Nat.not_le_of_gt hσ_lt hge
    · intro h_pipe
      have hge := (hproj_spec.2.1 σ (Or.inr (Or.inr h_pipe))).1
      exact Nat.not_le_of_gt hσ_lt hge

private def extractRawLinksFor (ρ : RegionVar) (A_pipe : RegionAbs) : List InternalLink :=
  let valLinks := A_pipe.vals.filterMap fun
    | .borrowMut ℓ (.ignored τ) => some (InternalLink.mutLoan ℓ τ)
    | _ => none
  let projLinks := A_pipe.projs.filterMap fun
    | .projBorrows σ τ [ρ'] => if ρ' == ρ then some (InternalLink.symProj σ τ) else none
    | _ => none
  valLinks ++ projLinks

private def reorderLinksByTys (ρ : RegionVar) :
    List InternalLink → List DataTy → List InternalLink
  | _, [] => []
  | avail, dty :: rest =>
    match avail.find? (fun l => l.dataTy ρ == some dty) with
    | some chosen =>
      let idx := avail.idxOf chosen
      let rem := avail.take idx ++ avail.drop (idx + 1)
      chosen :: reorderLinksByTys ρ rem rest
    | none => avail

private def lookupLinks (linkMap : List (RegionVar × List InternalLink)) (ρ : RegionVar) :
    List InternalLink :=
  match linkMap.find? (fun p => p.1 == ρ) with
  | some (_, ls) => ls
  | none => []

/-- Construct the target `FinalSym.mkNested` return value and post-state `(v_out, Ω₁)`
    for a Stage 1b returning branch `Ω'` starting from `Ω₀`. -/
def FunDecl.finalNestedStateAuto? (fd : FunDecl) (Ω₀ Ω' : State) : Option (Val × State) :=
  if !fd.nestedInnerRegions.isEmpty &&
     !hasSelfNestedMut fd.params fd.retTy &&
     decide ((fd.regions ++ fd.pipeIds).Nodup) &&
     !fd.regions.contains staticRegion &&
     fd.retTy.staticShapeOk &&
     (fd.pipeIds.zip fd.nestedInnerRegions).all (fun (pid, ρ) =>
       Ω₀.abs.any (fun A => A.absId == pid && A.regions == [ρ] &&
         A.projs.filter AbsProj.isPendingProjLoans == fd.extPipeNested ρ)) then
    let σ₀ := max Ω₀.nextSym Ω'.nextSym
    let ℓ₀ := max Ω₀.nextLoan Ω'.nextLoan
    match projOutputNestedVal? Ω₀ σ₀ ℓ₀ fd.retTy,
          projOutputNestedVal? Ω' σ₀ ℓ₀ fd.retTy with
    | some v_out, some v_out' =>
      if v_out == v_out' then
        let linkMap : List (RegionVar × List InternalLink) :=
          (fd.pipeIds.zip fd.nestedInnerRegions).map fun (pid, ρ) =>
            match Ω'.findAbs? pid with
            | some A_pipe =>
              let raw := extractRawLinksFor ρ A_pipe
              (ρ, reorderLinksByTys ρ raw (fd.remSlotTysFor ρ))
            | none => (ρ, [])
        let links := fun ρ =>
          if fd.nestedInnerRegions.contains ρ then lookupLinks linkMap ρ else []
        if fd.nestedInnerRegions.all (fun ρ =>
             (links ρ).all (fun l => (l.dataTy ρ).isSome) &&
             ((links ρ).filterMap (InternalLink.dataTy ρ) == fd.remSlotTysFor ρ) &&
             InternalLink.mutBeforeSymProj (links ρ)) then
          let A_ret_main := projOutputNestedAbs σ₀ ℓ₀ fd.retTy
          let A_ret_pipe := projOutputNestedPipe ℓ₀ fd.retTy
          let staticOutId := pickStaticOutId (fd.regions ++ fd.pipeIds) Ω'
          let A_sig := buildNestedAbsList fd.regions fd.nestedInnerRegions fd.regions fd.pipeIds
            fd.outerRegionsOfInner
            (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
            (fun ρ => A_ret_pipe ρ ++ fd.extPipeNested ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
            (fun ρ => (A_ret_main ρ).1 ++ (fd.extAbsNested ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
            (fun ρ => (A_ret_main ρ).2 ++ (fd.extAbsNested ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
            (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
            mkStaticOutAbs staticOutId (A_ret_main staticRegion).1
          some (v_out, fd.finalSymState v_out A_sig)
        else none
      else none
    | _, _ => none
  else none

theorem finalSym_of_finalNestedStateAuto? {fd : FunDecl} {Ω₀ Ω' : State} {v_out : Val} {Ω₁ : State}
    (h : fd.finalNestedStateAuto? Ω₀ Ω' = some (v_out, Ω₁)) :
    FinalSym fd fd.regions fd.extAbsNested Ω₀ Ω' Ω₁ := by
  simp only [FunDecl.finalNestedStateAuto?] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨hnested, hself⟩, hnodupAll⟩, hnoSt⟩, hretShape⟩, hpipe₀⟩
  split at h <;> try contradiction
  rename_i v₀ v' hret₀ hret'
  split at h <;> try contradiction
  rename_i hveq
  simp only [beq_iff_eq] at hveq; subst hveq
  split at h <;> try contradiction
  rename_i hlinks
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hlinks
  injection h with hEq; injection hEq with hv hΩ₁; subst hv; subst hΩ₁
  refine .mkNested (fun hne => by simp [hne] at hnested) hself fd.pipeIds_length hnodupAll ?_
    (projOutputNestedVal?_spec hret₀).1 (projOutputNestedVal?_spec hret').1 ?_ ?_ ?_ ?_ rfl
    (pickStaticOutId_not_mem (fd.regions ++ fd.pipeIds) Ω') hnoSt hretShape
  · intro p hp
    have hA := hpipe₀ p hp
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hA
    obtain ⟨A, hAmem, ⟨⟨hid, hreg⟩, hfilt⟩⟩ := hA
    exact ⟨A, hAmem, hid, hreg, hfilt⟩
  · intro ρ hρ l hl
    exact (hlinks ρ hρ).1.1 l hl
  · intro ρ hρ
    exact (hlinks ρ hρ).1.2
  · intro ρ hρ
    simp [hρ]
  · intro ρ hρ
    exact (hlinks ρ hρ).2

/-! ### Panic-Edge `FinalSymPanic` & `InstSigPanic` Verifiers -/

/-- Compute the flat Stage-1a target symbolic state `Ω₁_p` for a `.panic` branch `Ω'`. -/
def FunDecl.finalFlatPanicStateAuto? (fd : FunDecl) (_Ω₀ _Ω' : State) : Option State :=
  if fd.nestedInnerRegions.isEmpty &&
     fd.outlives.isEmpty &&
     !fd.regions.contains staticRegion &&
     fd.retTy.staticShapeOk then
    let A_sig : List RegionAbs :=
      (fd.regions.zip fd.regions).map (fun (id, ρ) =>
        { absId := id
          regions := [ρ]
          vals := (fd.extAbs ρ).1
          projs := (fd.extAbs ρ).2
          noPureShr := !fd.isPureShrCallee })
    some (fd.finalSymState (.bot fd.retTy) A_sig)
  else none

abbrev finalFlatPanicStateAuto? := FunDecl.finalFlatPanicStateAuto?

theorem finalSymPanic_of_finalFlatPanicStateAuto? {fd : FunDecl} {Ω₀ Ω' Ω₁_p : State}
    (h : fd.finalFlatPanicStateAuto? Ω₀ Ω' = some Ω₁_p) :
    FinalSymPanic fd fd.regions fd.extAbs Ω₀ Ω' Ω₁_p := by
  simp only [FunDecl.finalFlatPanicStateAuto?] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hcond
  rcases hcond with ⟨⟨⟨hnested, houtlives⟩, hnoSt⟩, hretShape⟩
  injection h with hEq; subst hEq
  exact .mk rfl hnested houtlives hnoSt hretShape

/-- Construct the target `FinalSymPanic.mkNested` post-state `Ω₁_p` for a Stage 1b `.panic` branch `Ω'`. -/
def FunDecl.finalNestedPanicStateAuto? (fd : FunDecl) (Ω₀ Ω' : State) : Option State :=
  if !fd.nestedInnerRegions.isEmpty &&
     !hasSelfNestedMut fd.params fd.retTy &&
     decide ((fd.regions ++ fd.pipeIds).Nodup) &&
     !fd.regions.contains staticRegion &&
     fd.retTy.staticShapeOk &&
     (fd.pipeIds.zip fd.nestedInnerRegions).all (fun (pid, ρ) =>
       Ω₀.abs.any (fun A => A.absId == pid && A.regions == [ρ] &&
         A.projs.filter AbsProj.isPendingProjLoans == fd.extPipeNested ρ)) then
    let linkMap : List (RegionVar × List InternalLink) :=
      (fd.pipeIds.zip fd.nestedInnerRegions).map fun (pid, ρ) =>
        match Ω'.findAbs? pid with
        | some A_pipe =>
          let raw := extractRawLinksFor ρ A_pipe
          (ρ, reorderLinksByTys ρ raw (fd.remSlotTysPanicFor ρ))
        | none => (ρ, [])
    let links := fun ρ =>
      if fd.nestedInnerRegions.contains ρ then lookupLinks linkMap ρ else []
    if fd.nestedInnerRegions.all (fun ρ =>
         (links ρ).all (fun l => (l.dataTy ρ).isSome) &&
         ((links ρ).filterMap (InternalLink.dataTy ρ) == fd.remSlotTysPanicFor ρ) &&
         InternalLink.mutBeforeSymProj (links ρ)) then
      let A_sig := buildNestedAbsList fd.regions fd.nestedInnerRegions fd.regions fd.pipeIds
        fd.outerRegionsOfInner
        (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
        (fun ρ => fd.extPipeNested ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
        (fun ρ => (fd.extAbsNested ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
        (fun ρ => (fd.extAbsNested ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
        (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
      some (fd.finalSymState (.bot fd.retTy) A_sig)
    else none
  else none

abbrev finalNestedPanicStateAuto? := FunDecl.finalNestedPanicStateAuto?

theorem finalSymPanic_of_finalNestedPanicStateAuto? {fd : FunDecl} {Ω₀ Ω' Ω₁_p : State}
    (h : fd.finalNestedPanicStateAuto? Ω₀ Ω' = some Ω₁_p) :
    FinalSymPanic fd fd.regions fd.extAbsNested Ω₀ Ω' Ω₁_p := by
  simp only [FunDecl.finalNestedPanicStateAuto?] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨hnested, hself⟩, hnodupAll⟩, hnoSt⟩, hretShape⟩, hpipe₀⟩
  split at h <;> try contradiction
  rename_i hlinks
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hlinks
  injection h with hEq; subst hEq
  refine .mkNested (fun hne => by simp [hne] at hnested) hself fd.pipeIds_length hnodupAll ?_
    ?_ ?_ ?_ ?_ rfl hnoSt hretShape
  · intro p hp
    have hA := hpipe₀ p hp
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hA
    obtain ⟨A, hAmem, ⟨⟨hid, hreg⟩, hfilt⟩⟩ := hA
    exact ⟨A, hAmem, hid, hreg, hfilt⟩
  · intro ρ hρ l hl
    exact (hlinks ρ hρ).1.1 l hl
  · intro ρ hρ
    exact (hlinks ρ hρ).1.2
  · intro ρ hρ
    simp [hρ]
  · intro ρ hρ
    exact (hlinks ρ hρ).2

private theorem nestedInnerRegionsOf_eq_fd (fd : FunDecl) :
    nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = fd.nestedInnerRegions := by
  simp only [nestedInnerRegionsOf, FunDecl.nestedInnerRegions, isNestedInnerRegion,
    outerRegionsOfInner, List.map_map, List.flatMap_map]
  rfl

private def projStateForPanicIfNeeded (paramTys : List Ty) (Ω : State) : State :=
  if paramTys.any Ty.hasUnfoldableRef then Ω else State.empty

/-- Synthesize panic-edge call abstractions `As_panic` for Stage 1a/1b `InstSigPanic`. -/
def instSigPanicAuto? (fd : FunDecl) (Ω_n : State) (argVals : List Val) :
    Option (List RegionAbs) :=
  let paramTys := fd.params.map Prod.snd
  let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
  let nestedInnerDag := nestedInnerRegionsDagOf fd.regions paramTys fd.retTy
  withNat Ω_n.nextAbsId fun baseAbsId =>
  let absIds := List.range' baseAbsId fd.regions.length
  let Ω_proj := projStateForPanicIfNeeded paramTys Ω_n
  if nestedInner.isEmpty && nestedInnerDag.isEmpty && fd.outlives.isEmpty then
    let A_in := projInputsMap Ω_proj argVals paramTys
    let As_panic : List RegionAbs := (absIds.zip fd.regions).map (fun (id, ρ) =>
      { absId := id
        regions := [ρ]
        vals := (A_in ρ).1
        projs := (A_in ρ).2
        noPureShr := !fd.isPureShrCallee })
    if !hasSelfNestedMutTys paramTys fd.retTy &&
       absIds.all (fun id => !Ω_n.hasAbsId id) &&
       !fd.regions.contains staticRegion &&
       paramTys.all Ty.staticShapeOk &&
       fd.retTy.staticShapeOk &&
       wellTypedArgs? Ω_n fd.regions argVals paramTys &&
       fd.regions.all (fun ρ => (projInputs? Ω_proj ρ argVals paramTys).isSome) &&
       argVals.all (fun v => v.allBorrowShrResHaveLoan Ω_n) &&
       InstSig.projPartitionOk Ω_n (fd.regions.flatMap (fun ρ => (A_in ρ).2)) then
      some As_panic
    else none
  else if !nestedInner.isEmpty && fd.outlives.isEmpty &&
          wellShapedNested2Sig fd.regions paramTys fd.retTy &&
          nestedInnerDag == nestedInner then
    let pipeIds := List.range' (baseAbsId + fd.regions.length) nestedInner.length
    let A_in := projInputsNestedMain Ω_proj argVals paramTys
    let P_in := projInputsNestedPipe Ω_proj argVals paramTys
    let As_panic : List RegionAbs := buildNestedAbsList fd.regions nestedInner absIds pipeIds
      (outerRegionsOfInnerTys paramTys fd.retTy)
      (fun _ => []) P_in
      (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
      fd.remSlotTysPanicFor (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
    if !hasSelfNestedMutTys paramTys fd.retTy &&
       decide fd.regions.Nodup &&
       decide ((absIds ++ pipeIds).Nodup) &&
       (absIds ++ pipeIds).all (fun id => !Ω_n.hasAbsId id) &&
       !fd.regions.contains staticRegion &&
       paramTys.all Ty.staticShapeOk &&
       fd.retTy.staticShapeOk &&
       wellTypedArgsNested? Ω_n fd.regions argVals paramTys &&
       fd.regions.all (fun ρ => (projInputsNested? Ω_proj ρ argVals paramTys).isSome) &&
       argVals.all (fun v => v.allBorrowShrResHaveLoan Ω_n) &&
       InstSig.projPartitionOk Ω_n (fd.regions.flatMap (fun ρ => (A_in ρ).2)) &&
       wellShapedNested2Sig fd.regions paramTys fd.retTy &&
       nestedArgMutOrderOk fd.regions argVals paramTys then
      some As_panic
    else none
  else none

theorem instSigPanic_of_instSigPanicAuto? {fd : FunDecl} {Ω_n : State} {argVals : List Val}
    {As_panic : List RegionAbs}
    (h : instSigPanicAuto? fd Ω_n argVals = some As_panic) :
    InstSigPanic Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As_panic ∧
    As_panic.map RegionAbs.childOutTys = fd.callExpectedChildTysPanic ∧
    ∀ A ∈ As_panic, A.noPureShr =
      (if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
       else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by
  simp only [instSigPanicAuto?, withNat_eq] at h
  split at h
  · rename_i hEmpty
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hEmpty
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨hself, hfAbs⟩, hnoStReg⟩, hpShape⟩, hrShape⟩, htyped⟩, hinSome⟩, hshrOk⟩, hprojPart⟩
    have hpShape' : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true :=
      List.all_eq_true.mpr hpShape
    injection h with hEq; subst hEq
    have hnil : fd.nestedInnerRegions = [] :=
      (nestedInnerRegionsOf_eq_fd fd).symm.trans hEmpty.1.1
    refine ⟨?_, ?_, ?_⟩
    · refine .mk List.length_range' List.nodup_range'
        (fun id hid => State.freshAbsId_of_hasAbsId_false (hfAbs id hid))
        (wellTypedArgs_of_wellTypedArgs? htyped) (fun ρ hρ => ?_)
        (fun v hv ℓ hbor => Val.lookup_loanShr_of_allBorrowShrResHaveLoan (hshrOk v hv) hbor)
        hprojPart hEmpty.1.1 hself (!fd.isPureShrCallee)
        hnoStReg hpShape' hrShape
      obtain ⟨⟨vals', projs'⟩, hvs'⟩ := Option.isSome_iff_exists.mp (hinSome ρ hρ)
      have hvs_n : projInputs? Ω_n ρ argVals (fd.params.map Prod.snd) = some (vals', projs') := by
        by_cases hu : (fd.params.map Prod.snd).any Ty.hasUnfoldableRef = Bool.true
        · simpa [projStateForPanicIfNeeded, hu] using hvs'
        · have huf : (fd.params.map Prod.snd).any Ty.hasUnfoldableRef = Bool.false :=
            Bool.eq_false_iff.mpr hu
          have hproj_eq : projInputs? Ω_n ρ argVals (fd.params.map Prod.snd) =
              projInputs? (projStateForPanicIfNeeded (fd.params.map Prod.snd) Ω_n)
                ρ argVals (fd.params.map Prod.snd) := by
            simp only [projStateForPanicIfNeeded, huf, Bool.false_eq_true, ↓reduceIte]
            exact projInputs?_eq_of_any_hasUnfoldableRef_false huf
          exact hproj_eq.trans hvs'
      change ProjInputs Ω_n ρ argVals (fd.params.map Prod.snd)
        ((projInputs? _ ρ argVals (fd.params.map Prod.snd)).getD ([], [])).1
        ((projInputs? _ ρ argVals (fd.params.map Prod.snd)).getD ([], [])).2
      rw [hvs']
      exact projInputs_of_projInputs? hvs_n
    · have aux : ∀ (regs : List RegionVar) (ids : List AbsId), ids.length = regs.length →
          ((ids.zip regs).map (fun (id, ρ) =>
            ({ absId := id, regions := [ρ],
               vals := (projInputsMap (projStateForPanicIfNeeded (fd.params.map Prod.snd) Ω_n) argVals (fd.params.map Prod.snd) ρ).1,
               projs := (projInputsMap (projStateForPanicIfNeeded (fd.params.map Prod.snd) Ω_n) argVals (fd.params.map Prod.snd) ρ).2,
               noPureShr := !fd.isPureShrCallee } : RegionAbs))).map RegionAbs.childOutTys =
          regs.flatMap (fun _ => [[]]) := by
        intro regs ids hlen
        induction regs generalizing ids with
        | nil => simp
        | cons ρ rs ih =>
          cases ids with
          | nil => simp at hlen
          | cons id ids' =>
            simp only [List.zip_cons_cons, List.map_cons, List.flatMap_cons, List.singleton_append,
              List.cons.injEq, RegionAbs.childOutTys, List.flatMap_nil, true_and]
            exact ih _ (by simpa using hlen)
      refine (aux fd.regions _ List.length_range').trans ?_
      simp [FunDecl.callExpectedChildTysPanic, hnil]
    · intro A hA
      obtain ⟨⟨id, ρ⟩, _, rfl⟩ := List.mem_map.mp hA
      simp [hnil]
  · split at h <;> try contradiction
    rename_i hnestedCond
    have hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] := by
      intro hnil; simp [hnil] at hnestedCond
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hself, hnodupReg⟩, hnodupAll⟩, hfAbs⟩, hnoStReg⟩, hpShape⟩, hrShape⟩, htyped⟩, hinSome⟩, hshrOk⟩, hprojPart⟩, hws2⟩, hord⟩
    have hpShape' : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true :=
      List.all_eq_true.mpr hpShape
    injection h with hEq; subst hEq
    refine ⟨?_, ?_, ?_⟩
    · refine .mkNested
        (A_in_dir := projInputsNestedDir (projStateForPanicIfNeeded (fd.params.map Prod.snd) Ω_n) argVals (fd.params.map Prod.snd))
        (A_in_nest := projInputsNestedNest (projStateForPanicIfNeeded (fd.params.map Prod.snd) Ω_n) argVals (fd.params.map Prod.snd))
        hnested hself hnodupReg List.length_range' List.length_range' hnodupAll
        (fun id hid => State.freshAbsId_of_hasAbsId_false (hfAbs id hid))
        (wellTypedArgsNested_of_wellTypedArgsNested? htyped) (fun ρ hρ => ?_)
        (fun ρ _ => by
          unfold projInputsNestedMain projInputsNestedDir projInputsNestedNest
          cases projInputsNested? _ ρ argVals (fd.params.map Prod.snd) <;> rfl)
        (fun v hv ℓ hbor => Val.lookup_loanShr_of_allBorrowShrResHaveLoan (hshrOk v hv) hbor)
        hprojPart hws2 hord fd.remSlotTysPanicFor
        (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
        hnoStReg hpShape' hrShape
      obtain ⟨⟨dir', nest', projs', pipe'⟩, hvs'⟩ := Option.isSome_iff_exists.mp (hinSome ρ hρ)
      have hvs_n : projInputsNested? Ω_n ρ argVals (fd.params.map Prod.snd) =
          some (dir', nest', projs', pipe') := by
        by_cases hu : (fd.params.map Prod.snd).any Ty.hasUnfoldableRef = Bool.true
        · simpa [projStateForPanicIfNeeded, hu] using hvs'
        · have huf : (fd.params.map Prod.snd).any Ty.hasUnfoldableRef = Bool.false :=
            Bool.eq_false_iff.mpr hu
          have hproj_eq : projInputsNested? Ω_n ρ argVals (fd.params.map Prod.snd) =
              projInputsNested? (projStateForPanicIfNeeded (fd.params.map Prod.snd) Ω_n)
                ρ argVals (fd.params.map Prod.snd) := by
            simp only [projStateForPanicIfNeeded, huf, Bool.false_eq_true, ↓reduceIte]
            exact projInputsNested?_eq_of_any_hasUnfoldableRef_false huf
          exact hproj_eq.trans hvs'
      change ProjInputsNested Ω_n ρ argVals (fd.params.map Prod.snd)
        (projInputsNestedDir _ argVals (fd.params.map Prod.snd) ρ)
        (projInputsNestedNest _ argVals (fd.params.map Prod.snd) ρ)
        (projInputsNestedMain _ argVals (fd.params.map Prod.snd) ρ).2
        (projInputsNestedPipe _ argVals (fd.params.map Prod.snd) ρ)
      simp only [projInputsNestedDir, projInputsNestedNest, projInputsNestedMain, projInputsNestedPipe, hvs']
      exact projInputsNested_of_projInputsNested? hvs_n
    · have hni := nestedInnerRegionsOf_eq_fd fd
      simp only [buildNestedAbsList, FunDecl.callExpectedChildTysPanic, hni, List.map_flatMap,
        List.contains_iff_mem]
      congr 1; funext ρ
      by_cases hρ : ρ ∈ fd.nestedInnerRegions
      · simp [hρ, RegionAbs.childOutTys]
      · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true,
          RegionAbs.childOutTys]
        rw [List.flatMap_eq_nil_iff]
        intro p hp
        obtain ⟨r_in, _, hmap⟩ := List.mem_filterMap.mp hp
        simp only [Option.map_eq_some_iff] at hmap
        obtain ⟨_, _, rfl⟩ := hmap
        rfl
    · intro A hA
      have hne : fd.nestedInnerRegions.isEmpty = Bool.false := by
        rw [← nestedInnerRegionsOf_eq_fd fd]
        exact Bool.eq_false_iff.mpr (mt List.isEmpty_iff.mp hnested)
      rw [hne]
      exact mem_buildNestedAbsList_noPureShr _ _ _ _ _ _ _ _ _ _ _
        (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) A hA

end LeanDev.LLBCSharp
