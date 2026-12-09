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

/-- Initial signature region abstractions `A_in` for `fd`. -/
def FunDecl.initAbs (fd : FunDecl) : List RegionAbs :=
  (fd.regions.zip fd.regions).map (fun (id, ρ) =>
    { absId := id
      regions := [ρ]
      vals := (fd.extAbs ρ).1 ++ (fd.outParamAbs ρ).1
      projs := (fd.extAbs ρ).2 ++ (fd.outParamAbs ρ).2
      noPureShr := !fd.isPureShrCallee })

/-- Construct the canonical initial symbolic parameter values and state `(paramVals, Ω₀)` for any `fd`. -/
def FunDecl.initStateAuto? (fd : FunDecl) : Option (List Val × State) :=
  if fd.nestedInnerRegions.isEmpty &&
     !hasSelfNestedMut fd.params fd.retTy &&
     decide fd.regions.Nodup &&
     decide ((fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup) &&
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
  rcases hcond with ⟨⟨⟨⟨hnested, hself⟩, hnodupReg⟩, hnodupVars⟩, hext_chk, houtlives⟩
  split at h <;> try contradiction
  rename_i paramVals' hproj_val
  injection h with hEq
  injection hEq with hvs hΩ₀
  subst hvs; subst hΩ₀
  have hext_spec := initExternListCheck_spec hext_chk
  have hproj_spec := projOutputListVal?_spec hproj_val
  refine .mk rfl hnodupReg hext_spec.1 hproj_spec.1 ?_ ?_ rfl hnodupVars hnodupReg
    hnested hself houtlives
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

/-- Initial signature region abstractions `A_in` for Stage 1b nested signatures. -/
def FunDecl.initAbsNested (fd : FunDecl) : List RegionAbs :=
  buildNestedAbsList fd.regions fd.nestedInnerRegions fd.regions fd.pipeIds
    fd.outerRegionsOfInner
    (fun _ => [])
    (fun ρ => fd.extPipeNested ρ ++ fd.outParamPipeNested ρ)
    (fun ρ => (fd.extAbsNested ρ).1 ++ (fd.outParamAbsNested ρ).1)
    (fun ρ => (fd.extAbsNested ρ).2 ++ (fd.outParamAbsNested ρ).2)
    (fun _ => []) (fun _ _ => []) (fd.hasMutSignature || !fd.isPureShrCallee)

/-- Construct the canonical initial symbolic parameter values and state `(paramVals, Ω₀)`
    for a Stage 1b nested signature (`fd.nestedInnerRegions ≠ []`). -/
def FunDecl.initStateAutoNested? (fd : FunDecl) : Option (List Val × State) :=
  if !fd.nestedInnerRegions.isEmpty &&
     !hasSelfNestedMut fd.params fd.retTy &&
     decide ((fd.regions ++ fd.pipeIds).Nodup) &&
     decide fd.regions.Nodup &&
     decide ((fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup) &&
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
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hnested, hself⟩, hnodupAll⟩, hnodupReg⟩, hnodupVars⟩, hext_chk⟩, hws2⟩, houtlives⟩
  split at h <;> try contradiction
  rename_i paramVals' hproj_val
  injection h with hEq
  injection hEq with hvs hΩ₀
  subst hvs; subst hΩ₀
  have hext_spec := initExternNestedListCheck_spec hext_chk
  have hproj_spec := projOutputNestedListVal?_spec hproj_val
  refine .mkNested (fun hne => by simp [hne] at hnested) hself rfl fd.pipeIds_length
    hnodupAll hext_spec.1 hproj_spec.1 ?_ ?_ rfl hnodupVars hnodupReg hws2 houtlives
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
          let A_sig := buildNestedAbsList fd.regions fd.nestedInnerRegions fd.regions fd.pipeIds
            fd.outerRegionsOfInner
            (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
            (fun ρ => A_ret_pipe ρ ++ fd.extPipeNested ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
            (fun ρ => (A_ret_main ρ).1 ++ (fd.extAbsNested ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
            (fun ρ => (A_ret_main ρ).2 ++ (fd.extAbsNested ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
            (fun _ => []) (fun _ _ => []) (fd.hasMutSignature || !fd.isPureShrCallee)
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
  rcases hcond with ⟨⟨⟨hnested, hself⟩, hnodupAll⟩, hpipe₀⟩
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

end LeanDev.LLBCSharp
