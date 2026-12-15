import LeanDev.Elab.TranslateITree
import LeanDev.Examples.Utils.BorrowCheckDag

namespace LeanDev.LLBCSharp

open LeanDev.ITree (Effect ITree BaseE SumE CallE)

/-! ## Stage 2b General-DAG Function-Level Synthesis & Certification (`BorrowChecksITreeDag`) -/

/-! ### Pre-Final Sibling-`outlives` Link Policy (`prepOutlivesDagSteps`) -/

private def declVarTy? (fd : FunDecl) (x : Var) : Option Ty :=
  if x == fd.retVar then some fd.retTy
  else ((fd.params ++ fd.locals).find? (fun p => p.1 == x)).map Prod.snd

private def collectBorMutHoles (h : Hole) : Val → List (Hole × Val)
  | v@(.borrowMut _ _) => [(h, v)]
  | .pair v₀ v₁ => collectBorMutHoles (.step h .fst) v₀ ++ collectBorMutHoles (.step h .snd) v₁
  | .left v _ => collectBorMutHoles (.step h .left) v
  | .right v _ => collectBorMutHoles (.step h .right) v
  | _ => []

private def collectTypedBorMutHoles (h : Hole) : Val → Ty → List (Hole × RegionVar × Loan × Val)
  | .borrowMut ℓ w, .refMut ρ _ => [(h, ρ, ℓ, w)]
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    collectTypedBorMutHoles (.step h .fst) v₀ τ₀ ++
    collectTypedBorMutHoles (.step h .snd) v₁ τ₁
  | .left v _, .sum τ₀ _ => collectTypedBorMutHoles (.step h .left) v τ₀
  | .right v _, .sum _ τ₁ => collectTypedBorMutHoles (.step h .right) v τ₁
  | _, _ => []

private def outlChildrenReachableAux (outlChildren : RegionVar → List RegionVar) :
    Nat → List RegionVar → RegionVar → Bool
  | 0, _, _ => Bool.false
  | fuel + 1, frontier, target =>
    if frontier.contains target then Bool.true
    else
      let next := (frontier.flatMap outlChildren).eraseDups
      if next.isEmpty then Bool.false
      else outlChildrenReachableAux outlChildren fuel next target

private def outlChildrenReachable (outlChildren : RegionVar → List RegionVar) (fuel : Nat)
    (r_from r_to : RegionVar) : Bool :=
  r_from == r_to || outlChildrenReachableAux outlChildren fuel [r_from] r_to

private def tryMergeAbsIntoShort? (Ω : State) (r_short otherId : AbsId) :
    Option (State × StateRelStep) :=
  let sWaits := StateRelStep.mergeUnionWaits r_short otherId r_short
  match runStateRelStep? Ω sWaits with
  | some Ω' => some (Ω', sWaits)
  | none =>
    let sNoWaits := StateRelStep.mergeUnion r_short otherId r_short
    (runStateRelStep? Ω sNoWaits).map fun Ω' => (Ω', sNoWaits)

private def tryMergeMutCancelIntoLong? (Ω : State) (longId otherId : AbsId) (ℓ : Loan) (τ : Ty) :
    Option (State × StateRelStep) :=
  let sWaits := StateRelStep.mergeMutCancelWaits longId otherId longId ℓ τ
  match runStateRelStep? Ω sWaits with
  | some Ω' => some (Ω', sWaits)
  | none =>
    let sNoWaits := StateRelStep.mergeMutCancel longId otherId longId ℓ τ
    (runStateRelStep? Ω sNoWaits).map fun Ω' => (Ω', sNoWaits)

private def findPipeRegionForLoan? (fd : FunDecl) (Ω : State) (ℓ₁ : Loan) :
    Option (AbsId × RegionVar) :=
  (fd.pipeIdsDag.zip fd.nestedInnerRegionsDag).findSome? fun (pid, ρ_pipe) =>
    match Ω.findAbs? pid with
    | some A_pipe =>
      if A_pipe.vals.any (fun | .borrowMut ℓ' (.ignored _) => ℓ' == ℓ₁ | _ => Bool.false) then
        some (pid, ρ_pipe)
      else none
    | none => none

private def moveToAnonIfNeeded? (fd : FunDecl) (Ω : State) (id : Ident) (h : Hole) (v_hole : Val) :
    Option (Unnamed × State × List StateRelStep) :=
  match id with
  | .unnamed u =>
    if h == .id (.unnamed u) then some (u, Ω, [])
    else
      let u_fresh := Ω.nextUnnamed
      let s₁ := StateRelStep.moveHoleToAnon h v_hole.ty u_fresh
      (runStateRelStep? Ω s₁).map fun Ω₁ => (u_fresh, Ω₁, [s₁])
  | .var x =>
    let u_fresh := Ω.nextUnnamed
    let s₁ :=
      if h == .id (.var x) then
        let τ_x := (declVarTy? fd x).getD (stateValTy Ω v_hole)
        StateRelStep.moveVarToAnon x τ_x u_fresh
      else
        StateRelStep.moveHoleToAnon h v_hole.ty u_fresh
    (runStateRelStep? Ω s₁).map fun Ω₁ => (u_fresh, Ω₁, [s₁])

private def reborrowAndMergeIntoShort? (Ω : State) (r_short : RegionVar) (h : Hole) :
    Option (State × List StateRelStep) :=
  let ℓ_fresh := Ω.nextLoan
  let tmpId := Ω.nextAbsId
  let s₁ := StateRelStep.reborrowMutBorAbs h ℓ_fresh tmpId []
  match runStateRelStep? Ω s₁ with
  | some Ω₁ =>
    (tryMergeAbsIntoShort? Ω₁ r_short tmpId).map fun (Ω₂, s₂) => (Ω₂, [s₁, s₂])
  | none => none

private def absorbReborrowChainStep? (fd : FunDecl) (isPanic : Bool) (Ω : State) :
    Option (State × List StateRelStep) :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? fun (id, val) =>
    if !isPanic && id == .var fd.retVar then none
    else
      (collectBorMutHoles (.id id) val).findSome? fun (h, v_hole) =>
        match v_hole with
        | .borrowMut ℓ₀ (.loanMut ℓ₁ τ) =>
          if !(τ.hasBorrows && τ.nestedMutShapeOk) && (findPipeRegionForLoan? fd Ω ℓ₁).isNone then
            Ω.abs.findSome? fun A_long =>
              if !A_long.isStatic && A_long.vals.contains (.loanMut ℓ₀ τ) then
                match moveToAnonIfNeeded? fd Ω id h v_hole with
                | some (u_tgt, Ω₁, preSteps) =>
                  let tmpId := Ω₁.nextAbsId
                  let s₂ := StateRelStep.anonMutBorMutLoanToAbs u_tgt tmpId []
                  match runStateRelStep? Ω₁ s₂ with
                  | some Ω₂ =>
                    (tryMergeMutCancelIntoLong? Ω₂ A_long.absId tmpId ℓ₀ τ).map fun (Ω₃, s₃) =>
                      (Ω₃, preSteps ++ [s₂, s₃])
                  | none => none
                | none => none
              else none
          else none
        | _ => none

private def absorbReborrowChainsLoop (fd : FunDecl) (isPanic : Bool) :
    Nat → State → List StateRelStep → State × List StateRelStep
  | 0, Ω, acc => (Ω, acc)
  | fuel + 1, Ω, acc =>
    match absorbReborrowChainStep? fd isPanic Ω with
    | some (Ω', steps) => absorbReborrowChainsLoop fd isPanic fuel Ω' (acc ++ steps)
    | none => (Ω, acc)

private def satisfyOneOutlSlot? (fd : FunDecl) (isPanic : Bool) (r_short r_long : RegionVar)
    (dty : DataTy) (Ω : State) : Option (State × List StateRelStep) :=
  match Ω.findAbs? r_short, Ω.findAbs? r_long with
  | some _, some A_long =>
    let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
      fd.outerRegionsOfInnerDag fd.outlives
    let reachFuel := fd.regions.length + 1
    let missingEdges := if isPanic then fd.missingOutlEdgesDagPanic Ω else fd.missingOutlEdgesDag Ω
    let hasOutgoingRelay :=
      missingEdges.any (fun (_, rl, dtys) => rl == r_short && dtys.contains dty)
    A_long.vals.findSome? fun v_long =>
      match v_long with
      | .loanMut ℓ τ =>
        if eraseTyData τ != dty then none
        else
          let fromOtherAbs? :=
            Ω.abs.findSome? fun A_other =>
              if !A_other.isStatic && A_other.absId != r_short && A_other.absId != r_long &&
                 !fd.pipeIdsDag.contains A_other.absId &&
                 A_other.vals.contains (.borrowMut ℓ (.ignored τ)) then
                (tryMergeAbsIntoShort? Ω r_short A_other.absId).map fun (Ω', s) => (Ω', [s])
              else none
          fromOtherAbs?.orElse fun _ =>
          let fromNonRetVar? :=
            (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? fun (id, val) =>
              if !isPanic && id == .var fd.retVar then none
              else
                (collectBorMutHoles (.id id) val).findSome? fun (h, v_hole) =>
                  match v_hole with
                  | .borrowMut ℓ' (.loanMut ℓ₁ τ_loan) =>
                    if ℓ' == ℓ && !(τ_loan.hasBorrows && τ_loan.nestedMutShapeOk) &&
                       eraseTyData τ_loan == dty then
                      match findPipeRegionForLoan? fd Ω ℓ₁ with
                      | some (_, ρ_pipe) =>
                        if ρ_pipe == r_short then
                          match moveToAnonIfNeeded? fd Ω id h v_hole with
                          | some (u_tgt, Ω₁, preSteps) =>
                            let tmpId := Ω₁.nextAbsId
                            let s₂ := StateRelStep.anonMutBorMutLoanToAbs u_tgt tmpId []
                            match runStateRelStep? Ω₁ s₂ with
                            | some Ω₂ =>
                              (tryMergeAbsIntoShort? Ω₂ r_short tmpId).map fun (Ω₃, s₃) =>
                                (Ω₃, preSteps ++ [s₂, s₃])
                            | none => none
                          | none => none
                        else if outlChildrenReachable outlChildren reachFuel r_short ρ_pipe then
                          reborrowAndMergeIntoShort? Ω r_short h
                        else none
                      | none => none
                    else none
                  | .borrowMut ℓ' w =>
                    if ℓ' == ℓ && w.hasNoBorrowsOrBot && w.hasNoLoansOrBorrows &&
                       !(w.ty.hasBorrows && w.ty.nestedMutShapeOk) && eraseTyData w.ty == dty then
                      if hasOutgoingRelay then
                        reborrowAndMergeIntoShort? Ω r_short h
                      else
                        match moveToAnonIfNeeded? fd Ω id h v_hole with
                        | some (u_tgt, Ω₁, preSteps) =>
                          let tmpId := Ω₁.nextAbsId
                          let s₂ := StateRelStep.anonMutBorToAbs u_tgt tmpId []
                          match runStateRelStep? Ω₁ s₂ with
                          | some Ω₂ =>
                            (tryMergeAbsIntoShort? Ω₂ r_short tmpId).map fun (Ω₃, s₃) =>
                              (Ω₃, preSteps ++ [s₂, s₃])
                          | none => none
                        | none => none
                    else none
                  | _ => none
          fromNonRetVar?.orElse fun _ =>
          if isPanic then none
          else
            match Ω (.var fd.retVar) with
            | some retVal =>
              (collectTypedBorMutHoles (.id (.var fd.retVar)) retVal fd.retTy).findSome?
                fun (h, ρ_ret, ℓ', w) =>
                  if ℓ' == ℓ &&
                     outlChildrenReachable outlChildren reachFuel r_short ρ_ret &&
                     !(w.ty.hasBorrows && w.ty.nestedMutShapeOk) && eraseTyData w.ty == dty then
                    reborrowAndMergeIntoShort? Ω r_short h
                  else none
            | none => none
      | _ => none
  | _, _ => none

private def satisfyOutlEdgesLoop (fd : FunDecl) (isPanic : Bool) :
    Nat → State → List StateRelStep → State × List StateRelStep
  | 0, Ω, acc => (Ω, acc)
  | fuel + 1, Ω, acc =>
    let missing := if isPanic then fd.missingOutlEdgesDagPanic Ω else fd.missingOutlEdgesDag Ω
    if missing.isEmpty then (Ω, acc)
    else
      let step? := missing.findSome? fun (r_short, r_long, dtys) =>
        dtys.findSome? fun dty => satisfyOneOutlSlot? fd isPanic r_short r_long dty Ω
      match step? with
      | some (Ω', steps) => satisfyOutlEdgesLoop fd isPanic fuel Ω' (acc ++ steps)
      | none => (Ω, acc)

/-- Pre-final `StateRelStep` policy synthesizing missing sibling-`outlives` residual links
    using existing `StateRelStep` constructors (`moveVarToAnon`, `anonMutBorToAbs`,
    `anonMutBorMutLoanToAbs`, `reborrowMutBorAbs`, `mergeMutCancelWaits`, `mergeUnionWaits`). -/
def prepOutlivesDagSteps (fd : FunDecl) (Ω' : State) : State × List StateRelStep :=
  let (Ω₁, acc₁) := absorbReborrowChainsLoop fd Bool.false 16 Ω' []
  satisfyOutlEdgesLoop fd Bool.false 16 Ω₁ acc₁

/-- Panic-edge counterpart of `prepOutlivesDagSteps`: solves missing `outlives` residual links
    against `fd.remEdgeSlotTysPanicFor` (`fd.missingOutlEdgesDagPanic`) while treating `fd.retVar`
    as droppable (`isPanic = true`). -/
def prepOutlivesDagPanicSteps (fd : FunDecl) (Ω' : State) : State × List StateRelStep :=
  let (Ω₁, acc₁) := absorbReborrowChainsLoop fd Bool.true 16 Ω' []
  satisfyOutlEdgesLoop fd Bool.true 16 Ω₁ acc₁

/-- Check a single post-execution branch for a Stage 2b DAG function using `finalDagStateAuto?` /
    `finalDagPanicStateAuto?` (with fallback to `prepOutlivesDag{,Panic}Steps` +
    `finalDag{,Panic}StateAutoFrom?` when `fd.outlives` is non-empty). -/
def checkBranchDagITree? {E : Effect} (fd : FunDecl) (Ω₀ : State) :
    Outcome × State → Option (ContITree E (FnOutcome E))
  | (.panic, Ω') =>
    let finAbsIds := (Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId
    match fd.finalDagPanicStateAuto? Ω₀ Ω' with
    | some Ω₁_p =>
      (stateRelWithJoinITree? Ω' Ω₁_p).map fun K =>
        K (finalContDagPanicITree fd finAbsIds Ω₁_p)
    | none =>
      if fd.outlives.isEmpty then none
      else
        let (Ω_prep, prepSteps) := prepOutlivesDagPanicSteps fd Ω'
        match fd.finalDagPanicStateAutoFrom? Ω₀ Ω' Ω_prep with
        | some Ω₁_p =>
          let st1 := prepSteps ++ solveStateRelSteps Ω_prep Ω₁_p
          let rel? :=
            (stateRelToTargetITree? Ω' st1 Ω₁_p).orElse fun _ =>
              let st2 := prepSteps ++ clearVarsToTargetBotSteps Ω₁_p Ω_prep ++
                solveStateRelSteps (clearVarsToTargetBot Ω₁_p Ω_prep) Ω₁_p
              stateRelToTargetITree? Ω' st2 Ω₁_p
          rel?.map fun K =>
            K (finalContDagPanicITree fd finAbsIds Ω₁_p)
        | none => none
  | (.ret, Ω') =>
    let finAbsIds := (Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId
    match fd.finalDagStateAuto? Ω₀ Ω' with
    | some (_, Ω₁) =>
      (stateRelWithJoinITree? Ω' Ω₁).map fun K =>
        K (finalContDagITree fd finAbsIds Ω₁)
    | none =>
      if fd.outlives.isEmpty then none
      else
        let (Ω_prep, prepSteps) := prepOutlivesDagSteps fd Ω'
        match fd.finalDagStateAutoFrom? Ω₀ Ω' Ω_prep with
        | some (_, Ω₁) =>
          let st1 := prepSteps ++ solveStateRelSteps Ω_prep Ω₁
          let rel? :=
            (stateRelToTargetITree? Ω' st1 Ω₁).orElse fun _ =>
              let st2 := prepSteps ++ clearVarsToTargetBotSteps Ω₁ Ω_prep ++
                solveStateRelSteps (clearVarsToTargetBot Ω₁ Ω_prep) Ω₁
              stateRelToTargetITree? Ω' st2 Ω₁
          rel?.map fun K =>
            K (finalContDagITree fd finAbsIds Ω₁)
        | none => none
  | _ => none

theorem branch_ok_of_checkBranchDagITree? {E : Effect} {fd : FunDecl} {Ω₀ : State}
    {res : Outcome × State}
    {k : ContITree E (FnOutcome E)}
    (h : checkBranchDagITree? fd Ω₀ res = some k) :
    (∃ Ω' Ω₁_p, res = (.panic, Ω') ∧ FinalSymDagPanic fd fd.regions fd.extAbsDag Ω₀ Ω' Ω₁_p ∧
      StateRelITree Ω' Ω₁_p
        (finalContDagPanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p) k) ∨
    (∃ Ω' Ω₁, res = (.ret, Ω') ∧ FinalSymDag fd fd.regions fd.extAbsDag Ω₀ Ω' Ω₁ ∧
      StateRelITree Ω' Ω₁
        (finalContDagITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁) k) := by
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchDagITree?] at h
  | panic =>
    simp only [checkBranchDagITree?] at h
    split at h
    · rename_i Ω₁_p hfin
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨K, hrel, rfl⟩ := h
      exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymDagPanic_of_finalDagPanicStateAuto? hfin,
        stateRelITree_of_stateRelWithJoinITree? hrel _⟩
    · split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i Ω₁_p hfin
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨K, hrel, rfl⟩ := h
      dsimp only [Option.orElse] at hrel
      split at hrel
      · rename_i K₁ h1
        injection hrel with hK; subst hK
        exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymDagPanic_of_finalDagPanicStateAutoFrom? hfin,
          stateRelITree_of_stateRelToTargetITree? h1 _⟩
      · exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymDagPanic_of_finalDagPanicStateAutoFrom? hfin,
          stateRelITree_of_stateRelToTargetITree? hrel _⟩
  | ret =>
    simp only [checkBranchDagITree?] at h
    split at h
    · rename_i v_out Ω₁ hfin
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨K, hrel, rfl⟩ := h
      exact Or.inr ⟨Ω', Ω₁, rfl, finalSymDag_of_finalDagStateAuto? hfin,
        stateRelITree_of_stateRelWithJoinITree? hrel _⟩
    · split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i v_out Ω₁ hfin
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨K, hrel, rfl⟩ := h
      dsimp only [Option.orElse] at hrel
      split at hrel
      · rename_i K₁ h1
        injection hrel with hK; subst hK
        exact Or.inr ⟨Ω', Ω₁, rfl, finalSymDag_of_finalDagStateAutoFrom? hfin,
          stateRelITree_of_stateRelToTargetITree? h1 _⟩
      · exact Or.inr ⟨Ω', Ω₁, rfl, finalSymDag_of_finalDagStateAutoFrom? hfin,
          stateRelITree_of_stateRelToTargetITree? hrel _⟩

/-- Synthesize final branch continuations for all leaves `S` of a Stage 2b DAG function. -/
def finalContsDagITree? {E : Effect} (fd : FunDecl) (Ω₀ : State) :
    List (Outcome × State) → Option (List (ContITree E (FnOutcome E)))
  | [] => some []
  | res :: rest =>
    match checkBranchDagITree? fd Ω₀ res, finalContsDagITree? fd Ω₀ rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none

theorem finalContsDagITree?_spec {E : Effect} {fd : FunDecl} {Ω₀ : State}
    {S : List (Outcome × State)} {K : List (ContITree E (FnOutcome E))}
    (h : finalContsDagITree? fd Ω₀ S = some K) :
    ∃ (hlen : S.length = K.length),
      ∀ (i : Nat) (hi : i < S.length),
        (∃ Ω' Ω₁_p, S[i]'hi = (.panic, Ω') ∧
          FinalSymDagPanic fd fd.regions fd.extAbsDag Ω₀ Ω' Ω₁_p ∧
          StateRelITree Ω' Ω₁_p
            (finalContDagPanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p)
            (K[i]'(by omega))) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSymDag fd fd.regions fd.extAbsDag Ω₀ Ω' Ω₁ ∧
          StateRelITree Ω' Ω₁
            (finalContDagITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁)
            (K[i]'(by omega))) := by
  induction S generalizing K with
  | nil =>
    simp only [finalContsDagITree?, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons res rest ih =>
    simp only [finalContsDagITree?] at h
    split at h <;> try contradiction
    rename_i k ks hk hks
    injection h with hEq; subst hEq
    obtain ⟨hlen, hrest⟩ := ih hks
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => exact branch_ok_of_checkBranchDagITree? hk
    | succ i' => simpa using hrest i' (by simpa using hi)

theorem finalContDagITree_of_isSome {E : Effect} {fd : FunDecl} {Ω₀ : State}
    {S : List (Outcome × State)}
    (hsome : (finalContsDagITree? (E := E) fd Ω₀ S).isSome = Bool.true) :
    ∃ (hlen : S.length = ((finalContsDagITree? (E := E) fd Ω₀ S).get hsome).length),
      ∀ (i : Nat) (hi : i < S.length),
        (∃ Ω' Ω₁_p, S[i]'hi = (.panic, Ω') ∧
          FinalSymDagPanic fd fd.regions fd.extAbsDag Ω₀ Ω' Ω₁_p ∧
          StateRelITree Ω' Ω₁_p
            (finalContDagPanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p)
            (((finalContsDagITree? (E := E) fd Ω₀ S).get hsome)[i]'(by omega))) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSymDag fd fd.regions fd.extAbsDag Ω₀ Ω' Ω₁ ∧
          StateRelITree Ω' Ω₁
            (finalContDagITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁)
            (((finalContsDagITree? (E := E) fd Ω₀ S).get hsome)[i]'(by omega))) :=
  finalContsDagITree?_spec (Option.some_get hsome).symm

/-- Synthesize the semantic `FnSem E` for a Stage 2b DAG function declaration `fd`. -/
def synthesizeFunSemDagITree? {E : Effect}
    (policy : State → Stmt → Option (List ReorgStep))
    (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl) (fuel : Nat := 200)
    (externMayUnwind : FunName → Bool := fun _ => Bool.false) :
    Option (FnSem E) :=
  match fd.initStateAutoDag? with
  | some (paramVals, Ω₀) =>
    if fd.regionsStaticWF then
      let allAbsIds := Ω₀.abs.map RegionAbs.absId
      let calleeMay := prog.mayUnwind externMayUnwind
      match evalStmtWithPolicyITree? policy allAbsIds fuel prog fnEnv Ω₀ fd.body fd.retVar calleeMay with
      | some (S_raw, F_raw) =>
        let (S, F) := postReorgPanicBranchesITree allAbsIds S_raw F_raw
        match finalContsDagITree? fd Ω₀ S with
        | some K => (F K).map (initSymWrapITree fd allAbsIds paramVals Ω₀.abs)
        | none => none
      | none => none
    else none
  | none => none

theorem borrowChecksSemDag_of_synthesizeFunSemDagITree? {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    (h : synthesizeFunSemDagITree? policy prog fnEnv fd fuel externMayUnwind = some fnSem) :
    BorrowChecksSemDag prog fnEnv fd fnSem := by
  simp only [synthesizeFunSemDagITree?] at h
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
  obtain ⟨hlen, hbranches⟩ := finalContsDagITree?_spec hK
  exact ⟨fd.regions, fd.extAbsDag, paramVals, Ω₀,
    (postReorgPanicBranchesITree (Ω₀.abs.map RegionAbs.absId) S_raw F_raw).1, K, e_body,
    initSymDag_of_initStateAutoDag? hinit,
    symEvalStmtITree_of_postReorgPanicBranchesITree
      (fun _ _ hk₀ => symEvalStmtITree_of_evalStmtWithPolicyITree? heval hk₀) hF,
    hlen, hregs, fun _ => rfl, hbranches⟩

theorem borrowChecksITreeDag_of_synthesizeFunSemDagITree? {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanDag E fd}
    (hsynth : synthesizeFunSemDagITree? policy prog fnEnv fd fuel externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreeDag prog fnEnv fd f_lean := by
  rcases borrowChecksSemDag_of_synthesizeFunSemDagITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr⟩

theorem borrowChecksITreeDag_of_isSome {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanDag E fd}
    (hsome : (synthesizeFunSemDagITree? policy prog fnEnv fd fuel externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeFunSemDagITree? policy prog fnEnv fd fuel externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreeDag prog fnEnv fd f_lean :=
  borrowChecksITreeDag_of_synthesizeFunSemDagITree? (Option.some_get hsome).symm heq

theorem borrowChecksITreePanicDag_of_synthesizeFunSemDagITree? {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanPanicDag E fd}
    (hsynth : synthesizeFunSemDagITree? policy prog fnEnv fd fuel externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanicDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanicDag prog fnEnv fd f_lean := by
  rcases borrowChecksSemDag_of_synthesizeFunSemDagITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr⟩

theorem borrowChecksITreePanicDag_of_isSome {E : Effect}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanPanicDag E fd}
    (hsome : (synthesizeFunSemDagITree? policy prog fnEnv fd fuel externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanicDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeFunSemDagITree? policy prog fnEnv fd fuel externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanicDag prog fnEnv fd f_lean :=
  borrowChecksITreePanicDag_of_synthesizeFunSemDagITree? (Option.some_get hsome).symm heq

/-! ### Certified Stage 2b DAG Synthesis (`synthesizeFunSemWithCertDagITree?`) -/

/-- Certified variant of `checkBranchDagITree?` accepting precomputed `StateRelStep`s. -/
def checkBranchWithCertDagITree? {E : Effect} (fd : FunDecl) (Ω₀ : State)
    (steps? : Option (List StateRelStep)) :
    Outcome × State → Option (ContITree E (FnOutcome E))
  | (.panic, Ω') =>
    let finAbsIds := (Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId
    match fd.finalDagPanicStateAuto? Ω₀ Ω' with
    | some Ω₁_p =>
      let rel? :=
        match steps? with
        | some st => stateRelToTargetITree? Ω' st Ω₁_p
        | none => stateRelWithJoinITree? Ω' Ω₁_p
      rel?.map fun K =>
        K (finalContDagPanicITree fd finAbsIds Ω₁_p)
    | none =>
      if fd.outlives.isEmpty then none
      else
        let (Ω_prep, prepSteps) := prepOutlivesDagPanicSteps fd Ω'
        match fd.finalDagPanicStateAutoFrom? Ω₀ Ω' Ω_prep with
        | some Ω₁_p =>
          let rel? :=
            match steps? with
            | some st => stateRelToTargetITree? Ω' st Ω₁_p
            | none =>
              let st1 := prepSteps ++ solveStateRelSteps Ω_prep Ω₁_p
              (stateRelToTargetITree? Ω' st1 Ω₁_p).orElse fun _ =>
                let st2 := prepSteps ++ clearVarsToTargetBotSteps Ω₁_p Ω_prep ++
                  solveStateRelSteps (clearVarsToTargetBot Ω₁_p Ω_prep) Ω₁_p
                stateRelToTargetITree? Ω' st2 Ω₁_p
          rel?.map fun K =>
            K (finalContDagPanicITree fd finAbsIds Ω₁_p)
        | none => none
  | (.ret, Ω') =>
    let finAbsIds := (Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId
    match fd.finalDagStateAuto? Ω₀ Ω' with
    | some (_, Ω₁) =>
      let rel? :=
        match steps? with
        | some st => stateRelToTargetITree? Ω' st Ω₁
        | none => stateRelWithJoinITree? Ω' Ω₁
      rel?.map fun K =>
        K (finalContDagITree fd finAbsIds Ω₁)
    | none =>
      if fd.outlives.isEmpty then none
      else
        let (Ω_prep, prepSteps) := prepOutlivesDagSteps fd Ω'
        match fd.finalDagStateAutoFrom? Ω₀ Ω' Ω_prep with
        | some (_, Ω₁) =>
          let rel? :=
            match steps? with
            | some st => stateRelToTargetITree? Ω' st Ω₁
            | none =>
              let st1 := prepSteps ++ solveStateRelSteps Ω_prep Ω₁
              (stateRelToTargetITree? Ω' st1 Ω₁).orElse fun _ =>
                let st2 := prepSteps ++ clearVarsToTargetBotSteps Ω₁ Ω_prep ++
                  solveStateRelSteps (clearVarsToTargetBot Ω₁ Ω_prep) Ω₁
                stateRelToTargetITree? Ω' st2 Ω₁
          rel?.map fun K =>
            K (finalContDagITree fd finAbsIds Ω₁)
        | none => none
  | _ => none

theorem branch_ok_of_checkBranchWithCertDagITree? {E : Effect} {fd : FunDecl} {Ω₀ : State}
    {steps? : Option (List StateRelStep)}
    {res : Outcome × State} {k : ContITree E (FnOutcome E)}
    (h : checkBranchWithCertDagITree? fd Ω₀ steps? res = some k) :
    (∃ Ω' Ω₁_p, res = (.panic, Ω') ∧ FinalSymDagPanic fd fd.regions fd.extAbsDag Ω₀ Ω' Ω₁_p ∧
      StateRelITree Ω' Ω₁_p
        (finalContDagPanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p) k) ∨
    (∃ Ω' Ω₁, res = (.ret, Ω') ∧ FinalSymDag fd fd.regions fd.extAbsDag Ω₀ Ω' Ω₁ ∧
      StateRelITree Ω' Ω₁
        (finalContDagITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁) k) := by
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchWithCertDagITree?] at h
  | panic =>
    simp only [checkBranchWithCertDagITree?] at h
    split at h
    · rename_i Ω₁_p hfin
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨K, hrel, rfl⟩ := h
      cases steps? with
      | some st =>
        exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymDagPanic_of_finalDagPanicStateAuto? hfin,
          stateRelITree_of_stateRelToTargetITree? hrel _⟩
      | none =>
        exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymDagPanic_of_finalDagPanicStateAuto? hfin,
          stateRelITree_of_stateRelWithJoinITree? hrel _⟩
    · split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i Ω₁_p hfin
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨K, hrel, rfl⟩ := h
      cases steps? with
      | some st =>
        exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymDagPanic_of_finalDagPanicStateAutoFrom? hfin,
          stateRelITree_of_stateRelToTargetITree? hrel _⟩
      | none =>
        dsimp only [Option.orElse] at hrel
        split at hrel
        · rename_i K₁ h1
          injection hrel with hK; subst hK
          exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymDagPanic_of_finalDagPanicStateAutoFrom? hfin,
            stateRelITree_of_stateRelToTargetITree? h1 _⟩
        · exact Or.inl ⟨Ω', Ω₁_p, rfl, finalSymDagPanic_of_finalDagPanicStateAutoFrom? hfin,
            stateRelITree_of_stateRelToTargetITree? hrel _⟩
  | ret =>
    simp only [checkBranchWithCertDagITree?] at h
    split at h
    · rename_i v_out Ω₁ hfin
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨K, hrel, rfl⟩ := h
      cases steps? with
      | some st =>
        exact Or.inr ⟨Ω', Ω₁, rfl, finalSymDag_of_finalDagStateAuto? hfin,
          stateRelITree_of_stateRelToTargetITree? hrel _⟩
      | none =>
        exact Or.inr ⟨Ω', Ω₁, rfl, finalSymDag_of_finalDagStateAuto? hfin,
          stateRelITree_of_stateRelWithJoinITree? hrel _⟩
    · split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i v_out Ω₁ hfin
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨K, hrel, rfl⟩ := h
      cases steps? with
      | some st =>
        exact Or.inr ⟨Ω', Ω₁, rfl, finalSymDag_of_finalDagStateAutoFrom? hfin,
          stateRelITree_of_stateRelToTargetITree? hrel _⟩
      | none =>
        dsimp only [Option.orElse] at hrel
        split at hrel
        · rename_i K₁ h1
          injection hrel with hK; subst hK
          exact Or.inr ⟨Ω', Ω₁, rfl, finalSymDag_of_finalDagStateAutoFrom? hfin,
            stateRelITree_of_stateRelToTargetITree? h1 _⟩
        · exact Or.inr ⟨Ω', Ω₁, rfl, finalSymDag_of_finalDagStateAutoFrom? hfin,
            stateRelITree_of_stateRelToTargetITree? hrel _⟩

/-- Certified variant of `finalContsDagITree?` threading precomputed `StateRelStep` lists. -/
def finalContsWithCertDagITree? {E : Effect} (fd : FunDecl) (Ω₀ : State) :
    List (Option (List StateRelStep)) → List (Outcome × State) →
      Option (List (ContITree E (FnOutcome E)))
  | _, [] => some []
  | st? :: restSt, res :: rest =>
    match checkBranchWithCertDagITree? fd Ω₀ st? res,
          finalContsWithCertDagITree? fd Ω₀ restSt rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none
  | [], res :: rest =>
    match checkBranchWithCertDagITree? fd Ω₀ none res,
          finalContsWithCertDagITree? fd Ω₀ [] rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none

theorem finalContsWithCertDagITree?_spec {E : Effect} {fd : FunDecl} {Ω₀ : State}
    {stepsList : List (Option (List StateRelStep))} {S : List (Outcome × State)}
    {K : List (ContITree E (FnOutcome E))}
    (h : finalContsWithCertDagITree? fd Ω₀ stepsList S = some K) :
    ∃ (hlen : S.length = K.length),
      ∀ (i : Nat) (hi : i < S.length),
        (∃ Ω' Ω₁_p, S[i]'hi = (.panic, Ω') ∧
          FinalSymDagPanic fd fd.regions fd.extAbsDag Ω₀ Ω' Ω₁_p ∧
          StateRelITree Ω' Ω₁_p
            (finalContDagPanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p)
            (K[i]'(by omega))) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSymDag fd fd.regions fd.extAbsDag Ω₀ Ω' Ω₁ ∧
          StateRelITree Ω' Ω₁
            (finalContDagITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁)
            (K[i]'(by omega))) := by
  induction S generalizing stepsList K with
  | nil =>
    simp only [finalContsWithCertDagITree?, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons res rest ih =>
    cases stepsList with
    | nil =>
      simp only [finalContsWithCertDagITree?] at h; split at h <;> try contradiction
      rename_i k ks hk hks; injection h with hEq; subst hEq
      obtain ⟨hlen, hrest⟩ := ih hks; refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => exact branch_ok_of_checkBranchWithCertDagITree? hk
      | succ i' => simpa using hrest i' (by simpa using hi)
    | cons st? restSt =>
      simp only [finalContsWithCertDagITree?] at h; split at h <;> try contradiction
      rename_i k ks hk hks; injection h with hEq; subst hEq
      obtain ⟨hlen, hrest⟩ := ih hks; refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => exact branch_ok_of_checkBranchWithCertDagITree? hk
      | succ i' => simpa using hrest i' (by simpa using hi)

/-- Kernel-fast certified Stage 2b DAG synthesizer taking precomputed `joinEntries` and `finalSteps`. -/
def synthesizeFunSemWithCertDagITree? {E : Effect}
    (joinEntries : List (List Nat × JoinCert)) (finalSteps : List (Option (List StateRelStep)))
    (policy : State → Stmt → Option (List ReorgStep))
    (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl) (fuel : Nat := 200)
    (externMayUnwind : FunName → Bool := fun _ => Bool.false) :
    Option (FnSem E) :=
  match fd.initStateAutoDag? with
  | some (paramVals, Ω₀) =>
    if fd.regionsStaticWF then
      let allAbsIds := Ω₀.abs.map RegionAbs.absId
      let calleeMay := prog.mayUnwind externMayUnwind
      match evalStmtWithCertITree? (lookupJoinOracle joinEntries) policy allAbsIds fuel prog fnEnv [] Ω₀ fd.body fd.retVar calleeMay with
      | some (S_raw, F_raw) =>
        let (S, F) := postReorgPanicBranchesITree allAbsIds S_raw F_raw
        match finalContsWithCertDagITree? fd Ω₀ finalSteps S with
        | some K => (F K).map (initSymWrapITree fd allAbsIds paramVals Ω₀.abs)
        | none => none
      | none => none
    else none
  | none => none

theorem borrowChecksSemDag_of_synthesizeFunSemWithCertDagITree? {E : Effect}
    {joinEntries : List (List Nat × JoinCert)} {finalSteps : List (Option (List StateRelStep))}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    (h : synthesizeFunSemWithCertDagITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind = some fnSem) :
    BorrowChecksSemDag prog fnEnv fd fnSem := by
  simp only [synthesizeFunSemWithCertDagITree?] at h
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
  obtain ⟨hlen, hbranches⟩ := finalContsWithCertDagITree?_spec hK
  exact ⟨fd.regions, fd.extAbsDag, paramVals, Ω₀,
    (postReorgPanicBranchesITree (Ω₀.abs.map RegionAbs.absId) S_raw F_raw).1, K, e_body,
    initSymDag_of_initStateAutoDag? hinit,
    symEvalStmtITree_of_postReorgPanicBranchesITree
      (fun _ _ hk₀ => symEvalStmtITree_of_evalStmtWithCertITree? heval hk₀) hF,
    hlen, hregs, fun _ => rfl, hbranches⟩

theorem borrowChecksITreeDag_of_synthesizeFunSemWithCertDagITree? {E : Effect}
    {joinEntries : List (List Nat × JoinCert)} {finalSteps : List (Option (List StateRelStep))}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanDag E fd}
    (hsynth : synthesizeFunSemWithCertDagITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreeDag prog fnEnv fd f_lean := by
  rcases borrowChecksSemDag_of_synthesizeFunSemWithCertDagITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr⟩

theorem borrowChecksITreeDag_of_certIsSome {E : Effect}
    (joinEntries : List (List Nat × JoinCert)) (finalSteps : List (Option (List StateRelStep)))
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanDag E fd}
    (hsome : (synthesizeFunSemWithCertDagITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeFunSemWithCertDagITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreeDag prog fnEnv fd f_lean :=
  borrowChecksITreeDag_of_synthesizeFunSemWithCertDagITree? (Option.some_get hsome).symm heq

theorem borrowChecksITreePanicDag_of_synthesizeFunSemWithCertDagITree? {E : Effect}
    {joinEntries : List (List Nat × JoinCert)} {finalSteps : List (Option (List StateRelStep))}
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanPanicDag E fd}
    (hsynth : synthesizeFunSemWithCertDagITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind = some fnSem)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanicDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        fnSem (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanicDag prog fnEnv fd f_lean := by
  rcases borrowChecksSemDag_of_synthesizeFunSemWithCertDagITree? hsynth with
    ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hfn, hbr⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf,
    fun args => (heq args).trans (hfn args), hbr⟩

theorem borrowChecksITreePanicDag_of_certIsSome {E : Effect}
    (joinEntries : List (List Nat × JoinCert)) (finalSteps : List (Option (List StateRelStep)))
    {policy : State → Stmt → Option (List ReorgStep)} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {fuel : Nat} {externMayUnwind : FunName → Bool}
    {f_lean : FnLeanPanicDag E fd}
    (hsome : (synthesizeFunSemWithCertDagITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind).isSome = Bool.true)
    (heq : ∀ args : EraseTuple (fd.params.map Prod.snd),
      wrapFnToSemPanicDag fd f_lean (toDataTuple (fd.params.map Prod.snd) args) =
        ((synthesizeFunSemWithCertDagITree? joinEntries finalSteps policy prog fnEnv fd fuel externMayUnwind).get hsome)
          (toDataTuple (fd.params.map Prod.snd) args)) :
    BorrowChecksITreePanicDag prog fnEnv fd f_lean :=
  borrowChecksITreePanicDag_of_synthesizeFunSemWithCertDagITree? (Option.some_get hsome).symm heq

private def solveDagBranchWithPrep? (Ω' : State)
    (resolved? : Option (State × List StateRelStep × State)) :
    Option (List StateRelStep) :=
  match resolved? with
  | some (Ω₁, prepSteps, Ω_prep) =>
    let st1 := prepSteps ++ solveStateRelSteps Ω_prep Ω₁
    match stateRelToTargetITree? (E := LeanDev.ITree.EmptyE) (R := Unit) Ω' st1 Ω₁ with
    | some _ => some st1
    | none =>
      let st2 := prepSteps ++ clearVarsToTargetBotSteps Ω₁ Ω_prep ++
        solveStateRelSteps (clearVarsToTargetBot Ω₁ Ω_prep) Ω₁
      (stateRelToTargetITree? (E := LeanDev.ITree.EmptyE) (R := Unit) Ω' st2 Ω₁).map fun _ => st2
  | none => none

/-- Precompute per-branch `StateRelStep` certificates for a Stage 2b DAG function. -/
def collectFinalStepsDag? (fd : FunDecl) (Ω₀ : State) :
    List (Outcome × State) → Option (List (Option (List StateRelStep)))
  | [] => some []
  | (.panic, Ω') :: rest =>
    let resolved? : Option (State × List StateRelStep × State) :=
      match fd.finalDagPanicStateAuto? Ω₀ Ω' with
      | some Ω₁_p => some (Ω₁_p, [], Ω')
      | none =>
        if fd.outlives.isEmpty then none
        else
          let (Ω_prep, prepSteps) := prepOutlivesDagPanicSteps fd Ω'
          (fd.finalDagPanicStateAutoFrom? Ω₀ Ω' Ω_prep).map fun Ω₁_p => (Ω₁_p, prepSteps, Ω_prep)
    match solveDagBranchWithPrep? Ω' resolved? with
    | some steps => (collectFinalStepsDag? fd Ω₀ rest).map (some steps :: ·)
    | none => none
  | (.ret, Ω') :: rest =>
    let resolved? : Option (State × List StateRelStep × State) :=
      match fd.finalDagStateAuto? Ω₀ Ω' with
      | some (_, Ω₁) => some (Ω₁, [], Ω')
      | none =>
        if fd.outlives.isEmpty then none
        else
          let (Ω_prep, prepSteps) := prepOutlivesDagSteps fd Ω'
          (fd.finalDagStateAutoFrom? Ω₀ Ω' Ω_prep).map fun (_, Ω₁) => (Ω₁, prepSteps, Ω_prep)
    match solveDagBranchWithPrep? Ω' resolved? with
    | some steps => (collectFinalStepsDag? fd Ω₀ rest).map (some steps :: ·)
    | none => none
  | _ :: _ => none

/-- Extract `(joinEntries, finalSteps)` certificates offline during `#compile_llbc` elaboration
    for a Stage 2b DAG function. -/
def extractSynthCertsDag? {E : Effect}
    (policy : State → Stmt → Option (List ReorgStep))
    (prog : Prog) (fnEnv : FnEnv E) (fd : FunDecl) (fuel : Nat := 200)
    (externMayUnwind : FunName → Bool := fun _ => Bool.false) :
    Option (List (List Nat × JoinCert) × List (Option (List StateRelStep))) :=
  match fd.initStateAutoDag? with
  | some (_, Ω₀) =>
    if fd.regionsStaticWF then
      let allAbsIds := Ω₀.abs.map RegionAbs.absId
      let calleeMay := prog.mayUnwind externMayUnwind
      match evalStmtTraceCerts? policy allAbsIds fuel prog fnEnv [] Ω₀ fd.body fd.retVar calleeMay with
      | some (S_raw, joins) =>
        let S := S_raw.map (fun p => (p.1, (postReorgPanicBranchITree (E := E) (R := Unit) allAbsIds p.1 p.2).1))
        (collectFinalStepsDag? fd Ω₀ S).map (fun finals => (joins, finals))
      | none => none
    else none
  | none => none

end LeanDev.LLBCSharp
