import LeanDev.Examples.Utils.ReorgAndStateRel

namespace LeanDev.LLBCSharp

/-! ## Computable State Join (`joinStateAuto?`) and Collapse (`collapseStarAuto?`) -/

/-- Computable value join `JoinVal Ω_l Ω_r h v₀ v₁ v₂ As`. -/
def joinValAuto? (Ω_l Ω_r : State) (h : Hole) : Val → Val → Option (Val × List MarkedRegionAbs)
  | v₀, v₁ =>
    if v₀ == v₁ && v₀.isPlainVal then
      some (v₀, [])
    else match v₀, v₁ with
    | .bot τ₀, v =>
      if !h.insideBorrowedValue && !v.hasOuterLoan && v.hasNoLoansOrBorrows &&
         decide (v.sizeof = τ₀.sizeof) then
        some (.bot τ₀, [])
      else none
    | v, .bot τ₁ =>
      if !h.insideBorrowedValue && !v.hasOuterLoan && v.hasNoLoansOrBorrows &&
         decide (v.sizeof = τ₁.sizeof) then
        some (.bot τ₁, [])
      else none
    | .loanShr ℓ₀ w₀, .loanShr ℓ₁ w₁ =>
      if ℓ₀ == ℓ₁ && w₀.canTakeImmBor && w₁.canTakeImmBor then
        match joinValAuto? Ω_l Ω_r (h.step .loanShr) w₀ w₁ with
        | some (w₂, As) => some (.loanShr ℓ₀ w₂, As)
        | none => none
      else none
    | .borrowShr ℓ₀, .borrowShr ℓ₁ =>
      match Ω_l.findSharedLoanHole? ℓ₀, Ω_r.findSharedLoanHole? ℓ₁ with
      | some h_loan₀, some h_loan₁ =>
        match Ω_l.lookup h_loan₀, Ω_r.lookup h_loan₁ with
        | some (.loanShr ℓ₀' w₀), some (.loanShr ℓ₁' w₁) =>
          let ℓ₂ := max Ω_l.nextLoan Ω_r.nextLoan
          let σ₀ := Ω_l.nextSym
          let σ₁ := Ω_r.nextSym
          let absId₀ := max Ω_l.nextAbsId Ω_r.nextAbsId
          let absId₁ := absId₀ + 1
          let τ₀ := w₀.ty
          let τ₁ := w₁.ty
          if ℓ₀' == ℓ₀ && ℓ₁' == ℓ₁ && w₀.isPlainVal && w₁.isPlainVal &&
             !Ω_l.hasLoan ℓ₂ && !Ω_r.hasLoan ℓ₂ &&
             !Ω_l.hasSym σ₀ && !Ω_r.hasSym σ₁ &&
             !Ω_l.hasAbsId absId₀ && !Ω_r.hasAbsId absId₀ &&
             !Ω_l.hasAbsId absId₁ && !Ω_r.hasAbsId absId₁ &&
             decide (w₀.sizeof = τ₀.sizeof) && decide (w₁.sizeof = τ₁.sizeof) &&
             decide (h_loan₀.UniqueAbsIn Ω_l) && decide (h_loan₁.UniqueAbsIn Ω_r) then
            some (.borrowShr ℓ₂,
              [{ absId := absId₀
                 regions := []
                 vals := [MarkedVal.left (.borrowShr ℓ₀), MarkedVal.left (.loanShr ℓ₂ (.sym σ₀ τ₀))] },
               { absId := absId₁
                 regions := []
                 vals := [MarkedVal.right (.borrowShr ℓ₁), MarkedVal.right (.loanShr ℓ₂ (.sym σ₁ τ₁))] }])
          else none
        | _, _ => none
      | _, _ => none
    | .loanMut ℓ₀ τ₀, .loanMut ℓ₁ τ₁ =>
      let ℓ₂ := max Ω_l.nextLoan Ω_r.nextLoan
      let absId := max Ω_l.nextAbsId Ω_r.nextAbsId
      if τ₀ == τ₁ && !h.insideSharedValue &&
         !Ω_l.hasLoan ℓ₂ && !Ω_r.hasLoan ℓ₂ &&
         !Ω_l.hasAbsId absId && !Ω_r.hasAbsId absId then
        some (.loanMut ℓ₂ τ₀,
          [{ absId := absId
             regions := []
             vals :=
               [MarkedVal.unmarked (.borrowMut ℓ₂ (.ignored τ₀)),
                MarkedVal.left (.loanMut ℓ₀ τ₀),
                MarkedVal.right (.loanMut ℓ₁ τ₀)] }])
      else none
    | .loanMut ℓ₀ τ, v =>
      let ℓ₁ := max Ω_l.nextLoan Ω_r.nextLoan
      let absId₀ := max Ω_l.nextAbsId Ω_r.nextAbsId
      let absId₁ := absId₀ + 1
      if v.hasNoBorrowsOrBot && v.hasNoLoansOrBorrows && !h.insideSharedValue &&
         !Ω_l.hasLoan ℓ₁ && !Ω_r.hasLoan ℓ₁ &&
         !Ω_l.hasAbsId absId₀ && !Ω_r.hasAbsId absId₀ &&
         !Ω_l.hasAbsId absId₁ && !Ω_r.hasAbsId absId₁ &&
         decide (v.sizeof = τ.sizeof) && decide (v.ty = τ) then
        some (.loanMut ℓ₁ τ,
          [{ absId := absId₀
             regions := []
             vals := [MarkedVal.left (.borrowMut ℓ₁ (.ignored τ)), MarkedVal.left (.loanMut ℓ₀ τ)] },
           { absId := absId₁
             regions := []
             vals := [MarkedVal.right (.borrowMut ℓ₁ (.ignored τ))] }])
      else none
    | v, .loanMut ℓ₀ τ =>
      let ℓ₁ := max Ω_l.nextLoan Ω_r.nextLoan
      let absId₀ := max Ω_l.nextAbsId Ω_r.nextAbsId
      let absId₁ := absId₀ + 1
      if v.hasNoBorrowsOrBot && v.hasNoLoansOrBorrows && !h.insideSharedValue &&
         !Ω_l.hasLoan ℓ₁ && !Ω_r.hasLoan ℓ₁ &&
         !Ω_l.hasAbsId absId₀ && !Ω_r.hasAbsId absId₀ &&
         !Ω_l.hasAbsId absId₁ && !Ω_r.hasAbsId absId₁ &&
         decide (v.sizeof = τ.sizeof) && decide (v.ty = τ) then
        some (.loanMut ℓ₁ τ,
          [{ absId := absId₀
             regions := []
             vals := [MarkedVal.left (.borrowMut ℓ₁ (.ignored τ))] },
           { absId := absId₁
             regions := []
             vals := [MarkedVal.right (.borrowMut ℓ₁ (.ignored τ)), MarkedVal.right (.loanMut ℓ₀ τ)] }])
      else none
    | _, _ =>
      let σ := max Ω_l.nextSym Ω_r.nextSym
      let τ := v₀.ty
      if v₀.isPlainVal && v₁.isPlainVal &&
         !Ω_l.hasSym σ && !Ω_r.hasSym σ &&
         decide (v₀.sizeof = τ.sizeof) && decide (v₁.sizeof = τ.sizeof) &&
         decide (v₁.ty = τ) then
        some (.sym σ τ, [])
      else none

theorem joinVal_of_joinValAuto? {Ω_l Ω_r : State} {h : Hole} {v₀ v₁ v₂ : Val}
    {As : List MarkedRegionAbs}
    (hj : joinValAuto? Ω_l Ω_r h v₀ v₁ = some (v₂, As)) :
    JoinVal Ω_l Ω_r h v₀ v₁ v₂ As := by
  induction v₀ generalizing h v₁ v₂ As with
  | loanShr ℓ₀ w₀ ih =>
    unfold joinValAuto? at hj
    split at hj
    · rename_i hsame
      simp only [Bool.and_eq_true, beq_iff_eq] at hsame
      rcases hsame with ⟨rfl, hplain⟩
      injection hj with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact .same Ω_l Ω_r h _ hplain
    · cases v₁ with
      | bot τ₁ =>
        simp only at hj
        split at hj <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hnotBor, hnoOuter⟩, hplain⟩, hsz⟩
        injection hj with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        simpa using JoinVal.botRight τ₁ hnotBor hnoOuter (.empty hplain) (by nofun) (by nofun) hsz
      | loanShr ℓ₁ w₁ =>
        simp only at hj
        split at hj <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨rfl, hcan₀⟩, hcan₁⟩
        split at hj <;> try contradiction
        rename_i w₂ As' hinner
        injection hj with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact .sameSharedLoan ℓ₀ hcan₀ hcan₁ (ih hinner)
      | loanMut ℓ₁ τ₁ =>
        simp only at hj
        split at hj <;> try contradiction
        rename_i hcond
        simp [Val.hasNoLoansOrBorrows] at hcond
      | _ =>
        simp [Val.isPlainVal] at hj
  | bot τ₀ =>
    unfold joinValAuto? at hj
    split at hj
    · rename_i hsame
      simp [Val.isPlainVal] at hsame
    · simp only at hj
      split at hj <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hnotBor, hnoOuter⟩, hplain⟩, hsz⟩
      injection hj with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simpa using JoinVal.botLeft τ₀ hnotBor hnoOuter (.empty hplain) (by nofun) (by nofun) hsz
  | borrowShr ℓ₀ =>
    unfold joinValAuto? at hj
    split at hj
    · rename_i hsame
      simp [Val.isPlainVal] at hsame
    · cases v₁ with
      | bot τ₁ =>
        simp only at hj
        split at hj <;> try contradiction
        rename_i hcond
        simp [Val.hasNoLoansOrBorrows] at hcond
      | borrowShr ℓ₁ =>
        simp only at hj
        split at hj <;> try contradiction
        rename_i h_loan₀ h_loan₁ _ _
        split at hj <;> try contradiction
        rename_i ℓ₀' w₀ ℓ₁' w₁ hlook₀ hlook₁
        split at hj <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hp₀⟩, hp₁⟩, hfl_l⟩, hfl_r⟩, hfs₀⟩, hfs₁⟩, hfa₀_l⟩, hfa₀_r⟩, hfa₁_l⟩, hfa₁_r⟩, hsz₀⟩, hsz₁⟩, hu₀⟩, hu₁⟩
        injection hj with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact .sharedBorrows _ _ _ _ _ _ _ [] [] hlook₀ hlook₁ hp₀ hp₁
          (State.freshLoan_of_hasLoan_false hfl_l)
          (State.freshLoan_of_hasLoan_false hfl_r)
          (State.freshSym_of_hasSym_false hfs₀)
          (State.freshSym_of_hasSym_false hfs₁)
          (State.freshAbsId_of_hasAbsId_false hfa₀_l)
          (State.freshAbsId_of_hasAbsId_false hfa₀_r)
          (State.freshAbsId_of_hasAbsId_false hfa₁_l)
          (State.freshAbsId_of_hasAbsId_false hfa₁_r)
          (Nat.ne_of_lt (Nat.lt_succ_self _))
          hsz₀ hsz₁ rfl rfl hu₀ hu₁
      | loanMut ℓ₁ τ₁ =>
        simp only at hj
        split at hj <;> contradiction
      | _ =>
        simp [Val.isPlainVal] at hj
  | loanMut ℓ₀ τ₀ =>
    unfold joinValAuto? at hj
    split at hj
    · rename_i hsame; simp [Val.isPlainVal] at hsame
    · cases v₁ with
      | bot τ₁ =>
        simp only at hj
        split at hj <;> try contradiction
        rename_i hcond; simp [Val.hasOuterLoan] at hcond
      | loanMut ℓ₁ τ₁ =>
        simp only at hj
        split at hj <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨rfl, hnotShr⟩, hfl_l⟩, hfl_r⟩, hfa_l⟩, hfa_r⟩
        injection hj with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact .mutLoans h ℓ₀ ℓ₁ _ τ₀ _ []
          (State.freshLoan_of_hasLoan_false hfl_l)
          (State.freshLoan_of_hasLoan_false hfl_r)
          (State.freshAbsId_of_hasAbsId_false hfa_l)
          (State.freshAbsId_of_hasAbsId_false hfa_r)
          hnotShr
      | lit _ | left _ _ | right _ _ | pair _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
        simp only at hj
        split at hj <;> first | contradiction | (
          rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnoBorBot, hnoLoanBor⟩, hnotShr⟩, hfl_l⟩, hfl_r⟩, hfa₀_l⟩, hfa₀_r⟩, hfa₁_l⟩, hfa₁_r⟩, hsz⟩, hty⟩
          injection hj with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          simpa using JoinVal.mutLoanLeft h ℓ₀ _ τ₀ _ _ [] [] hnoBorBot (.empty hnoLoanBor)
            (State.freshLoan_of_hasLoan_false hfl_l)
            (State.freshLoan_of_hasLoan_false hfl_r)
            (State.freshAbsId_of_hasAbsId_false hfa₀_l)
            (State.freshAbsId_of_hasAbsId_false hfa₀_r)
            (State.freshAbsId_of_hasAbsId_false hfa₁_l)
            (State.freshAbsId_of_hasAbsId_false hfa₁_r)
            (Nat.ne_of_lt (Nat.lt_succ_self _))
            hsz hty hnotShr)
  | lit _ | left _ _ _ | right _ _ _ | pair _ _ _ _ | borrowMut _ _ _ | borrowRes _ | sym _ _ | ignored _ =>
    unfold joinValAuto? at hj
    split at hj
    · rename_i hsame
      simp only [Bool.and_eq_true, beq_iff_eq] at hsame
      rcases hsame with ⟨rfl, hplain⟩
      injection hj with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact .same Ω_l Ω_r h _ hplain
    · cases v₁ with
      | bot τ₁ =>
        simp only at hj
        split at hj <;> first | contradiction | (
          rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨hnotBor, hnoOuter⟩, hplain⟩, hsz⟩
          injection hj with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          simpa using JoinVal.botRight τ₁ hnotBor hnoOuter (.empty hplain) (by nofun) (by nofun) hsz)
      | loanMut ℓ₁ τ₁ =>
        simp only at hj
        split at hj <;> first | contradiction | (
          rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnoBorBot, hnoLoanBor⟩, hnotShr⟩, hfl_l⟩, hfl_r⟩, hfa₀_l⟩, hfa₀_r⟩, hfa₁_l⟩, hfa₁_r⟩, hsz⟩, hty⟩
          injection hj with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          simpa using JoinVal.mutLoanRight h ℓ₁ _ τ₁ _ _ [] [] hnoBorBot (.empty hnoLoanBor)
            (State.freshLoan_of_hasLoan_false hfl_l)
            (State.freshLoan_of_hasLoan_false hfl_r)
            (State.freshAbsId_of_hasAbsId_false hfa₀_l)
            (State.freshAbsId_of_hasAbsId_false hfa₀_r)
            (State.freshAbsId_of_hasAbsId_false hfa₁_l)
            (State.freshAbsId_of_hasAbsId_false hfa₁_r)
            (Nat.ne_of_lt (Nat.lt_succ_self _))
            hsz hty hnotShr)
      | _ =>
        simp only at hj
        split at hj <;> first | contradiction | (
          rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨⟨hp₀, hp₁⟩, hfs_l⟩, hfs_r⟩, hsz₀⟩, hsz₁⟩, hty₁⟩
          injection hj with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact .symbolic h _ _ hp₀ hp₁
            (State.freshSym_of_hasSym_false hfs_l)
            (State.freshSym_of_hasSym_false hfs_r)
            hsz₀ hsz₁ rfl hty₁)

/-- Push matching empty abstractions on the right for unilateral left abstractions. -/
def introAbsRightList? : List RegionAbs → State → Option State
  | [], Ω_r => some Ω_r
  | A :: rest, Ω_r =>
    if !Ω_r.hasAbsId A.absId then
      introAbsRightList? rest (Ω_r.pushAbs { absId := A.absId, regions := A.regions, vals := [] })
    else none

theorem joinState_of_introAbsRightList? {As : List RegionAbs} {Ω_l Ω_r Ω_r' : State} {Ω_j : MarkedState}
    (hintro : introAbsRightList? As Ω_r = some Ω_r')
    (hrest : JoinState Ω_l Ω_r' Ω_j) :
    JoinState Ω_l Ω_r Ω_j := by
  induction As generalizing Ω_r with
  | nil =>
    simp only [introAbsRightList?, Option.some.injEq] at hintro
    subst hintro; exact hrest
  | cons A rest ih =>
    simp only [introAbsRightList?] at hintro
    split at hintro <;> try contradiction
    rename_i hfresh
    simp only [Bool.not_eq_true'] at hfresh
    exact .introAbsRight A.absId A.regions (State.freshAbsId_of_hasAbsId_false hfresh) (ih hintro)

/-- Push matching empty abstractions on the left for unilateral right abstractions. -/
def introAbsLeftList? : List RegionAbs → State → Option State
  | [], Ω_l => some Ω_l
  | A :: rest, Ω_l =>
    if !Ω_l.hasAbsId A.absId then
      introAbsLeftList? rest (Ω_l.pushAbs { absId := A.absId, regions := A.regions, vals := [] })
    else none

theorem joinState_of_introAbsLeftList? {As : List RegionAbs} {Ω_l Ω_l' Ω_r : State} {Ω_j : MarkedState}
    (hintro : introAbsLeftList? As Ω_l = some Ω_l')
    (hrest : JoinState Ω_l' Ω_r Ω_j) :
    JoinState Ω_l Ω_r Ω_j := by
  induction As generalizing Ω_l with
  | nil =>
    simp only [introAbsLeftList?, Option.some.injEq] at hintro
    subst hintro; exact hrest
  | cons A rest ih =>
    simp only [introAbsLeftList?] at hintro
    split at hintro <;> try contradiction
    rename_i hfresh
    simp only [Bool.not_eq_true'] at hfresh
    exact .introAbsLeft A.absId A.regions (State.freshAbsId_of_hasAbsId_false hfresh) (ih hintro)

/-- Join environment bindings over `ids`, accumulating marked abstractions into `markedAbs`. -/
def joinEnvList? : List Ident → List MarkedRegionAbs → State → State → Option MarkedState
  | [], markedAbs, Ω_l, Ω_r =>
    let Ω_j : MarkedState := { env := Ω_l.env, abs := markedAbs }
    if (Ω_j.projMarked .left).stateBeq Ω_l && (Ω_j.projMarked .right).stateBeq Ω_r then
      some Ω_j
    else none
  | id :: rest, markedAbs, Ω_l, Ω_r =>
    match Ω_l id, Ω_r id with
    | some v₀, some v₁ =>
      match joinValAuto? Ω_l Ω_r (.id id) v₀ v₁ with
      | some (v₂, As) =>
        joinEnvList? rest (markedAbs ++ As)
          ((Ω_l.set id v₂).pushAbsList (As.map (MarkedRegionAbs.projMarked .left)))
          ((Ω_r.set id v₂).pushAbsList (As.map (MarkedRegionAbs.projMarked .right)))
      | none => none
    | _, _ => none

theorem joinState_of_joinEnvList? {ids : List Ident} {markedAbs : List MarkedRegionAbs}
    {Ω_l Ω_r : State} {Ω_j : MarkedState}
    (h : joinEnvList? ids markedAbs Ω_l Ω_r = some Ω_j) :
    JoinState Ω_l Ω_r Ω_j := by
  induction ids generalizing markedAbs Ω_l Ω_r with
  | nil =>
    simp only [joinEnvList?] at h
    split at h <;> try contradiction
    rename_i hbeq
    simp only [Bool.and_eq_true] at hbeq
    injection h with hEq; subst hEq
    exact .refl Ω_l Ω_r _ (State.eq_of_stateBeq hbeq.1) (State.eq_of_stateBeq hbeq.2)
  | cons id rest ih =>
    simp only [joinEnvList?] at h
    split at h <;> try contradiction
    rename_i v₀ v₁ hl hr
    split at h <;> try contradiction
    rename_i v₂ As hj
    exact .joinEnv id hl hr (joinVal_of_joinValAuto? hj) (ih h)

/-- Computable state join `JoinState Ω_l Ω_r Ω_j`. -/
def joinStateAuto? (Ω_l Ω_r : State) : Option MarkedState :=
  let As_l := Ω_l.abs
  let As_r := Ω_r.abs
  let initMarked := As_l.map MarkedRegionAbs.markLeft ++ As_r.map MarkedRegionAbs.markRight
  match introAbsLeftList? As_r Ω_l, introAbsRightList? As_l Ω_r with
  | some Ω_l', some Ω_r' =>
    let ids := (Iris.Std.FiniteMap.toList (M := StateF) Ω_l'.env).map Prod.fst
    joinEnvList? ids initMarked Ω_l' Ω_r'
  | _, _ => none

theorem joinState_of_joinStateAuto? {Ω_l Ω_r : State} {Ω_j : MarkedState}
    (h : joinStateAuto? Ω_l Ω_r = some Ω_j) :
    JoinState Ω_l Ω_r Ω_j := by
  simp only [joinStateAuto?] at h
  split at h <;> try contradiction
  rename_i Ω_l' Ω_r' hl hr
  exact joinState_of_introAbsLeftList? hl
    (joinState_of_introAbsRightList? hr (joinState_of_joinEnvList? h))

/-! ## Computable Collapse (`CollapseStep`, `runCollapseStep?`, `collapseStarAuto?`) -/

/-- Split a `List MarkedVal` at the first occurrence of `target`. -/
def splitAtMarkedVal (target : MarkedVal) : List MarkedVal → List MarkedVal × List MarkedVal
  | [] => ([], [])
  | mv :: mvs =>
    if mv == target then ([], mvs)
    else
      let (pre, suf) := splitAtMarkedVal target mvs
      (mv :: pre, suf)

/-- Explicit collapse step witness. -/
inductive CollapseStep where
  | clearEmptyAbs (absId : AbsId)
  | mergeUnion (absId₀ absId₁ : AbsId)
  | mergeMutCancel (absId₀ absId₁ : AbsId) (mark : Option JoinSide) (ℓ : Loan) (τ : Ty)
  | mergeShrCancel (absId₀ absId₁ : AbsId) (mark : Option JoinSide) (ℓ : Loan) (v : Val)
  | dupMutBorrow (absId : AbsId) (i j : Nat) (ℓ : Loan) (τ : Ty) (leftFirst : Bool)
  | dupMutLoan (absId : AbsId) (i j : Nat) (ℓ : Loan) (τ : Ty) (leftFirst : Bool)
  | dupSharedBorrow (absId : AbsId) (i j : Nat) (ℓ : Loan) (leftFirst : Bool)
  | dupSharedLoanSame (absId : AbsId) (i j : Nat) (ℓ : Loan) (v : Val) (leftFirst : Bool)
  | dupSharedLoanSym (absId : AbsId) (i j : Nat) (ℓ : Loan) (v₀ v₁ : Val) (σ : SymId) (τ : Ty) (leftFirst : Bool)
  | sameSharedBorrow (absId : AbsId) (side : JoinSide) (i j : Nat) (ℓ : Loan) (h_loan : Hole) (v_loan : Val)
  | unmarkedSharedLoan (absId : AbsId) (side : JoinSide) (i : Nat) (ℓ : Loan)
      (h_loan_l h_loan_r : Hole) (v_l v_r : Val)
  | elimSharedLoan (absId : AbsId) (side : JoinSide) (i : Nat) (ℓ : Loan) (v : Val)
  deriving DecidableEq, Repr

/-- Slice `mvs` around indices `i < j`. -/
def slicePairMarkedVals (mvs : List MarkedVal) (i j : Nat) :
    List MarkedVal × List MarkedVal × List MarkedVal :=
  (mvs.take i, (mvs.drop (i + 1)).take (j - i - 1), mvs.drop (j + 1))

/-- Order two opposite-marked values according to `leftFirst`. -/
def mkMarkedPair (leftFirst : Bool) (u₀ u₁ : Val) : MarkedVal × MarkedVal :=
  if leftFirst then (MarkedVal.left u₀, MarkedVal.right u₁)
  else (MarkedVal.right u₁, MarkedVal.left u₀)

/-- Verify and execute a single `CollapseStep`. -/
def runCollapseStep? (Ω : MarkedState) : CollapseStep → Option MarkedState
  | .clearEmptyAbs absId =>
    match Ω.findAbs? absId with
    | some A =>
      if A.absId == absId && A.vals == [] && decide (Ω.UniqueAbsAt absId) then
        some (Ω.removeAbs absId)
      else none
    | none => none
  | .mergeUnion absId₀ absId₁ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      let A : MarkedRegionAbs :=
        { absId := absId₀, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ A₁.vals }
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         decide (Ω_rem.FreshAbsId absId₀) then
        some (Ω_rem.pushAbs A)
      else none
    | _, _ => none
  | .mergeMutCancel absId₀ absId₁ mark ℓ τ =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let mv₀ : MarkedVal := { mark := mark, val := .loanMut ℓ τ }
      let mv₁ : MarkedVal := { mark := mark, val := .borrowMut ℓ (.ignored τ) }
      let (pre₀, suf₀) := splitAtMarkedVal mv₀ A₀.vals
      let (pre₁, suf₁) := splitAtMarkedVal mv₁ A₁.vals
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      let A : MarkedRegionAbs :=
        { absId := absId₀, regions := A₀.regions ++ A₁.regions, vals := (pre₀ ++ suf₀) ++ (pre₁ ++ suf₁) }
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         A₀.vals == pre₀ ++ [mv₀] ++ suf₀ &&
         A₁.vals == pre₁ ++ [mv₁] ++ suf₁ &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         decide (Ω_rem.FreshAbsId absId₀) &&
         !(((Ω.projMarked .left).removeAbs absId₀).removeAbs absId₁).hasLoan ℓ &&
         !(((Ω.projMarked .right).removeAbs absId₀).removeAbs absId₁).hasLoan ℓ &&
         !(A.projMarked .left).containsLoan ℓ &&
         !(A.projMarked .right).containsLoan ℓ then
        some (Ω_rem.pushAbs A)
      else none
    | _, _ => none
  | .mergeShrCancel absId₀ absId₁ mark ℓ v =>
    match Ω.findAbs? absId₀, Ω.findAbs? absId₁ with
    | some A₀, some A₁ =>
      let mv₀ : MarkedVal := { mark := mark, val := .loanShr ℓ v }
      let mv₁ : MarkedVal := { mark := mark, val := .borrowShr ℓ }
      let (pre₁, suf₁) := splitAtMarkedVal mv₁ A₁.vals
      let Ω_rem := (Ω.removeAbs absId₀).removeAbs absId₁
      let A : MarkedRegionAbs :=
        { absId := absId₀, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ (pre₁ ++ suf₁) }
      if A₀.absId == absId₀ && A₁.absId == absId₁ && decide (absId₀ ≠ absId₁) &&
         decide (mv₀ ∈ A₀.vals) &&
         A₁.vals == pre₁ ++ [mv₁] ++ suf₁ &&
         decide (Ω.UniqueAbsAt absId₀) && decide (Ω.UniqueAbsAt absId₁) &&
         decide (Ω_rem.FreshAbsId absId₀) &&
         !(((Ω.projMarked .left).removeAbs absId₀).removeAbs absId₁).hasLoanShr ℓ &&
         !(((Ω.projMarked .right).removeAbs absId₀).removeAbs absId₁).hasLoanShr ℓ then
        some (Ω_rem.pushAbs A)
      else none
    | _, _ => none
  | .dupMutBorrow absId i j ℓ τ leftFirst =>
    match Ω.findAbs? absId with
    | some A =>
      let (pre, mid, suf) := slicePairMarkedVals A.vals i j
      let pair := mkMarkedPair leftFirst (.borrowMut ℓ (.ignored τ)) (.borrowMut ℓ (.ignored τ))
      if A.absId == absId && A.vals == pre ++ [pair.1] ++ mid ++ [pair.2] ++ suf &&
         decide (Ω.UniqueAbsAt absId) then
        some (Ω.updateAbsVals absId (pre ++ [MarkedVal.unmarked (.borrowMut ℓ (.ignored τ))] ++ mid ++ suf))
      else none
    | none => none
  | .dupMutLoan absId i j ℓ τ leftFirst =>
    match Ω.findAbs? absId with
    | some A =>
      let (pre, mid, suf) := slicePairMarkedVals A.vals i j
      let pair := mkMarkedPair leftFirst (.loanMut ℓ τ) (.loanMut ℓ τ)
      if A.absId == absId && A.vals == pre ++ [pair.1] ++ mid ++ [pair.2] ++ suf &&
         decide (Ω.UniqueAbsAt absId) then
        some (Ω.updateAbsVals absId (pre ++ [MarkedVal.unmarked (.loanMut ℓ τ)] ++ mid ++ suf))
      else none
    | none => none
  | .dupSharedBorrow absId i j ℓ leftFirst =>
    match Ω.findAbs? absId with
    | some A =>
      let (pre, mid, suf) := slicePairMarkedVals A.vals i j
      let pair := mkMarkedPair leftFirst (.borrowShr ℓ) (.borrowShr ℓ)
      if A.absId == absId && A.vals == pre ++ [pair.1] ++ mid ++ [pair.2] ++ suf &&
         decide (Ω.UniqueAbsAt absId) then
        some (Ω.updateAbsVals absId (pre ++ [MarkedVal.unmarked (.borrowShr ℓ)] ++ mid ++ suf))
      else none
    | none => none
  | .dupSharedLoanSame absId i j ℓ v leftFirst =>
    match Ω.findAbs? absId with
    | some A =>
      let (pre, mid, suf) := slicePairMarkedVals A.vals i j
      let pair := mkMarkedPair leftFirst (.loanShr ℓ v) (.loanShr ℓ v)
      if A.absId == absId && A.vals == pre ++ [pair.1] ++ mid ++ [pair.2] ++ suf &&
         decide (Ω.UniqueAbsAt absId) then
        some (Ω.updateAbsVals absId (pre ++ [MarkedVal.unmarked (.loanShr ℓ v)] ++ mid ++ suf))
      else none
    | none => none
  | .dupSharedLoanSym absId i j ℓ v₀ v₁ σ τ leftFirst =>
    match Ω.findAbs? absId with
    | some A =>
      let (pre, mid, suf) := slicePairMarkedVals A.vals i j
      let pair := mkMarkedPair leftFirst (.loanShr ℓ v₀) (.loanShr ℓ v₁)
      if A.absId == absId && A.vals == pre ++ [pair.1] ++ mid ++ [pair.2] ++ suf &&
         v₀.isPlainVal && v₁.isPlainVal &&
         !(Ω.projMarked .left).hasSym σ && !(Ω.projMarked .right).hasSym σ &&
         decide (v₀.sizeof = τ.sizeof) && decide (v₁.sizeof = τ.sizeof) &&
         decide (v₀.ty = τ) && decide (v₁.ty = τ) &&
         decide (Ω.UniqueAbsAt absId) then
        some (Ω.updateAbsVals absId (pre ++ [MarkedVal.unmarked (.loanShr ℓ (.sym σ τ))] ++ mid ++ suf))
      else none
    | none => none
  | .sameSharedBorrow absId side i j ℓ h_loan v_loan =>
    match Ω.findAbs? absId with
    | some A =>
      let (pre, mid, suf) := slicePairMarkedVals A.vals i j
      let mv : MarkedVal := { mark := some side, val := .borrowShr ℓ }
      if A.absId == absId && A.vals == pre ++ [mv] ++ mid ++ [mv] ++ suf &&
         (Ω.projMarked side).lookup h_loan == some (.loanShr ℓ v_loan) &&
         decide (Ω.UniqueAbsAt absId) then
        some (Ω.updateAbsVals absId (pre ++ [mv] ++ mid ++ suf))
      else none
    | none => none
  | .unmarkedSharedLoan absId side i ℓ h_loan_l h_loan_r v_l v_r =>
    match Ω.findAbs? absId with
    | some A =>
      let pre := A.vals.take i
      let suf := A.vals.drop (i + 1)
      let mv : MarkedVal := { mark := some side, val := .borrowShr ℓ }
      if A.absId == absId && A.vals == pre ++ [mv] ++ suf &&
         (Ω.projMarked .left).lookup h_loan_l == some (.loanShr ℓ v_l) &&
         (Ω.projMarked .right).lookup h_loan_r == some (.loanShr ℓ v_r) &&
         decide ((Ω.abs.map MarkedRegionAbs.absId).Nodup) then
        some (Ω.updateAbsVals absId (pre ++ [MarkedVal.unmarked (.borrowShr ℓ)] ++ suf))
      else none
    | none => none
  | .elimSharedLoan absId side i ℓ v =>
    match Ω.findAbs? absId with
    | some A =>
      let pre := A.vals.take i
      let suf := A.vals.drop (i + 1)
      let mv : MarkedVal := { mark := some side, val := .loanShr ℓ v }
      if A.absId == absId && A.vals == pre ++ [mv] ++ suf &&
         v.hasNoLoansOrBorrows &&
         !(Ω.projMarked side).hasBorrowShrRes ℓ &&
         !((Ω.updateAbsVals absId (pre ++ suf)).projMarked side).hasLoan ℓ &&
         decide (Ω.UniqueAbsAt absId) then
        some (Ω.updateAbsVals absId (pre ++ suf))
      else none
    | none => none

private theorem marks_of_leftFirst (leftFirst : Bool) (u₀ u₁ : Val) :
    ((mkMarkedPair leftFirst u₀ u₁).1 = MarkedVal.left u₀ ∧
     (mkMarkedPair leftFirst u₀ u₁).2 = MarkedVal.right u₁) ∨
    ((mkMarkedPair leftFirst u₀ u₁).1 = MarkedVal.right u₁ ∧
     (mkMarkedPair leftFirst u₀ u₁).2 = MarkedVal.left u₀) := by
  cases leftFirst
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

theorem collapse_of_runCollapseStep? {Ω Ω' : MarkedState} {step : CollapseStep}
    (h : runCollapseStep? Ω step = some Ω') :
    Collapse Ω Ω' := by
  cases step with
  | clearEmptyAbs absId =>
    simp only [runCollapseStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hId, hempty⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .clearEmptyAbs hA hempty huniq
  | mergeUnion absId₀ absId₁ =>
    simp only [runCollapseStep?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hId₀, hId₁⟩, hne⟩, huniq₀⟩, huniq₁⟩, hfresh⟩
    subst hId₀ hId₁
    injection h with hEq; subst hEq
    refine .mergeAbs hA₀ hA₁ hne (.union A₀ A₁ A₀.absId) huniq₀ huniq₁ hfresh ?_ ?_
    · intro m ℓ h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      have hw' : w ∈ (({ absId := A₀.absId, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ A₁.vals } : MarkedRegionAbs).projMarked m).vals := by
        simp [MarkedRegionAbs.projMarked, List.filterMap_append]
        exact Or.inr (by simpa [MarkedRegionAbs.projMarked] using hw)
      exact False.elim (List.any_eq_false.mp h₂ w hw' hw_con)
    · intro m ℓ h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      have hw' : w ∈ (({ absId := A₀.absId, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ A₁.vals } : MarkedRegionAbs).projMarked m).vals := by
        simp [MarkedRegionAbs.projMarked, List.filterMap_append]
        exact Or.inl (by simpa [MarkedRegionAbs.projMarked] using hw)
      exact False.elim (List.any_eq_false.mp h₂ w hw' hw_con)
  | mergeMutCancel absId₀ absId₁ mark ℓ τ =>
    simp only [runCollapseStep?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hId₀, hId₁⟩, hne⟩, hvals₀⟩, hvals₁⟩, huniq₀⟩, huniq₁⟩, hfresh⟩, hfl_l⟩, hfl_r⟩, hcon_l⟩, hcon_r⟩
    subst hId₀ hId₁
    injection h with hEq; subst hEq
    let pre₀ := (splitAtMarkedVal { mark := mark, val := .loanMut ℓ τ } A₀.vals).1
    let suf₀ := (splitAtMarkedVal { mark := mark, val := .loanMut ℓ τ } A₀.vals).2
    let pre₁ := (splitAtMarkedVal { mark := mark, val := .borrowMut ℓ (.ignored τ) } A₁.vals).1
    let suf₁ := (splitAtMarkedVal { mark := mark, val := .borrowMut ℓ (.ignored τ) } A₁.vals).2
    let A_new : MarkedRegionAbs :=
      { absId := A₀.absId, regions := A₀.regions ++ A₁.regions, vals := (pre₀ ++ suf₀) ++ (pre₁ ++ suf₁) }
    have hmerge : MergeMarkedAbs A₀ A₁ A_new :=
      .mutCancel mark hvals₀ hvals₁ (.union _ _ A₀.absId)
    refine .mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfresh ?_ ?_
    · intro m ℓ' h₁ h₂
      simp only [MarkedRegionAbs.projMarked, RegionAbs.containsBorrowShrRes] at h₁
      rw [hvals₁] at h₁
      simp only [List.filterMap_append, List.any_append, Bool.or_eq_true] at h₁
      have hmid_false : ([({ mark := mark, val := .borrowMut ℓ (.ignored τ) } : MarkedVal)].filterMap (MarkedVal.projMarked m)).any
          (fun w => w.containsBorrowShrRes ℓ') = Bool.false := by
        cases mark with
        | none => simp [MarkedVal.projMarked, Val.containsBorrowShrRes]
        | some s => by_cases hs : s == m <;> simp [MarkedVal.projMarked, hs, Val.containsBorrowShrRes]
      rw [hmid_false] at h₁
      have htrue : (A_new.projMarked m).containsBorrowShrRes ℓ' = Bool.true := by
        simp only [A_new, MarkedRegionAbs.projMarked, RegionAbs.containsBorrowShrRes,
          List.filterMap_append, List.any_append, Bool.or_eq_true]
        rcases h₁ with (hpre | hfalse) | hsuf
        · exact Or.inr (Or.inl hpre)
        · contradiction
        · exact Or.inr (Or.inr hsuf)
      rw [htrue] at h₂; contradiction
    · intro m ℓ' h₁ h₂
      simp only [MarkedRegionAbs.projMarked, RegionAbs.containsLoanMut] at h₁
      rw [hvals₀] at h₁
      simp only [List.filterMap_append, List.any_append, Bool.or_eq_true] at h₁
      rcases h₁ with (hpre | hmid) | hsuf
      · have htrue : (A_new.projMarked m).containsLoanMut ℓ' = Bool.true := by
          simp only [A_new, MarkedRegionAbs.projMarked, RegionAbs.containsLoanMut,
            List.filterMap_append, List.any_append, Bool.or_eq_true]
          exact Or.inl (Or.inl hpre)
        rw [htrue] at h₂; contradiction
      · cases hm : MarkedVal.projMarked m { mark := mark, val := .loanMut ℓ τ } with
        | none => simp [hm] at hmid
        | some u =>
          have hu : u = .loanMut ℓ τ := by
            cases mark with
            | none => simp [MarkedVal.projMarked] at hm; exact hm.symm
            | some s =>
              simp only [MarkedVal.projMarked] at hm
              split at hm <;> simp at hm; exact hm.symm
          subst hu
          simp only [List.filterMap_cons, hm, List.filterMap_nil, List.any_cons, List.any_nil,
            Bool.or_false, Val.containsLoanMut, beq_iff_eq] at hmid
          subst hmid
          cases m with
          | left => exact ⟨State.freshLoan_of_hasLoan_false hfl_l, hcon_l⟩
          | right => exact ⟨State.freshLoan_of_hasLoan_false hfl_r, hcon_r⟩
      · have htrue : (A_new.projMarked m).containsLoanMut ℓ' = Bool.true := by
          simp only [A_new, MarkedRegionAbs.projMarked, RegionAbs.containsLoanMut,
            List.filterMap_append, List.any_append, Bool.or_eq_true]
          exact Or.inl (Or.inr hsuf)
        rw [htrue] at h₂; contradiction
  | mergeShrCancel absId₀ absId₁ mark ℓ v =>
    simp only [runCollapseStep?] at h
    split at h <;> try contradiction
    rename_i A₀ A₁ hA₀ hA₁
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hId₀, hId₁⟩, hne⟩, hmem₀⟩, hvals₁⟩, huniq₀⟩, huniq₁⟩, hfresh⟩, hls_l⟩, hls_r⟩
    subst hId₀ hId₁
    injection h with hEq; subst hEq
    let pre₁ := (splitAtMarkedVal { mark := mark, val := .borrowShr ℓ } A₁.vals).1
    let suf₁ := (splitAtMarkedVal { mark := mark, val := .borrowShr ℓ } A₁.vals).2
    let A_new : MarkedRegionAbs :=
      { absId := A₀.absId, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ (pre₁ ++ suf₁) }
    have hmerge : MergeMarkedAbs A₀ A₁ A_new :=
      .sharedCancel mark hmem₀ hvals₁ (.union _ _ A₀.absId)
    refine .mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfresh ?_ ?_
    · intro m ℓ' h₁ h₂
      simp only [MarkedRegionAbs.projMarked, RegionAbs.containsBorrowShrRes] at h₁
      rw [hvals₁] at h₁
      simp only [List.filterMap_append, List.any_append, Bool.or_eq_true] at h₁
      rcases h₁ with (hpre | hmid) | hsuf
      · have htrue : (A_new.projMarked m).containsBorrowShrRes ℓ' = Bool.true := by
          simp only [A_new, MarkedRegionAbs.projMarked, RegionAbs.containsBorrowShrRes,
            List.filterMap_append, List.any_append, Bool.or_eq_true]
          exact Or.inr (Or.inl hpre)
        rw [htrue] at h₂; contradiction
      · cases hm : MarkedVal.projMarked m { mark := mark, val := .borrowShr ℓ } with
        | none => simp [hm] at hmid
        | some u =>
          have hu : u = .borrowShr ℓ := by
            cases mark with
            | none => simp [MarkedVal.projMarked] at hm; exact hm.symm
            | some s =>
              simp only [MarkedVal.projMarked] at hm
              split at hm <;> simp at hm; exact hm.symm
          subst hu
          simp only [List.filterMap_cons, hm, List.filterMap_nil, List.any_cons, List.any_nil,
            Bool.or_false, Val.containsBorrowShrRes, beq_iff_eq] at hmid
          subst hmid
          cases m with
          | left => exact State.not_containsLoanShr_of_hasLoanShr_false hls_l
          | right => exact State.not_containsLoanShr_of_hasLoanShr_false hls_r
      · have htrue : (A_new.projMarked m).containsBorrowShrRes ℓ' = Bool.true := by
          simp only [A_new, MarkedRegionAbs.projMarked, RegionAbs.containsBorrowShrRes,
            List.filterMap_append, List.any_append, Bool.or_eq_true]
          exact Or.inr (Or.inr hsuf)
        rw [htrue] at h₂; contradiction
    · intro m ℓ' h₁ h₂
      obtain ⟨w, hw, hw_con⟩ := List.any_eq_true.mp h₁
      have hw' : w ∈ (A_new.projMarked m).vals := by
        simp [A_new, MarkedRegionAbs.projMarked, List.filterMap_append]
        exact Or.inl (by simpa [MarkedRegionAbs.projMarked] using hw)
      exact False.elim (List.any_eq_false.mp h₂ w hw' hw_con)
  | dupMutBorrow absId i j ℓ τ leftFirst =>
    simp only [runCollapseStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hId, hvals⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .dupMutBorrow hA (marks_of_leftFirst leftFirst _ _) hvals huniq
  | dupMutLoan absId i j ℓ τ leftFirst =>
    simp only [runCollapseStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hId, hvals⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .dupMutLoan hA (marks_of_leftFirst leftFirst _ _) hvals huniq
  | dupSharedBorrow absId i j ℓ leftFirst =>
    simp only [runCollapseStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hId, hvals⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .dupSharedBorrow hA (marks_of_leftFirst leftFirst _ _) hvals huniq
  | dupSharedLoanSame absId i j ℓ v leftFirst =>
    simp only [runCollapseStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hId, hvals⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .dupSharedLoanSame hA (marks_of_leftFirst leftFirst _ _) hvals huniq
  | dupSharedLoanSym absId i j ℓ v₀ v₁ σ τ leftFirst =>
    simp only [runCollapseStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hId, hvals⟩, hp₀⟩, hp₁⟩, hfs_l⟩, hfs_r⟩, hsz₀⟩, hsz₁⟩, hty₀⟩, hty₁⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .dupSharedLoanSym σ τ hA (marks_of_leftFirst leftFirst _ _) hvals hp₀ hp₁
      (State.freshSym_of_hasSym_false hfs_l)
      (State.freshSym_of_hasSym_false hfs_r)
      hsz₀ hsz₁ hty₀ hty₁ huniq
  | sameSharedBorrow absId side i j ℓ h_loan v_loan =>
    simp only [runCollapseStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hId, hvals⟩, hloan⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .sameSharedBorrow side hA hvals hloan huniq
  | unmarkedSharedLoan absId side i ℓ h_loan_l h_loan_r v_l v_r =>
    simp only [runCollapseStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hId, hvals⟩, hloan_l⟩, hloan_r⟩, hnodup⟩
    subst hId
    injection h with hEq; subst hEq
    exact .unmarkedSharedLoan side hA hvals hloan_l hloan_r hnodup
  | elimSharedLoan absId side i ℓ v =>
    simp only [runCollapseStep?] at h
    split at h <;> try contradiction
    rename_i A hA
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hId, hvals⟩, hv⟩, hnoBor⟩, hfresh⟩, huniq⟩
    subst hId
    injection h with hEq; subst hEq
    exact .elimSharedLoan side hA hvals hv
      (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hnoBor)
      (State.freshLoan_of_hasLoan_false hfresh)
      huniq

/-- Heuristic picker for the next `CollapseStep` on `Ω`. -/
def pickCollapseStep? (Ω : MarkedState) : Option CollapseStep :=
  -- 1. Clear empty abstractions
  match Ω.abs.findSome? (fun A => if A.vals.isEmpty then some (.clearEmptyAbs A.absId) else none) with
  | some s => some s
  | none =>
  -- 2. Cross-abstraction cancelling merges (`mutCancel` / `sharedCancel`)
  let cancelStep? := Ω.abs.findSome? fun A₀ =>
    Ω.abs.findSome? fun A₁ =>
      if A₀.absId == A₁.absId then none
      else
        A₀.vals.findSome? fun mv₀ =>
          match mv₀.val with
          | .loanMut ℓ τ =>
            let s := CollapseStep.mergeMutCancel A₀.absId A₁.absId mv₀.mark ℓ τ
            if (runCollapseStep? Ω s).isSome then some s else none
          | .loanShr ℓ v =>
            let s := CollapseStep.mergeShrCancel A₀.absId A₁.absId mv₀.mark ℓ v
            if (runCollapseStep? Ω s).isSome then some s else none
          | _ => none
  match cancelStep? with
  | some s => some s
  | none =>
  -- 3. Union-merge marked abstractions once all cross-abstraction cancellations are done
  let unionStep? :=
    if Ω.hasNoMarks then none
    else match Ω.abs with
      | A₀ :: A₁ :: _ =>
        let s := CollapseStep.mergeUnion A₀.absId A₁.absId
        if (runCollapseStep? Ω s).isSome then some s else none
      | _ => none
  match unionStep? with
  | some s => some s
  | none =>
  -- 4. Opposite-mark deduplication inside an abstraction
  let σ_next := max (Ω.projMarked .left).nextSym (Ω.projMarked .right).nextSym
  let dupOppStep? := Ω.abs.findSome? fun A =>
    let indexed := (List.range A.vals.length).zip A.vals
    indexed.findSome? fun (i, mv₀) =>
      indexed.findSome? fun (j, mv₁) =>
        if !(i < j) then none
        else
          let check (s : CollapseStep) : Option CollapseStep :=
            if (runCollapseStep? Ω s).isSome then some s else none
          match mv₀.mark, mv₁.mark, mv₀.val, mv₁.val with
          | some .left, some .right, .borrowMut ℓ (.ignored τ), .borrowMut ℓ' (.ignored _) =>
            if ℓ == ℓ' then check (.dupMutBorrow A.absId i j ℓ τ Bool.true) else none
          | some .right, some .left, .borrowMut ℓ (.ignored τ), .borrowMut ℓ' (.ignored _) =>
            if ℓ == ℓ' then check (.dupMutBorrow A.absId i j ℓ τ Bool.false) else none
          | some .left, some .right, .loanMut ℓ τ, .loanMut ℓ' _ =>
            if ℓ == ℓ' then check (.dupMutLoan A.absId i j ℓ τ Bool.true) else none
          | some .right, some .left, .loanMut ℓ τ, .loanMut ℓ' _ =>
            if ℓ == ℓ' then check (.dupMutLoan A.absId i j ℓ τ Bool.false) else none
          | some .left, some .right, .borrowShr ℓ, .borrowShr ℓ' =>
            if ℓ == ℓ' then check (.dupSharedBorrow A.absId i j ℓ Bool.true) else none
          | some .right, some .left, .borrowShr ℓ, .borrowShr ℓ' =>
            if ℓ == ℓ' then check (.dupSharedBorrow A.absId i j ℓ Bool.false) else none
          | some .left, some .right, .loanShr ℓ v₀, .loanShr ℓ' v₁ =>
            if ℓ == ℓ' then
              if v₀ == v₁ then check (.dupSharedLoanSame A.absId i j ℓ v₀ Bool.true)
              else check (.dupSharedLoanSym A.absId i j ℓ v₀ v₁ σ_next v₀.ty Bool.true)
            else none
          | some .right, some .left, .loanShr ℓ v₁, .loanShr ℓ' v₀ =>
            if ℓ == ℓ' then
              if v₀ == v₁ then check (.dupSharedLoanSame A.absId i j ℓ v₀ Bool.false)
              else check (.dupSharedLoanSym A.absId i j ℓ v₀ v₁ σ_next v₀.ty Bool.false)
            else none
          | _, _, _, _ => none
  match dupOppStep? with
  | some s => some s
  | none =>
  -- 5. Same-side shared-borrow deduplication (`Collapse.sameSharedBorrow`, Fix 1)
  let sameShrStep? := Ω.abs.findSome? fun A =>
    let indexed := (List.range A.vals.length).zip A.vals
    indexed.findSome? fun (i, mv₀) =>
      indexed.findSome? fun (j, mv₁) =>
        if !(i < j) then none
        else match mv₀.mark, mv₁.mark, mv₀.val, mv₁.val with
        | some side, some side', .borrowShr ℓ, .borrowShr ℓ' =>
          if side == side' && ℓ == ℓ' then
            match (Ω.projMarked side).findSharedLoanHole? ℓ with
            | some h_loan =>
              match (Ω.projMarked side).lookup h_loan with
              | some (.loanShr _ v_loan) =>
                let s := CollapseStep.sameSharedBorrow A.absId side i j ℓ h_loan v_loan
                if (runCollapseStep? Ω s).isSome then some s else none
              | _ => none
            | none => none
          else none
        | _, _, _, _ => none
  match sameShrStep? with
  | some s => some s
  | none =>
  -- 6. Unmarking shared borrow against outer live shared loan (`Collapse.unmarkedSharedLoan`, Fix 2)
  let unmarkShrStep? := Ω.abs.findSome? fun A =>
    let indexed := (List.range A.vals.length).zip A.vals
    indexed.findSome? fun (i, mv) =>
      match mv.mark, mv.val with
      | some side, .borrowShr ℓ =>
        match (Ω.projMarked .left).findSharedLoanHole? ℓ, (Ω.projMarked .right).findSharedLoanHole? ℓ with
        | some h_l, some h_r =>
          match (Ω.projMarked .left).lookup h_l, (Ω.projMarked .right).lookup h_r with
          | some (.loanShr _ v_l), some (.loanShr _ v_r) =>
            let s := CollapseStep.unmarkedSharedLoan A.absId side i ℓ h_l h_r v_l v_r
            if (runCollapseStep? Ω s).isSome then some s else none
          | _, _ => none
        | _, _ => none
      | _, _ => none
  match unmarkShrStep? with
  | some s => some s
  | none =>
  -- 7. Eliminating dead marked shared loan (`Collapse.elimSharedLoan`, Fix 3)
  Ω.abs.findSome? fun A =>
    let indexed := (List.range A.vals.length).zip A.vals
    indexed.findSome? fun (i, mv) =>
      match mv.mark, mv.val with
      | some side, .loanShr ℓ v =>
        let s := CollapseStep.elimSharedLoan A.absId side i ℓ v
        if (runCollapseStep? Ω s).isSome then some s else none
      | _, _ => none

/-- Multi-step computable collapse `CollapseStar Ω Ω'`. -/
def collapseStarAuto? : Nat → MarkedState → Option MarkedState
  | 0, Ω => some Ω
  | fuel + 1, Ω =>
    if Ω.hasNoMarks then some Ω
    else match pickCollapseStep? Ω with
      | some step =>
        match runCollapseStep? Ω step with
        | some Ω₁ => collapseStarAuto? fuel Ω₁
        | none => some Ω
      | none => some Ω

theorem collapseStar_of_collapseStarAuto? {fuel : Nat} {Ω Ω' : MarkedState}
    (h : collapseStarAuto? fuel Ω = some Ω') :
    CollapseStar Ω Ω' := by
  induction fuel generalizing Ω with
  | zero =>
    simp only [collapseStarAuto?, Option.some.injEq] at h
    subst h; exact .refl Ω
  | succ fuel ih =>
    simp only [collapseStarAuto?] at h
    split at h
    · injection h with hEq; subst hEq; exact .refl Ω
    · split at h
      · split at h
        · rename_i step _ Ω₁ hrun
          exact .step (collapse_of_runCollapseStep? hrun) (ih h)
        · injection h with hEq; subst hEq; exact .refl Ω
      · injection h with hEq; subst hEq; exact .refl Ω

/-- Join and collapse two states `Ω₀` and `Ω₁` (erasing anonymous variables first) into a single
    unmarked state `Ω_joined` satisfying `StateRel Ω₀ Ω_joined ∧ StateRel Ω₁ Ω_joined` via Theorem 5.1 (`join_collapse_le`). -/
def joinAndCollapse? (Ω₀ Ω₁ : State) (collapseFuel : Nat := 60) : Option State :=
  match runStateRelStep? Ω₀ .eraseAllAnons, runStateRelStep? Ω₁ .eraseAllAnons with
  | some Ω₀', some Ω₁' =>
    match joinStateAuto? Ω₀' Ω₁' with
    | some Ω_j =>
      match collapseStarAuto? collapseFuel Ω_j with
      | some Ω_c =>
        if Ω_c.hasNoMarks then some Ω_c.toState else none
      | none => none
    | none => none
  | _, _ => none

theorem stateRel_of_joinAndCollapse? {Ω₀ Ω₁ Ω_joined : State} {collapseFuel : Nat}
    (h : joinAndCollapse? Ω₀ Ω₁ collapseFuel = some Ω_joined) :
    StateRel Ω₀ Ω_joined ∧ StateRel Ω₁ Ω_joined := by
  simp only [joinAndCollapse?] at h
  split at h <;> try contradiction
  rename_i Ω₀' Ω₁' herase₀ herase₁
  split at h <;> try contradiction
  rename_i Ω_j hjoin
  split at h <;> try contradiction
  rename_i Ω_c hcol
  split at h <;> try contradiction
  rename_i hnoMarks
  injection h with hEq; subst hEq
  have ⟨hrel₀, hrel₁⟩ := join_collapse_le
    (joinState_of_joinStateAuto? hjoin)
    (collapseStar_of_collapseStarAuto? hcol)
    hnoMarks
  exact ⟨StateRel.trans (stateRel_of_runStateRelStep? herase₀) hrel₀,
         StateRel.trans (stateRel_of_runStateRelStep? herase₁) hrel₁⟩

end LeanDev.LLBCSharp
