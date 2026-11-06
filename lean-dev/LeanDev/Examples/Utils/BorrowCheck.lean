import LeanDev.Examples.Utils.EvalStmt

namespace LeanDev.LLBCSharp

/-! ## Universal `InitSym`, `FinalSym`, and `BorrowChecks` Verifier -/

/-- Parameter types of a function declaration `fd`. -/
def FunDecl.paramTys (fd : FunDecl) : List Ty :=
  fd.params.map Prod.snd

/-- Number of external borrow loans allocated by `InitExternList` for `fd.params`. -/
def FunDecl.extLoanCount (fd : FunDecl) : Nat :=
  projLoanCountList fd.paramTys

/-- External borrow abstraction map `A_ext` for `fd.params` using loans `[0, fd.extLoanCount)`. -/
def FunDecl.extAbs (fd : FunDecl) : RegionVar → List Val :=
  initExternListAbs 0 fd.paramTys

/-- Input parameter loan abstraction map `A_out_params` for `fd.params` using
    symbolic IDs `[0, ...)` and loans `[fd.extLoanCount, 2 * fd.extLoanCount)`. -/
def FunDecl.outParamAbs (fd : FunDecl) : RegionVar → List Val :=
  projOutputListAbs 0 fd.extLoanCount fd.paramTys

/-- Initial signature region abstractions `A_in` for `fd`. -/
def FunDecl.initAbs (fd : FunDecl) : List RegionAbs :=
  (fd.regions.zip fd.regions).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := fd.extAbs ρ ++ fd.outParamAbs ρ })

/-- Construct the canonical initial symbolic parameter values and state `(paramVals, Ω₀)` for any `fd`. -/
def FunDecl.initStateAuto? (fd : FunDecl) : Option (List Val × State) :=
  if decide fd.regions.Nodup &&
     decide ((fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup) &&
     initExternListCheck State.empty 0 fd.paramTys then
    match projOutputListVal? State.empty 0 fd.extLoanCount fd.paramTys with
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
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hnodupReg, hnodupVars⟩, hext_chk⟩
  split at h <;> try contradiction
  rename_i paramVals' hproj_val
  injection h with hEq
  injection hEq with hvs hΩ₀
  subst hvs; subst hΩ₀
  have hext_spec := initExternListCheck_spec hext_chk
  have hproj_spec := projOutputListVal?_spec hproj_val
  refine .mk rfl hnodupReg hext_spec.1 hproj_spec.1 ?_ rfl hnodupVars hnodupReg
  intro ℓ hℓ_ext
  have hℓ_lt : (ℓ : Nat) < fd.extLoanCount := by
    have hb := (hext_spec.2 ℓ hℓ_ext).2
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

/-- Universal branch checker for any function declaration `fd`:
    verifies that each execution outcome is either `.panic` or `.ret` in a state `Ω'`
    that refines `fd.finalSymState` via `solveStateRelSteps`. -/
def checkBranch (fd : FunDecl) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ₀ := max Ω₀.nextSym Ω'.nextSym
    let ℓ₀ := max Ω₀.nextLoan Ω'.nextLoan
    match projOutputVal? Ω₀ σ₀ ℓ₀ fd.retTy, projOutputVal? Ω' σ₀ ℓ₀ fd.retTy with
    | some v_out, some v_out' =>
      v_out == v_out' &&
      let A_out_ret := projOutputAbs σ₀ ℓ₀ fd.retTy
      let A_sig : List RegionAbs :=
        (fd.regions.zip fd.regions).map (fun (id, ρ) =>
          { absId := id, regions := [ρ], vals := A_out_ret ρ ++ fd.extAbs ρ })
      let Ω₁ := fd.finalSymState v_out A_sig
      let steps := solveStateRelSteps Ω' Ω₁
      checkStateRelToTarget Ω' steps Ω₁
    | _, _ => Bool.false
  | _ => Bool.false

theorem branch_ok_of_checkBranch {fd : FunDecl} {Ω₀ : State} {res : Outcome × State}
    (h : checkBranch fd Ω₀ res = Bool.true) :
    (∃ Ω', res = (.panic, Ω')) ∨
    (∃ Ω' Ω₁, res = (.ret, Ω') ∧ FinalSym fd fd.regions fd.extAbs Ω₀ Ω' Ω₁ ∧ StateRel Ω' Ω₁) := by
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ =>
    simp [checkBranch] at h
  | panic =>
    exact Or.inl ⟨Ω', rfl⟩
  | ret =>
    simp only [checkBranch] at h
    split at h <;> try contradiction
    rename_i v_out v_out' hout₀ hout'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hrel⟩
    let σ₀ := max Ω₀.nextSym Ω'.nextSym
    let ℓ₀ := max Ω₀.nextLoan Ω'.nextLoan
    let A_out_ret := projOutputAbs σ₀ ℓ₀ fd.retTy
    let A_sig : List RegionAbs :=
      (fd.regions.zip fd.regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := A_out_ret ρ ++ fd.extAbs ρ })
    let Ω₁ := fd.finalSymState v_out A_sig
    refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
    exact .mk (projOutput_of_projOutputVal? hout₀) (projOutput_of_projOutputVal? hout') rfl

/-- Universal computable `BorrowChecks` checker for any `LLBCSharp` function declaration `fd`:
    every region variable mentioned in the parameter / return types must be one of `fd.regions`,
    and every branch of the symbolic execution of `fd.body` must pass `checkBranch`. -/
def checkBorrowChecks (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  match fd.initStateAuto? with
  | some (_, Ω₀) =>
    match evalStmtAuto? fd.regions fuel prog Ω₀ fd.body fd.retVar with
    | some S =>
      decide (∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions) &&
      decide (∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions) &&
      S.all (checkBranch fd Ω₀)
    | none => Bool.false
  | none => Bool.false

theorem borrowChecks_of_checkBorrowChecks {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecks prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecks] at h
  split at h <;> try contradiction
  rename_i paramVals Ω₀ hinit
  split at h <;> try contradiction
  rename_i S heval
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hparams_regs, hret_regs⟩, h⟩
  exact ⟨fd.regions, fd.extAbs, paramVals, Ω₀, S,
    initSym_of_initStateAuto? hinit,
    symEvalStmt_of_evalStmtAuto? heval,
    hparams_regs, hret_regs,
    fun res hres => branch_ok_of_checkBranch (h res hres)⟩

/-! The end-to-end adequacy theorems (`progAdequate_of_borrowChecks`, `progAdequate_singleton`,
    `progAdequate_pair`, `progAdequate_triple`), which additionally need `LeanDev.Translation` and
    `LeanDev.Adequacy`, live in `LeanDev.Examples.Utils.Adequacy`. -/

end LeanDev.LLBCSharp
