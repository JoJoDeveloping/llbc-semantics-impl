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

end LeanDev.LLBCSharp
