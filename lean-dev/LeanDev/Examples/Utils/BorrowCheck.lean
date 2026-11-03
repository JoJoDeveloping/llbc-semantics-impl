import LeanDev.Examples.Utils.EvalStmt
import LeanDev.Translation
import LeanDev.Adequacy

namespace LeanDev.LLBCSharp

/-! ## High-Level `InitSym`, `FinalSym`, and `BorrowChecks` Verifiers -/

/-- Empty signature abstractions `A_in` for `fd.regions` when `fd` has no borrow parameters. -/
def FunDecl.emptyRegionsAbs (fd : FunDecl) : List RegionAbs :=
  (fd.regions.zip fd.regions).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := [] })

/-- Initial symbolic state `Ω₀` for a parameterless function `fd`. -/
def FunDecl.initStateNoParams (fd : FunDecl) : State :=
  fd.initSymState [] fd.emptyRegionsAbs

theorem InitSym.of_no_params {fd : FunDecl}
    (hparams : fd.params = [])
    (hnodup : fd.regions.Nodup)
    (hnodupVars : (fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) :
    InitSym fd fd.regions (fun _ => []) [] fd.initStateNoParams := by
  have h₁ : InitExternList State.empty (fd.params.map Prod.snd) (fun _ => []) := by
    rw [hparams]; exact .nil
  have h₂ : ProjOutputList State.empty (fd.params.map Prod.snd) [] (fun _ => []) := by
    rw [hparams]; exact .nil
  exact .mk rfl hnodup h₁ h₂ (by intro ℓ ⟨ρ, w, hw, _⟩; simp at hw) rfl hnodupVars hnodup

/-- Check that a branch `(r, Ω')` of a function `fd` (with no external borrows and borrow-free return type)
    either panics or refines `fd.finalSymState`. -/
def checkBranchNoExtBorrow (fd : FunDecl) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ_ret := max Ω₀.nextSym Ω'.nextSym
    let Ω₁ := fd.finalSymState (.sym σ_ret fd.retTy) fd.emptyRegionsAbs
    let steps : List StateRelStep :=
      [.eraseAllAnons, .clearVars (fd.params ++ fd.locals), .toSym (.id (.var fd.retVar)) σ_ret fd.retTy]
    !fd.retTy.hasBorrows && !Ω₀.hasSym σ_ret && !Ω'.hasSym σ_ret &&
    checkStateRelToTarget Ω' steps Ω₁
  | _ => Bool.false

theorem branch_ok_of_checkBranchNoExtBorrow {fd : FunDecl} {Ω₀ : State} {res : Outcome × State}
    (h : checkBranchNoExtBorrow fd Ω₀ res = Bool.true) :
    (∃ Ω', res = (.panic, Ω')) ∨
    (∃ Ω' Ω₁, res = (.ret, Ω') ∧ FinalSym fd fd.regions (fun _ => []) Ω₀ Ω' Ω₁ ∧ StateRel Ω' Ω₁) := by
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ =>
    simp [checkBranchNoExtBorrow] at h
  | panic =>
    exact Or.inl ⟨Ω', rfl⟩
  | ret =>
    simp only [checkBranchNoExtBorrow, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hnoBor, hfresh₀⟩, hfresh'⟩, hrel⟩
    let σ_ret := max Ω₀.nextSym Ω'.nextSym
    let Ω₁ := fd.finalSymState (.sym σ_ret fd.retTy) fd.emptyRegionsAbs
    refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
    exact .mk
      (.symbolic hnoBor (State.freshSym_of_hasSym_false hfresh₀))
      (.symbolic hnoBor (State.freshSym_of_hasSym_false hfresh'))
      rfl

/-- Computable end-to-end `BorrowChecks` checker for a parameterless function `fd` (e.g. `main`). -/
def checkBorrowChecksNoParams (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  fd.params.isEmpty && decide fd.regions.Nodup &&
  decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
  let Ω₀ := fd.initStateNoParams
  match evalStmtAuto? fd.regions fuel prog Ω₀ fd.body with
  | some S => S.all (checkBranchNoExtBorrow fd Ω₀)
  | none => Bool.false

theorem borrowChecks_of_checkBorrowChecksNoParams {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksNoParams prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksNoParams, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hparams, hnodup⟩, hnodupVars⟩, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  simp only [List.all_eq_true] at hbody
  exact ⟨fd.regions, fun _ => [], [], fd.initStateNoParams, S,
    InitSym.of_no_params hparams hnodup hnodupVars,
    symEvalStmt_of_evalStmtAuto? heval,
    fun res hres => branch_ok_of_checkBranchNoExtBorrow (hbody res hres)⟩



/-- Initial symbolic state `Ω₀` for a function `fd` with a single borrow-free parameter `(x, τ)`. -/
def FunDecl.initStateOnePlainParam (fd : FunDecl) (τ : Ty) : State :=
  fd.initSymState [.sym 0 τ] fd.emptyRegionsAbs

theorem InitSym.of_one_plain_param {fd : FunDecl} {x : Var} {τ : Ty}
    (hparams : fd.params = [(x, τ)])
    (hnodup : fd.regions.Nodup)
    (hnoBor : τ.hasBorrows = Bool.false)
    (hnodupVars : (fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) :
    InitSym fd fd.regions (fun _ => []) [.sym 0 τ] (fd.initStateOnePlainParam τ) := by
  have h₁ : InitExternList State.empty (fd.params.map Prod.snd) (fun _ => []) := by
    rw [hparams]
    simpa using InitExternList.cons (.symbolic hnoBor) .nil (by intro ℓ ⟨_, _, hw, _⟩; simp at hw)
  have h₂ : ProjOutputList State.empty (fd.params.map Prod.snd) [.sym 0 τ] (fun _ => []) := by
    rw [hparams]
    refine by
      simpa using ProjOutputList.cons
        (.symbolic hnoBor (State.freshSym_of_hasSym_false (Ω := State.empty) rfl))
        .nil
        ⟨fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩,
         fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩⟩
  exact .mk rfl hnodup h₁ h₂ (by intro ℓ ⟨_, _, hw, _⟩; simp at hw) rfl hnodupVars hnodup

/-- Computable `BorrowChecks` checker for a function `fd` with a single borrow-free parameter `(x, τ)`
    and borrow-free return type (e.g. `call_choose`). -/
def checkBorrowChecksOnePlainParam (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  match fd.params with
  | [(_, τ)] =>
    !τ.hasBorrows && decide fd.regions.Nodup &&
    decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
    let Ω₀ := fd.initStateOnePlainParam τ
    match evalStmtAuto? fd.regions fuel prog Ω₀ fd.body with
    | some S => S.all (checkBranchNoExtBorrow fd Ω₀)
    | none => Bool.false
  | _ => Bool.false

theorem borrowChecks_of_checkBorrowChecksOnePlainParam {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksOnePlainParam prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksOnePlainParam] at h
  split at h <;> try contradiction
  rename_i x τ hparams
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hnoBor, hnodup⟩, hnodupVars⟩, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  simp only [List.all_eq_true] at hbody
  exact ⟨fd.regions, fun _ => [], [.sym 0 τ], fd.initStateOnePlainParam τ, S,
    InitSym.of_one_plain_param hparams hnodup hnoBor hnodupVars,
    symEvalStmt_of_evalStmtAuto? heval,
    fun res hres => branch_ok_of_checkBranchNoExtBorrow (hbody res hres)⟩

/-- Computable `BorrowChecks` checker for a function `fd` with a single borrow-free parameter `(x, τ)`
    and borrow-free return type using branch joining & state collapse (`evalStmtJoinAuto?`). -/
def checkBorrowChecksOnePlainParamJoin (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  match fd.params with
  | [(_, τ)] =>
    !τ.hasBorrows && decide fd.regions.Nodup &&
    decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
    let Ω₀ := fd.initStateOnePlainParam τ
    match evalStmtJoinAuto? fd.regions fuel prog Ω₀ fd.body with
    | some S => S.all (checkBranchNoExtBorrow fd Ω₀)
    | none => Bool.false
  | _ => Bool.false

theorem borrowChecks_of_checkBorrowChecksOnePlainParamJoin {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksOnePlainParamJoin prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksOnePlainParamJoin] at h
  split at h <;> try contradiction
  rename_i x τ hparams
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hnoBor, hnodup⟩, hnodupVars⟩, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  simp only [List.all_eq_true] at hbody
  exact ⟨fd.regions, fun _ => [], [.sym 0 τ], fd.initStateOnePlainParam τ, S,
    InitSym.of_one_plain_param hparams hnodup hnoBor hnodupVars,
    symEvalStmt_of_evalStmtJoinAuto? heval,
    fun res hres => branch_ok_of_checkBranchNoExtBorrow (hbody res hres)⟩



/-- External borrow map for a single `&'0 mut τ` parameter. -/
def extOneRefMut (τ : Ty) : RegionVar → List Val :=
  fun ρ => (if ρ == 0 then [.borrowMut 0 (.ignored τ)] else []) ++ []

/-- Input loan map for a single `&'0 mut τ` parameter. -/
def outOneRefMut (τ : Ty) : RegionVar → List Val :=
  fun ρ => (if ρ == 0 then [.loanMut 1 τ] else []) ++ []

/-- Initial signature abstractions `A_in` for a single `&'0 mut τ` parameter. -/
def absInOneRefMut (τ : Ty) : List RegionAbs :=
  ([0].zip [0]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := extOneRefMut τ ρ ++ outOneRefMut τ ρ })

/-- Target final signature abstractions `A_sig` for `fn f<'0>(x: &'0 mut τ) -> ()`. -/
def absFinalOneRefMut (τ : Ty) : List RegionAbs :=
  ([0].zip [0]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := [] ++ extOneRefMut τ ρ })

/-- Initial symbolic state `Ω₀` for `fn f<'0>(x: &'0 mut τ) -> ()`. -/
def FunDecl.initStateOneRefMut (fd : FunDecl) (τ : Ty) : State :=
  fd.initSymState [.borrowMut 1 (.sym 0 τ)] (absInOneRefMut τ)

theorem InitSym.of_one_refMut {fd : FunDecl} {x : Var} {τ : Ty}
    (hregs : fd.regions = [0])
    (hparams : fd.params = [(x, .refMut 0 τ)])
    (hnoBor : τ.hasBorrows = Bool.false)
    (hnodupVars : (fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) :
    InitSym fd [0] (extOneRefMut τ) [.borrowMut 1 (.sym 0 τ)] (fd.initStateOneRefMut τ) := by
  have hext : InitExternList State.empty (fd.params.map Prod.snd) (extOneRefMut τ) := by
    rw [hparams]
    exact .cons
      (.mut hnoBor (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
      .nil
      (by intro ℓ _ ⟨_, _, hw, _⟩; simp at hw)
  have hout : ProjOutputList State.empty (fd.params.map Prod.snd) [.borrowMut 1 (.sym 0 τ)] (outOneRefMut τ) := by
    rw [hparams]
    exact .cons
      (.mut hnoBor
        (State.freshSym_of_hasSym_false (Ω := State.empty) rfl)
        (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
      .nil
      ⟨fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩,
       fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩⟩
  refine .mk (by simp [hregs]) (by decide) hext hout ?_ (by simp [hregs, absInOneRefMut])
    hnodupVars (by rw [hregs]; decide)
  intro ℓ ⟨ρ, w, hw, hℓ⟩
  have hℓ0 : ℓ = 0 := by
    by_cases hρ : ρ == 0
    · simp only [extOneRefMut, hρ, ↓reduceIte, List.append_nil, List.mem_singleton] at hw
      subst hw; simp [Val.containsLoan] at hℓ; exact hℓ
    · simp [extOneRefMut, hρ] at hw
  subst hℓ0
  refine ⟨by rfl, ?_⟩
  rintro ⟨ρ', w', hw', hℓ'⟩
  by_cases hρ' : ρ' == 0
  · simp only [outOneRefMut, hρ', ↓reduceIte, List.append_nil, List.mem_singleton] at hw'
    subst hw'; simp [Val.containsLoan] at hℓ'
  · simp [outOneRefMut, hρ'] at hw'

/-- Branch checker for `fn f<'0>(x: &'0 mut τ) -> ()` (e.g. `ref_incr`, `OptionMatch.f`). -/
def checkBranchOneRefMutUnit (fd : FunDecl) (x : Var) (τ : Ty) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ_ret := max Ω₀.nextSym Ω'.nextSym
    let Ω₁ := fd.finalSymState (.sym σ_ret .unit) (absFinalOneRefMut τ)
    let steps : List StateRelStep :=
      [.eraseAllAnons, .moveVarToAnon x (.refMut 0 τ) 0, .anonMutBorToAbs 0 1,
       .mergeMutCancel 0 1 0 1 τ,
       .clearVars (fd.params ++ fd.locals),
       .toSym (.id (.var fd.retVar)) σ_ret .unit]
    !Ω₀.hasSym σ_ret && !Ω'.hasSym σ_ret && checkStateRelToTarget Ω' steps Ω₁
  | _ => Bool.false

/-- Computable `BorrowChecks` checker for `fn f<'0>(x: &'0 mut τ) -> ()` (e.g. `ref_incr`, `OptionMatch.f`). -/
def checkBorrowChecksOneRefMutUnit (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  match fd.regions, fd.params, fd.retTy with
  | [0], [(x, .refMut 0 τ)], .unit =>
    !τ.hasBorrows &&
    decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
    let Ω₀ := fd.initStateOneRefMut τ
    match evalStmtAuto? [0] fuel prog Ω₀ fd.body with
    | some S => S.all (checkBranchOneRefMutUnit fd x τ Ω₀)
    | none => Bool.false
  | _, _, _ => Bool.false

theorem borrowChecks_of_checkBorrowChecksOneRefMutUnit {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksOneRefMutUnit prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksOneRefMutUnit] at h
  split at h <;> try contradiction
  rename_i x τ hregs hparams hret
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨hnoBor, hnodupVars⟩, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  simp only [List.all_eq_true] at hbody
  refine ⟨[0], extOneRefMut τ, [.borrowMut 1 (.sym 0 τ)], fd.initStateOneRefMut τ, S,
    InitSym.of_one_refMut hregs hparams hnoBor hnodupVars,
    symEvalStmt_of_evalStmtAuto? heval,
    fun res hres => ?_⟩
  have hbr := hbody res hres
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchOneRefMutUnit] at hbr
  | panic => exact Or.inl ⟨Ω', rfl⟩
  | ret =>
    simp only [checkBranchOneRefMutUnit, Bool.and_eq_true, Bool.not_eq_true'] at hbr
    rcases hbr with ⟨⟨hfresh₀, hfresh'⟩, hrel⟩
    let σ_ret := max (fd.initStateOneRefMut τ).nextSym Ω'.nextSym
    let Ω₁ := fd.finalSymState (.sym σ_ret .unit) (absFinalOneRefMut τ)
    refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
    have hret₀ : ProjOutput (fd.initStateOneRefMut τ) fd.retTy (.sym σ_ret .unit) (fun _ => []) := by
      rw [hret]
      exact .symbolic rfl (State.freshSym_of_hasSym_false hfresh₀)
    have hret' : ProjOutput Ω' fd.retTy (.sym σ_ret .unit) (fun _ => []) := by
      rw [hret]
      exact .symbolic rfl (State.freshSym_of_hasSym_false hfresh')
    exact .mk hret₀ hret' (by simp [hregs, absFinalOneRefMut])

/-- Target final signature abstractions `A_sig` for `fn f<'0>(x: &'0 mut τ) -> &'0 τ_ret` (e.g. `freeze`). -/
def absFinalOneRefMutShr (τ τ_ret : Ty) (σ_ret : SymId) (ℓ_ret : Loan) : List RegionAbs :=
  ([0].zip [0]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ],
      vals := (if ρ == 0 then [.loanShr ℓ_ret (.sym σ_ret τ_ret)] else []) ++ extOneRefMut τ ρ })

/-- Branch checker for `fn f<'0>(x: &'0 mut τ) -> &'0 τ_ret` (e.g. `freeze`). -/
def checkBranchOneRefMutShr (fd : FunDecl) (x : Var) (τ τ_ret : Ty) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ_ret := max Ω₀.nextSym Ω'.nextSym
    let ℓ_ret := max Ω₀.nextLoan Ω'.nextLoan
    let Ω₁ := fd.finalSymState (.borrowShr ℓ_ret) (absFinalOneRefMutShr τ τ_ret σ_ret ℓ_ret)
    let ℓ_sub :=
      match Ω' (.var fd.retVar) with
      | some (.borrowShr ℓ) => ℓ
      | _ => 2
    let steps : List StateRelStep :=
      [.eraseAllAnons,
       .moveVarToAnon x (.refMut 0 τ) 0,
       .anonMutBorShrLoanToAbs 0 1 [],
       .mergeMutCancel 0 1 0 1 τ,
       .toSym (.step (.abs 0 1) .loanShr) σ_ret τ_ret,
       .substLoan ℓ_ret ℓ_sub,
       .absCommAppend 0 1,
       .clearVars (fd.params ++ fd.locals)]
    !τ_ret.hasBorrows &&
    !Ω₀.hasSym σ_ret && !Ω'.hasSym σ_ret &&
    !Ω₀.hasLoan ℓ_ret && !Ω'.hasLoan ℓ_ret &&
    checkStateRelToTarget Ω' steps Ω₁
  | _ => Bool.false

/-- Computable `BorrowChecks` checker for `fn f<'0>(x: &'0 mut τ) -> &'0 τ_ret` (e.g. `freeze`). -/
def checkBorrowChecksOneRefMutShr (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  match fd.regions, fd.params, fd.retTy with
  | [0], [(x, .refMut 0 τ)], .ref 0 τ_ret =>
    !τ.hasBorrows &&
    decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
    let Ω₀ := fd.initStateOneRefMut τ
    match evalStmtAuto? [0] fuel prog Ω₀ fd.body with
    | some S => S.all (checkBranchOneRefMutShr fd x τ τ_ret Ω₀)
    | none => Bool.false
  | _, _, _ => Bool.false

theorem borrowChecks_of_checkBorrowChecksOneRefMutShr {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksOneRefMutShr prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksOneRefMutShr] at h
  split at h <;> try contradiction
  rename_i x τ τ_ret hregs hparams hret
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨hnoBor, hnodupVars⟩, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  simp only [List.all_eq_true] at hbody
  refine ⟨[0], extOneRefMut τ, [.borrowMut 1 (.sym 0 τ)], fd.initStateOneRefMut τ, S,
    InitSym.of_one_refMut hregs hparams hnoBor hnodupVars,
    symEvalStmt_of_evalStmtAuto? heval,
    fun res hres => ?_⟩
  have hbr := hbody res hres
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchOneRefMutShr] at hbr
  | panic => exact Or.inl ⟨Ω', rfl⟩
  | ret =>
    simp only [checkBranchOneRefMutShr, Bool.and_eq_true, Bool.not_eq_true'] at hbr
    rcases hbr with ⟨⟨⟨⟨⟨hnoBorRet, hfreshSym₀⟩, hfreshSym'⟩, hfreshLoan₀⟩, hfreshLoan'⟩, hrel⟩
    let σ_ret := max (fd.initStateOneRefMut τ).nextSym Ω'.nextSym
    let ℓ_ret := max (fd.initStateOneRefMut τ).nextLoan Ω'.nextLoan
    let Ω₁ := fd.finalSymState (.borrowShr ℓ_ret) (absFinalOneRefMutShr τ τ_ret σ_ret ℓ_ret)
    refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
    have hret₀ : ProjOutput (fd.initStateOneRefMut τ) fd.retTy (.borrowShr ℓ_ret)
        (fun ρ => if ρ == 0 then [.loanShr ℓ_ret (.sym σ_ret τ_ret)] else []) := by
      rw [hret]
      exact .shared hnoBorRet (State.freshSym_of_hasSym_false hfreshSym₀)
        (State.freshLoan_of_hasLoan_false hfreshLoan₀)
    have hret' : ProjOutput Ω' fd.retTy (.borrowShr ℓ_ret)
        (fun ρ => if ρ == 0 then [.loanShr ℓ_ret (.sym σ_ret τ_ret)] else []) := by
      rw [hret]
      exact .shared hnoBorRet (State.freshSym_of_hasSym_false hfreshSym')
        (State.freshLoan_of_hasLoan_false hfreshLoan')
    exact .mk hret₀ hret' (by simp [hregs, absFinalOneRefMutShr])



/-- External borrow map for `choose<'0>(b: bool, x: &'0 mut int, y: &'0 mut int)`. -/
def extChoose : RegionVar → List Val :=
  fun ρ => [] ++
    ((if ρ == 0 then [.borrowMut 0 (.ignored .int)] else []) ++
     ((if ρ == 0 then [.borrowMut 1 (.ignored .int)] else []) ++ []))

/-- Input loan map for `choose<'0>(b: bool, x: &'0 mut int, y: &'0 mut int)`. -/
def outChoose : RegionVar → List Val :=
  fun ρ => [] ++
    ((if ρ == 0 then [.loanMut 2 .int] else []) ++
     ((if ρ == 0 then [.loanMut 3 .int] else []) ++ []))

/-- Initial signature abstractions `A_in` for `choose`. -/
def absInChoose : List RegionAbs :=
  ([0].zip [0]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := extChoose ρ ++ outChoose ρ })

/-- Initial symbolic parameter values for `choose`. -/
def paramValsChoose : List Val :=
  [.sym 0 .bool, .borrowMut 2 (.sym 1 .int), .borrowMut 3 (.sym 2 .int)]

/-- Initial symbolic state `Ω₀` for `choose`. -/
def FunDecl.initStateChoose (fd : FunDecl) : State :=
  fd.initSymState paramValsChoose absInChoose

theorem InitSym.of_choose {fd : FunDecl} {b x y : Var}
    (hregs : fd.regions = [0])
    (hparams : fd.params = [(b, .bool), (x, .refMut 0 .int), (y, .refMut 0 .int)])
    (hnodupVars : (fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) :
    InitSym fd [0] extChoose paramValsChoose fd.initStateChoose := by
  have hext : InitExternList State.empty (fd.params.map Prod.snd) extChoose := by
    rw [hparams]
    refine .cons (.symbolic rfl) (.cons
      (.mut rfl (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
      (.cons (.mut rfl (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl)) .nil
        (by intro ℓ _ ⟨_, _, hw, _⟩; simp at hw))
      ?_) (by intro ℓ ⟨_, _, hw, _⟩; simp at hw)
    intro ℓ ⟨ρ, w, hw, hℓ⟩ ⟨ρ', w', hw', hℓ'⟩
    have hℓ0 : ℓ = 0 := by
      by_cases hρ : ρ == 0
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simp [Val.containsLoan] at hℓ; exact hℓ
      · simp [hρ] at hw
    subst hℓ0
    by_cases hρ' : ρ' == 0
    · simp only [hρ', ↓reduceIte, List.append_nil, List.mem_singleton] at hw'
      subst hw'; simp [Val.containsLoan] at hℓ'
    · simp [hρ'] at hw'
  have hout : ProjOutputList State.empty (fd.params.map Prod.snd) paramValsChoose outChoose := by
    rw [hparams]
    refine .cons
      (.symbolic rfl (State.freshSym_of_hasSym_false (Ω := State.empty) rfl))
      (.cons
        (.mut rfl
          (State.freshSym_of_hasSym_false (Ω := State.empty) rfl)
          (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
        (.cons
          (.mut rfl
            (State.freshSym_of_hasSym_false (Ω := State.empty) rfl)
            (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
          .nil
          ⟨fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩,
           fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩⟩)
        ⟨?_, ?_⟩)
      ⟨?_, ?_⟩
    · intro σ hσ
      have hσ1 : σ = 1 := by
        rcases hσ with h₁ | ⟨ρ, w, hw, h₂⟩
        · simp [Val.containsSym] at h₁; exact h₁
        · by_cases hρ : ρ == 0
          · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
            subst hw; simp [Val.containsSym] at h₂
          · simp [hρ] at hw
      subst hσ1
      refine ⟨by decide, ?_⟩
      rintro ⟨ρ, w, hw, h₂⟩
      by_cases hρ : ρ == 0
      · simp only [hρ, ↓reduceIte, List.append_nil, List.mem_singleton] at hw
        subst hw; simp [Val.containsSym] at h₂
      · simp [hρ] at hw
    · intro ℓ hℓ
      have hℓ2 : ℓ = 2 := by
        rcases hℓ with h₁ | ⟨ρ, w, hw, h₂⟩
        · simp [Val.containsLoan] at h₁; exact h₁
        · by_cases hρ : ρ == 0
          · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
            subst hw; simp [Val.containsLoan] at h₂; exact h₂
          · simp [hρ] at hw
      subst hℓ2
      refine ⟨by decide, ?_⟩
      rintro ⟨ρ, w, hw, h₂⟩
      by_cases hρ : ρ == 0
      · simp only [hρ, ↓reduceIte, List.append_nil, List.mem_singleton] at hw
        subst hw; simp [Val.containsLoan] at h₂
      · simp [hρ] at hw
    · intro σ hσ
      have hσ0 : σ = 0 := by
        rcases hσ with h₁ | ⟨_, _, hw, _⟩
        · simp [Val.containsSym] at h₁; exact h₁
        · simp at hw
      subst hσ0
      refine ⟨by decide, ?_⟩
      rintro ⟨ρ, w, hw, h₂⟩
      by_cases hρ : ρ == 0
      · simp only [hρ, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> simp [Val.containsSym] at h₂
      · simp [hρ] at hw
    · intro ℓ hℓ
      rcases hℓ with h₁ | ⟨_, _, hw, _⟩
      · simp [Val.containsLoan] at h₁
      · simp at hw
  refine .mk (by simp [hregs]) (by decide) hext hout ?_ (by simp [hregs, absInChoose])
    hnodupVars (by rw [hregs]; decide)
  intro ℓ ⟨ρ, w, hw, hℓ⟩
  have hℓ01 : ℓ = 0 ∨ ℓ = 1 := by
    by_cases hρ : ρ == 0
    · simp only [extChoose, hρ, ↓reduceIte, List.nil_append, List.append_nil,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · simp [Val.containsLoan] at hℓ; exact Or.inl hℓ
      · simp [Val.containsLoan] at hℓ; exact Or.inr hℓ
    · simp [extChoose, hρ] at hw
  rcases hℓ01 with rfl | rfl
  · refine ⟨by decide, ?_⟩
    rintro ⟨ρ', w', hw', hℓ'⟩
    by_cases hρ' : ρ' == 0
    · simp only [outChoose, hρ', ↓reduceIte, List.nil_append, List.append_nil,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp [Val.containsLoan] at hℓ'
    · simp [outChoose, hρ'] at hw'
  · refine ⟨by decide, ?_⟩
    rintro ⟨ρ', w', hw', hℓ'⟩
    by_cases hρ' : ρ' == 0
    · simp only [outChoose, hρ', ↓reduceIte, List.nil_append, List.append_nil,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp [Val.containsLoan] at hℓ'
    · simp [outChoose, hρ'] at hw'

/-- Branch checker for `choose<'0>(b: bool, x: &'0 mut int, y: &'0 mut int) -> &'0 mut int`. -/
def checkBranchChoose (fd : FunDecl) (x y : Var) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ_ret := max Ω₀.nextSym Ω'.nextSym
    let ℓ_ret := max Ω₀.nextLoan Ω'.nextLoan
    let A_sig : List RegionAbs :=
      ([0].zip [0]).map (fun (id, ρ) =>
        { absId := id, regions := [ρ],
          vals := (if ρ == 0 then [.loanMut ℓ_ret .int] else []) ++ extChoose ρ })
    let Ω₁ := fd.finalSymState (.borrowMut ℓ_ret (.sym σ_ret .int)) A_sig
    let steps : List StateRelStep :=
      if Ω' (.var x) == some (.bot (.refMut 0 .int)) then
        [.eraseAllAnons, .moveVarToAnon y (.refMut 0 .int) 0, .anonMutBorToAbs 0 1,
         .mergeMutCancel 0 1 0 3 .int,
         .reborrowMutBorAbs (.id (.var fd.retVar)) ℓ_ret 1,
         .mergeMutCancel 0 1 0 2 .int, .absCommAppend 0 2,
         .toSym (.step (.id (.var fd.retVar)) .borrowMut) σ_ret .int,
         .clearVars (fd.params ++ fd.locals)]
      else
        [.eraseAllAnons, .moveVarToAnon x (.refMut 0 .int) 0, .anonMutBorToAbs 0 1,
         .mergeMutCancel 0 1 0 2 .int,
         .reborrowMutBorAbs (.id (.var fd.retVar)) ℓ_ret 1,
         .mergeMutCancel 0 1 0 3 .int, .absCommAppend 0 2,
         .toSym (.step (.id (.var fd.retVar)) .borrowMut) σ_ret .int,
         .clearVars (fd.params ++ fd.locals)]
    !Ω₀.hasSym σ_ret && !Ω'.hasSym σ_ret &&
    !Ω₀.hasLoan ℓ_ret && !Ω'.hasLoan ℓ_ret &&
    checkStateRelToTarget Ω' steps Ω₁
  | _ => Bool.false

/-- Computable `BorrowChecks` checker for `choose`. -/
def checkBorrowChecksChoose (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  match fd.regions, fd.params, fd.retTy with
  | [0], [(_, .bool), (x, .refMut 0 .int), (y, .refMut 0 .int)], .refMut 0 .int =>
    decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
    let Ω₀ := fd.initStateChoose
    match evalStmtAuto? [0] fuel prog Ω₀ fd.body with
    | some S => S.all (checkBranchChoose fd x y Ω₀)
    | none => Bool.false
  | _, _, _ => Bool.false

theorem borrowChecks_of_checkBorrowChecksChoose {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksChoose prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksChoose] at h
  split at h <;> try contradiction
  rename_i b x y hregs hparams hret
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hnodupVars, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  simp only [List.all_eq_true] at hbody
  refine ⟨[0], extChoose, paramValsChoose, fd.initStateChoose, S,
    InitSym.of_choose hregs hparams hnodupVars,
    symEvalStmt_of_evalStmtAuto? heval,
    fun res hres => ?_⟩
  have hbr := hbody res hres
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchChoose] at hbr
  | panic => exact Or.inl ⟨Ω', rfl⟩
  | ret =>
    simp only [checkBranchChoose, Bool.and_eq_true, Bool.not_eq_true'] at hbr
    rcases hbr with ⟨⟨⟨⟨hfreshSym₀, hfreshSym'⟩, hfreshLoan₀⟩, hfreshLoan'⟩, hrel⟩
    let σ_ret := max fd.initStateChoose.nextSym Ω'.nextSym
    let ℓ_ret := max fd.initStateChoose.nextLoan Ω'.nextLoan
    let A_sig : List RegionAbs :=
      ([0].zip [0]).map (fun (id, ρ) =>
        { absId := id, regions := [ρ],
          vals := (if ρ == 0 then [.loanMut ℓ_ret .int] else []) ++ extChoose ρ })
    let Ω₁ := fd.finalSymState (.borrowMut ℓ_ret (.sym σ_ret .int)) A_sig
    refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
    have hret₀ : ProjOutput fd.initStateChoose fd.retTy (.borrowMut ℓ_ret (.sym σ_ret .int))
        (fun ρ => if ρ == 0 then [.loanMut ℓ_ret .int] else []) := by
      rw [hret]
      exact .mut rfl (State.freshSym_of_hasSym_false hfreshSym₀) (State.freshLoan_of_hasLoan_false hfreshLoan₀)
    have hret' : ProjOutput Ω' fd.retTy (.borrowMut ℓ_ret (.sym σ_ret .int))
        (fun ρ => if ρ == 0 then [.loanMut ℓ_ret .int] else []) := by
      rw [hret]
      exact .mut rfl (State.freshSym_of_hasSym_false hfreshSym') (State.freshLoan_of_hasLoan_false hfreshLoan')
    exact .mk hret₀ hret' (by simp [hregs, A_sig])



/-- External borrow map for `swap<'0, '1>(z: (&'0 mut int, &'1 mut int))`. -/
def extSwap : RegionVar → List Val :=
  fun ρ => ((if ρ == 0 then [.borrowMut 0 (.ignored .int)] else []) ++
            (if ρ == 1 then [.borrowMut 1 (.ignored .int)] else [])) ++ []

/-- Input loan map for `swap<'0, '1>(z: (&'0 mut int, &'1 mut int))`. -/
def outSwap : RegionVar → List Val :=
  fun ρ => ((if ρ == 0 then [.loanMut 2 .int] else []) ++
            (if ρ == 1 then [.loanMut 3 .int] else [])) ++ []

/-- Initial signature abstractions `A_in` for `swap`. -/
def absInSwap : List RegionAbs :=
  ([0, 1].zip [0, 1]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := extSwap ρ ++ outSwap ρ })

/-- Initial symbolic parameter values for `swap`. -/
def paramValsSwap : List Val :=
  [.pair (.borrowMut 2 (.sym 0 .int)) (.borrowMut 3 (.sym 1 .int))]

/-- Initial symbolic state `Ω₀` for `swap`. -/
def FunDecl.initStateSwap (fd : FunDecl) : State :=
  fd.initSymState paramValsSwap absInSwap

theorem InitSym.of_swap {fd : FunDecl} {z : Var}
    (hregs : fd.regions = [0, 1])
    (hparams : fd.params = [(z, .pair (.refMut 0 .int) (.refMut 1 .int))])
    (hnodupVars : (fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) :
    InitSym fd [0, 1] extSwap paramValsSwap fd.initStateSwap := by
  have hext : InitExternList State.empty (fd.params.map Prod.snd) extSwap := by
    rw [hparams]
    refine .cons
      (.pair
        (.mut rfl (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
        (.mut rfl (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
        ?_)
      .nil
      (by intro ℓ _ ⟨_, _, hw, _⟩; simp at hw)
    intro ℓ ⟨ρ, w, hw, hℓ⟩ ⟨ρ', w', hw', hℓ'⟩
    have hℓ0 : ℓ = 0 := by
      by_cases hρ : ρ == 0
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simp [Val.containsLoan] at hℓ; exact hℓ
      · simp [hρ] at hw
    have hℓ1 : ℓ = 1 := by
      by_cases hρ' : ρ' == 1
      · simp only [hρ', ↓reduceIte, List.mem_singleton] at hw'
        subst hw'; simp [Val.containsLoan] at hℓ'; exact hℓ'
      · simp [hρ'] at hw'
    rw [hℓ0] at hℓ1
    contradiction
  have hout : ProjOutputList State.empty (fd.params.map Prod.snd) paramValsSwap outSwap := by
    rw [hparams]
    have hp : ProjOutput State.empty (.pair (.refMut 0 .int) (.refMut 1 .int))
        (.pair (.borrowMut 2 (.sym 0 .int)) (.borrowMut 3 (.sym 1 .int)))
        (projOutputAbs 0 2 (.pair (.refMut 0 .int) (.refMut 1 .int))) :=
      projOutput_of_projOutputVal? (Ω := State.empty) (σ₀ := 0) (ℓ₀ := 2) (τ := .pair (.refMut 0 .int) (.refMut 1 .int)) rfl
    exact .cons hp .nil
      ⟨fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩,
       fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩⟩
  refine .mk (by simp [hregs]) (by decide) hext hout ?_ (by simp [hregs, absInSwap])
    hnodupVars (by rw [hregs]; decide)
  intro ℓ ⟨ρ, w, hw, hℓ⟩
  have hℓ01 : ℓ = 0 ∨ ℓ = 1 := by
    by_cases hρ0 : ρ == 0
    · rw [beq_iff_eq] at hρ0; subst hρ0
      simp [extSwap] at hw
      subst hw; simp [Val.containsLoan] at hℓ; exact Or.inl hℓ
    · by_cases hρ1 : ρ == 1
      · rw [beq_iff_eq] at hρ1; subst hρ1
        simp [extSwap] at hw
        subst hw; simp [Val.containsLoan] at hℓ; exact Or.inr hℓ
      · simp [extSwap, hρ0, hρ1] at hw
  rcases hℓ01 with rfl | rfl
  · refine ⟨by decide, ?_⟩
    rintro ⟨ρ', w', hw', hℓ'⟩
    by_cases hρ0 : ρ' == 0
    · rw [beq_iff_eq] at hρ0; subst hρ0
      simp [outSwap] at hw'; subst hw'; simp [Val.containsLoan] at hℓ'
    · by_cases hρ1 : ρ' == 1
      · rw [beq_iff_eq] at hρ1; subst hρ1
        simp [outSwap] at hw'; subst hw'; simp [Val.containsLoan] at hℓ'
      · simp [outSwap, hρ0, hρ1] at hw'
  · refine ⟨by decide, ?_⟩
    rintro ⟨ρ', w', hw', hℓ'⟩
    by_cases hρ0 : ρ' == 0
    · rw [beq_iff_eq] at hρ0; subst hρ0
      simp [outSwap] at hw'; subst hw'; simp [Val.containsLoan] at hℓ'
    · by_cases hρ1 : ρ' == 1
      · rw [beq_iff_eq] at hρ1; subst hρ1
        simp [outSwap] at hw'; subst hw'; simp [Val.containsLoan] at hℓ'
      · simp [outSwap, hρ0, hρ1] at hw'

/-- Branch checker for `swap<'0, '1>(z: (&'0 mut int, &'1 mut int)) -> (&'1 mut int, &'0 mut int)`. -/
def checkBranchSwap (fd : FunDecl) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ₀ := max Ω₀.nextSym Ω'.nextSym
    let ℓ₀ := max Ω₀.nextLoan Ω'.nextLoan
    let retTySwap : Ty := .pair (.refMut 1 .int) (.refMut 0 .int)
    match projOutputVal? Ω₀ σ₀ ℓ₀ retTySwap, projOutputVal? Ω' σ₀ ℓ₀ retTySwap with
    | some v_out, some v_out' =>
      v_out == v_out' &&
      let A_out_ret := projOutputAbs σ₀ ℓ₀ retTySwap
      let A_sig : List RegionAbs :=
        ([0, 1].zip [0, 1]).map (fun (id, ρ) =>
          { absId := id, regions := [ρ],
            vals := A_out_ret ρ ++ extSwap ρ })
      let Ω₁ := fd.finalSymState v_out A_sig
      let steps : List StateRelStep :=
        [.eraseAllAnons,
         .reborrowMutBorAbs (.step (.id (.var fd.retVar)) .snd) (ℓ₀ + 1) 2,
         .mergeMutCancel 0 2 0 2 .int, .absCommAppend 0 1,
         .toSym (.step (.step (.id (.var fd.retVar)) .snd) .borrowMut) (σ₀ + 1) .int,
         .reborrowMutBorAbs (.step (.id (.var fd.retVar)) .fst) ℓ₀ 2,
         .mergeMutCancel 1 2 1 3 .int, .absCommAppend 1 1,
         .toSym (.step (.step (.id (.var fd.retVar)) .fst) .borrowMut) σ₀ .int,
         .clearVars (fd.params ++ fd.locals)]
      checkStateRelToTarget Ω' steps Ω₁
    | _, _ => Bool.false
  | _ => Bool.false

/-- Computable `BorrowChecks` checker for `swap`. -/
def checkBorrowChecksSwap (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  match fd.regions, fd.params, fd.retTy with
  | [0, 1], [(_, .pair (.refMut 0 .int) (.refMut 1 .int))], .pair (.refMut 1 .int) (.refMut 0 .int) =>
    decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
    let Ω₀ := fd.initStateSwap
    match evalStmtAuto? [0, 1] fuel prog Ω₀ fd.body with
    | some S => S.all (checkBranchSwap fd Ω₀)
    | none => Bool.false
  | _, _, _ => Bool.false

theorem borrowChecks_of_checkBorrowChecksSwap {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksSwap prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksSwap] at h
  split at h <;> try contradiction
  rename_i z hregs hparams hret
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hnodupVars, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  simp only [List.all_eq_true] at hbody
  refine ⟨[0, 1], extSwap, paramValsSwap, fd.initStateSwap, S,
    InitSym.of_swap hregs hparams hnodupVars,
    symEvalStmt_of_evalStmtAuto? heval,
    fun res hres => ?_⟩
  have hbr := hbody res hres
  rcases res with ⟨r, Ω'⟩
  cases r with
  | unit | brk _ | cont _ => simp [checkBranchSwap] at hbr
  | panic => exact Or.inl ⟨Ω', rfl⟩
  | ret =>
    simp only [checkBranchSwap] at hbr
    split at hbr <;> try contradiction
    rename_i v_out v_out' hout₀ hout'
    simp only [Bool.and_eq_true, beq_iff_eq] at hbr
    rcases hbr with ⟨rfl, hrel⟩
    let σ₀ := max fd.initStateSwap.nextSym Ω'.nextSym
    let ℓ₀ := max fd.initStateSwap.nextLoan Ω'.nextLoan
    let retTySwap : Ty := .pair (.refMut 1 .int) (.refMut 0 .int)
    let A_out_ret := projOutputAbs σ₀ ℓ₀ retTySwap
    let A_sig : List RegionAbs :=
      ([0, 1].zip [0, 1]).map (fun (id, ρ) =>
        { absId := id, regions := [ρ],
          vals := A_out_ret ρ ++ extSwap ρ })
    let Ω₁ := fd.finalSymState v_out A_sig
    refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
    have hret₀ : ProjOutput fd.initStateSwap fd.retTy v_out A_out_ret := by
      rw [hret]; exact projOutput_of_projOutputVal? hout₀
    have hret' : ProjOutput Ω' fd.retTy v_out A_out_ret := by
      rw [hret]; exact projOutput_of_projOutputVal? hout'
    exact .mk hret₀ hret' (by simp [hregs, A_sig])



/-- External borrow map for a single `&'0 τ` parameter. -/
def extOneRefShr : RegionVar → List Val :=
  fun ρ => (if ρ == 0 then [.borrowShr 0] else []) ++ []

/-- Input loan map for a single `&'0 τ` parameter. -/
def outOneRefShr (τ : Ty) : RegionVar → List Val :=
  fun ρ => (if ρ == 0 then [.loanShr 1 (.sym 0 τ)] else []) ++ []

/-- Initial signature abstractions `A_in` for a single `&'0 τ` parameter. -/
def absInOneRefShr (τ : Ty) : List RegionAbs :=
  ([0].zip [0]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := extOneRefShr ρ ++ outOneRefShr τ ρ })

/-- Target final signature abstractions `A_sig` for `fn f<'0>(x: &'0 τ) -> &'0 τ_ret`. -/
def absFinalOneRefShr (ℓ_ret : Loan) (σ_ret : SymId) (τ_ret : Ty) : List RegionAbs :=
  ([0].zip [0]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ],
      vals := (if ρ == 0 then [.loanShr ℓ_ret (.sym σ_ret τ_ret)] else []) ++ extOneRefShr ρ })

/-- Target final signature abstractions `A_sig` for `fn f<'0>(x: &'0 τ) -> τ_ret` (borrow-free `τ_ret`). -/
def absFinalOneRefShrPlain : List RegionAbs :=
  ([0].zip [0]).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := [] ++ extOneRefShr ρ })

/-- Initial symbolic state `Ω₀` for `fn f<'0>(x: &'0 τ) -> ...`. -/
def FunDecl.initStateOneRefShr (fd : FunDecl) (τ : Ty) : State :=
  fd.initSymState [.borrowShr 1] (absInOneRefShr τ)

theorem InitSym.of_one_refShr {fd : FunDecl} {x : Var} {τ : Ty}
    (hregs : fd.regions = [0])
    (hparams : fd.params = [(x, .ref 0 τ)])
    (hnoBor : τ.hasBorrows = Bool.false)
    (hnodupVars : (fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) :
    InitSym fd [0] extOneRefShr [.borrowShr 1] (fd.initStateOneRefShr τ) := by
  have hext : InitExternList State.empty (fd.params.map Prod.snd) extOneRefShr := by
    rw [hparams]
    exact .cons
      (.shared hnoBor (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
      .nil
      (by intro ℓ _ ⟨_, _, hw, _⟩; simp at hw)
  have hout : ProjOutputList State.empty (fd.params.map Prod.snd) [.borrowShr 1] (outOneRefShr τ) := by
    rw [hparams]
    exact .cons
      (.shared hnoBor
        (State.freshSym_of_hasSym_false (Ω := State.empty) rfl)
        (State.freshLoan_of_hasLoan_false (Ω := State.empty) rfl))
      .nil
      ⟨fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩,
       fun _ _ => ⟨rfl, by intro ⟨_, _, hw, _⟩; simp at hw⟩⟩
  refine .mk (by simp [hregs]) (by decide) hext hout ?_ (by simp [hregs, absInOneRefShr])
    hnodupVars (by rw [hregs]; decide)
  intro ℓ ⟨ρ, w, hw, hℓ⟩
  have hℓ0 : ℓ = 0 := by
    by_cases hρ : ρ == 0
    · simp only [extOneRefShr, hρ, ↓reduceIte, List.append_nil, List.mem_singleton] at hw
      subst hw; simp [Val.containsLoan] at hℓ; exact hℓ
    · simp [extOneRefShr, hρ] at hw
  subst hℓ0
  refine ⟨by rfl, ?_⟩
  rintro ⟨ρ', w', hw', hℓ'⟩
  by_cases hρ' : ρ' == 0
  · simp only [outOneRefShr, hρ', ↓reduceIte, List.append_nil, List.mem_singleton] at hw'
    subst hw'; simp [Val.containsLoan] at hℓ'
  · simp [outOneRefShr, hρ'] at hw'

/-- Branch checker for `fn f<'0>(x: &'0 τ) -> &'0 τ_ret` (e.g. `id_shr`, `get_fst`). -/
def checkBranchOneRefShr (fd : FunDecl) (x : Var) (τ τ_ret : Ty) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ_ret := max Ω₀.nextSym Ω'.nextSym
    let ℓ_ret := max Ω₀.nextLoan Ω'.nextLoan
    let Ω₁ := fd.finalSymState (.borrowShr ℓ_ret) (absFinalOneRefShr ℓ_ret σ_ret τ_ret)
    let absorbParamSteps : List StateRelStep :=
      if Ω' (.var x) == some (.borrowShr 1) then
        [.moveVarToAnon x (.ref 0 τ) 0, .anonShrBorToAbs 0 1, .mergeShrCancel 0 1 0 1]
      else []
    let finishSteps : List StateRelStep :=
      match Ω' (.var fd.retVar) with
      | some (.borrowShr ℓ_sub) =>
        if ℓ_sub == 1 then
          [.toSym (.step (.abs 0 1) .loanShr) σ_ret τ_ret,
           .substLoan ℓ_ret 1,
           .absCommAppend 0 1,
           .clearVars (fd.params ++ fd.locals)]
        else
          let clearIdx :=
            match Ω'.lookup (.step (.step (.abs 0 1) .loanShr) .fst) with
            | some (.loanShr ℓ' _) => if ℓ' == ℓ_sub then 2 else 1
            | _ => 2
          [.absEndSharedLoan (.abs 0 1),
           .absDeconstructPair 0 1,
           .absClearValue 0 clearIdx,
           .toSym (.step (.abs 0 1) .loanShr) σ_ret τ_ret,
           .substLoan ℓ_ret ℓ_sub,
           .absCommAppend 0 1,
           .clearVars (fd.params ++ fd.locals)]
      | _ => []
    let steps : List StateRelStep :=
      [.eraseAllAnons] ++ absorbParamSteps ++ finishSteps
    !τ_ret.hasBorrows &&
    !Ω₀.hasSym σ_ret && !Ω'.hasSym σ_ret &&
    !Ω₀.hasLoan ℓ_ret && !Ω'.hasLoan ℓ_ret &&
    checkStateRelToTarget Ω' steps Ω₁
  | _ => Bool.false

/-- Branch checker for `fn f<'0>(x: &'0 τ) -> τ_ret` when `τ_ret` has no borrows. -/
def checkBranchOneRefShrPlain (fd : FunDecl) (x : Var) (τ : Ty) (Ω₀ : State) : Outcome × State → Bool
  | (.panic, _) => Bool.true
  | (.ret, Ω') =>
    let σ_ret := max Ω₀.nextSym Ω'.nextSym
    let Ω₁ := fd.finalSymState (.sym σ_ret fd.retTy) absFinalOneRefShrPlain
    let absorbParamSteps : List StateRelStep :=
      if Ω' (.var x) == some (.borrowShr 1) then
        [.moveVarToAnon x (.ref 0 τ) 0, .anonShrBorToAbs 0 1, .mergeShrCancel 0 1 0 1]
      else []
    let steps : List StateRelStep :=
      [.eraseAllAnons] ++ absorbParamSteps ++
      [.absEndSharedLoan (.abs 0 1),
       .absClearValue 0 1,
       .clearVars (fd.params ++ fd.locals),
       .toSym (.id (.var fd.retVar)) σ_ret fd.retTy]
    !fd.retTy.hasBorrows && !Ω₀.hasSym σ_ret && !Ω'.hasSym σ_ret &&
    checkStateRelToTarget Ω' steps Ω₁
  | _ => Bool.false

/-- Computable `BorrowChecks` checker for a function with a single shared-reference parameter
    `fn f<'0>(x: &'0 τ) -> ...` (returning either `&'0 τ_ret` or a borrow-free type `τ_ret`). -/
def checkBorrowChecksOneRefShr (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  match fd.regions, fd.params with
  | [0], [(x, .ref 0 τ)] =>
    !τ.hasBorrows &&
    decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) &&
    let Ω₀ := fd.initStateOneRefShr τ
    match evalStmtAuto? [0] fuel prog Ω₀ fd.body with
    | some S =>
      match fd.retTy with
      | .ref 0 τ_ret => S.all (checkBranchOneRefShr fd x τ τ_ret Ω₀)
      | _ => S.all (checkBranchOneRefShrPlain fd x τ Ω₀)
    | none => Bool.false
  | _, _ => Bool.false

theorem borrowChecks_of_checkBorrowChecksOneRefShr {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecksOneRefShr prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecksOneRefShr] at h
  split at h <;> try contradiction
  rename_i x τ hregs hparams
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨hnoBor, hnodupVars⟩, hbody⟩
  split at hbody <;> try contradiction
  rename_i S heval
  refine ⟨[0], extOneRefShr, [.borrowShr 1], fd.initStateOneRefShr τ, S,
    InitSym.of_one_refShr hregs hparams hnoBor hnodupVars,
    symEvalStmt_of_evalStmtAuto? heval,
    fun res hres => ?_⟩
  split at hbody
  · rename_i τ_ret hret
    simp only [List.all_eq_true] at hbody
    have hbr := hbody res hres
    rcases res with ⟨r, Ω'⟩
    cases r with
    | unit | brk _ | cont _ => simp [checkBranchOneRefShr] at hbr
    | panic => exact Or.inl ⟨Ω', rfl⟩
    | ret =>
      simp only [checkBranchOneRefShr, Bool.and_eq_true, Bool.not_eq_true'] at hbr
      rcases hbr with ⟨⟨⟨⟨⟨hnoBorRet, hfreshSym₀⟩, hfreshSym'⟩, hfreshLoan₀⟩, hfreshLoan'⟩, hrel⟩
      let σ_ret := max (fd.initStateOneRefShr τ).nextSym Ω'.nextSym
      let ℓ_ret := max (fd.initStateOneRefShr τ).nextLoan Ω'.nextLoan
      let Ω₁ := fd.finalSymState (.borrowShr ℓ_ret) (absFinalOneRefShr ℓ_ret σ_ret τ_ret)
      refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
      have hret₀ : ProjOutput (fd.initStateOneRefShr τ) fd.retTy (.borrowShr ℓ_ret)
          (fun ρ => if ρ == 0 then [.loanShr ℓ_ret (.sym σ_ret τ_ret)] else []) := by
        rw [hret]
        exact .shared hnoBorRet (State.freshSym_of_hasSym_false hfreshSym₀)
          (State.freshLoan_of_hasLoan_false hfreshLoan₀)
      have hret' : ProjOutput Ω' fd.retTy (.borrowShr ℓ_ret)
          (fun ρ => if ρ == 0 then [.loanShr ℓ_ret (.sym σ_ret τ_ret)] else []) := by
        rw [hret]
        exact .shared hnoBorRet (State.freshSym_of_hasSym_false hfreshSym')
          (State.freshLoan_of_hasLoan_false hfreshLoan')
      exact .mk hret₀ hret' (by simp [hregs, absFinalOneRefShr])
  · simp only [List.all_eq_true] at hbody
    have hbr := hbody res hres
    rcases res with ⟨r, Ω'⟩
    cases r with
    | unit | brk _ | cont _ => simp [checkBranchOneRefShrPlain] at hbr
    | panic => exact Or.inl ⟨Ω', rfl⟩
    | ret =>
      simp only [checkBranchOneRefShrPlain, Bool.and_eq_true, Bool.not_eq_true'] at hbr
      rcases hbr with ⟨⟨⟨hnoBorRet, hfreshSym₀⟩, hfreshSym'⟩, hrel⟩
      let σ_ret := max (fd.initStateOneRefShr τ).nextSym Ω'.nextSym
      let Ω₁ := fd.finalSymState (.sym σ_ret fd.retTy) absFinalOneRefShrPlain
      refine Or.inr ⟨Ω', Ω₁, rfl, ?_, stateRel_of_checkStateRelToTarget hrel⟩
      have hret₀ : ProjOutput (fd.initStateOneRefShr τ) fd.retTy (.sym σ_ret fd.retTy) (fun _ => []) :=
        .symbolic hnoBorRet (State.freshSym_of_hasSym_false hfreshSym₀)
      have hret' : ProjOutput Ω' fd.retTy (.sym σ_ret fd.retTy) (fun _ => []) :=
        .symbolic hnoBorRet (State.freshSym_of_hasSym_false hfreshSym')
      exact .mk hret₀ hret' (by simp [hregs, absFinalOneRefShrPlain])



/-- Unified computable `BorrowChecks` checker dispatching across supported function signatures. -/
def checkBorrowChecks (prog : Prog) (fd : FunDecl) (fuel : Nat := 200) : Bool :=
  checkBorrowChecksNoParams prog fd fuel ||
  checkBorrowChecksOnePlainParam prog fd fuel ||
  checkBorrowChecksOneRefMutUnit prog fd fuel ||
  checkBorrowChecksOneRefMutShr prog fd fuel ||
  checkBorrowChecksOneRefShr prog fd fuel ||
  checkBorrowChecksChoose prog fd fuel ||
  checkBorrowChecksSwap prog fd fuel

theorem borrowChecks_of_checkBorrowChecks {prog : Prog} {fd : FunDecl} (fuel : Nat := 200)
    (h : checkBorrowChecks prog fd fuel = Bool.true := by decide) :
    BorrowChecks prog fd := by
  simp only [checkBorrowChecks, Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact borrowChecks_of_checkBorrowChecksNoParams fuel h
  · exact borrowChecks_of_checkBorrowChecksOnePlainParam fuel h
  · exact borrowChecks_of_checkBorrowChecksOneRefMutUnit fuel h
  · exact borrowChecks_of_checkBorrowChecksOneRefMutShr fuel h
  · exact borrowChecks_of_checkBorrowChecksOneRefShr fuel h
  · exact borrowChecks_of_checkBorrowChecksChoose fuel h
  · exact borrowChecks_of_checkBorrowChecksSwap fuel h



/-- End-to-end adequacy theorem for a program with borrow-checked functions. -/
theorem progAdequate_of_borrowChecks {prog : LeanDev.LLBC.Prog}
    (hbc : ∀ fd' ∈ toSymbolic prog, BorrowChecks (toSymbolic prog) fd') :
    LeanDev.ProgAdequate prog :=
  LeanDev.progAdequate_of_borrowChecks hbc

theorem progAdequate_singleton {fd : LeanDev.LLBC.FunDecl}
    (hbc : BorrowChecks (toSymbolic [fd]) (toSymbolic fd)) :
    LeanDev.ProgAdequate [fd] :=
  progAdequate_of_borrowChecks (by
    intro fd' hmem
    simp only [toSymbolic_prog_eq, toSymbolicProg, List.map_cons, List.map_nil, List.mem_singleton] at hmem
    subst hmem
    exact hbc)

theorem progAdequate_pair {fd₁ fd₂ : LeanDev.LLBC.FunDecl}
    (h₁ : BorrowChecks (toSymbolic [fd₁, fd₂]) (toSymbolic fd₁))
    (h₂ : BorrowChecks (toSymbolic [fd₁, fd₂]) (toSymbolic fd₂)) :
    LeanDev.ProgAdequate [fd₁, fd₂] :=
  progAdequate_of_borrowChecks (by
    intro fd' hmem
    simp only [toSymbolic_prog_eq, toSymbolicProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact h₁
    · exact h₂)

theorem progAdequate_triple {fd₁ fd₂ fd₃ : LeanDev.LLBC.FunDecl}
    (h₁ : BorrowChecks (toSymbolic [fd₁, fd₂, fd₃]) (toSymbolic fd₁))
    (h₂ : BorrowChecks (toSymbolic [fd₁, fd₂, fd₃]) (toSymbolic fd₂))
    (h₃ : BorrowChecks (toSymbolic [fd₁, fd₂, fd₃]) (toSymbolic fd₃)) :
    LeanDev.ProgAdequate [fd₁, fd₂, fd₃] :=
  progAdequate_of_borrowChecks (by
    intro fd' hmem
    simp only [toSymbolic_prog_eq, toSymbolicProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃)



end LeanDev.LLBCSharp
