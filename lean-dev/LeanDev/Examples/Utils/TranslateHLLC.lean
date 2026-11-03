import LeanDev.Examples.Utils.BorrowCheck
import LeanDev.LLBCSharp

namespace LeanDev.LLBCSharp

theorem reorgHLLC_of_reorgEndMutHole? {Ω Ω' : State} {h_loan h_borrow : Hole} {k : HLLC.Expr}
    (h : reorgEndMutHole? Ω h_loan h_borrow = some Ω' := by decide) :
    ReorgHLLC Ω Ω' k (applyReorgEndMut Ω h_loan h_borrow k) := by
  simp only [reorgEndMutHole?] at h
  split at h <;> try contradiction
  rename_i ℓ τ ℓ' v hloan hbor
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, hnotBor⟩, hnotAbs⟩, hvalid⟩, hsz⟩, hplain⟩, huniq⟩
  split at h <;> try contradiction
  rename_i Ω₁ hupd₁
  refine .endMutBorrow hloan hbor hnotBor hnotAbs hvalid hupd₁ h hsz ?_ huniq
  intro hins
  rcases hplain with hnot | hp
  · rw [hnot] at hins; contradiction
  · exact hp



theorem reorgHLLC_of_reorgEndShrBorHole? {Ω Ω' : State} {h h_loan : Hole} {k : HLLC.Expr}
    (hr : reorgEndShrBorHole? Ω h h_loan = some Ω' := by decide) :
    ReorgHLLC Ω Ω' k k := by
  simp only [reorgEndShrBorHole?] at hr
  split at hr <;> try contradiction
  rename_i ℓ ℓ' v' hbor hloan
  split at hr <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
  rcases hcond with ⟨⟨rfl, hnotBor⟩, hnotAbs⟩
  exact .endSharedReservedBorrow hbor (Or.inl rfl) hnotBor hnotAbs hloan hr



theorem reorgHLLC_of_reorgEndShrLoanHole? {Ω Ω' : State} {h_loan : Hole} {k : HLLC.Expr}
    (hr : reorgEndShrLoanHole? Ω h_loan = some Ω' := by decide) :
    ReorgHLLC Ω Ω' k (applyReorgEndShrLoan Ω h_loan k) := by
  simp only [reorgEndShrLoanHole?] at hr
  split at hr <;> try contradiction
  rename_i ℓ v hloan
  split at hr <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨hnoBor, huniq⟩
  split at hr <;> try contradiction
  rename_i Ω₁ hupd
  split at hr <;> try contradiction
  rename_i hfres
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hfres
  injection hr with hEq; subst hEq
  refine .endSharedLoan hloan (State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hnoBor) hupd ?_ huniq
  intro hins
  rcases hfres with hnot | hf
  · rw [hnot] at hins; contradiction
  · exact State.freshLoan_of_hasLoan_false hf



theorem reorgHLLC_of_reorgExpandPair? {Ω Ω' : State} {h : Hole} {k : HLLC.Expr}
    (hr : reorgExpandPair? Ω h = some Ω' := by decide) :
    ReorgHLLC Ω Ω' k k := by
  simp only [reorgExpandPair?] at hr
  split at hr <;> try contradiction
  rename_i σ τ₀ τ₁ hlook
  split at hr <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hfresh₀, hfresh₁⟩, huniq⟩
  exact .expandPair hlook
    (State.freshSym_of_hasSym_false hfresh₀)
    (State.freshSym_of_hasSym_false hfresh₁)
    (Nat.ne_of_lt (Nat.lt_succ_self Ω.nextSym))
    hr huniq



/-- Compute the HLLC continuation wrapper for a `ReorgStep`. -/
def applyReorgStepHLLC (Ω : State) (step : ReorgStep) (k : HLLC.Expr) : HLLC.Expr :=
  match step with
  | .endMut ℓ =>
    match Ω.findMutLoanHole? ℓ, Ω.findMutBorrowHole? ℓ with
    | some h_loan, some h_bor => applyReorgEndMut Ω h_loan h_bor k
    | _, _ => k
  | .endShrLoan ℓ =>
    match Ω.findSharedLoanHole? ℓ with
    | some h_loan => applyReorgEndShrLoan Ω h_loan k
    | none => k
  | .endAbs absId =>
    match Ω.findAbs? absId with
    | some A => applyReorgEndAbs Ω A k
    | none => k
  | _ => k



theorem reorgHLLC_of_runReorgStep? {Ω Ω' : State} {step : ReorgStep} {k : HLLC.Expr}
    (h : runReorgStep? Ω step = some Ω' := by decide) :
    ReorgHLLC Ω Ω' k (applyReorgStepHLLC Ω step k) := by
  cases step with
  | endMut ℓ =>
    simp only [runReorgStep?, applyReorgStepHLLC] at h ⊢
    split at h <;> try contradiction
    rename_i h_loan h_bor h_loan_eq h_bor_eq
    rw [h_loan_eq, h_bor_eq]
    exact reorgHLLC_of_reorgEndMutHole? h
  | endShrBor ℓ =>
    simp only [runReorgStep?, applyReorgStepHLLC] at h ⊢
    split at h <;> try contradiction
    exact reorgHLLC_of_reorgEndShrBorHole? h
  | endShrLoan ℓ =>
    simp only [runReorgStep?, applyReorgStepHLLC] at h ⊢
    split at h <;> try contradiction
    rename_i h_loan h_loan_eq
    rw [h_loan_eq]
    exact reorgHLLC_of_reorgEndShrLoanHole? h
  | endAbs absId =>
    simp only [runReorgStep?, reorgEndAbs?, applyReorgStepHLLC] at h ⊢
    split at h <;> try contradiction
    rename_i A hfind
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨hId, huniq⟩
    subst hId
    rw [hfind]
    exact .endAbstraction hfind (releaseAbsVals_of_releaseAbsVals? h) huniq
  | expandPair h_hole =>
    simp only [runReorgStep?, applyReorgStepHLLC] at h ⊢
    exact reorgHLLC_of_reorgExpandPair? h


theorem SymEvalStmtHLLC.seq_singleton {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω₀ Ω₁ : State} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr}
    {e₀ e₁ : HLLC.Expr}
    (h₀ : SymEvalStmtHLLC prog prog_hllc Ω₀ s₀ [(.unit, Ω₁)] [e₁] e₀)
    (h₁ : SymEvalStmtHLLC prog prog_hllc Ω₁ s₁ S K e₁) :
    SymEvalStmtHLLC prog prog_hllc Ω₀ (.seq s₀ s₁) S K e₀ := by
  simpa using SymEvalStmtHLLC.seq h₀ (.consUnit h₁ (.nil s₁))



theorem symEvalStmtHLLC_assign_of_stepAssign? {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {p : Place} {rv : Rval} {k : HLLC.Expr}
    (h : stepAssign? Ω p rv = some Ω' := by decide) :
    SymEvalStmtHLLC prog prog_hllc Ω (.assign p rv) [(.unit, Ω')] [k]
      (.letIn p.rootVar (translatePlaceUpdate Ω p (translateRval Ω rv)) k) := by
  simp only [stepAssign?] at h
  split at h <;> try contradiction
  rename_i v Ω₁ hrv
  split at h <;> try contradiction
  rename_i h_hole hres
  split at h <;> try contradiction
  rename_i v_p Ω₂ hlook hupd
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨hover, hfresh⟩, hsz_p⟩, hsz_v⟩
  injection h with hEq; subst hEq
  exact .assign (evalRval_of_evalRval? hrv) (resolvePlace_of_resolvePlace? hres) hlook hover hupd
    (Option.isNone_iff_eq_none.mp hfresh) hsz_p hsz_v



theorem symEvalStmtHLLC_output_of_stepOutput? {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {p : Place} {k : HLLC.Expr}
    (h : stepOutput? Ω p = some Ω' := by decide) :
    SymEvalStmtHLLC prog prog_hllc Ω (.output p) [(.unit, Ω')] [k] k := by
  simp only [stepOutput?] at h
  split at h <;> try contradiction
  rename_i v hrd
  split at h <;> try contradiction
  rename_i v' hcopy
  injection h with hEq; subst hEq
  exact .output (readPlace_of_readPlace? hrd) (copyVal_of_copyVal? hcopy)



/-- Compute the back-variable names for a symbolic function call. -/
def callBackVars (prog : Prog) (Ω₀ : State) (fnName : FunName) (args : List Operand) : List Var :=
  match prog.findFun? fnName with
  | some fd =>
    if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then
      match evalArgs? Ω₀ args with
      | some (_, Ω_n) =>
        ((List.range' Ω_n.nextAbsId fd.regions.length).zip fd.regions).map (fun (id, _) => s!"back_{id}")
      | none => []
    else []
  | none => []

theorem symEvalStmtHLLC_call_of_stepCall? {prog : Prog} {prog_hllc : HLLC.Prog} {Ω₀ Ω_post : State}
    {dest : Place} {fnName : FunName} {args : List Operand} {k : HLLC.Expr}
    (h : stepCall? prog Ω₀ dest fnName args = some Ω_post := by decide) :
    SymEvalStmtHLLC prog prog_hllc Ω₀ (.call dest fnName args) [(.unit, Ω_post)] [k]
      (buildCallExpr Ω₀ dest.rootVar fnName args (callBackVars prog Ω₀ fnName args) k) := by
  simp only [stepCall?] at h
  split at h <;> try contradiction
  rename_i fd hfd
  split at h <;> try contradiction
  rename_i argVals Ω_n hargs
  split at h <;> try contradiction
  rename_i v_out hout
  split at h <;> try contradiction
  rename_i hcond₁
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond₁
  rcases hcond₁ with ⟨⟨⟨⟨hfreshAbs, htyped⟩, hinSome⟩, hshrOk⟩, hdisjOut⟩
  split at h <;> try contradiction
  rename_i h_hole hres
  split at h <;> try contradiction
  rename_i v_p Ω' hlook hupd
  split at h <;> try contradiction
  rename_i hcond₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond₂
  rcases hcond₂ with ⟨⟨⟨hover, hfreshAnon⟩, hsz_p⟩, hsz_v⟩
  injection h with hEq; subst hEq
  let paramTys := fd.params.map Prod.snd
  let absIds := List.range' Ω_n.nextAbsId fd.regions.length
  let σ₀ := Ω_n.nextSym
  let ℓ₀ := argVals.foldr (fun v acc => max v.nextLoanBound acc) Ω_n.nextLoan
  let A_in := projInputsMap argVals paramTys
  let A_out := projOutputAbs σ₀ ℓ₀ fd.retTy
  let As : List RegionAbs := (absIds.zip fd.regions).map (fun (id, ρ) =>
    { absId := id
      regions := [ρ]
      vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })
  have hinst : InstSig Ω_n fd.regions paramTys argVals fd.retTy As v_out := by
    refine .mk (List.length_range') (List.nodup_range')
      (fun id hid => State.freshAbsId_of_hasAbsId_false (hfreshAbs id hid))
      (wellTypedArgs_of_wellTypedArgs? htyped)
      (fun ρ hρ => ?_)
      (projOutput_of_projOutputVal? hout)
      (fun v hv ℓ hbor => Val.lookup_loanShr_of_allBorrowShrResHaveLoan (hshrOk v hv) hbor)
      (fun v hv _ hout_l => Val.containsLoan_false_of_disjointLoans (hdisjOut v hv) hout_l)
    · obtain ⟨vs', hvs'⟩ := Option.isSome_iff_exists.mp (hinSome ρ hρ)
      change ProjInputs ρ argVals (fd.params.map Prod.snd) ((projInputs? ρ argVals (fd.params.map Prod.snd)).getD [])
      rw [hvs']
      exact projInputs_of_projInputs? hvs'
  have h_back : As.map (fun A => s!"back_{A.absId}") = ((absIds.zip fd.regions).map (fun (id, _) => s!"back_{id}")) := by
    dsimp [As]
    rw [List.map_map]
    rfl
  have h_call_eq : callBackVars prog Ω₀ fnName args =
      (if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then As.map (fun A => s!"back_{A.absId}") else []) := by
    simp only [callBackVars, hfd, hargs]
    split
    · rw [h_back]
    · rfl
  rw [h_call_eq]
  exact .callSymbolic hfd (evalArgs_of_evalArgs? hargs) hinst rfl
    (resolvePlace_of_resolvePlace? hres) hlook hover hupd
    (Option.isNone_iff_eq_none.mp hfreshAnon) hsz_p hsz_v



/-- Continuation evaluator for `SymEvalContHLLC`. -/
def evalContAutoHLLC? (eval : State → Stmt → List HLLC.Expr → Option (List (Outcome × State) × HLLC.Expr))
    (evalAuto : State → Stmt → Option (List (Outcome × State))) :
    List (Outcome × State) → Stmt → List HLLC.Expr → Option (List (Outcome × State) × List HLLC.Expr)
  | [], _, [] => some ([], [])
  | (r, Ω) :: rest, s₁, K =>
    if r == .unit then
      match evalAuto Ω s₁ with
      | some S₁ =>
        let K₁ := K.take S₁.length
        let K_rest := K.drop S₁.length
        match eval Ω s₁ K₁, evalContAutoHLLC? eval evalAuto rest s₁ K_rest with
        | some (S₁', k_unit), some (S_rest, K₀_rest) =>
          some (S₁' ++ S_rest, k_unit :: K₀_rest)
        | _, _ => none
      | none => none
    else
      match K with
      | k :: ks =>
        match evalContAutoHLLC? eval evalAuto rest s₁ ks with
        | some (S_rest, K₀_rest) =>
          some ((r, Ω) :: S_rest, k :: K₀_rest)
        | none => none
      | [] => none
  | _, _, _ => none

/-- Continuation evaluator for `SymEvalLoopContHLLC` over exit outcome branches (`r ≠ .cont 0`). -/
def evalLoopContAutoHLLC? :
    List (Outcome × State) → List HLLC.Expr → Option (List (Outcome × State) × List HLLC.Expr)
  | [], [] => some ([], [])
  | (.brk 0, Ω) :: rest, k :: ks =>
    match evalLoopContAutoHLLC? rest ks with
    | some (S_rest, K_exit_rest) => some ((.unit, Ω) :: S_rest, k :: K_exit_rest)
    | none => none
  | (.brk (i + 1), Ω) :: rest, k :: ks =>
    match evalLoopContAutoHLLC? rest ks with
    | some (S_rest, K_exit_rest) => some ((.brk i, Ω) :: S_rest, k :: K_exit_rest)
    | none => none
  | (.cont (i + 1), Ω) :: rest, k :: ks =>
    match evalLoopContAutoHLLC? rest ks with
    | some (S_rest, K_exit_rest) => some ((.cont i, Ω) :: S_rest, k :: K_exit_rest)
    | none => none
  | (.panic, Ω) :: rest, k :: ks =>
    match evalLoopContAutoHLLC? rest ks with
    | some (S_rest, K_exit_rest) => some ((.panic, Ω) :: S_rest, k :: K_exit_rest)
    | none => none
  | (.ret, Ω) :: rest, k :: ks =>
    match evalLoopContAutoHLLC? rest ks with
    | some (S_rest, K_exit_rest) => some ((.ret, Ω) :: S_rest, k :: K_exit_rest)
    | none => none
  | _, _ => none

theorem symEvalLoopContHLLC_of_evalLoopContAutoHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr}
    (h : evalLoopContAutoHLLC? S_exit K = some (S, K_exit)) :
    SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit := by
  induction S_exit generalizing S K K_exit with
  | nil =>
    cases K with
    | nil =>
      simp only [evalLoopContAutoHLLC?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact .nil s
    | cons _ _ => simp [evalLoopContAutoHLLC?] at h
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    cases K with
    | nil => simp [evalLoopContAutoHLLC?] at h
    | cons k ks =>
      cases r with
      | brk i =>
        cases i with
        | zero =>
          simp only [evalLoopContAutoHLLC?] at h
          split at h <;> try contradiction
          rename_i res hrest
          injection h with hEq
          rcases hEq with ⟨rfl, rfl⟩
          exact .consBreakInner (ih hrest)
        | succ i =>
          simp only [evalLoopContAutoHLLC?] at h
          split at h <;> try contradiction
          rename_i res hrest
          injection h with hEq
          rcases hEq with ⟨rfl, rfl⟩
          exact .consBreakOuter (ih hrest)
      | cont i =>
        cases i with
        | zero => simp [evalLoopContAutoHLLC?] at h
        | succ i =>
          simp only [evalLoopContAutoHLLC?] at h
          split at h <;> try contradiction
          rename_i res hrest
          injection h with hEq
          rcases hEq with ⟨rfl, rfl⟩
          exact .consContinueOuter (ih hrest)
      | panic =>
        simp only [evalLoopContAutoHLLC?] at h
        split at h <;> try contradiction
        rename_i res hrest
        injection h with hEq
        rcases hEq with ⟨rfl, rfl⟩
        exact .consPanic (ih hrest)
      | ret =>
        simp only [evalLoopContAutoHLLC?] at h
        split at h <;> try contradiction
        rename_i res hrest
        injection h with hEq
        rcases hEq with ⟨rfl, rfl⟩
        exact .consReturn (ih hrest)
      | unit => simp [evalLoopContAutoHLLC?] at h

theorem symEvalContHLLC_of_evalContAutoHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {eval : State → Stmt → List HLLC.Expr → Option (List (Outcome × State) × HLLC.Expr)}
    {evalAuto : State → Stmt → Option (List (Outcome × State))}
    (heval : ∀ Ω s K S e, eval Ω s K = some (S, e) → SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {K K₀ : List HLLC.Expr}
    (h : evalContAutoHLLC? eval evalAuto S₀ s₁ K = some (S, K₀)) :
    SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀ := by
  induction S₀ generalizing S K K₀ with
  | nil =>
    cases K with
    | nil =>
      simp only [evalContAutoHLLC?, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact .nil s₁
    | cons _ _ => simp [evalContAutoHLLC?] at h
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    simp only [evalContAutoHLLC?] at h
    split at h
    · rename_i hr
      have hr_eq : r = .unit := eq_of_beq hr
      subst hr_eq
      split at h <;> try contradiction
      rename_i S₁ _
      split at h <;> try contradiction
      rename_i S₁' k_unit S_rest K₀_rest h₁ hrest
      injection h with hEq
      rcases hEq with ⟨rfl, rfl⟩
      have hK : K = (K.take S₁.length) ++ (K.drop S₁.length) := (List.take_append_drop S₁.length K).symm
      rw [hK]
      exact .consUnit (heval Ω s₁ (K.take S₁.length) S₁' k_unit h₁) (ih hrest)
    · rename_i hr
      have hr_ne : r ≠ .unit := fun hEq => by subst hEq; simp at hr
      cases K with
      | nil => simp at h
      | cons k ks =>
        simp only at h
        split at h <;> try contradiction
        rename_i S_rest K₀_rest hrest
        injection h with hEq
        rcases hEq with ⟨rfl, rfl⟩
        exact .consNonUnit hr_ne (ih hrest)



/-! ## Multi-Path Evaluator with HLLC Translation (`evalStmtAutoHLLC?`) -/

/-- Helper to evaluate a symbolic function call step with HLLC functional translation. -/
def evalCallHLLC? (prog : Prog) (Ω : State) (dest : Place) (fnName : FunName)
    (args : List Operand) (K : List HLLC.Expr) : Option (List (Outcome × State) × HLLC.Expr) :=
  match stepCall? prog Ω dest fnName args with
  | some Ω' =>
    match K with
    | [k] => some ([(.unit, Ω')], buildCallExpr Ω dest.rootVar fnName args (callBackVars prog Ω fnName args) k)
    | _ => none
  | none => none

theorem symEvalStmtHLLC_call_of_evalCallHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {dest : Place} {fnName : FunName} {args : List Operand} {K : List HLLC.Expr}
    {res : List (Outcome × State) × HLLC.Expr}
    (h : evalCallHLLC? prog Ω dest fnName args K = some res) :
    SymEvalStmtHLLC prog prog_hllc Ω (.call dest fnName args) res.1 K res.2 := by
  simp only [evalCallHLLC?] at h
  split at h <;> try contradiction
  rename_i Ω' hstep
  cases K with
  | nil => simp at h
  | cons k ks =>
    cases ks with
    | nil =>
      injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      exact symEvalStmtHLLC_call_of_stepCall? hstep
    | cons _ _ => simp at h

theorem symEvalStmtHLLC_ite_symbolic {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt}
    {S₀ S₁ : List (Outcome × State)} {K : List HLLC.Expr} {e₀ e₁ : HLLC.Expr} {n : Nat}
    (hcond : EvalOp .llbcSharp Ω op v Ω')
    (hsym : v.stripLoans = .sym σ .bool)
    (hlen : S₀.length = n)
    (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .true) s₀ S₀ (K.take n) e₀)
    (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .false) s₁ S₁ (K.drop n) e₁) :
    SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) (S₀ ++ S₁) K
      (.ite (translateOperand Ω op) e₀ e₁) := by
  have hK : K = (K.take n) ++ (K.drop n) := (List.take_append_drop n K).symm
  subst hlen
  rw [hK]
  exact .ifSymbolic hcond hsym heval₀ heval₁

theorem symEvalStmtHLLC_matchSum_symbolic {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
    {S₀ S₁ : List (Outcome × State)} {K : List HLLC.Expr} {e₀ e₁ : HLLC.Expr} {n : Nat}
    (hread : ReadPlace Ω .imm p v)
    (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (hlen : S₀.length = n)
    (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ (K.take n) e₀)
    (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ (K.drop n) e₁) :
    SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) K
      (.matchSum (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁) := by
  have hK : K = (K.take n) ++ (K.drop n) := (List.take_append_drop n K).symm
  subst hlen
  rw [hK]
  exact .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁

theorem symEvalStmtHLLC_loopFixpoint_helper {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω₀ Ω_inv : State} {body : Stmt} {S_body S : List (Outcome × State)}
    {p : Var} {m : Nat} {e_body : HLLC.Expr} {K K_exit : List HLLC.Expr}
    (hinit : StateRel Ω₀ Ω_inv)
    (hbody : SymEvalStmtHLLC prog prog_hllc Ω_inv body S_body
      (makeLoopBodyContinuations p m S_body (S_body.filter (fun (r, _) => r != Outcome.cont 0))) e_body)
    (hinv : ∀ r Ω', (r, Ω') ∈ S_body → (r = .cont 0 ∧ StateRel Ω' Ω_inv) ∨
      (r, Ω') ∈ S_body.filter (fun (r, _) => r != Outcome.cont 0))
    (hloop : SymEvalLoopContHLLC prog prog_hllc (S_body.filter (fun (r, _) => r != Outcome.cont 0)) body S K K_exit) :
    SymEvalStmtHLLC prog prog_hllc Ω₀ (.loop body) S K
      (.letIn "_exit" (.loop (.var p) p e_body) (matchExit (.var "_exit") (bindExitVars p K 0))) :=
  .loopFixpoint hinit hbody hinv (fun _ _ h => (List.mem_filter.mp h).1) hloop rfl

theorem symEvalStmtHLLC_seq_helper {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {s₀ s₁ : Stmt} {S₀ S₀' S : List (Outcome × State)}
    {K₀ K : List HLLC.Expr} {e₀ : HLLC.Expr}
    (heval₀ : SymEvalStmtHLLC prog prog_hllc Ω s₀ S₀' K₀ e₀)
    (hS : S₀' = S₀)
    (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀) :
    SymEvalStmtHLLC prog prog_hllc Ω (.seq s₀ s₁) S K e₀ := by
  subst hS
  exact .seq heval₀ hcont

theorem symEvalStmtHLLC_reorg_step {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω₀ Ω₁ : State} {step : ReorgStep} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (hstep : runReorgStep? Ω₀ step = some Ω₁)
    (heval : SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e) :
    SymEvalStmtHLLC prog prog_hllc Ω₀ s S K (applyReorgStepHLLC Ω₀ step e) :=
  .reorg (reorgHLLC_of_runReorgStep? hstep) heval

theorem symEvalStmtHLLC_assign_step {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {p : Place} {rv : Rval} {K : List HLLC.Expr}
    {res : List (Outcome × State) × HLLC.Expr}
    (hstep : stepAssign? Ω p rv = some Ω')
    (hK : (match K with
          | [k] => some ([(.unit, Ω')], .letIn p.rootVar (translatePlaceUpdate Ω p (translateRval Ω rv)) k)
          | _ => none) = some res) :
    SymEvalStmtHLLC prog prog_hllc Ω (.assign p rv) res.1 K res.2 := by
  cases K with
  | nil => simp at hK
  | cons k ks =>
    cases ks with
    | nil =>
      injection hK with hEq; rcases hEq with ⟨rfl, rfl⟩
      exact symEvalStmtHLLC_assign_of_stepAssign? hstep
    | cons _ _ => simp at hK

theorem symEvalStmtHLLC_output_step {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω Ω' : State} {p : Place} {K : List HLLC.Expr}
    {res : List (Outcome × State) × HLLC.Expr}
    (hstep : stepOutput? Ω p = some Ω')
    (hK : (match K with | [k] => some ([(.unit, Ω')], k) | _ => none) = some res) :
    SymEvalStmtHLLC prog prog_hllc Ω (.output p) res.1 K res.2 := by
  cases K with
  | nil => simp at hK
  | cons k ks =>
    cases ks with
    | nil =>
      injection hK with hEq; rcases hEq with ⟨rfl, rfl⟩
      exact symEvalStmtHLLC_output_of_stepOutput? hstep
    | cons _ _ => simp at hK

/-- Multi-path symbolic statement evaluator computing the elaborated HLLC expression alongside branches. -/
def evalStmtAutoHLLC? (fixedAbs : List AbsId) :
    Nat → Prog → HLLC.Prog → State → Stmt → List HLLC.Expr → Option (List (Outcome × State) × HLLC.Expr)
  | 0, _, _, _, _, _ => none
  | fuel + 1, prog, prog_hllc, Ω, s, K =>
    match s with
    | .skip => match K with | [k] => some ([(.unit, Ω)], k) | _ => none
    | .panic => match K with | [_] => some ([(.panic, Ω)], .panic) | _ => none
    | .brk i => match K with | [k] => some ([(.brk i, Ω)], k) | _ => none
    | .cont i => match K with | [k] => some ([(.cont i, Ω)], k) | _ => none
    | .ret =>
      match pickReorgForStmt? fixedAbs Ω .ret with
      | some step => match runReorgStep? Ω step with
        | some Ω₁ =>
          match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ .ret K with
          | some (S', e') => some (S', applyReorgStepHLLC Ω step e')
          | none => none
        | none => match K with | [k] => some ([(.ret, Ω)], k) | _ => none
      | none => match K with | [k] => some ([(.ret, Ω)], k) | _ => none
    | .seq s₀ s₁ =>
      match evalStmtAuto? fixedAbs fuel prog Ω s₀ with
      | some S₀ =>
        match evalContAutoHLLC? (evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc)
                                (evalStmtAuto? fixedAbs fuel prog) S₀ s₁ K with
        | some (S, K₀) => match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s₀ K₀ with
          | some (S₀', e₀) => if decide (branchListBeq S₀' S₀) then some (S, e₀) else none
          | none => none
        | none => none
      | none => none
    | .assign p rv =>
      match stepAssign? Ω p rv with
      | some Ω' => match K with
        | [k] =>
          let expr := .letIn p.rootVar (translatePlaceUpdate Ω p (translateRval Ω rv)) k
          some ([(.unit, Ω')], expr)
        | _ => none
      | none => match pickReorgForStmt? fixedAbs Ω (.assign p rv) with
        | some step => match runReorgStep? Ω step with
          | some Ω₁ =>
            match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ (.assign p rv) K with
            | some (S', e') => some (S', applyReorgStepHLLC Ω step e')
            | none => none
          | none => none
        | none => none
    | .output p =>
      match stepOutput? Ω p with
      | some Ω' => match K with | [k] => some ([(.unit, Ω')], k) | _ => none
      | none => match pickReorgForStmt? fixedAbs Ω (.output p) with
        | some step => match runReorgStep? Ω step with
          | some Ω₁ =>
            match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ (.output p) K with
            | some (S', e') => some (S', applyReorgStepHLLC Ω step e')
            | none => none
          | none => none
        | none => none
    | .call dest fnName args =>
      match evalCallHLLC? prog Ω dest fnName args K with
      | some res => some res
      | none => match pickReorgForStmt? fixedAbs Ω (.call dest fnName args) with
        | some step => match runReorgStep? Ω step with
          | some Ω₁ =>
            match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ (.call dest fnName args) K with
            | some (S', e') => some (S', applyReorgStepHLLC Ω step e')
            | none => none
          | none => none
        | none => none
    | .ite cond s₀ s₁ =>
      match evalOp? Ω Ω.nextSym cond with
      | some (v, Ω') => match v with
        | .lit (.bool Bool.true) => evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω' s₀ K
        | .lit (.bool Bool.false) => evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω' s₁ K
        | _ => match v.stripLoans with
          | .sym σ .bool => match evalStmtAuto? fixedAbs fuel prog (Ω'.substSymFast σ .true) s₀ with
            | some S₀ =>
              let K₀ := K.take S₀.length; let K₁ := K.drop S₀.length
              match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω'.substSymFast σ .true) s₀ K₀,
                    evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω'.substSymFast σ .false) s₁ K₁ with
              | some (S₀', e₀), some (S₁', e₁) =>
                if decide (S₀'.length == S₀.length) then some (S₀' ++ S₁', .ite (translateOperand Ω cond) e₀ e₁) else none
              | _, _ => none
            | none => none
          | _ => none
      | none => match pickReorgForStmt? fixedAbs Ω (.ite cond s₀ s₁) with
        | some step => match runReorgStep? Ω step with
          | some Ω₁ =>
            match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ (.ite cond s₀ s₁) K with
            | some (S', e') => some (S', applyReorgStepHLLC Ω step e')
            | none => none
          | none => none
        | none => none
    | .matchSum p s₀ s₁ =>
      match readPlace? Ω .imm p with
      | some v => match v.stripLoans with
        | .left _ _ => evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s₀ K
        | .right _ _ => evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s₁ K
        | .sym σ (.sum τ₀ τ₁) =>
          let σ₀ := Ω.nextSym; let σ₁ := Ω.nextSym + 1
          if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ then
            match evalStmtAuto? fixedAbs fuel prog (Ω.substSymFast σ (.left (.sym σ₀ τ₀) τ₁)) s₀ with
            | some S₀ =>
              let K₀ := K.take S₀.length; let K₁ := K.drop S₀.length
              match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω.substSymFast σ (.left (.sym σ₀ τ₀) τ₁)) s₀ K₀,
                    evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω.substSymFast σ (.right (.sym σ₁ τ₁) τ₀)) s₁ K₁ with
              | some (S₀', e₀), some (S₁', e₁) =>
                if decide (S₀'.length == S₀.length) then some (S₀' ++ S₁', .matchSum (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁) else none
              | _, _ => none
            | none => none
          else none
        | _ => match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) with
          | some step => match runReorgStep? Ω step with
            | some Ω₁ =>
              match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ (.matchSum p s₀ s₁) K with
              | some (S', e') => some (S', applyReorgStepHLLC Ω step e')
              | none => none
            | none => none
          | none => none
      | none => match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) with
        | some step => match runReorgStep? Ω step with
          | some Ω₁ =>
            match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω₁ (.matchSum p s₀ s₁) K with
            | some (S', e') => some (S', applyReorgStepHLLC Ω step e')
            | none => none
          | none => none
        | none => none
    | .loop body =>
      match (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (id, v) =>
        match id, v with | .var p, .borrowMut ℓ_cur v₀ => some (p, ℓ_cur, v₀) | _, _ => none) with
      | some (p, ℓ_cur, v₀) =>
        let τ := v₀.ty; let invInfo := pickLoopInvariant fixedAbs Ω p ℓ_cur v₀
        let abs_inv := invInfo.1; let ℓ_inv := invInfo.2.1; let steps_init := invInfo.2.2
        match runStateRelSteps? Ω steps_init with
        | some Ω_inv => match evalStmtAuto? fixedAbs fuel prog Ω_inv body with
          | some S_body =>
            let abs_tmp := Ω_inv.nextAbsId
            let cont_branches := S_body.filter (fun (r, _) => r == Outcome.cont 0)
            let exit_branches := S_body.filter (fun (r, _) => r != Outcome.cont 0)
            let checkContBranch : Outcome × State → Bool := fun (_, Ω_body) =>
              let u_mut := ((Iris.Std.FiniteMap.toList (M := StateF) Ω_body.env).findSome? (fun (id, v) =>
                match id, v with | Ident.unnamed u, .borrowMut _ (.loanMut _ _) => some u | _, _ => none)).getD 0
              let ℓ_step := match Ω_body (.var p) with | some (.borrowMut ℓ' _) => ℓ' | _ => ℓ_inv + 1
              let clearSteps : List StateRelStep :=
                (Iris.Std.FiniteMap.toList (M := StateF) Ω_inv.env).filterMap (fun (id, v) =>
                  match id, v with | .var x, .bot τ_x => if x != p && Ω_body (.var x) != some (.bot τ_x) then some (StateRelStep.clearVar x τ_x) else none | _, _ => none)
              let steps_inv : List StateRelStep :=
                [.anonMutBorMutLoanToAbs u_mut abs_tmp] ++ clearSteps ++
                [.eraseAllAnons, .mergeMutCancel abs_inv abs_tmp abs_inv ℓ_inv τ,
                 .reborrowMutBorAbs (.id (.var p)) ℓ_inv abs_tmp,
                 .mergeMutCancel abs_inv abs_tmp abs_inv ℓ_step τ,
                 .toSym (.step (.id (.var p)) .borrowMut) 0 τ]
              checkStateRelToTarget Ω_body steps_inv Ω_inv
            if cont_branches.all checkContBranch then
              let m := exit_branches.length
              let K_body := makeLoopBodyContinuations p m S_body exit_branches
              match evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω_inv body K_body with
              | some (S_body', e_body) =>
                if decide (branchListBeq S_body' S_body) then
                  match evalLoopContAutoHLLC? exit_branches K with
                  | some (S, _) => some (S, .letIn "_exit" (.loop (.var p) p e_body) (matchExit (.var "_exit") (bindExitVars p K 0)))
                  | none => none
                else none
              | none => none
            else none
          | none => none
        | none => none
      | none => none

theorem symEvalStmtHLLC_ite_case {fixedAbs : List AbsId} {fuel : Nat}
    {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {cond : Operand} {s₀ s₁ : Stmt} {K : List HLLC.Expr}
    {S : List (Outcome × State)} {e : HLLC.Expr}
    (ih : ∀ {Ω s K S e}, evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s K = some (S, e) → SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (h : evalStmtAutoHLLC? fixedAbs (fuel + 1) prog prog_hllc Ω (.ite cond s₀ s₁) K = some (S, e)) :
    SymEvalStmtHLLC prog prog_hllc Ω (.ite cond s₀ s₁) S K e := by
  simp only [evalStmtAutoHLLC?] at h
  split at h
  · rename_i v Ω' hcond
    split at h
    · exact .ifTrue (evalOp_of_evalOp? hcond) (ih h)
    · exact .ifFalse (evalOp_of_evalOp? hcond) (ih h)
    · split at h <;> try contradiction
      rename_i σ hstrip
      split at h <;> try contradiction
      rename_i S₀ hs₀
      generalize hres₀ : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω'.substSymFast σ Val.true) s₀ (K.take S₀.length) = res₀ at h
      generalize hres₁ : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω'.substSymFast σ Val.false) s₁ (K.drop S₀.length) = res₁ at h
      cases res₀ with
      | none => contradiction
      | some r₀ =>
        rcases r₀ with ⟨S₀', e₀⟩
        cases res₁ with
        | none => contradiction
        | some r₁ =>
          rcases r₁ with ⟨S₁', e₁⟩
          dsimp only at h
          split at h <;> try contradiction
          rename_i hlen
          injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
          have hs₀' := ih hres₀
          have hs₁' := ih hres₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact symEvalStmtHLLC_ite_symbolic (evalOp_of_evalOp? hcond) hstrip
            (decide_eq_true_eq.mp hlen) hs₀' hs₁'
  · split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i Ω₁ hreorg
    split at h <;> try contradiction
    rename_i res heval_next
    injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
    exact symEvalStmtHLLC_reorg_step hreorg (ih heval_next)

theorem symEvalStmtHLLC_matchSum_case {fixedAbs : List AbsId} {fuel : Nat}
    {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {p : Place} {s₀ s₁ : Stmt} {K : List HLLC.Expr}
    {S : List (Outcome × State)} {e : HLLC.Expr}
    (ih : ∀ {Ω s K S e}, evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s K = some (S, e) → SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (h : evalStmtAutoHLLC? fixedAbs (fuel + 1) prog prog_hllc Ω (.matchSum p s₀ s₁) K = some (S, e)) :
    SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) S K e := by
  simp only [evalStmtAutoHLLC?] at h
  split at h
  · rename_i v hrd
    split at h <;> try contradiction
    · rename_i v' τ₁ hstrip
      exact .matchSum (readPlace_of_readPlace? hrd) (Or.inl ⟨v', τ₁, hstrip, rfl⟩) (ih h)
    · rename_i v' τ₀ hstrip
      exact .matchSum (readPlace_of_readPlace? hrd) (Or.inr ⟨v', τ₀, hstrip, rfl⟩) (ih h)
    · rename_i σ τ₀ τ₁ hstrip
      split at h <;> try contradiction
      rename_i hfresh
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfresh
      split at h <;> try contradiction
      rename_i S₀ hs₀
      generalize hres₀ : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω.substSymFast σ ((Val.sym Ω.nextSym τ₀).left τ₁)) s₀ (K.take S₀.length) = res₀ at h
      generalize hres₁ : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc (Ω.substSymFast σ ((Val.sym (Ω.nextSym + 1) τ₁).right τ₀)) s₁ (K.drop S₀.length) = res₁ at h
      cases res₀ with
      | none => contradiction
      | some r₀ =>
        rcases r₀ with ⟨S₀', e₀⟩
        cases res₁ with
        | none => contradiction
        | some r₁ =>
          rcases r₁ with ⟨S₁', e₁⟩
          dsimp only at h
          split at h <;> try contradiction
          rename_i hlen
          injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
          have hs₀' := ih hres₀
          have hs₁' := ih hres₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact symEvalStmtHLLC_matchSum_symbolic (readPlace_of_readPlace? hrd) hstrip
            (State.freshSym_of_hasSym_false hfresh.1) (State.freshSym_of_hasSym_false hfresh.2)
            (decide_eq_true_eq.mp hlen) hs₀' hs₁'
    · split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i Ω₁ hreorg
      split at h <;> try contradiction
      rename_i res heval_next
      injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
      exact symEvalStmtHLLC_reorg_step hreorg (ih heval_next)
  · split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i Ω₁ hreorg
    split at h <;> try contradiction
    rename_i res heval_next
    injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
    exact symEvalStmtHLLC_reorg_step hreorg (ih heval_next)

theorem symEvalStmtHLLC_loop_case {fixedAbs : List AbsId} {fuel : Nat}
    {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {body : Stmt} {K : List HLLC.Expr}
    {S : List (Outcome × State)} {e : HLLC.Expr}
    (ih : ∀ {Ω s K S e}, evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s K = some (S, e) → SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (h : evalStmtAutoHLLC? fixedAbs (fuel + 1) prog prog_hllc Ω (.loop body) K = some (S, e)) :
    SymEvalStmtHLLC prog prog_hllc Ω (.loop body) S K e := by
  simp only [evalStmtAutoHLLC?] at h
  split at h <;> try contradiction
  rename_i p ℓ_cur v₀ _
  split at h <;> try contradiction
  rename_i Ω_inv hinit
  split at h <;> try contradiction
  rename_i S_body hbody
  split at h <;> try contradiction
  rename_i hcont_ok
  generalize hbody_hllc : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω_inv body
      (makeLoopBodyContinuations p (S_body.filter (fun (r, _) => r != Outcome.cont 0)).length S_body (S_body.filter (fun (r, _) => r != Outcome.cont 0))) = res_body at h
  cases res_body with
  | none => contradiction
  | some r_body =>
    rcases r_body with ⟨S_body', e_body⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbeq
    have hbeq_eq : S_body' = S_body := branchList_eq_of_beq (decide_eq_true_eq.mp hbeq)
    subst hbeq_eq
    generalize hloop : evalLoopContAutoHLLC? (S_body'.filter (fun (r, _) => r != Outcome.cont 0)) K = res_loop at h
    cases res_loop with
    | none => contradiction
    | some r_loop =>
      rcases r_loop with ⟨S_loop, K_exit⟩
      dsimp only at h
      injection h with hEq
      injection hEq with hS he
      subst hS; subst he
      exact symEvalStmtHLLC_loopFixpoint_helper (stateRel_of_runStateRelSteps? hinit)
        (ih hbody_hllc)
        (by
          intro r Ω' hmem
          by_cases hr : (r == Outcome.cont 0)
          · have hr_eq : r = Outcome.cont 0 := eq_of_beq hr
            subst hr_eq
            have hmem_cont : (Outcome.cont 0, Ω') ∈ S_body'.filter (fun (r, _) => r == Outcome.cont 0) :=
              List.mem_filter.mpr ⟨hmem, by simp⟩
            have hrel := List.all_eq_true.mp hcont_ok (Outcome.cont 0, Ω') hmem_cont
            exact Or.inl ⟨rfl, stateRel_of_checkStateRelToTarget hrel⟩
          · have hr_bne : (r != Outcome.cont 0) = Bool.true := by
              simp only [bne, hr, Bool.not_false]
            exact Or.inr (List.mem_filter.mpr ⟨hmem, hr_bne⟩))
        (symEvalLoopContHLLC_of_evalLoopContAutoHLLC? hloop)

theorem symEvalStmtHLLC_seq_case {fixedAbs : List AbsId} {fuel : Nat}
    {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {s₀ s₁ : Stmt} {K : List HLLC.Expr}
    {S : List (Outcome × State)} {e : HLLC.Expr}
    (ih : ∀ {Ω s K S e}, evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s K = some (S, e) → SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (h : evalStmtAutoHLLC? fixedAbs (fuel + 1) prog prog_hllc Ω (.seq s₀ s₁) K = some (S, e)) :
    SymEvalStmtHLLC prog prog_hllc Ω (.seq s₀ s₁) S K e := by
  simp only [evalStmtAutoHLLC?] at h
  split at h <;> try contradiction
  rename_i S₀ hs₀
  generalize heval_cont : evalContAutoHLLC? (evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc)
                            (evalStmtAuto? fixedAbs fuel prog) S₀ s₁ K = res_cont at h
  cases res_cont with
  | none => contradiction
  | some r_cont =>
    rcases r_cont with ⟨S_cont, K₀⟩
    dsimp only at h
    generalize heval₀ : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s₀ K₀ = res₀ at h
    cases res₀ with
    | none => contradiction
    | some r₀ =>
      rcases r₀ with ⟨S₀', e₀⟩
      dsimp only at h
      split at h <;> try contradiction
      rename_i hbeq
      have hS : S₀' = S₀ := branchList_eq_of_beq (decide_eq_true_eq.mp hbeq)
      injection h with hEq
      injection hEq with hS_res he_res
      subst hS_res; subst he_res
      exact symEvalStmtHLLC_seq_helper (ih heval₀) hS
        (symEvalContHLLC_of_evalContAutoHLLC? (fun _ _ _ _ _ h' => ih h') heval_cont)

theorem symEvalStmtHLLC_of_evalStmtAutoHLLC? {fixedAbs : List AbsId} {fuel : Nat}
    {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {s : Stmt} {K : List HLLC.Expr}
    {S : List (Outcome × State)} {e : HLLC.Expr}
    (h : evalStmtAutoHLLC? fixedAbs fuel prog prog_hllc Ω s K = some (S, e) := by decide) :
    SymEvalStmtHLLC prog prog_hllc Ω s S K e := by
  induction fuel generalizing Ω s K S e with
  | zero => simp [evalStmtAutoHLLC?] at h
  | succ fuel ih =>
    cases s with
    | skip =>
      simp only [evalStmtAutoHLLC?] at h
      cases K with
      | nil => contradiction
      | cons k ks =>
        cases ks with
        | nil =>
          injection h with hEq; injection hEq with hS he; subst hS; subst he
          exact .skip Ω k
        | cons _ _ => contradiction
    | panic =>
      simp only [evalStmtAutoHLLC?] at h
      cases K with
      | nil => contradiction
      | cons k ks =>
        cases ks with
        | nil =>
          injection h with hEq; injection hEq with hS he; subst hS; subst he
          exact .panic Ω k
        | cons _ _ => contradiction
    | brk i =>
      simp only [evalStmtAutoHLLC?] at h
      cases K with
      | nil => contradiction
      | cons k ks =>
        cases ks with
        | nil =>
          injection h with hEq; injection hEq with hS he; subst hS; subst he
          exact .brk Ω i k
        | cons _ _ => contradiction
    | cont i =>
      simp only [evalStmtAutoHLLC?] at h
      cases K with
      | nil => contradiction
      | cons k ks =>
        cases ks with
        | nil =>
          injection h with hEq; injection hEq with hS he; subst hS; subst he
          exact .cont Ω i k
        | cons _ _ => contradiction
    | ret =>
      simp only [evalStmtAutoHLLC?] at h
      split at h
      · rename_i step _
        split at h
        · rename_i Ω₁ hstep
          split at h <;> try contradiction
          rename_i res heval_next
          injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
          exact symEvalStmtHLLC_reorg_step hstep (ih heval_next)
        · cases K with
          | nil => contradiction
          | cons k ks =>
            cases ks with
            | nil =>
              injection h with hEq; injection hEq with hS he; subst hS; subst he
              exact .ret Ω k
            | cons _ _ => contradiction
      · cases K with
        | nil => contradiction
        | cons k ks =>
          cases ks with
          | nil =>
            injection h with hEq; injection hEq with hS he; subst hS; subst he
            exact .ret Ω k
          | cons _ _ => contradiction
    | seq s₀ s₁ =>
      exact symEvalStmtHLLC_seq_case ih h
    | assign p rv =>
      simp only [evalStmtAutoHLLC?] at h
      split at h
      · rename_i Ω' hstep
        exact symEvalStmtHLLC_assign_step hstep h
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        split at h <;> try contradiction
        rename_i res heval_next
        injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
        exact symEvalStmtHLLC_reorg_step hreorg (ih heval_next)
    | output p =>
      simp only [evalStmtAutoHLLC?] at h
      split at h
      · rename_i Ω' hstep
        exact symEvalStmtHLLC_output_step hstep h
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        split at h <;> try contradiction
        rename_i res heval_next
        injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
        exact symEvalStmtHLLC_reorg_step hreorg (ih heval_next)
    | call dest fnName args =>
      simp only [evalStmtAutoHLLC?] at h
      split at h
      · rename_i res hcall
        injection h with hEq; subst hEq
        exact symEvalStmtHLLC_call_of_evalCallHLLC? hcall
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        split at h <;> try contradiction
        rename_i res heval_next
        injection h with hEq; rcases hEq with ⟨rfl, rfl⟩
        exact symEvalStmtHLLC_reorg_step hreorg (ih heval_next)
    | ite cond s₀ s₁ =>
      exact symEvalStmtHLLC_ite_case ih h
    | matchSum p s₀ s₁ =>
      exact symEvalStmtHLLC_matchSum_case ih h
    | loop body =>
      exact symEvalStmtHLLC_loop_case ih h

/-- Translate a function body into an HLLC expression using symbolic execution. -/
def translateFunDeclBody? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl)
    (absIds : List AbsId) (Ω₀ : State) (fuel : Nat := 200) :
    Option (List (Outcome × State) × List HLLC.Expr × HLLC.Expr) :=
  match evalStmtAuto? absIds fuel prog Ω₀ fd.body with
  | some S =>
    let K := makeFunBodyContinuations fd S
    match evalStmtAutoHLLC? absIds fuel prog prog_hllc Ω₀ fd.body K with
    | some (S', e) =>
      if decide (branchListBeq S' S) then some (S, K, e) else none
    | none => none
  | none => none

theorem symEvalStmtHLLC_of_translateFunDeclBody? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {absIds : List AbsId} {Ω₀ : State} {fuel : Nat}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : translateFunDeclBody? prog prog_hllc fd absIds Ω₀ fuel = some (S, K, e)) :
    SymEvalStmtHLLC prog prog_hllc Ω₀ fd.body S K e := by
  simp only [translateFunDeclBody?] at h
  split at h <;> try contradiction
  rename_i S_auto h_auto
  generalize heval_hllc : evalStmtAutoHLLC? absIds fuel prog prog_hllc Ω₀ fd.body (makeFunBodyContinuations fd S_auto) = res_hllc at h
  cases res_hllc with
  | none => contradiction
  | some r_hllc =>
    rcases r_hllc with ⟨S', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbeq
    have hS : S' = S_auto := branchList_eq_of_beq (decide_eq_true_eq.mp hbeq)
    subst hS
    injection h with hEq
    injection hEq with hS_res h_rest
    injection h_rest with hK_res he_res
    subst hS_res; subst hK_res; subst he_res
    exact symEvalStmtHLLC_of_evalStmtAutoHLLC? heval_hllc

theorem continuations_of_translateFunDeclBody? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {absIds : List AbsId} {Ω₀ : State} {fuel : Nat}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : translateFunDeclBody? prog prog_hllc fd absIds Ω₀ fuel = some (S, K, e)) :
    K = makeFunBodyContinuations fd S := by
  simp only [translateFunDeclBody?] at h
  split at h <;> try contradiction
  rename_i S_auto h_auto
  generalize heval_hllc : evalStmtAutoHLLC? absIds fuel prog prog_hllc Ω₀ fd.body (makeFunBodyContinuations fd S_auto) = res_hllc at h
  cases res_hllc with
  | none => contradiction
  | some r_hllc =>
    rcases r_hllc with ⟨S', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    injection h with hEq
    injection hEq with hS_res h_rest
    injection h_rest with hK_res he_res
    subst hS_res; subst hK_res
    rfl



/-- Translate an LLBC type to an HLLC type (erasing borrow references). -/
def translateTy : Ty → HLLC.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (translateTy τ₀) (translateTy τ₁)
  | .sum τ₀ τ₁ => .sum (translateTy τ₀) (translateTy τ₁)
  | .ref _ τ => translateTy τ
  | .refMut _ τ => translateTy τ

/-- Synthesize the translated HLLC function declaration for a parameterless function `fd` (e.g. `main`). -/
def synthesizeFunDeclNoParamsHLLC? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option (HLLC.FunDecl × List (Outcome × State) × List HLLC.Expr) :=
  if fd.params.isEmpty && decide fd.regions.Nodup &&
     decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) then
    let Ω₀ := fd.initStateNoParams
    match translateFunDeclBody? prog prog_hllc fd fd.regions Ω₀ fuel with
    | some (S, K, e) =>
      if S.all (checkBranchNoExtBorrow fd Ω₀) then
        some ({ name := fd.name, params := [], retTy := translateTy fd.retTy, body := e }, S, K)
      else none
    | none => none
  else none

theorem borrowChecksHLLC_of_synthesizeFunDeclNoParamsHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {S : List (Outcome × State)} {K : List HLLC.Expr} {fuel : Nat}
    (h : synthesizeFunDeclNoParamsHLLC? prog prog_hllc fd fuel = some (fd_hllc, S, K)) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclNoParamsHLLC?] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hparams, hnodup⟩, hnodupVars⟩
  generalize htrans : translateFunDeclBody? prog prog_hllc fd fd.regions fd.initStateNoParams fuel = res at h
  cases res with
  | none => contradiction
  | some r_trans =>
    rcases r_trans with ⟨S', K', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbranches
    simp only [List.all_eq_true] at hbranches
    injection h with hEq
    injection hEq with hfd_res h_rest
    injection h_rest with hS_res hK_res
    subst hfd_res; subst hS_res; subst hK_res
    refine ⟨fd.regions, fun _ => [], [], fd.initStateNoParams, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
    · exact InitSym.of_no_params hparams hnodup hnodupVars
    · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
    · intro res hres
      exact branch_ok_of_checkBranchNoExtBorrow (hbranches res hres)

/-- Synthesize the translated HLLC function declaration for a parameterless function `fd` (e.g. `main`). -/
def translateFunDeclNoParams? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match synthesizeFunDeclNoParamsHLLC? prog prog_hllc fd fuel with
  | some (fd_hllc, _, _) => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDeclNoParams? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDeclNoParams? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDeclNoParams?] at h
  generalize hsynth : synthesizeFunDeclNoParamsHLLC? prog prog_hllc fd fuel = res at h
  cases res with
  | none => contradiction
  | some r_synth =>
    rcases r_synth with ⟨fd_hllc', S, K⟩
    dsimp only at h
    injection h with h_fd
    subst h_fd
    exact borrowChecksHLLC_of_synthesizeFunDeclNoParamsHLLC? hsynth



/-- Synthesize the translated HLLC function declaration for a function `fd` with a single plain borrow-free parameter. -/
def synthesizeFunDeclOnePlainParamHLLC? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option (HLLC.FunDecl × List (Outcome × State) × List HLLC.Expr) :=
  match fd.params with
  | [(x, τ)] =>
    if !τ.hasBorrows && decide fd.regions.Nodup &&
       decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) then
      let Ω₀ := fd.initStateOnePlainParam τ
      match translateFunDeclBody? prog prog_hllc fd fd.regions Ω₀ fuel with
      | some (S, K, e) =>
        if S.all (checkBranchNoExtBorrow fd Ω₀) then
          some ({ name := fd.name, params := [(x, translateTy τ)], retTy := translateTy fd.retTy, body := e }, S, K)
        else none
      | none => none
    else none
  | _ => none

theorem borrowChecksHLLC_of_synthesizeFunDeclOnePlainParamHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {S : List (Outcome × State)} {K : List HLLC.Expr} {fuel : Nat}
    (h : synthesizeFunDeclOnePlainParamHLLC? prog prog_hllc fd fuel = some (fd_hllc, S, K)) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclOnePlainParamHLLC?] at h
  split at h <;> try contradiction
  rename_i x τ hparams
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hnoBor, hnodup⟩, hnodupVars⟩
  generalize htrans : translateFunDeclBody? prog prog_hllc fd fd.regions (fd.initStateOnePlainParam τ) fuel = res at h
  cases res with
  | none => contradiction
  | some r_trans =>
    rcases r_trans with ⟨S', K', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbranches
    simp only [List.all_eq_true] at hbranches
    injection h with hEq
    injection hEq with hfd_res h_rest
    injection h_rest with hS_res hK_res
    subst hfd_res; subst hS_res; subst hK_res
    refine ⟨fd.regions, fun _ => [], [.sym 0 τ], fd.initStateOnePlainParam τ, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
    · exact InitSym.of_one_plain_param hparams hnodup hnoBor hnodupVars
    · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
    · intro res hres
      exact branch_ok_of_checkBranchNoExtBorrow (hbranches res hres)

/-- Synthesize the translated HLLC function declaration for a function `fd` with a single plain borrow-free parameter. -/
def translateFunDeclOnePlainParam? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match synthesizeFunDeclOnePlainParamHLLC? prog prog_hllc fd fuel with
  | some (fd_hllc, _, _) => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDeclOnePlainParam? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDeclOnePlainParam? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDeclOnePlainParam?] at h
  generalize hsynth : synthesizeFunDeclOnePlainParamHLLC? prog prog_hllc fd fuel = res at h
  cases res with
  | none => contradiction
  | some r_synth =>
    rcases r_synth with ⟨fd_hllc', S, K⟩
    dsimp only at h
    injection h with h_fd
    subst h_fd
    exact borrowChecksHLLC_of_synthesizeFunDeclOnePlainParamHLLC? hsynth



/-- Synthesize the translated HLLC function declaration for `fn f<'0>(x: &'0 mut τ) -> ()`. -/
def synthesizeFunDeclOneRefMutUnitHLLC? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option (HLLC.FunDecl × List (Outcome × State) × List HLLC.Expr) :=
  match fd.regions, fd.params, fd.retTy with
  | [0], [(x, .refMut 0 τ)], .unit =>
    if !τ.hasBorrows &&
       decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) then
      let Ω₀ := fd.initStateOneRefMut τ
      match translateFunDeclBody? prog prog_hllc fd [0] Ω₀ fuel with
      | some (S, K, e) =>
        if S.all (checkBranchOneRefMutUnit fd x τ Ω₀) then
          some ({ name := fd.name, params := [(x, translateTy τ)], retTy := .pair .unit (.fn .unit (translateTy τ)), body := e }, S, K)
        else none
      | none => none
    else none
  | _, _, _ => none

theorem borrowChecksHLLC_of_synthesizeFunDeclOneRefMutUnitHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {S : List (Outcome × State)} {K : List HLLC.Expr} {fuel : Nat}
    (h : synthesizeFunDeclOneRefMutUnitHLLC? prog prog_hllc fd fuel = some (fd_hllc, S, K)) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclOneRefMutUnitHLLC?] at h
  split at h <;> try contradiction
  rename_i x τ hregs hparams hret
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨hnoBor, hnodupVars⟩
  generalize htrans : translateFunDeclBody? prog prog_hllc fd [0] (fd.initStateOneRefMut τ) fuel = res at h
  cases res with
  | none => contradiction
  | some r_trans =>
    rcases r_trans with ⟨S', K', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbranches
    simp only [List.all_eq_true] at hbranches
    injection h with hEq
    injection hEq with hfd_res h_rest
    injection h_rest with hS_res hK_res
    subst hfd_res; subst hS_res; subst hK_res
    refine ⟨[0], extOneRefMut τ, [.borrowMut 1 (.sym 0 τ)], fd.initStateOneRefMut τ, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
    · exact InitSym.of_one_refMut hregs hparams hnoBor hnodupVars
    · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
    · intro res hres
      have hbr := hbranches res hres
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

/-- Synthesize the translated HLLC function declaration for `fn f<'0>(x: &'0 mut τ) -> ()`. -/
def translateFunDeclOneRefMutUnit? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match synthesizeFunDeclOneRefMutUnitHLLC? prog prog_hllc fd fuel with
  | some (fd_hllc, _, _) => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDeclOneRefMutUnit? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDeclOneRefMutUnit? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDeclOneRefMutUnit?] at h
  generalize hsynth : synthesizeFunDeclOneRefMutUnitHLLC? prog prog_hllc fd fuel = res at h
  cases res with
  | none => contradiction
  | some r_synth =>
    rcases r_synth with ⟨fd_hllc', S, K⟩
    dsimp only at h
    injection h with h_fd
    subst h_fd
    exact borrowChecksHLLC_of_synthesizeFunDeclOneRefMutUnitHLLC? hsynth



/-- Synthesize the translated HLLC function declaration for `fn f<'0>(x: &'0 mut τ) -> &'0 τ_ret` (e.g. `freeze`). -/
def synthesizeFunDeclOneRefMutShrHLLC? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option (HLLC.FunDecl × List (Outcome × State) × List HLLC.Expr) :=
  match fd.regions, fd.params, fd.retTy with
  | [0], [(x, .refMut 0 τ)], .ref 0 τ_ret =>
    if !τ.hasBorrows &&
       decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) then
      let Ω₀ := fd.initStateOneRefMut τ
      match translateFunDeclBody? prog prog_hllc fd [0] Ω₀ fuel with
      | some (S, K, e) =>
        if S.all (checkBranchOneRefMutShr fd x τ τ_ret Ω₀) then
          some ({ name := fd.name, params := [(x, translateTy τ)],
                  retTy := .pair (translateTy τ_ret) (.fn .unit (translateTy τ)), body := e }, S, K)
        else none
      | none => none
    else none
  | _, _, _ => none

theorem borrowChecksHLLC_of_synthesizeFunDeclOneRefMutShrHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {S : List (Outcome × State)} {K : List HLLC.Expr} {fuel : Nat}
    (h : synthesizeFunDeclOneRefMutShrHLLC? prog prog_hllc fd fuel = some (fd_hllc, S, K)) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclOneRefMutShrHLLC?] at h
  split at h <;> try contradiction
  rename_i x τ τ_ret hregs hparams hret
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨hnoBor, hnodupVars⟩
  generalize htrans : translateFunDeclBody? prog prog_hllc fd [0] (fd.initStateOneRefMut τ) fuel = res at h
  cases res with
  | none => contradiction
  | some r_trans =>
    rcases r_trans with ⟨S', K', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbranches
    simp only [List.all_eq_true] at hbranches
    injection h with hEq
    injection hEq with hfd_res h_rest
    injection h_rest with hS_res hK_res
    subst hfd_res; subst hS_res; subst hK_res
    refine ⟨[0], extOneRefMut τ, [.borrowMut 1 (.sym 0 τ)], fd.initStateOneRefMut τ, S', K', e',
      InitSym.of_one_refMut hregs hparams hnoBor hnodupVars,
      symEvalStmtHLLC_of_translateFunDeclBody? htrans,
      continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
    intro res hres
    have hbr := hbranches res hres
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

/-- Synthesize the translated HLLC function declaration for `fn f<'0>(x: &'0 mut τ) -> &'0 τ_ret`. -/
def translateFunDeclOneRefMutShr? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match synthesizeFunDeclOneRefMutShrHLLC? prog prog_hllc fd fuel with
  | some (fd_hllc, _, _) => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDeclOneRefMutShr? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDeclOneRefMutShr? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDeclOneRefMutShr?] at h
  generalize hsynth : synthesizeFunDeclOneRefMutShrHLLC? prog prog_hllc fd fuel = res at h
  cases res with
  | none => contradiction
  | some r_synth =>
    rcases r_synth with ⟨fd_hllc', S, K⟩
    dsimp only at h
    injection h with h_fd
    subst h_fd
    exact borrowChecksHLLC_of_synthesizeFunDeclOneRefMutShrHLLC? hsynth



/-- Synthesize the translated HLLC function declaration for `choose<'0>(b: bool, x: &'0 mut int, y: &'0 mut int) -> &'0 mut int`. -/
def synthesizeFunDeclChooseHLLC? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option (HLLC.FunDecl × List (Outcome × State) × List HLLC.Expr) :=
  match fd.regions, fd.params, fd.retTy with
  | [0], [(b, .bool), (x, .refMut 0 .int), (y, .refMut 0 .int)], .refMut 0 .int =>
    if decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) then
      let Ω₀ := fd.initStateChoose
      match translateFunDeclBody? prog prog_hllc fd [0] Ω₀ fuel with
      | some (S, K, e) =>
        if S.all (checkBranchChoose fd x y Ω₀) then
          some ({ name := fd.name,
                  params := [(b, .bool), (x, .int), (y, .int)],
                  retTy := .pair .int (.fn .int (.pair .int .int)),
                  body := e }, S, K)
        else none
      | none => none
    else none
  | _, _, _ => none

theorem borrowChecksHLLC_of_synthesizeFunDeclChooseHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {S : List (Outcome × State)} {K : List HLLC.Expr} {fuel : Nat}
    (h : synthesizeFunDeclChooseHLLC? prog prog_hllc fd fuel = some (fd_hllc, S, K)) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclChooseHLLC?] at h
  split at h <;> try contradiction
  rename_i b x y hregs hparams hret
  split at h <;> try contradiction
  rename_i hnodupVars
  simp only [decide_eq_true_eq] at hnodupVars
  generalize htrans : translateFunDeclBody? prog prog_hllc fd [0] fd.initStateChoose fuel = res at h
  cases res with
  | none => contradiction
  | some r_trans =>
    rcases r_trans with ⟨S', K', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbranches
    simp only [List.all_eq_true] at hbranches
    injection h with hEq
    injection hEq with hfd_res h_rest
    injection h_rest with hS_res hK_res
    subst hfd_res; subst hS_res; subst hK_res
    refine ⟨[0], extChoose, paramValsChoose, fd.initStateChoose, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
    · exact InitSym.of_choose hregs hparams hnodupVars
    · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
    · intro res hres
      have hbr := hbranches res hres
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

/-- Synthesize the translated HLLC function declaration for `choose`. -/
def translateFunDeclChoose? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match synthesizeFunDeclChooseHLLC? prog prog_hllc fd fuel with
  | some (fd_hllc, _, _) => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDeclChoose? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDeclChoose? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDeclChoose?] at h
  generalize hsynth : synthesizeFunDeclChooseHLLC? prog prog_hllc fd fuel = res at h
  cases res with
  | none => contradiction
  | some r_synth =>
    rcases r_synth with ⟨fd_hllc', S, K⟩
    dsimp only at h
    injection h with h_fd
    subst h_fd
    exact borrowChecksHLLC_of_synthesizeFunDeclChooseHLLC? hsynth



/-- Synthesize the translated HLLC function declaration for `swap<'0, '1>(z: (&'0 mut int, &'1 mut int)) -> (&'1 mut int, &'0 mut int)`. -/
def synthesizeFunDeclSwapHLLC? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option (HLLC.FunDecl × List (Outcome × State) × List HLLC.Expr) :=
  match fd.regions, fd.params, fd.retTy with
  | [0, 1], [(z, .pair (.refMut 0 .int) (.refMut 1 .int))], .pair (.refMut 1 .int) (.refMut 0 .int) =>
    if decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) then
      let Ω₀ := fd.initStateSwap
      match translateFunDeclBody? prog prog_hllc fd [0, 1] Ω₀ fuel with
      | some (S, K, e) =>
        if S.all (checkBranchSwap fd Ω₀) then
          some ({ name := fd.name,
                  params := [(z, .pair .int .int)],
                  retTy := .pair (.pair .int .int) (.pair (.fn .int .int) (.fn .int .int)),
                  body := e }, S, K)
        else none
      | none => none
    else none
  | _, _, _ => none

theorem borrowChecksHLLC_of_synthesizeFunDeclSwapHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {S : List (Outcome × State)} {K : List HLLC.Expr} {fuel : Nat}
    (h : synthesizeFunDeclSwapHLLC? prog prog_hllc fd fuel = some (fd_hllc, S, K)) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclSwapHLLC?] at h
  split at h <;> try contradiction
  rename_i z hregs hparams hret
  split at h <;> try contradiction
  rename_i hnodupVars
  simp only [decide_eq_true_eq] at hnodupVars
  generalize htrans : translateFunDeclBody? prog prog_hllc fd [0, 1] fd.initStateSwap fuel = res at h
  cases res with
  | none => contradiction
  | some r_trans =>
    rcases r_trans with ⟨S', K', e'⟩
    dsimp only at h
    split at h <;> try contradiction
    rename_i hbranches
    simp only [List.all_eq_true] at hbranches
    injection h with hEq
    injection hEq with hfd_res h_rest
    injection h_rest with hS_res hK_res
    subst hfd_res; subst hS_res; subst hK_res
    refine ⟨[0, 1], extSwap, paramValsSwap, fd.initStateSwap, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
    · exact InitSym.of_swap hregs hparams hnodupVars
    · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
    · intro res hres
      have hbr := hbranches res hres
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

/-- Synthesize the translated HLLC function declaration for `swap`. -/
def translateFunDeclSwap? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match synthesizeFunDeclSwapHLLC? prog prog_hllc fd fuel with
  | some (fd_hllc, _, _) => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDeclSwap? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDeclSwap? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDeclSwap?] at h
  generalize hsynth : synthesizeFunDeclSwapHLLC? prog prog_hllc fd fuel = res at h
  cases res with
  | none => contradiction
  | some r_synth =>
    rcases r_synth with ⟨fd_hllc', S, K⟩
    dsimp only at h
    injection h with h_fd
    subst h_fd
    exact borrowChecksHLLC_of_synthesizeFunDeclSwapHLLC? hsynth



/-- Synthesize the translated HLLC function declaration for `fn f<'0>(x: &'0 τ) -> ...`. -/
def synthesizeFunDeclOneRefShrHLLC? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option (HLLC.FunDecl × List (Outcome × State) × List HLLC.Expr) :=
  match fd.regions, fd.params with
  | [0], [(x, .ref 0 τ)] =>
    if !τ.hasBorrows &&
       decide ((fd.retVar :: ((fd.params.map Prod.fst) ++ (fd.locals.map Prod.fst))).Nodup) then
      let Ω₀ := fd.initStateOneRefShr τ
      match translateFunDeclBody? prog prog_hllc fd [0] Ω₀ fuel with
      | some (S, K, e) =>
        match fd.retTy with
        | .ref 0 τ_ret =>
          if S.all (checkBranchOneRefShr fd x τ τ_ret Ω₀) then
            some ({ name := fd.name,
                    params := [(x, translateTy τ)],
                    retTy := translateTy fd.retTy,
                    body := e }, S, K)
          else none
        | _ =>
          if S.all (checkBranchOneRefShrPlain fd x τ Ω₀) then
            some ({ name := fd.name,
                    params := [(x, translateTy τ)],
                    retTy := translateTy fd.retTy,
                    body := e }, S, K)
          else none
      | none => none
    else none
  | _, _ => none

theorem borrowChecksHLLC_of_synthesizeFunDeclOneRefShrHLLC? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {S : List (Outcome × State)} {K : List HLLC.Expr} {fuel : Nat}
    (h : synthesizeFunDeclOneRefShrHLLC? prog prog_hllc fd fuel = some (fd_hllc, S, K)) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [synthesizeFunDeclOneRefShrHLLC?] at h
  split at h <;> try contradiction
  rename_i x τ hregs hparams
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨hnoBor, hnodupVars⟩
  generalize htrans : translateFunDeclBody? prog prog_hllc fd [0] (fd.initStateOneRefShr τ) fuel = res at h
  cases res with
  | none => contradiction
  | some r_trans =>
    rcases r_trans with ⟨S', K', e'⟩
    dsimp only at h
    split at h
    · rename_i τ_ret hret
      split at h <;> try contradiction
      rename_i hbranches
      simp only [List.all_eq_true] at hbranches
      injection h with hEq
      injection hEq with hfd_res h_rest
      injection h_rest with hS_res hK_res
      subst hfd_res; subst hS_res; subst hK_res
      refine ⟨[0], extOneRefShr, [.borrowShr 1], fd.initStateOneRefShr τ, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
      · exact InitSym.of_one_refShr hregs hparams hnoBor hnodupVars
      · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
      · intro res hres
        have hbr := hbranches res hres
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
    · rename_i hret
      split at h <;> try contradiction
      rename_i hbranches
      simp only [List.all_eq_true] at hbranches
      injection h with hEq
      injection hEq with hfd_res h_rest
      injection h_rest with hS_res hK_res
      subst hfd_res; subst hS_res; subst hK_res
      refine ⟨[0], extOneRefShr, [.borrowShr 1], fd.initStateOneRefShr τ, S', K', e', ?_, ?_, continuations_of_translateFunDeclBody? htrans, rfl, rfl, ?_⟩
      · exact InitSym.of_one_refShr hregs hparams hnoBor hnodupVars
      · exact symEvalStmtHLLC_of_translateFunDeclBody? htrans
      · intro res hres
        have hbr := hbranches res hres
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

/-- Synthesize the translated HLLC function declaration for `fn f<'0>(x: &'0 τ) -> ...`. -/
def translateFunDeclOneRefShr? (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match synthesizeFunDeclOneRefShrHLLC? prog prog_hllc fd fuel with
  | some (fd_hllc, _, _) => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDeclOneRefShr? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDeclOneRefShr? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDeclOneRefShr?] at h
  generalize hsynth : synthesizeFunDeclOneRefShrHLLC? prog prog_hllc fd fuel = res at h
  cases res with
  | none => contradiction
  | some r_synth =>
    rcases r_synth with ⟨fd_hllc', S, K⟩
    dsimp only at h
    injection h with h_fd
    subst h_fd
    exact borrowChecksHLLC_of_synthesizeFunDeclOneRefShrHLLC? hsynth



/-- Unified computable HLLC translation dispatching across supported function signatures. -/
def translateFunDecl? (prog : Prog) (prog_hllc : HLLC.Prog := []) (fd : FunDecl) (fuel : Nat := 200) :
    Option HLLC.FunDecl :=
  match translateFunDeclNoParams? prog prog_hllc fd fuel with
  | some fd_hllc => some fd_hllc
  | none =>
  match translateFunDeclOnePlainParam? prog prog_hllc fd fuel with
  | some fd_hllc => some fd_hllc
  | none =>
  match translateFunDeclOneRefMutUnit? prog prog_hllc fd fuel with
  | some fd_hllc => some fd_hllc
  | none =>
  match translateFunDeclOneRefMutShr? prog prog_hllc fd fuel with
  | some fd_hllc => some fd_hllc
  | none =>
  match translateFunDeclOneRefShr? prog prog_hllc fd fuel with
  | some fd_hllc => some fd_hllc
  | none =>
  match translateFunDeclChoose? prog prog_hllc fd fuel with
  | some fd_hllc => some fd_hllc
  | none =>
  match translateFunDeclSwap? prog prog_hllc fd fuel with
  | some fd_hllc => some fd_hllc
  | none => none

theorem borrowChecksHLLC_of_translateFunDecl? {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} (fuel : Nat := 200)
    (h : translateFunDecl? prog prog_hllc fd fuel = some fd_hllc := by rfl) :
    BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  simp only [translateFunDecl?] at h
  generalize h₁ : translateFunDeclNoParams? prog prog_hllc fd fuel = r₁ at h
  cases r₁ with
  | some fd' =>
    injection h with hEq; subst hEq
    exact borrowChecksHLLC_of_translateFunDeclNoParams? fuel h₁
  | none =>
    dsimp only at h
    generalize h₂ : translateFunDeclOnePlainParam? prog prog_hllc fd fuel = r₂ at h
    cases r₂ with
    | some fd' =>
      injection h with hEq; subst hEq
      exact borrowChecksHLLC_of_translateFunDeclOnePlainParam? fuel h₂
    | none =>
      dsimp only at h
      generalize h₃ : translateFunDeclOneRefMutUnit? prog prog_hllc fd fuel = r₃ at h
      cases r₃ with
      | some fd' =>
        injection h with hEq; subst hEq
        exact borrowChecksHLLC_of_translateFunDeclOneRefMutUnit? fuel h₃
      | none =>
        dsimp only at h
        generalize h₃' : translateFunDeclOneRefMutShr? prog prog_hllc fd fuel = r₃' at h
        cases r₃' with
        | some fd' =>
          injection h with hEq; subst hEq
          exact borrowChecksHLLC_of_translateFunDeclOneRefMutShr? fuel h₃'
        | none =>
        dsimp only at h
        generalize h₄ : translateFunDeclOneRefShr? prog prog_hllc fd fuel = r₄ at h
        cases r₄ with
        | some fd' =>
          injection h with hEq; subst hEq
          exact borrowChecksHLLC_of_translateFunDeclOneRefShr? fuel h₄
        | none =>
          dsimp only at h
          generalize h₅ : translateFunDeclChoose? prog prog_hllc fd fuel = r₅ at h
          cases r₅ with
          | some fd' =>
            injection h with hEq; subst hEq
            exact borrowChecksHLLC_of_translateFunDeclChoose? fuel h₅
          | none =>
            dsimp only at h
            generalize h₆ : translateFunDeclSwap? prog prog_hllc fd fuel = r₆ at h
            cases r₆ with
            | some fd' =>
              injection h with hEq; subst hEq
              exact borrowChecksHLLC_of_translateFunDeclSwap? fuel h₆
            | none => contradiction

/-- Helper to translate a list of function declarations from `fullProg`. -/
def translateProgAux? (fullProg : Prog) (prog_hllc : HLLC.Prog) (fuel : Nat) : Prog → Option HLLC.Prog
  | [] => some []
  | fd :: fds =>
    match translateFunDecl? fullProg prog_hllc fd fuel with
    | some fd_hllc =>
      match translateProgAux? fullProg prog_hllc fuel fds with
      | some fds_hllc => some (fd_hllc :: fds_hllc)
      | none => none
    | none => none

/-- Translate an entire LLBC program into an HLLC program. -/
def translateProg? (prog : Prog) (prog_hllc : HLLC.Prog := []) (fuel : Nat := 200) : Option HLLC.Prog :=
  translateProgAux? prog prog_hllc fuel prog

theorem borrowChecksHLLC_of_translateProgAux? {fullProg : Prog} {p_env : HLLC.Prog} {fuel : Nat}
    {fds : Prog} {fds_hllc : HLLC.Prog}
    (h : translateProgAux? fullProg p_env fuel fds = some fds_hllc) :
    ∀ fd ∈ fds, ∃ fd_hllc ∈ fds_hllc, BorrowChecksHLLC fullProg p_env fd fd_hllc := by
  intro fd hmem
  induction fds generalizing fds_hllc with
  | nil => contradiction
  | cons hd tl ih =>
    simp only [translateProgAux?] at h
    split at h <;> try contradiction
    rename_i hd_hllc hhd
    split at h <;> try contradiction
    rename_i tl_hllc htl
    injection h with hEq; subst hEq
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htl_mem
    · exact ⟨hd_hllc, by simp, borrowChecksHLLC_of_translateFunDecl? fuel hhd⟩
    · obtain ⟨fd_hllc, hmem_tl, hbc⟩ := ih htl htl_mem
      exact ⟨fd_hllc, by simp [hmem_tl], hbc⟩

theorem borrowChecksHLLC_of_translateProg? {prog : Prog} {prog_hllc : HLLC.Prog} {p_env : HLLC.Prog} {fuel : Nat}
    (h : translateProg? prog p_env fuel = some prog_hllc) :
    ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, BorrowChecksHLLC prog p_env fd fd_hllc :=
  borrowChecksHLLC_of_translateProgAux? h

theorem borrowChecksProgHLLC_of_translateProg? {prog : Prog} {prog_hllc : HLLC.Prog} (fuel : Nat := 200)
    (h : translateProg? prog prog_hllc fuel = some prog_hllc := by rfl) :
    ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, BorrowChecksHLLC prog prog_hllc fd fd_hllc :=
  borrowChecksHLLC_of_translateProg? h

theorem borrowChecksProgHLLC_singleton {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    (hbc : BorrowChecksHLLC [fd] [fd_hllc] fd fd_hllc) :
    ∀ fd' ∈ [fd], ∃ fd'_hllc ∈ [fd_hllc], BorrowChecksHLLC [fd] [fd_hllc] fd' fd'_hllc := by
  intro fd' hmem
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact ⟨fd_hllc, List.mem_singleton_self _, hbc⟩

theorem borrowChecksProgHLLC_pair {fd₁ fd₂ : FunDecl} {fd_hllc₁ fd_hllc₂ : HLLC.FunDecl}
    (h₁ : BorrowChecksHLLC [fd₁, fd₂] [fd_hllc₁, fd_hllc₂] fd₁ fd_hllc₁)
    (h₂ : BorrowChecksHLLC [fd₁, fd₂] [fd_hllc₁, fd_hllc₂] fd₂ fd_hllc₂) :
    ∀ fd' ∈ [fd₁, fd₂], ∃ fd'_hllc ∈ [fd_hllc₁, fd_hllc₂], BorrowChecksHLLC [fd₁, fd₂] [fd_hllc₁, fd_hllc₂] fd' fd'_hllc := by
  intro fd' hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨fd_hllc₁, by simp, h₁⟩
  · exact ⟨fd_hllc₂, by simp, h₂⟩

theorem borrowChecksProgHLLC_triple {fd₁ fd₂ fd₃ : FunDecl} {fd_hllc₁ fd_hllc₂ fd_hllc₃ : HLLC.FunDecl}
    (h₁ : BorrowChecksHLLC [fd₁, fd₂, fd₃] [fd_hllc₁, fd_hllc₂, fd_hllc₃] fd₁ fd_hllc₁)
    (h₂ : BorrowChecksHLLC [fd₁, fd₂, fd₃] [fd_hllc₁, fd_hllc₂, fd_hllc₃] fd₂ fd_hllc₂)
    (h₃ : BorrowChecksHLLC [fd₁, fd₂, fd₃] [fd_hllc₁, fd_hllc₂, fd_hllc₃] fd₃ fd_hllc₃) :
    ∀ fd' ∈ [fd₁, fd₂, fd₃], ∃ fd'_hllc ∈ [fd_hllc₁, fd_hllc₂, fd_hllc₃],
      BorrowChecksHLLC [fd₁, fd₂, fd₃] [fd_hllc₁, fd_hllc₂, fd_hllc₃] fd' fd'_hllc := by
  intro fd' hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ⟨fd_hllc₁, by simp, h₁⟩
  · exact ⟨fd_hllc₂, by simp, h₂⟩
  · exact ⟨fd_hllc₃, by simp, h₃⟩



end LeanDev.LLBCSharp
