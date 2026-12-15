import LeanDev.LLBCSharp.Generic.SubstTopExpandFanoutFinal

/-!
# Flat Expand+Fanout Derivation Lowering & Top-Level Exports (`SubstTopExpandFanoutDeriv.lean`)

Completes Stage 3b-3 path-indexed `expandRefMut = true` multi-region fan-out lowering
for flat Stage 1a `GenDeriv`s without `.callSymbolic`, `.postSplitPendingAndClear`,
`.endAbstraction*`, `.splitPendingMutBorrow`, or `.mergeAbs*`:
1. **Section 1:** Single-step statement-lowering helpers (`reorg`, `skip`, `ret`, `panic`,
   `brk`, `cont`, `output`, `assign`, `ifTrue`, `ifFalse`, `ifSymbolic`, `matchSumLeft`,
   `matchSumRight`).
2. **Section 2:** Mutual statement & continuation synthesis, validity, invariant preservation,
   and ITree lowering (`synthSymEvalStmtGenITreeExpandFanout`, `symEvalStmtGen_validExpandFanout`,
   `symEvalStmtGen_inv_expandFanout`, `symEvalStmtGen_substExpandFanout`).
3. **Section 3:** Top-level flat exports (`FunDeclFlatSubstWFExpandFanout`,
   `GenDerivFlatExitValidExpandFanout`, `synthExitContsFlatExpandFanout`,
   `synthGenFnSemFlatExpandFanout`, `borrowChecksSem_of_genDeriv_flat_expand_fanout_with`,
   `borrowChecksSafeNested_of_genDeriv_flat_expand_fanout_with`).
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.ITree

/-! ## Section 1: Single-Step Statement Lowering (`expandRefMut = true` Fan-Out) -/

private theorem list_eq_singleton_headD_deriv {α : Type _} :
    ∀ (xs : List α) (d : α), xs.length = 1 → [xs.headD d] = xs
  | [_], _, _ => rfl

private theorem uniqueAbsIn_of_all_deriv {Ω : GState} (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (h : GHole) : h.UniqueAbsIn Ω := by
  dsimp only [GHole.UniqueAbsIn]
  cases h.absId? with
  | none => trivial
  | some aid => exact huniq aid

private theorem substGValExpandPath_canEndMutBor_deriv (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) :
    ∀ v : GVal, (substGValExpandPath loanOf symOf θ v).canEndMutBor = v.canEndMutBor
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .loanShr _ _
  | .resBorrowMut _ _ | .sym _ _ => rfl
  | .symB σ τ => by
    have hloop : ∀ path τc, (expandSymBVal loanOf symOf σ path τc).canEndMutBor = true := by
      intro path τc
      induction τc generalizing path with
      | pair _ _ ih₀ ih₁ =>
        simp [expandSymBVal, LLBCSharp.Val.canEndMutBor, ih₀, ih₁]
      | refMut _ τ_in => dsimp only [expandSymBVal]; cases !τ_in.hasBorrows <;> rfl
      | _ =>
        dsimp only [expandSymBVal]
        cases LLBCSharp.Ty.hasBorrows _
        · cases path.isEmpty <;> rfl
        · rfl
    exact hloop [] (substGTySym θ τ)
  | .left v _ | .right _ v | .borrowMut _ v =>
    substGValExpandPath_canEndMutBor_deriv loanOf symOf θ v
  | .pair v₀ v₁ => by
    simp [substGValExpandPath, GVal.canEndMutBor, LLBCSharp.Val.canEndMutBor,
      substGValExpandPath_canEndMutBor_deriv loanOf symOf θ v₀,
      substGValExpandPath_canEndMutBor_deriv loanOf symOf θ v₁]

private theorem substGValExpandPath_canOverwriteInAssign (loanOf : PathLoanFn) (symOf : PathSymFn)
    (θ : TySubst) {v : GVal} (h : v.canOverwriteInAssign = true) :
    (substGValExpandPath loanOf symOf θ v).canOverwriteInAssign = true := by
  have hol : v.hasOuterLoan = false := GVal.hasOuterLoan_false_of_canEndMutBor h
  simp [LLBCSharp.Val.canOverwriteInAssign, substGValExpandPath_hasOuterLoan loanOf symOf θ v, hol]

private theorem updatePlaceGen_substExpandFanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    {p : GPlace} {w v_p : GVal} (hu : UpdatePlaceGen Ω p w v_p Ω') :
    ∃ hc : LLBCSharp.Hole,
      LLBCSharp.ResolvePlace (substGStateExpandFanout loanOf symOf tps θ Ω) .mut
        (substGPlaceSym θ p) hc ∧
      (substGStateExpandFanout loanOf symOf tps θ Ω).lookup hc =
        some (substGValExpandPath loanOf symOf θ v_p) ∧
      (substGValExpandPath loanOf symOf θ v_p).canOverwriteInAssign = true ∧
      (substGStateExpandFanout loanOf symOf tps θ Ω).update hc
        (substGValExpandPath loanOf symOf θ w) =
        some (substGStateExpandFanout loanOf symOf tps θ Ω') ∧
      (substGValExpandPath loanOf symOf θ v_p).sizeof = (substGPlaceSym θ p).ty.sizeof ∧
      (substGValExpandPath loanOf symOf θ w).sizeof = (substGPlaceSym θ p).ty.sizeof ∧
      LLBCSharp.EqUpToRegions (substGValExpandPath loanOf symOf θ v_p).ty
        (substGPlaceSym θ p).ty ∧
      LLBCSharp.EqUpToRegions (substGValExpandPath loanOf symOf θ w).ty
        (substGPlaceSym θ p).ty := by
  rcases hu with ⟨hnoTvar, hres, hlook, hoverwrite, hupd, hsize_p, hsize_w, hty_p, hty_w⟩
  rename_i h
  refine ⟨substGHoleFanout h,
    resolvePlaceGen_substExpandFanout loanOf symOf tps θ her huniq hres,
    substGStateExpandFanout_lookupHole? loanOf symOf tps θ her (uniqueAbsIn_of_all_deriv huniq _) hlook,
    substGValExpandPath_canOverwriteInAssign loanOf symOf θ hoverwrite,
    substGStateExpandFanout_updateHole? loanOf symOf tps θ her (uniqueAbsIn_of_all_deriv huniq _) hupd,
    ?_, ?_, ?_, ?_⟩
  · rw [substGPlaceSym_ty θ hnoTvar]
    exact substGValExpandPath_sizeof_of_sizeEq loanOf symOf θ (sizeEqBool_sound hsize_p)
  · rw [substGPlaceSym_ty θ hnoTvar]
    exact substGValExpandPath_sizeof_of_sizeEq loanOf symOf θ (sizeEqBool_sound hsize_w)
  · rw [substGPlaceSym_ty θ hnoTvar]
    exact LLBCSharp.EqUpToRegions.trans (substGValExpandPath_ty loanOf symOf θ v_p)
      (eqUpToRegions_substGTySym_of_eqUpToRegions hty_p θ)
  · rw [substGPlaceSym_ty θ hnoTvar]
    exact LLBCSharp.EqUpToRegions.trans (substGValExpandPath_ty loanOf symOf θ w)
      (eqUpToRegions_substGTySym_of_eqUpToRegions hty_w θ)

private theorem symEvalStmtGen_reorg_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) {Ω₀ Ω₁ : GState} {s : GStmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k₁ : LLBCSharp.ContITree E R} (hreorg : ReorgGen tps Ω₀ Ω₁)
    (her : ErasedAbsEmptyVals tps θ Ω₀) (huniq : ∀ aid, Ω₀.UniqueAbsAt aid)
    (hna : hreorg.noAbsEndOrSplitExpandFanout)
    (hvc : hreorg.validForConcreteExpandFanout loanOf symOf θ)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv
      (substGStateExpandFanout loanOf symOf tps θ Ω₁) (substGStmtSym θ s) S K k₁) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω₀)
      (substGStmtSym θ s) S K (lowerReorgGenContExpandFanout loanOf symOf θ hreorg k₁) :=
  LLBCSharp.SymEvalStmtITree.reorg
    (reorgGen_subst_itree_expandFanout loanOf symOf hval hreorg hna hvc her huniq k₁) heval

private theorem symEvalStmtGen_skip_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGStmtSym θ .skip) [(.unit, substGStateExpandFanout loanOf symOf tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.skip (substGStateExpandFanout loanOf symOf tps θ Ω) k

private theorem symEvalStmtGen_ret_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGStmtSym θ .ret) [(.ret, substGStateExpandFanout loanOf symOf tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.ret (substGStateExpandFanout loanOf symOf tps θ Ω) k

private theorem symEvalStmtGen_panic_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGStmtSym θ .panic) [(.panic, substGStateExpandFanout loanOf symOf tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.panic (substGStateExpandFanout loanOf symOf tps θ Ω) k

private theorem symEvalStmtGen_abort_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (R := R) (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGStmtSym θ .abort) [] [] (fun _ => ITree.abort) :=
  LLBCSharp.SymEvalStmtITree.abort (substGStateExpandFanout loanOf symOf tps θ Ω)

private theorem symEvalStmtGen_brk_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (i : Nat) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGStmtSym θ (.brk i)) [(.brk i, substGStateExpandFanout loanOf symOf tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.brk (substGStateExpandFanout loanOf symOf tps θ Ω) i k

private theorem symEvalStmtGen_cont_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (i : Nat) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGStmtSym θ (.cont i)) [(.cont i, substGStateExpandFanout loanOf symOf tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.cont (substGStateExpandFanout loanOf symOf tps θ Ω) i k

private theorem symEvalStmtGen_output_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) {Ω : GState} {p : GPlace} {v v' : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hread : ReadPlaceGen Ω .imm p v) (hcopy : CopyValGen tps Ω v v')
    (hf : hcopy.symFreshFromSymOf symOf)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGStmtSym θ (.output p)) [(.unit, substGStateExpandFanout loanOf symOf tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.output
    (readPlaceGen_substExpandFanout loanOf symOf tps θ her huniq hread)
    (copyValGen_substExpandFanout loanOf symOf hval hcopy hf)

private theorem symEvalStmtGen_assign_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) {Ω Ω' Ω'' : GState} {p : GPlace} {rv : GRval}
    {v v_p : GVal} {u : LLBCSharp.Unnamed}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hrv : EvalRvalGen tps Ω rv v Ω') (hupd : UpdatePlaceGen Ω' p v v_p Ω'')
    (hfresh : Ω''.lookupIdent? (.unnamed u) = none)
    (hmt : hrv.MoveTyEqFanout)
    (hsym : hrv.symFreshFromSymOf symOf)
    (hloan : hrv.loanFreshFromLoanOf loanOf)
    (hex : hrv.exactTyForExpandPath θ)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGStmtSym θ (.assign p rv))
      [(.unit, substGStateExpandFanout loanOf symOf tps θ (Ω''.setIdent (.unnamed u) v_p))] [k]
      (LLBCSharp.applyAssignITree (substGStateExpandFanout loanOf symOf tps θ Ω)
        (substGPlaceSym θ p) (substGRvalSym θ rv)
        (substGValExpandPath loanOf symOf θ v)
        (substGValExpandPath loanOf symOf θ v_p) u k) := by
  have her' := evalRvalGen_erasedAbsEmptyVals_fanout tps θ her hrv
  have huniq' := evalRvalGen_uniqueAbsAt_fanout huniq hrv
  have hrv_c := evalRvalGen_substExpandFanout loanOf symOf hval her huniq hrv hsym hloan hex
  obtain ⟨hc, hres_c, hlook_c, hover_c, hupd_c, hsize_p, hsize_v, hty_p_eq, hty_v_eq⟩ :=
    updatePlaceGen_substExpandFanout loanOf symOf tps θ her' huniq' hupd
  have hfresh_c : (substGStateExpandFanout loanOf symOf tps θ Ω'') (.unnamed u) = none := by
    simp [substGStateExpandFanout_lookupIdent?, hfresh]
  have htys_rv : (substGStateExpandFanout loanOf symOf tps θ Ω).envTypesPreserved
      (substGStateExpandFanout loanOf symOf tps θ Ω') = Bool.true :=
    (evalRvalGen_envTypesPreservedStrong_expandFanout loanOf symOf tps θ her huniq hrv hmt).to_envTypesPreserved
  have hty_v : LLBCSharp.EqUpToRegions
      (LLBCSharp.stateValTy (substGStateExpandFanout loanOf symOf tps θ Ω')
        (substGValExpandPath loanOf symOf θ v))
      (substGPlaceSym θ p).ty := by
    rw [LLBCSharp.eqUpToRegions_stateValTy_iff]
    exact hty_v_eq
  have hty_p : ∀ _ : (substGValExpandPath loanOf symOf θ v_p).isBot = Bool.false ∨ ∀ id, hc ≠ .id id,
      LLBCSharp.eraseTyData
        (LLBCSharp.stateValTy (substGStateExpandFanout loanOf symOf tps θ Ω')
          (substGValExpandPath loanOf symOf θ v_p)) =
        LLBCSharp.eraseTyData (substGPlaceSym θ p).ty := by
    intro _
    rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]
    exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_p_eq
  have hty_bor : ∀ _ : hc.insideBorrowedValue = Bool.true,
      LLBCSharp.EqUpToRegions (substGValExpandPath loanOf symOf θ v).ty
        (substGValExpandPath loanOf symOf θ v_p).ty := fun _ =>
    LLBCSharp.EqUpToRegions.trans hty_v_eq hty_p_eq.symm
  rw [substGStateExpandFanout_setIdent]
  exact LLBCSharp.SymEvalStmtITree.assign hrv_c hres_c hlook_c hover_c hupd_c hfresh_c
    hsize_p hsize_v htys_rv hty_v hty_p hty_bor

private theorem symEvalStmtGen_ifTrue_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) {Ω Ω' : GState} {op : GOperand} {s₀ s₁ : GStmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hcond : EvalOpGen tps Ω op (.lit (.bool true)) Ω')
    (hmt : hcond.MoveTyEqFanout) (hf : hcond.symFreshFromSymOf symOf)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv
      (substGStateExpandFanout loanOf symOf tps θ Ω') (substGStmtSym θ s₀) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGStmtSym θ (.ite op s₀ s₁)) S K k :=
  LLBCSharp.SymEvalStmtITree.ifTrue
    (evalOpGen_substExpandFanout loanOf symOf hval her huniq hcond hf) heval
    (evalOpGen_envTypesPreservedStrong_expandFanout loanOf symOf tps θ her huniq hcond hmt).to_envTypesPreserved

private theorem symEvalStmtGen_ifFalse_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) {Ω Ω' : GState} {op : GOperand} {s₀ s₁ : GStmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hcond : EvalOpGen tps Ω op (.lit (.bool false)) Ω')
    (hmt : hcond.MoveTyEqFanout) (hf : hcond.symFreshFromSymOf symOf)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv
      (substGStateExpandFanout loanOf symOf tps θ Ω') (substGStmtSym θ s₁) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGStmtSym θ (.ite op s₀ s₁)) S K k :=
  LLBCSharp.SymEvalStmtITree.ifFalse
    (evalOpGen_substExpandFanout loanOf symOf hval her huniq hcond hf) heval
    (evalOpGen_envTypesPreservedStrong_expandFanout loanOf symOf tps θ her huniq hcond hmt).to_envTypesPreserved

private theorem symEvalStmtGen_ifSymbolic_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) {Ω Ω' : GState} {op : GOperand} {v : GVal}
    {σ : LLBCSharp.SymId} {s₀ s₁ : GStmt}
    {S₀ S₁ : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K₀ K₁ : List (LLBCSharp.ContITree E R)} {k₀ k₁ : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hcond : EvalOpGen tps Ω op v Ω')
    (hmt : hcond.MoveTyEqFanout) (hf : hcond.symFreshFromSymOf symOf)
    (hsym : v.stripLoans = .sym σ .bool)
    (hnb : Ω'.noSymBFanout σ)
    (hsz₀ : Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool true)))
    (hsz₁ : Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool false)))
    (hne_sym : ∀ σ₀ p,
      ((∃ id v', Ω'.lookupIdent? id = some v' ∧ v'.containsSym σ₀ = true) ∨
       (∃ B ∈ Ω'.abs, B.isErased tps θ = false ∧ ∃ v' ∈ B.vals, v'.containsSym σ₀ = true)) →
      symOf σ₀ p ≠ σ)
    (heval₀ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (substGStateExpandFanout loanOf symOf tps θ (Ω'.substSym σ (.lit (.bool true))))
      (substGStmtSym θ s₀) S₀ K₀ k₀)
    (heval₁ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (substGStateExpandFanout loanOf symOf tps θ (Ω'.substSym σ (.lit (.bool false))))
      (substGStmtSym θ s₁) S₁ K₁ k₁) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGStmtSym θ (.ite op s₀ s₁)) (S₀ ++ S₁) (K₀ ++ K₁)
      (fun ρ => ITree.bind
        (LLBCSharp.translateOperandITree (substGStateExpandFanout loanOf symOf tps θ Ω)
          (substGOperandSym θ op) ρ) fun
          | .lit (.bool true) => k₀ ρ
          | .lit (.bool false) => k₁ ρ
          | _ => ITree.ub) := by
  have hcond_c := evalOpGen_substExpandFanout loanOf symOf hval her huniq hcond hf
  have hsym_c : (substGValExpandPath loanOf symOf θ v).stripLoans = .sym σ .bool := by
    rw [substGValExpandPath_stripLoans, hsym]; rfl
  have htys :=
    (evalOpGen_envTypesPreservedStrong_expandFanout loanOf symOf tps θ her huniq hcond hmt).to_envTypesPreserved
  rw [substGStateExpandFanout_substSym loanOf symOf tps θ hnb hsz₀ hne_sym] at heval₀
  rw [substGStateExpandFanout_substSym loanOf symOf tps θ hnb hsz₁ hne_sym] at heval₁
  exact LLBCSharp.SymEvalStmtITree.ifSymbolic hcond_c hsym_c heval₀ heval₁ htys

private theorem symEvalStmtGen_matchSumLeft_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {p : GPlace} {s₀ s₁ : GStmt}
    {v w : GVal} {τ₁ : GTy} {S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hread : ReadPlaceGen Ω .imm p v) (hleft : v.stripLoans = .left w τ₁)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv
      (substGStateExpandFanout loanOf symOf tps θ Ω) (substGStmtSym θ s₀) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGStmtSym θ (.matchSum p s₀ s₁)) S K k := by
  have hread_c := readPlaceGen_substExpandFanout loanOf symOf tps θ her huniq hread
  have hleft_c : (substGValExpandPath loanOf symOf θ v).stripLoans =
      .left (substGValExpandPath loanOf symOf θ w) (substGTySym θ τ₁) := by
    rw [substGValExpandPath_stripLoans, hleft]; rfl
  exact LLBCSharp.SymEvalStmtITree.matchSum hread_c
    (Or.inl ⟨substGValExpandPath loanOf symOf θ w, substGTySym θ τ₁, hleft_c, rfl⟩) heval

private theorem symEvalStmtGen_matchSumRight_lower_expandFanout {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {p : GPlace} {s₀ s₁ : GStmt}
    {v w : GVal} {τ₀ : GTy} {S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hread : ReadPlaceGen Ω .imm p v) (hright : v.stripLoans = .right τ₀ w)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv
      (substGStateExpandFanout loanOf symOf tps θ Ω) (substGStmtSym θ s₁) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGStmtSym θ (.matchSum p s₀ s₁)) S K k := by
  have hread_c := readPlaceGen_substExpandFanout loanOf symOf tps θ her huniq hread
  have hright_c : (substGValExpandPath loanOf symOf θ v).stripLoans =
      .right (substGValExpandPath loanOf symOf θ w) (substGTySym θ τ₀) := by
    rw [substGValExpandPath_stripLoans, hright]; rfl
  exact LLBCSharp.SymEvalStmtITree.matchSum hread_c
    (Or.inr ⟨substGValExpandPath loanOf symOf θ w, substGTySym θ τ₀, hright_c, rfl⟩) heval

/-! ## Section 2: Mutual Statement Lowering (`expandRefMut = true` Fan-Out) -/

mutual

noncomputable def synthSymEvalStmtGenITreeExpandFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (reorgHint : ReorgHintEF tps) (relHint : RelHintEF tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalStmtGen tps gprog gexterns Ω s S →
      List (LLBCSharp.ContITree E R) → LLBCSharp.ContITree E R
  | _, _, _, .reorg hreorg heval, ks =>
    lowerReorgGenContExpandFanout loanOf symOf θ hreorg
      (synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ heval ks)
  | _, _, _, .skip _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .seq heval₀ hcont, ks =>
    let K₀ :=
      synthSymEvalContGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ hcont ks
    synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ heval₀ K₀
  | _, _, _, .ifTrue _ heval, ks =>
    synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .ifFalse _ heval, ks =>
    synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .ifSymbolic (Ω := Ω) (op := op) (S₀ := S₀) _ _ heval₀ heval₁, ks =>
    let k₀ :=
      synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ heval₀
        (ks.take S₀.length)
    let k₁ :=
      synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ heval₁
        (ks.drop S₀.length)
    fun ρ => ITree.bind
      (LLBCSharp.translateOperandITree (substGStateExpandFanout loanOf symOf tps θ Ω)
        (substGOperandSym θ op) ρ) fun
        | .lit (.bool true) => k₀ ρ
        | .lit (.bool false) => k₁ ρ
        | _ => ITree.ub
  | _, _, _, .matchSumLeft _ _ heval, ks =>
    synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .matchSumRight _ _ heval, ks =>
    synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .output _ _, ks => ks.headD (fun _ => ITree.ub)
  | Ω, _, _, .assign (p := p) (rv := rv) (v := v) (v_p := v_p) (u := u) _ _ _, ks =>
    LLBCSharp.applyAssignITree (substGStateExpandFanout loanOf symOf tps θ Ω)
      (substGPlaceSym θ p) (substGRvalSym θ rv)
      (substGValExpandPath loanOf symOf θ v)
      (substGValExpandPath loanOf symOf θ v_p) u
      (ks.headD (fun _ => ITree.ub))
  | _, _, _, .ret _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .panic _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .abort _, _ => fun _ => ITree.abort
  | _, _, _, .brk _ _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .cont _ _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .callSymbolic .., _ => fun _ => ITree.ub
  | _, _, _, .callSymbolicWithPanic .., _ => fun _ => ITree.ub
  | _, _, _, .postReorg (S₀ := S₀) heval hreorg _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranchEF reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContExpandFanout loanOf symOf θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .join (S₀ := S₀) heval hjoin _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranchEF relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITreeExpandFanout loanOf symOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .postSplitPendingAndClear .., _ => fun _ => ITree.ub

noncomputable def synthSymEvalContGenITreeExpandFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (reorgHint : ReorgHintEF tps) (relHint : RelHintEF tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalContGen tps gprog gexterns S₀ s S →
      List (LLBCSharp.ContITree E R) → List (LLBCSharp.ContITree E R)
  | _, _, _, .nil _, _ => []
  | _, _, _, .consUnit (S₁ := S₁) heval₁ hrest, ks =>
    let k_unit :=
      synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ heval₁
        (ks.take S₁.length)
    let K₀_rest :=
      synthSymEvalContGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ hrest
        (ks.drop S₁.length)
    k_unit :: K₀_rest
  | _, _, _, .consOther _ hrest, ks =>
    let k := ks.headD (fun _ => ITree.ub)
    let K₀_rest :=
      synthSymEvalContGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ hrest
        (ks.drop 1)
    k :: K₀_rest

end

mutual

def symEvalStmtGen_validExpandFanout {tps : List TyParamDecl} {gprog : GProg}
    {gexterns : List GFunSig} (loanOf : PathLoanFn) (symOf : PathSymFn)
    (reorgHint : ReorgHintEF tps) (relHint : RelHintEF tps)
    (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg hreorg heval =>
    hreorg.noAbsEndOrSplitExpandFanout ∧
    hreorg.validForConcreteExpandFanout loanOf symOf θ ∧
    symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ heval
  | _, _, _, .skip _ => True
  | _, _, _, .seq heval₀ hcont =>
    symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ heval₀ ∧
    symEvalContGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ hcont
  | _, _, _, .ifTrue hcond heval =>
    hcond.MoveTyEqFanout ∧ hcond.symFreshFromSymOf symOf ∧
    symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ heval
  | _, _, _, .ifFalse hcond heval =>
    hcond.MoveTyEqFanout ∧ hcond.symFreshFromSymOf symOf ∧
    symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ heval
  | _, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) hcond _ heval₀ heval₁ =>
    hcond.MoveTyEqFanout ∧ hcond.symFreshFromSymOf symOf ∧
    Ω'.noSymBFanout σ ∧
    Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool true)) ∧
    Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool false)) ∧
    (∀ σ₀ p,
      ((∃ id v', Ω'.lookupIdent? id = some v' ∧ v'.containsSym σ₀ = true) ∨
       (∃ B ∈ Ω'.abs, B.isErased tps θ = false ∧ ∃ v' ∈ B.vals, v'.containsSym σ₀ = true)) →
      symOf σ₀ p ≠ σ) ∧
    symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ heval₀ ∧
    symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ heval₁
  | _, _, _, .matchSumLeft _ _ heval =>
    symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ heval
  | _, _, _, .matchSumRight _ _ heval =>
    symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ heval
  | _, _, _, .output _ hcopy => hcopy.symFreshFromSymOf symOf
  | _, _, _, .assign hrv _ _ =>
    hrv.MoveTyEqFanout ∧ hrv.symFreshFromSymOf symOf ∧
    hrv.loanFreshFromLoanOf loanOf ∧ hrv.exactTyForExpandPath θ
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _
  | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .callSymbolic .. | _, _, _, .callSymbolicWithPanic .. => False
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback =>
    symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      let w := pickReorgBranchEF reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))
      w.2.2.noAbsEndOrSplitExpandFanout ∧ w.2.2.validForConcreteExpandFanout loanOf symOf θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      let w := pickReorgBackEF reorgHint (hback q hq)
      w.2.2.2.noAbsEndOrSplitExpandFanout ∧ w.2.2.2.validForConcreteExpandFanout loanOf symOf θ)
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback =>
    symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      let w := pickRelBranchEF relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))
      w.2.2.validTopExpandFanout loanOf symOf tps fnRegs θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      let w := pickRelBackEF relHint (hback q hq)
      w.2.2.2.validTopExpandFanout loanOf symOf tps fnRegs θ)
  | _, _, _, .postSplitPendingAndClear .. => False

def symEvalContGen_validExpandFanout {tps : List TyParamDecl} {gprog : GProg}
    {gexterns : List GFunSig} (loanOf : PathLoanFn) (symOf : PathSymFn)
    (reorgHint : ReorgHintEF tps) (relHint : RelHintEF tps)
    (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit heval₁ hrest =>
    symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ heval₁ ∧
    symEvalContGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ hrest
  | _, _, _, .consOther _ hrest =>
    symEvalContGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ hrest

end

mutual

theorem symEvalStmtGen_inv_expandFanout {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (reorgHint : ReorgHintEF tps) (relHint : RelHintEF tps) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S),
      (ErasedAbsEmptyVals tps θ Ω ∧ ∀ aid, Ω.UniqueAbsAt aid) →
      symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ d →
      ∀ p ∈ S, ErasedAbsEmptyVals tps θ p.2 ∧ ∀ aid, p.2.UniqueAbsAt aid
  | _, _, _, .reorg hreorg heval, ⟨her, huniq⟩, hvalid, p, hp =>
    symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ heval
      ⟨reorgGen_erasedAbsEmptyVals_ef tps θ hreorg hvalid.1 her huniq,
       reorgGen_erasedAbsEmptyVals_ef.uniqueAbsAt_reorgGen_ef hreorg hvalid.1 huniq⟩
      hvalid.2.2 p hp
  | _, _, _, .skip _, hinv, _, p, hp => by
    rw [List.mem_singleton] at hp; subst hp; exact hinv
  | _, _, _, .seq heval₀ hcont, hinv, hvalid, p, hp =>
    symEvalContGen_inv_expandFanout loanOf symOf reorgHint relHint θ hcont
      (symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ heval₀ hinv hvalid.1)
      hvalid.2 p hp
  | _, _, _, .ifTrue hcond heval, ⟨her, huniq⟩, hvalid, p, hp =>
    symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ heval
      ⟨evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond,
       evalOpGen_uniqueAbsAt_fanout huniq hcond⟩
      hvalid.2.2 p hp
  | _, _, _, .ifFalse hcond heval, ⟨her, huniq⟩, hvalid, p, hp =>
    symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ heval
      ⟨evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond,
       evalOpGen_uniqueAbsAt_fanout huniq hcond⟩
      hvalid.2.2 p hp
  | _, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) hcond _ heval₀ heval₁, ⟨her, huniq⟩, hvalid, p, hp => by
    have her' := evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond
    have huniq' := evalOpGen_uniqueAbsAt_fanout huniq hcond
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ heval₀
        ⟨erasedAbsEmptyVals_substSym_fanout tps θ Ω' σ (.lit (.bool true)) her',
         uniqueAbsAt_substSym_fanout huniq' σ (.lit (.bool true))⟩
        hvalid.2.2.2.2.2.2.1 p hp₀
    · exact symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ heval₁
        ⟨erasedAbsEmptyVals_substSym_fanout tps θ Ω' σ (.lit (.bool false)) her',
         uniqueAbsAt_substSym_fanout huniq' σ (.lit (.bool false))⟩
        hvalid.2.2.2.2.2.2.2 p hp₁
  | _, _, _, .matchSumLeft _ _ heval, hinv, hvalid, p, hp =>
    symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ heval hinv hvalid p hp
  | _, _, _, .matchSumRight _ _ heval, hinv, hvalid, p, hp =>
    symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ heval hinv hvalid p hp
  | _, _, _, .output _ _, hinv, _, p, hp => by
    rw [List.mem_singleton] at hp; subst hp; exact hinv
  | _, _, _, .assign hrv hupd _, ⟨her, huniq⟩, _, p, hp => by
    rw [List.mem_singleton] at hp; subst hp
    exact ⟨erasedAbsEmptyVals_assign_fanout tps θ her hrv hupd,
      uniqueAbsAt_assign_fanout huniq hrv hupd⟩
  | _, _, _, .ret _, hinv, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact hinv
  | _, _, _, .panic _, hinv, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact hinv
  | _, _, _, .abort _, _, _, _, hp => by cases hp
  | _, _, _, .brk _ _, hinv, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact hinv
  | _, _, _, .cont _ _, hinv, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact hinv
  | _, _, _, .callSymbolic .., _, hvalid, _, _
  | _, _, _, .callSymbolicWithPanic .., _, hvalid, _, _ => False.elim hvalid
  | _, _, _, .postReorg heval _ hback, hinv, hvalid, q, hq => by
    let w := pickReorgBackEF reorgHint (hback q hq)
    have hinv_p := symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ
      heval hinv hvalid.1 w.1 w.2.1.down
    have hna := (hvalid.2.2 q hq).1
    exact ⟨reorgGen_erasedAbsEmptyVals_ef tps θ w.2.2.2 hna hinv_p.1 hinv_p.2,
      reorgGen_erasedAbsEmptyVals_ef.uniqueAbsAt_reorgGen_ef w.2.2.2 hna hinv_p.2⟩
  | _, _, _, .join heval _ hback, hinv, hvalid, q, hq => by
    let w := pickRelBackEF relHint (hback q hq)
    have hinv_p := symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ
      heval hinv hvalid.1 w.1 w.2.1.down
    have hnm := (hvalid.2.2 q hq).1
    exact ⟨stateRelGen_erasedAbsEmptyVals_ef w.2.2.2 hnm hinv_p.2 hinv_p.1,
      stateRelGen_uniqueAbsAt_ef w.2.2.2 hnm hinv_p.2⟩
  | _, _, _, .postSplitPendingAndClear .., _, hvalid, _, _ => False.elim hvalid

theorem symEvalContGen_inv_expandFanout {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (reorgHint : ReorgHintEF tps) (relHint : RelHintEF tps) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S),
      (∀ p ∈ S₀, ErasedAbsEmptyVals tps θ p.2 ∧ ∀ aid, p.2.UniqueAbsAt aid) →
      symEvalContGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ c →
      ∀ p ∈ S, ErasedAbsEmptyVals tps θ p.2 ∧ ∀ aid, p.2.UniqueAbsAt aid
  | _, _, _, .nil _, _, _, _, hp => by cases hp
  | _, _, _, .consUnit heval₁ hrest, hinv₀, hvalid, p, hp => by
    rcases List.mem_append.mp hp with hp₁ | hp_rest
    · exact symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ
        heval₁ (hinv₀ _ List.mem_cons_self) hvalid.1 p hp₁
    · exact symEvalContGen_inv_expandFanout loanOf symOf reorgHint relHint θ
        hrest (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq)) hvalid.2 p hp_rest
  | _, _, _, .consOther _ hrest, hinv₀, hvalid, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp_rest
    · exact hinv₀ _ List.mem_cons_self
    · exact symEvalContGen_inv_expandFanout loanOf symOf reorgHint relHint θ
        hrest (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq)) hvalid p hp_rest

end

mutual

theorem symEvalStmtGen_substExpandFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (reorgHint : ReorgHintEF tps) (relHint : RelHintEF tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length →
      ErasedAbsEmptyVals tps θ Ω →
      (∀ aid, Ω.UniqueAbsAt aid) →
      symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ d →
      LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateExpandFanout loanOf symOf tps θ Ω)
        (substGStmtSym θ s)
        (S.map fun p => (p.1, substGStateExpandFanout loanOf symOf tps θ p.2)) ks
        (synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ d ks)
  | _, _, _, .reorg hreorg heval, ks, hlen, her, huniq, hvalid => by
    have her₁ := reorgGen_erasedAbsEmptyVals_ef tps θ hreorg hvalid.1 her huniq
    have huniq₁ := reorgGen_erasedAbsEmptyVals_ef.uniqueAbsAt_reorgGen_ef hreorg hvalid.1 huniq
    have heval_c := symEvalStmtGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
      hval himp_uniq heval ks hlen her₁ huniq₁ hvalid.2.2
    exact symEvalStmtGen_reorg_lower_expandFanout loanOf symOf hval hreorg her huniq
      hvalid.1 hvalid.2.1 heval_c
  | Ω, _, _, .skip _, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_deriv ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_skip_lower_expandFanout loanOf symOf tps θ Ω
      (ks.headD (fun _ => ITree.ub))
  | _, _, _, .seq heval₀ hcont, ks, hlen, her, huniq, hvalid => by
    have hinv_s₀ := symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ
      heval₀ ⟨her, huniq⟩ hvalid.1
    have hcont_c := symEvalContGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
      hval himp_uniq hcont ks hlen hinv_s₀ hvalid.2
    have heval_c := symEvalStmtGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
      hval himp_uniq heval₀
      (synthSymEvalContGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ hcont ks)
      hcont_c.1 her huniq hvalid.1
    exact LLBCSharp.SymEvalStmtITree.seq heval_c hcont_c.2
  | Ω, _, _, .ifTrue hcond heval, ks, hlen, her, huniq, hvalid => by
    have her' := evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond
    have huniq' := evalOpGen_uniqueAbsAt_fanout huniq hcond
    have heval_c := symEvalStmtGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
      hval himp_uniq heval ks hlen her' huniq' hvalid.2.2
    exact symEvalStmtGen_ifTrue_lower_expandFanout loanOf symOf hval her huniq hcond
      hvalid.1 hvalid.2.1 heval_c
  | Ω, _, _, .ifFalse hcond heval, ks, hlen, her, huniq, hvalid => by
    have her' := evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond
    have huniq' := evalOpGen_uniqueAbsAt_fanout huniq hcond
    have heval_c := symEvalStmtGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
      hval himp_uniq heval ks hlen her' huniq' hvalid.2.2
    exact symEvalStmtGen_ifFalse_lower_expandFanout loanOf symOf hval her huniq hcond
      hvalid.1 hvalid.2.1 heval_c
  | Ω, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) (S₀ := S₀) (S₁ := S₁) hcond hsym heval₀ heval₁,
      ks, hlen, her, huniq, hvalid => by
    simp only [List.length_append] at hlen
    have hlen₀ : (ks.take S₀.length).length = S₀.length := List.length_take_of_le (by omega)
    have hlen₁ : (ks.drop S₀.length).length = S₁.length := by rw [List.length_drop]; omega
    have her' := evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond
    have huniq' := evalOpGen_uniqueAbsAt_fanout huniq hcond
    have heval₀_c := symEvalStmtGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
      hval himp_uniq heval₀ (ks.take S₀.length) hlen₀
      (erasedAbsEmptyVals_substSym_fanout tps θ Ω' σ (.lit (.bool true)) her')
      (uniqueAbsAt_substSym_fanout huniq' σ (.lit (.bool true)))
      hvalid.2.2.2.2.2.2.1
    have heval₁_c := symEvalStmtGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
      hval himp_uniq heval₁ (ks.drop S₀.length) hlen₁
      (erasedAbsEmptyVals_substSym_fanout tps θ Ω' σ (.lit (.bool false)) her')
      (uniqueAbsAt_substSym_fanout huniq' σ (.lit (.bool false)))
      hvalid.2.2.2.2.2.2.2
    have hif := symEvalStmtGen_ifSymbolic_lower_expandFanout loanOf symOf hval her huniq hcond
      hvalid.1 hvalid.2.1 hsym hvalid.2.2.1 hvalid.2.2.2.1 hvalid.2.2.2.2.1
      hvalid.2.2.2.2.2.1 heval₀_c heval₁_c
    rw [List.take_append_drop, ← List.map_append] at hif
    exact hif
  | _, _, _, .matchSumLeft hread hleft heval, ks, hlen, her, huniq, hvalid =>
    symEvalStmtGen_matchSumLeft_lower_expandFanout loanOf symOf tps θ her huniq hread hleft
      (symEvalStmtGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
        hval himp_uniq heval ks hlen her huniq hvalid)
  | _, _, _, .matchSumRight hread hright heval, ks, hlen, her, huniq, hvalid =>
    symEvalStmtGen_matchSumRight_lower_expandFanout loanOf symOf tps θ her huniq hread hright
      (symEvalStmtGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
        hval himp_uniq heval ks hlen her huniq hvalid)
  | _, _, _, .output hread hcopy, ks, hlen, her, huniq, hvalid => by
    rw [← list_eq_singleton_headD_deriv ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_output_lower_expandFanout loanOf symOf hval her huniq hread hcopy hvalid
      (ks.headD (fun _ => ITree.ub))
  | _, _, _, .assign hrv hupd hfresh, ks, hlen, her, huniq, hvalid => by
    rw [← list_eq_singleton_headD_deriv ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_assign_lower_expandFanout loanOf symOf hval her huniq hrv hupd hfresh
      hvalid.1 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2 (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .ret _, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_deriv ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_ret_lower_expandFanout loanOf symOf tps θ Ω
      (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .panic _, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_deriv ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_panic_lower_expandFanout loanOf symOf tps θ Ω
      (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .abort _, ks, hlen, _, _, _ => by
    cases ks with
    | nil => exact symEvalStmtGen_abort_lower_expandFanout loanOf symOf tps θ Ω
    | cons _ _ => simp at hlen
  | _, _, _, .brk Ω i, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_deriv ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_brk_lower_expandFanout loanOf symOf tps θ Ω i
      (ks.headD (fun _ => ITree.ub))
  | _, _, _, .cont Ω i, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_deriv ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_cont_lower_expandFanout loanOf symOf tps θ Ω i
      (ks.headD (fun _ => ITree.ub))
  | _, _, _, .callSymbolic .., _, _, _, _, hvalid
  | _, _, _, .callSymbolicWithPanic .., _, _, _, _, hvalid => False.elim hvalid
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback, ks, hlen, her, huniq, hvalid => by
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranchEF reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContExpandFanout loanOf symOf θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have hlen₀ : K₀.length = S₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
      hval himp_uniq heval K₀ hlen₀ her huniq hvalid.1
    refine LLBCSharp.SymEvalStmtITree.postReorg heval_c (by simp [K₀]) (by simp [hlen]) ?_ ?_
    · intro i hi
      have hi₀ : i < S₀.length := by simpa using hi
      let w := pickReorgBranchEF reorgHint (hreorg (S₀[i]'hi₀) (List.getElem_mem hi₀))
      have hw_lt : w.1.1 < S.length := w.1.2
      have hinv_i := symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ
        heval ⟨her, huniq⟩ hvalid.1 (S₀[i]'hi₀) (List.getElem_mem hi₀)
      have hv_i := hvalid.2.1 i hi₀
      have hre := reorgGen_subst_itree_expandFanout loanOf symOf hval w.2.2 hv_i.1 hv_i.2
        hinv_i.1 hinv_i.2 (ks[w.1.1]'(by omega))
      have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
      have hget_K₀ : K₀[i]'(by omega) =
          lowerReorgGenContExpandFanout loanOf symOf θ w.2.2 (ks[w.1.1]'(by omega)) := by
        dsimp only [K₀]
        rw [List.getElem_map, List.getElem_finRange]
        exact congrArg (lowerReorgGenContExpandFanout loanOf symOf θ w.2.2) hget_ks
      refine ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, ?_⟩
      simpa [hget_K₀] using hre
    · intro r Ω₁_c hr_mem
      simp only [List.mem_map] at hr_mem
      rcases hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩
      cases hEq
      let w := pickReorgBackEF reorgHint (hback (r', Ω₁) hq_mem)
      have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
      have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
      have hinv_p := symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ
        heval ⟨her, huniq⟩ hvalid.1 w.1 w.2.1.down
      have hv_q := hvalid.2.2 (r', Ω₁) hq_mem
      have hre := reorgGen_subst_itree_expandFanout (E := E) (R := R) loanOf symOf hval w.2.2.2
        hv_q.1 hv_q.2 hinv_p.1 hinv_p.2 (fun _ => ITree.ub)
      exact ⟨substGStateExpandFanout loanOf symOf tps θ w.1.2, _, _,
        List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, hre⟩
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback, ks, hlen, her, huniq, hvalid => by
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranchEF relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITreeExpandFanout loanOf symOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have hlen₀ : K₀.length = S₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
      hval himp_uniq heval K₀ hlen₀ her huniq hvalid.1
    refine LLBCSharp.SymEvalStmtITree.join heval_c (by simp [K₀]) (by simp [hlen]) ?_ ?_
    · intro i hi
      have hi₀ : i < S₀.length := by simpa using hi
      let w := pickRelBranchEF relHint (hjoin (S₀[i]'hi₀) (List.getElem_mem hi₀))
      have hw_lt : w.1.1 < S.length := w.1.2
      have hinv_i := symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ
        heval ⟨her, huniq⟩ hvalid.1 (S₀[i]'hi₀) (List.getElem_mem hi₀)
      have hv_i := hvalid.2.1 i hi₀
      have hsr := stateRelGen_subst_expandFanout loanOf symOf hval himp_uniq
        w.2.2 hv_i hinv_i.1 hinv_i.2 (ks[w.1.1]'(by omega))
      have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
      have hget_K₀ : K₀[i]'(by omega) =
          synthStateRelGenITreeExpandFanout loanOf symOf tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
        dsimp only [K₀]
        rw [List.getElem_map, List.getElem_finRange]
        exact congrArg (synthStateRelGenITreeExpandFanout loanOf symOf tps θ w.2.2) hget_ks
      refine ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, ?_⟩
      simpa [hget_K₀] using hsr
    · intro r Ω₁_c hr_mem
      simp only [List.mem_map] at hr_mem
      rcases hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩
      cases hEq
      let w := pickRelBackEF relHint (hback (r', Ω₁) hq_mem)
      have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
      have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
      have hinv_p := symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ
        heval ⟨her, huniq⟩ hvalid.1 w.1 w.2.1.down
      have hv_q := hvalid.2.2 (r', Ω₁) hq_mem
      have hsr := stateRelGen_subst_expandFanout loanOf symOf hval himp_uniq
        w.2.2.2 hv_q hinv_p.1 hinv_p.2 (fun _ => (ITree.ub : ITree (BaseE ⊕ₑ E) R))
      exact ⟨substGStateExpandFanout loanOf symOf tps θ w.1.2, _, _,
        List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, hsr⟩
  | _, _, _, .postSplitPendingAndClear .., _, _, _, _, hvalid => False.elim hvalid

theorem symEvalContGen_substExpandFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (reorgHint : ReorgHintEF tps) (relHint : RelHintEF tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length →
      (∀ p ∈ S₀, ErasedAbsEmptyVals tps θ p.2 ∧ ∀ aid, p.2.UniqueAbsAt aid) →
      symEvalContGen_validExpandFanout loanOf symOf reorgHint relHint fnRegs θ c →
      (synthSymEvalContGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ c ks).length =
        S₀.length ∧
      LLBCSharp.SymEvalContITree prog fnEnv
        (S₀.map fun p => (p.1, substGStateExpandFanout loanOf symOf tps θ p.2))
        (substGStmtSym θ s)
        (S.map fun p => (p.1, substGStateExpandFanout loanOf symOf tps θ p.2))
        ks
        (synthSymEvalContGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ c ks)
  | _, _, _, .nil s₁, ks, hlen, _, _ => by
    cases ks with
    | nil => exact ⟨rfl, .nil (substGStmtSym θ s₁)⟩
    | cons _ _ => simp at hlen
  | _, _, _, .consUnit (S₁ := S₁) (S := S_rest) heval₁ hrest, ks, hlen, hinv₀, hvalid => by
    simp only [List.length_append] at hlen
    have hlen₁ : (ks.take S₁.length).length = S₁.length := List.length_take_of_le (by omega)
    have hlen_r : (ks.drop S₁.length).length = S_rest.length := by rw [List.length_drop]; omega
    have h0 := hinv₀ _ List.mem_cons_self
    have heval₁_c := symEvalStmtGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
      hval himp_uniq heval₁ (ks.take S₁.length) hlen₁ h0.1 h0.2 hvalid.1
    have hrest_c := symEvalContGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
      hval himp_uniq hrest (ks.drop S₁.length) hlen_r
      (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq)) hvalid.2
    refine ⟨by simp [synthSymEvalContGenITreeExpandFanout, hrest_c.1], ?_⟩
    have hc := LLBCSharp.SymEvalContITree.consUnit heval₁_c hrest_c.2
    rw [List.take_append_drop, ← List.map_append] at hc
    exact hc
  | _ :: _, _, _ :: _, .consOther hne hrest, ks, hlen, hinv₀, hvalid => by
    cases ks with
    | nil => simp at hlen
    | cons k k_rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hrest_c := symEvalContGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
        hval himp_uniq hrest k_rest hlen
        (fun x hx => hinv₀ x (List.mem_cons_of_mem _ hx)) hvalid
      refine ⟨by simp [synthSymEvalContGenITreeExpandFanout, hrest_c.1], ?_⟩
      exact LLBCSharp.SymEvalContITree.consNonUnit hne hrest_c.2

end

/-! ## Section 3: Top-Level Flat Expand+Fanout Exports -/

def GenDeriv.absIdsOfEF {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → List LLBCSharp.AbsId
  | .mk (absIds := absIds) .. => absIds

def GenDeriv.A_extOfEF {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → LLBC.RegionVar → List GVal × List GAbsProj
  | .mk (A_ext := A_ext) .. => A_ext

def GenDeriv.P_extOfEF {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → LLBC.RegionVar → List GAbsProj
  | .mk (P_ext := P_ext) .. => P_ext

def GenDeriv.M_extOfEF {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → LLBC.RegionVar → List GAbsProj
  | .mk (M_ext := M_ext) .. => M_ext

def GenDeriv.paramValsOfEF {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → List GVal
  | .mk (paramVals := paramVals) .. => paramVals

def GenDeriv.Ω₀OfEF {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → GState
  | .mk (Ω₀ := Ω₀) .. => Ω₀

def GenDeriv.SOfEF {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} :
    GenDeriv gprog gexterns gfd → List (LLBCSharp.Outcome × GState)
  | .mk (S := S) .. => S

def GenDeriv.hinitOfEF {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (d : GenDeriv gprog gexterns gfd) :
    InitSymGen gfd d.absIdsOfEF d.A_extOfEF d.P_extOfEF d.M_extOfEF d.paramValsOfEF d.Ω₀OfEF :=
  match d with
  | .mk (hinit := hinit) .. => hinit

def GenDeriv.hevalOfEF {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (d : GenDeriv gprog gexterns gfd) :
    SymEvalStmtGen gfd.tyParams gprog gexterns d.Ω₀OfEF gfd.body d.SOfEF :=
  match d with
  | .mk (heval := heval) .. => heval

theorem GenDeriv.hexitOfEF {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (d : GenDeriv gprog gexterns gfd) :
    ∀ p ∈ d.SOfEF,
      (∃ Ω₁_p, p.1 = .panic ∧
        Nonempty (FinalSymGenPanic gfd d.absIdsOfEF d.A_extOfEF d.P_extOfEF d.M_extOfEF d.Ω₀OfEF p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧
        Nonempty (FinalSymGen gfd d.absIdsOfEF d.A_extOfEF d.P_extOfEF d.M_extOfEF d.Ω₀OfEF p.2 Ω₁)) :=
  match d with
  | .mk (hexit := hexit) .. => hexit

/-- Flat-substitutability well-formedness for path-indexed `expandRefMut = true` fan-out. -/
def FunDeclFlatSubstWFExpandFanout (gfd : GFunDecl) (θ : TySubst) : Prop :=
  ValidTySubstMulti gfd.tyParams gfd.regions θ ∧
  (gfd.tyParams.map TyParamDecl.id).Nodup ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true) ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none) ∧
  (∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions) ∧
  (∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
    tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
    flatTvarShapeOkExpandFanout (LLBCSharp.toSymbolicTy (θ tp.id)) = true) ∧
  (∀ p ∈ gfd.params, tvarInEF gfd.tyParams p.2 = true) ∧
  tvarInEF gfd.tyParams gfd.retTy = true ∧
  (∀ p ∈ gfd.params, explicitRegsInEF gfd.regions p.2 = true) ∧
  explicitRegsInEF gfd.regions gfd.retTy = true ∧
  (∀ p ∈ gfd.params, noMutAroundBorrowsEF gfd.tyParams θ p.2 = true) ∧
  noMutAroundBorrowsEF gfd.tyParams θ gfd.retTy = true ∧
  (∀ p ∈ gfd.params, adtTyArgsNoBorrowsEF gfd.tyParams p.2 = true) ∧
  adtTyArgsNoBorrowsEF gfd.tyParams gfd.retTy = true ∧
  gfd.outlives = [] ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true → tp.outlivesRegions = []) ∧
  gfd.regions.contains LLBCSharp.staticRegion = false ∧
  (implicitRegsGen gfd.tyParams).contains LLBCSharp.staticRegion = false ∧
  (∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true) ∧
  (∀ p ∈ gfd.locals, p.2.staticShapeOkOf gfd.tyParams = true) ∧
  gfd.retTy.staticShapeOkOf gfd.tyParams = true ∧
  gfd.body.staticShapeOkOf gfd.tyParams = true

/-- Decidable checker for `FunDeclFlatSubstWFExpandFanout`. -/
def funDeclFlatSubstWFExpandFanoutBool (gfd : GFunDecl) (θ : TySubst) : Bool :=
  validTySubstMultiBool gfd.tyParams gfd.regions θ &&
  decide (gfd.tyParams.map TyParamDecl.id).Nodup &&
  gfd.tyParams.all (fun tp => tp.noBorrows || tp.implicitRegion.isSome) &&
  gfd.tyParams.all (fun tp => !tp.noBorrows || tp.implicitRegion.isNone) &&
  gfd.tyParams.all (fun tp => match tp.implicitRegion with
    | none => true | some r_tp => !gfd.regions.contains r_tp) &&
  gfd.tyParams.all (fun tp => gfd.tyParams.all (fun tp' =>
    (tp'.id == tp.id) || !tp.implicitRegion.isSome || (tp'.implicitRegion != tp.implicitRegion))) &&
  gfd.tyParams.all (fun tp => tp.noBorrows ||
    flatTvarShapeOkExpandFanout (LLBCSharp.toSymbolicTy (θ tp.id))) &&
  gfd.params.all (fun p => tvarInEF gfd.tyParams p.2) &&
  tvarInEF gfd.tyParams gfd.retTy &&
  gfd.params.all (fun p => explicitRegsInEF gfd.regions p.2) &&
  explicitRegsInEF gfd.regions gfd.retTy &&
  gfd.params.all (fun p => noMutAroundBorrowsEF gfd.tyParams θ p.2) &&
  noMutAroundBorrowsEF gfd.tyParams θ gfd.retTy &&
  gfd.params.all (fun p => adtTyArgsNoBorrowsEF gfd.tyParams p.2) &&
  adtTyArgsNoBorrowsEF gfd.tyParams gfd.retTy &&
  gfd.outlives.isEmpty &&
  gfd.tyParams.all (fun tp => tp.noBorrows ||
    !(LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows || tp.outlivesRegions.isEmpty) &&
  !gfd.regions.contains LLBCSharp.staticRegion &&
  !(implicitRegsGen gfd.tyParams).contains LLBCSharp.staticRegion &&
  gfd.params.all (fun p => p.2.staticShapeOkOf gfd.tyParams) &&
  gfd.locals.all (fun p => p.2.staticShapeOkOf gfd.tyParams) &&
  gfd.retTy.staticShapeOkOf gfd.tyParams &&
  gfd.body.staticShapeOkOf gfd.tyParams

theorem funDeclFlatSubstWFExpandFanout_of_bool {gfd : GFunDecl} {θ : TySubst}
    (hb : funDeclFlatSubstWFExpandFanoutBool gfd θ = true := by decide) :
    FunDeclFlatSubstWFExpandFanout gfd θ := by
  simp only [funDeclFlatSubstWFExpandFanoutBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    beq_iff_eq, bne_iff_ne] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hval, hnd⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩,
    h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩
  refine ⟨validTySubstMultiBool_sound hval, hnd, ?_, ?_, ?_, ?_, ?_,
    h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, h16, h17, h18, h19, h20, h21⟩
  · intro tp htp hnb
    rcases h1 tp htp with ha | ha
    · cases hnb.symm.trans ha
    · exact ha
  · intro tp htp hnb
    rcases h2 tp htp with ha | ha
    · cases hnb.symm.trans ha
    · exact Option.isNone_iff_eq_none.mp ha
  · intro tp htp r_tp hr hmem
    have htp3 := h3 tp htp
    rw [hr] at htp3; dsimp only at htp3
    rw [List.contains_iff_mem.mpr hmem] at htp3; cases htp3
  · intro tp htp tp' htp' hne his heq
    rcases h4 tp htp tp' htp' with (ha | ha) | ha
    · exact hne ha
    · exact Bool.false_ne_true (ha.symm.trans his)
    · exact ha heq
  · intro tp htp hnb
    rcases h5 tp htp with ha | ha
    · cases hnb.symm.trans ha
    · exact ha
  · intro tp htp hnb hbor
    rcases h15 tp htp with (ha | ha) | ha
    · cases hnb.symm.trans ha
    · cases hbor.symm.trans ha
    · exact ha

theorem FunDeclFlatSubstWFExpandFanout.regionsStaticWF {gfd : GFunDecl} {θ : TySubst}
    (hwf : FunDeclFlatSubstWFExpandFanout gfd θ) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.regionsStaticWF = Bool.true := by
  obtain ⟨hval, hnd_id, himp_complete, himp_none, _himp_fn, _himp_uniq, _hflatTvar,
    hparamTvars, hretTvars, hparamExp, hretExp, _hparamNoMut, _hretNoMut,
    _hparamAdt, _hretAdt, hout, htpOut, hnoStaticReg, _hnoImpStatic,
    hparamShape, hlocalShape, hretShape, hbodyShape⟩ := hwf
  exact regionsStaticWF_substGFunDecl_ef gfd θ hval hnd_id himp_none himp_complete
    hnoStaticReg hout htpOut hparamTvars hretTvars hparamExp hretExp
    hparamShape hlocalShape hretShape hbodyShape

/-- Exit-branch concrete validity conditions for flat `GenDeriv` lowering under
    path-indexed `expandRefMut = true` fan-out (covering both `.ret` and `.panic` exits). -/
def GenDerivFlatExitValidExpandFanout {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (finalHint : FinalHintEF gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧
        Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧
        Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)))
    (finalPanicHint : FinalPanicHintEF gfd absIds A_ext P_ext M_ext Ω₀ := fun _ => none) : Prop :=
  (∀ p, ∀ (hp : p ∈ S) (hret : p.1 = .ret),
    let w := pickFinalRetEF finalHint hexit hp hret
    finalMainImpIdsEF w.2 = initMainImpIdsEF hinit ∧
    (finalSymRelOfEF w.2).validTopExpandFanout loanOf symOf gfd.tyParams gfd.regions θ ∧
    (∀ σ pt, p.2.FreshLoan (loanOf σ pt)) ∧
    (∀ σ pt, p.2.FreshSym (symOf σ pt)) ∧
    (∀ σ pt, w.1.FreshLoan (loanOf σ pt)) ∧
    (∀ σ pt, w.1.FreshSym (symOf σ pt))) ∧
  (∀ p, ∀ (hp : p ∈ S) (hpan : p.1 = .panic),
    let w := pickFinalPanicEF finalPanicHint hexit hp hpan
    finalPanicMainImpIdsEF w.2 = initMainImpIdsEF hinit ∧
    (finalPanicSymRelOfEF w.2).validTopExpandFanout loanOf symOf gfd.tyParams gfd.regions θ)

noncomputable def synthExitContsFlatExpandFanout {E : Effect} {gfd : GFunDecl}
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (finalHint : FinalHintEF gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧
        Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧
        Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)))
    (finalPanicHint : FinalPanicHintEF gfd absIds A_ext P_ext M_ext Ω₀ := fun _ => none) :
    List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let absIds_c := flatExpandFanoutAbsIds gfd θ absIds (initMainImpIdsEF hinit)
  S.attach.map fun ⟨p, hp⟩ =>
    match h : p.1 with
    | .ret =>
      let w := pickFinalRetEF finalHint hexit hp h
      synthStateRelGenITreeExpandFanout loanOf symOf gfd.tyParams θ (finalSymRelOfEF w.2)
        (LLBCSharp.finalContITree fd absIds_c)
    | .panic =>
      let w := pickFinalPanicEF finalPanicHint hexit hp h
      synthStateRelGenITreeExpandFanout loanOf symOf gfd.tyParams θ (finalPanicSymRelOfEF w.2)
        (LLBCSharp.finalContPanicITree fd absIds_c)
    | _ => fun _ => ITree.ub

noncomputable def synthGenFnSemFlatExpandFanout {E : Effect} {gprog : GProg}
    {gexterns : List GFunSig} {gfd : GFunDecl}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (reorgHint : ReorgHintEF gfd.tyParams) (relHint : RelHintEF gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHintEF gfd d.absIdsOfEF d.A_extOfEF d.P_extOfEF d.M_extOfEF d.Ω₀OfEF)
    (finalPanicHint : FinalPanicHintEF gfd d.absIdsOfEF d.A_extOfEF d.P_extOfEF d.M_extOfEF d.Ω₀OfEF :=
      fun _ => none) :
    LLBCSharp.FnSem E :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let Ω₀_c := substGStateExpandFanout loanOf symOf gfd.tyParams θ d.Ω₀OfEF
  let K_exit :=
    synthExitContsFlatExpandFanout loanOf symOf finalHint θ d.hinitOfEF d.hexitOfEF finalPanicHint
  let e_body :=
    synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ d.hevalOfEF K_exit
  LLBCSharp.initSymWrapITree fd (Ω₀_c.abs.map LLBCSharp.RegionAbs.absId)
    (d.paramValsOfEF.map (substGValExpandPath loanOf symOf θ))
    Ω₀_c.abs e_body

theorem borrowChecksSem_of_genDeriv_flat_expand_fanout_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (reorgHint : ReorgHintEF gfd.tyParams) (relHint : RelHintEF gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hinjLoan : PathFnInjective loanOf) (hinjSym : PathFnInjective symOf)
    (hwf : FunDeclFlatSubstWFExpandFanout gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHintEF gfd d.absIdsOfEF d.A_extOfEF d.P_extOfEF d.M_extOfEF d.Ω₀OfEF)
    {finalPanicHint : FinalPanicHintEF gfd d.absIdsOfEF d.A_extOfEF d.P_extOfEF d.M_extOfEF d.Ω₀OfEF}
    (hfreshLoan₀ : ∀ σ p, d.Ω₀OfEF.FreshLoan (loanOf σ p))
    (hfreshSym₀ : ∀ σ p, d.Ω₀OfEF.FreshSym (symOf σ p))
    (hvalid : symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint gfd.regions θ d.hevalOfEF)
    (hexit_v : GenDerivFlatExitValidExpandFanout loanOf symOf finalHint θ d.hinitOfEF d.hexitOfEF finalPanicHint) :
    LLBCSharp.BorrowChecksSem prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemFlatExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) := by
  have hstaticWF := hwf.regionsStaticWF
  obtain ⟨hval, hnd_id, himp_complete, himp_none, _himp_fn, himp_uniq, hflatTvar,
    hparamTvars, hretTvars, hparamExp, hretExp, hparamNoMut, hretNoMut,
    hparamAdt, hretAdt, hout, htpOut, _hnoStaticReg, _hnoImpStatic,
    _hparamShape, _hlocalShape, _hretShape, _hbodyShape⟩ := hwf
  rcases d with ⟨hinit, heval, hexit⟩
  dsimp only [GenDeriv.absIdsOfEF, GenDeriv.A_extOfEF, GenDeriv.P_extOfEF, GenDeriv.M_extOfEF,
    GenDeriv.paramValsOfEF, GenDeriv.Ω₀OfEF, GenDeriv.SOfEF, GenDeriv.hinitOfEF,
    GenDeriv.hevalOfEF, GenDeriv.hexitOfEF] at finalHint finalPanicHint hfreshLoan₀ hfreshSym₀ hvalid hexit_v ⊢
  rename_i absIds A_ext P_ext M_ext paramVals Ω₀ S
  have hinit_extract := hinit
  cases hinit_extract with
  | @mk _ _ _ _ _ _ _ hlenAbs _ _ _ _ hnodupRegs hext _ _ _ _ _ _ _ _ _ _ =>
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let absIds_c := flatExpandFanoutAbsIds gfd θ absIds (initMainImpIdsEF hinit)
  let A_ext_c := lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_ext M_ext
  let paramVals_c := paramVals.map (substGValExpandPath loanOf symOf θ)
  let Ω₀_c := substGStateExpandFanout loanOf symOf gfd.tyParams θ Ω₀
  let S_c := S.map fun p => (p.1, substGStateExpandFanout loanOf symOf gfd.tyParams θ p.2)
  let K_c : List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
    synthExitContsFlatExpandFanout loanOf symOf finalHint θ hinit hexit finalPanicHint
  let e_body := synthSymEvalStmtGenITreeExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ heval K_c
  have hlenK : K_c.length = S.length := by simp [K_c, synthExitContsFlatExpandFanout]
  have hlen_c : S_c.length = K_c.length := by simp [S_c, hlenK]
  have hinit_c : LLBCSharp.InitSym fd absIds_c A_ext_c paramVals_c Ω₀_c :=
    initSymGen_subst_flat_expand_fanout loanOf symOf gfd θ hinit
      hval hnd_id himp_none himp_complete hflatTvar hparamTvars hretTvars hparamExp hretExp
      hparamNoMut hretNoMut hparamAdt hretAdt hout htpOut hinjLoan hinjSym hfreshLoan₀ hfreshSym₀
  have her₀ : ErasedAbsEmptyVals gfd.tyParams θ Ω₀ :=
    initSymGen_erasedAbsEmptyVals_ef gfd θ hinit hval hnd_id himp_none hparamExp
  have huniq₀ : ∀ aid, Ω₀.UniqueAbsAt aid := initSymGen_uniqueAbsAt_ef gfd hinit
  have heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv Ω₀_c fd.body S_c K_c e_body :=
    symEvalStmtGen_substExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ
      hval himp_uniq heval K_c hlenK her₀ huniq₀ hvalid
  have hni : fd.nestedInnerRegions = [] :=
    (nestedInnerRegions_substGFunDecl_eq_nil_ef gfd θ
      hval hparamTvars hretTvars hparamNoMut hretNoMut hparamAdt hretAdt).1
  refine ⟨absIds_c, A_ext_c, paramVals_c, Ω₀_c, S_c, K_c, e_body,
    hinit_c, heval_c, hlen_c, hstaticWF, ?_, ?_, hni⟩
  · intro _; rfl
  · intro i hi
    have hi_S : i < S.length := by simpa [S_c] using hi
    have hS_get : S_c[i]'hi =
        ((S[i]'hi_S).1, substGStateExpandFanout loanOf symOf gfd.tyParams θ (S[i]'hi_S).2) := by
      simp [S_c]
    rcases hexit (S[i]'hi_S) (List.getElem_mem hi_S) with ⟨_, hpan, _⟩ | ⟨_, hret, _⟩
    · left
      let w := pickFinalPanicEF finalPanicHint hexit (List.getElem_mem hi_S) hpan
      have hv_ex := hexit_v.2 (S[i]'hi_S) (List.getElem_mem hi_S) hpan
      have hfin_p_c := finalSymGenPanic_subst_flat_expand_fanout loanOf symOf gfd θ
        w.2 hlenAbs hnodupRegs hext hval hnd_id himp_none himp_complete
        hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut hparamAdt hretAdt
        hout htpOut
      have habs_eq :
          flatExpandFanoutAbsIds gfd θ absIds (finalPanicMainImpIdsEF w.2) = absIds_c :=
        congrArg (flatExpandFanoutAbsIds gfd θ absIds) hv_ex.1
      rw [habs_eq] at hfin_p_c
      have hinv_exit := symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ
        heval ⟨her₀, huniq₀⟩ hvalid (S[i]'hi_S) (List.getElem_mem hi_S)
      have hsr := stateRelGen_subst_expandFanout loanOf symOf hval himp_uniq
        (finalPanicSymRelOfEF w.2) hv_ex.2 hinv_exit.1 hinv_exit.2
        (LLBCSharp.finalContPanicITree (E := E) fd absIds_c)
      refine ⟨substGStateExpandFanout loanOf symOf gfd.tyParams θ (S[i]'hi_S).2,
        substGStateExpandFanout loanOf symOf gfd.tyParams θ w.1, ?_, hfin_p_c, ?_⟩
      · rw [hS_get, hpan]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRetEF finalHint hexit hp h
              synthStateRelGenITreeExpandFanout loanOf symOf gfd.tyParams θ (finalSymRelOfEF w.2)
                (LLBCSharp.finalContITree fd absIds_c)
            | .panic =>
              let w := pickFinalPanicEF finalPanicHint hexit hp h
              synthStateRelGenITreeExpandFanout loanOf symOf gfd.tyParams θ (finalPanicSymRelOfEF w.2)
                (LLBCSharp.finalContPanicITree fd absIds_c)
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · next hret_eq => cases hpan.symm.trans hret_eq
        · exact hsr
        · next _ hne => exact absurd hpan hne
    · right
      let w := pickFinalRetEF finalHint hexit (List.getElem_mem hi_S) hret
      have hv_ex := hexit_v.1 (S[i]'hi_S) (List.getElem_mem hi_S) hret
      have hfin_c := finalSymGen_subst_flat_expand_fanout loanOf symOf gfd θ
        w.2 hlenAbs hnodupRegs hext hval hnd_id himp_none himp_complete hflatTvar
        hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut hparamAdt hretAdt
        hout htpOut hinjLoan hinjSym hfreshLoan₀ hfreshSym₀
        hv_ex.2.2.1 hv_ex.2.2.2.1 hv_ex.2.2.2.2.1 hv_ex.2.2.2.2.2
      have habs_eq :
          flatExpandFanoutAbsIds gfd θ absIds (finalMainImpIdsEF w.2) = absIds_c :=
        congrArg (flatExpandFanoutAbsIds gfd θ absIds) hv_ex.1
      rw [habs_eq] at hfin_c
      have hinv_exit := symEvalStmtGen_inv_expandFanout loanOf symOf reorgHint relHint θ
        heval ⟨her₀, huniq₀⟩ hvalid (S[i]'hi_S) (List.getElem_mem hi_S)
      have hsr := stateRelGen_subst_expandFanout loanOf symOf hval himp_uniq
        (finalSymRelOfEF w.2) hv_ex.2.1 hinv_exit.1 hinv_exit.2
        (LLBCSharp.finalContITree (E := E) fd absIds_c)
      refine ⟨substGStateExpandFanout loanOf symOf gfd.tyParams θ (S[i]'hi_S).2,
        substGStateExpandFanout loanOf symOf gfd.tyParams θ w.1, ?_, hfin_c, ?_⟩
      · rw [hS_get, hret]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRetEF finalHint hexit hp h
              synthStateRelGenITreeExpandFanout loanOf symOf gfd.tyParams θ (finalSymRelOfEF w.2)
                (LLBCSharp.finalContITree fd absIds_c)
            | .panic =>
              let w := pickFinalPanicEF finalPanicHint hexit hp h
              synthStateRelGenITreeExpandFanout loanOf symOf gfd.tyParams θ (finalPanicSymRelOfEF w.2)
                (LLBCSharp.finalContPanicITree fd absIds_c)
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · exact hsr
        · next hpan_eq => cases hret.symm.trans hpan_eq
        · next hne _ => exact absurd hret hne

theorem borrowChecksSafeNested_of_genDeriv_flat_expand_fanout_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (reorgHint : ReorgHintEF gfd.tyParams) (relHint : RelHintEF gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hinjLoan : PathFnInjective loanOf) (hinjSym : PathFnInjective symOf)
    (hwf : FunDeclFlatSubstWFExpandFanout gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHintEF gfd d.absIdsOfEF d.A_extOfEF d.P_extOfEF d.M_extOfEF d.Ω₀OfEF)
    {finalPanicHint : FinalPanicHintEF gfd d.absIdsOfEF d.A_extOfEF d.P_extOfEF d.M_extOfEF d.Ω₀OfEF}
    (hfreshLoan₀ : ∀ σ p, d.Ω₀OfEF.FreshLoan (loanOf σ p))
    (hfreshSym₀ : ∀ σ p, d.Ω₀OfEF.FreshSym (symOf σ p))
    (hvalid : symEvalStmtGen_validExpandFanout loanOf symOf reorgHint relHint gfd.regions θ d.hevalOfEF)
    (hexit_v : GenDerivFlatExitValidExpandFanout loanOf symOf finalHint θ d.hinitOfEF d.hexitOfEF finalPanicHint) :
    BorrowChecksSafeNested prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemFlatExpandFanout loanOf symOf reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) :=
  borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_genDeriv_flat_expand_fanout_with loanOf symOf reorgHint relHint
      prog fnEnv θ hinjLoan hinjSym hwf d finalHint hfreshLoan₀ hfreshSym₀ hvalid hexit_v)

end LeanDev.LLBCSharp.Generic
