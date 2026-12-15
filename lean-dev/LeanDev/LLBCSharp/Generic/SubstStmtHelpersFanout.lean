import LeanDev.LLBCSharp.Generic.SubstCoreFanout
import LeanDev.LLBCSharp.Generic.SubstReorgFanout

/-!
# Multi-Region Fan-Out Statement Helpers (`LLBCSharp.Generic.SubstStmtHelpersFanout`)

Wave 3 Track 3A for **Stage 3b-3 (Option B Multi-Abstraction Fan-Out)**:
lowers generic expression, place, rvalue, and non-call/non-reorg statement judgments under
`ValidTySubstMulti` and `substGStateFanout` (`expandRefMut = false`):
1. **Section 1:** `CopyValGen`, `SharedLoanStepGen`, `EvalOpGen`, `EvalRvalGen`, `EvalArgsGen`
   lowering under `substGStateFanoutWith`, plus `ErasedAbsEmptyVals`, `PipePairsAdjacent`, and
   `UniqueAbsAt` preservation across operand/rvalue/argument evaluation and `UpdatePlaceGen`.
2. **Section 2:** `EnvTypesPreservedStrongFanout`, `State.envTypesPreserved` preservation for
   `EvalOpGen`/`EvalRvalGen`/`EvalArgsGen`, `GState.substSym` invariant preservation, and
   `substGStateFanout_substSym` commutation.
3. **Section 3:** Per-constructor `SymEvalStmtGen → LLBCSharp.SymEvalStmtITree` lowering lemmas
   (`skip`, `ret`, `panic`, `brk`, `cont`, `output`, `assign`, `ifTrue`, `ifFalse`,
   `ifSymbolic`, `matchSumLeft`, `matchSumRight`, `seq`, `SymEvalContGen` steps, and
   callback-parameterized `join`) at `substGStateFanout tps θ Ω`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree (Effect ITree BaseE SumE)

/-! ## Section 1: `CopyValGen`, `SharedLoanStepGen`, `EvalOpGen`, `EvalRvalGen`, `EvalArgsGen` -/

theorem copyValGen_substFanoutWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) {Ω : GState} :
    ∀ {v v' : GVal}, CopyValGen tps Ω v v' →
      LLBCSharp.CopyVal .llbcSharp (substGStateFanoutWith expandRefMut loanOf tps θ Ω)
        (substGValWith expandRefMut loanOf θ v) (substGValWith expandRefMut loanOf θ v')
  | _, _, .scalar l => by
    cases l <;> exact LLBCSharp.CopyVal.scalar _
  | _, _, .unit => LLBCSharp.CopyVal.scalar .unit
  | _, _, .sharedBorrow ℓ τ => LLBCSharp.CopyVal.sharedBorrow ℓ (substGTySym θ τ)
  | _, _, .sharedLoan hc =>
    LLBCSharp.CopyVal.sharedLoan (copyValGen_substFanoutWith expandRefMut loanOf hval hc)
  | _, _, .sumLeft hc =>
    LLBCSharp.CopyVal.sumLeft (copyValGen_substFanoutWith expandRefMut loanOf hval hc)
  | _, _, .sumRight hc =>
    LLBCSharp.CopyVal.sumRight (copyValGen_substFanoutWith expandRefMut loanOf hval hc)
  | _, _, .pair h₀ h₁ hdisj =>
    LLBCSharp.CopyVal.pair
      (copyValGen_substFanoutWith expandRefMut loanOf hval h₀)
      (copyValGen_substFanoutWith expandRefMut loanOf hval h₁)
      (fun σ hσ => by
        rw [substGValWith_containsSym] at hσ ⊢
        exact hdisj σ hσ)
  | _, _, .sym hfresh hcopy =>
    LLBCSharp.CopyVal.sym (Or.inr rfl)
      (substGStateFanoutWith_freshSym expandRefMut loanOf tps θ hfresh)
      (substGTySym_isCopy_of_isCopyOf_multi hval hcopy)

theorem copyValGen_substFanout {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) {Ω : GState}
    {v v' : GVal} (hc : CopyValGen tps Ω v v') :
    LLBCSharp.CopyVal .llbcSharp (substGStateFanout tps θ Ω)
      (substGVal θ v) (substGVal θ v') :=
  copyValGen_substFanoutWith false (fun _ => 0) hval hc

private theorem substGValWith_ne_loanShr_fanout (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ {v : GVal}, (∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w) →
      ∀ ℓ₀ w, substGValWith expandRefMut loanOf θ v ≠ .loanShr ℓ₀ w
  | .lit l, _, ℓ₀, w => by cases l <;> simp [substGValWith, LLBCSharp.toSymbolicLit]
  | .unit, _, _, _ | .bot _, _, _, _ | .ignored _, _, _, _ | .pair _ _, _, _, _
  | .left _ _, _, _, _ | .right _ _, _, _, _ | .sym _ _, _, _, _ | .borrowMut _ _, _, _, _
  | .loanMut _ _, _, _, _ | .borrowShr _ _, _, _, _ | .resBorrowMut _ _, _, _, _ => by
    simp [substGValWith]
  | .loanShr ℓ w', hnot, _, _ => False.elim (hnot ℓ w' rfl)
  | .symB σ τ, _, ℓ₀, w => by
    dsimp only [substGValWith]
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (substGTySym θ τ).hasBorrows <;> simp
    · simp only [↓reduceIte]
      cases substGTySym θ τ
      all_goals (dsimp only []; split <;> simp)

/-- Whether `substGValWith expandRefMut loanOf θ v` has `.ty` strictly equal to `substGTySym θ v.ty`
    (identically `true` when `expandRefMut = false`). -/
def GVal.preservesExactTyFanout (expandRefMut : Bool) (θ : TySubst) : GVal → Bool
  | .pair v₀ v₁ => v₀.preservesExactTyFanout expandRefMut θ && v₁.preservesExactTyFanout expandRefMut θ
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v => v.preservesExactTyFanout expandRefMut θ
  | .symB _ τ =>
    if expandRefMut then
      match substGTySym θ τ with
      | .refMut ρ τ_in => if !τ_in.hasBorrows then ρ == 0 else true
      | _ => true
    else true
  | _ => true

theorem GVal.preservesExactTyFanout_of_false (θ : TySubst) :
    ∀ v : GVal, v.preservesExactTyFanout false θ = true
  | .lit _ | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _
  | .resBorrowMut _ _ | .sym _ _ | .symB _ _ => rfl
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v =>
    GVal.preservesExactTyFanout_of_false θ v
  | .pair v₀ v₁ => by
    simp [GVal.preservesExactTyFanout, GVal.preservesExactTyFanout_of_false θ v₀,
      GVal.preservesExactTyFanout_of_false θ v₁]

theorem substGValWith_ty_eq_fanout (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) :
    ∀ v : GVal, v.preservesExactTyFanout expandRefMut θ = true →
      (substGValWith expandRefMut loanOf θ v).ty = substGTySym θ v.ty := by
  intro v
  induction v with
  | lit l => intro _; cases l <;> rfl
  | unit | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ | sym _ _ =>
    intro _; rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [GVal.preservesExactTyFanout, Bool.and_eq_true] at h
    simp [substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_pair, ih₀ h.1, ih₁ h.2]
  | left v τ₁ ih =>
    intro h
    simp [substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_sum, ih h]
  | right τ₀ v ih =>
    intro h
    simp [substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_sum, ih h]
  | borrowMut ℓ v ih =>
    intro h
    simp [substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_refMut, ih h]
  | loanShr ℓ v ih =>
    intro h; exact ih h
  | symB σ τ =>
    intro h
    dsimp only [GVal.preservesExactTyFanout] at h
    dsimp only [substGValWith, GVal.ty]
    cases he : expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (substGTySym θ τ).hasBorrows <;> rfl
    · simp only [he, ↓reduceIte] at h ⊢
      cases hτ : substGTySym θ τ with
      | refMut ρ τ_in =>
        rw [hτ] at h
        dsimp only [] at h ⊢
        cases hb : !τ_in.hasBorrows
        · simp [LLBCSharp.Val.ty]
        · simp only [hb, ↓reduceIte, beq_iff_eq] at h
          simp [LLBCSharp.Val.ty, h]
      | bool | int | unit | pair _ _ | sum _ _ | ref _ _ | rawPtr _ | unsafeCell _ | adt _ =>
        dsimp only []
        cases LLBCSharp.Ty.hasBorrows _ <;> rfl

theorem sharedLoanStepGen_substFanoutWith (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {v v' : GVal} {ℓ : LLBC.Loan}
    (hne : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ)
    (hs : SharedLoanStepGen Ω v v' ℓ) :
    LLBCSharp.SharedLoanStep (substGStateFanoutWith expandRefMut loanOf tps θ Ω)
      (substGValWith expandRefMut loanOf θ v) (substGValWith expandRefMut loanOf θ v') ℓ := by
  cases hs with
  | reuse heq =>
    subst heq
    exact Or.inl ⟨_, rfl, rfl⟩
  | fresh hnot hfresh =>
    exact Or.inr
      ⟨substGValWith_ne_loanShr_fanout expandRefMut loanOf θ hnot,
       substGStateFanoutWith_freshLoan expandRefMut loanOf tps θ hne hfresh, rfl⟩

theorem sharedLoanStepGen_substFanout (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {v v' : GVal} {ℓ : LLBC.Loan} (hs : SharedLoanStepGen Ω v v' ℓ) :
    LLBCSharp.SharedLoanStep (substGStateFanout tps θ Ω)
      (substGVal θ v) (substGVal θ v') ℓ :=
  sharedLoanStepGen_substFanoutWith false (fun _ => 0) tps θ (fun h => by cases h) hs

theorem resolvePlaceGen_substFanout (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    {k : LLBCSharp.Cap} {p : GPlace} {h : GHole} (hr : ResolvePlaceGen Ω k p h) :
    LLBCSharp.ResolvePlace (substGStateFanout tps θ Ω) k
      (substGPlaceSym θ p) (substGHoleFanout h) :=
  resolvePlaceGen_substFanoutWith false (fun _ => 0) tps θ her huniq hr

theorem readPlaceGen_substFanout (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    {k : LLBCSharp.Cap} {p : GPlace} {v : GVal} (hr : ReadPlaceGen Ω k p v) :
    LLBCSharp.ReadPlace (substGStateFanout tps θ Ω) k
      (substGPlaceSym θ p) (substGVal θ v) :=
  readPlaceGen_substFanoutWith false (fun _ => 0) tps θ her huniq hr

theorem updatePlaceGen_substFanout (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    {p : GPlace} {w v_p : GVal} (hu : UpdatePlaceGen Ω p w v_p Ω') :
    ∃ hc : LLBCSharp.Hole,
      LLBCSharp.ResolvePlace (substGStateFanout tps θ Ω) .mut (substGPlaceSym θ p) hc ∧
      (substGStateFanout tps θ Ω).lookup hc = some (substGVal θ v_p) ∧
      (substGVal θ v_p).canOverwriteInAssign = true ∧
      (substGStateFanout tps θ Ω).update hc (substGVal θ w) = some (substGStateFanout tps θ Ω') ∧
      (substGVal θ v_p).sizeof = (substGPlaceSym θ p).ty.sizeof ∧
      (substGVal θ w).sizeof = (substGPlaceSym θ p).ty.sizeof ∧
      LLBCSharp.EqUpToRegions (substGVal θ v_p).ty (substGPlaceSym θ p).ty ∧
      LLBCSharp.EqUpToRegions (substGVal θ w).ty (substGPlaceSym θ p).ty :=
  updatePlaceGen_substFanoutWith false (fun _ => 0) tps θ her huniq hu

theorem evalOpGen_erasedAbsEmptyVals_fanout (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal},
      ErasedAbsEmptyVals tps θ Ω → EvalOpGen tps Ω op v Ω' → ErasedAbsEmptyVals tps θ Ω'
  | _, _, _, _, her, .move _ hres _ _ hupd _ =>
    erasedAbsEmptyVals_updateHole? tps θ her
      (GHole.uniqueAbsIn_of_insideAbs_false _ (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide)))
      hupd
  | _, _, _, _, her, .copy _ _ | _, _, _, _, her, .const _ | _, _, _, _, her, .unit => her
  | _, _, _, _, her, .sumLeft he | _, _, _, _, her, .sumRight he =>
    evalOpGen_erasedAbsEmptyVals_fanout tps θ her he
  | _, _, _, _, her, .pair h₀ h₁ _ =>
    evalOpGen_erasedAbsEmptyVals_fanout tps θ (evalOpGen_erasedAbsEmptyVals_fanout tps θ her h₀) h₁

theorem evalOpGen_pipePairsAdjacent_fanout {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal},
      PipePairsAdjacent Ω.abs → EvalOpGen tps Ω op v Ω' → PipePairsAdjacent Ω'.abs
  | _, _, _, _, hadj, .move _ _ _ _ hupd _ => pipePairsAdjacent_updateHole? hadj hupd
  | _, _, _, _, hadj, .copy _ _ | _, _, _, _, hadj, .const _ | _, _, _, _, hadj, .unit => hadj
  | _, _, _, _, hadj, .sumLeft he | _, _, _, _, hadj, .sumRight he =>
    evalOpGen_pipePairsAdjacent_fanout hadj he
  | _, _, _, _, hadj, .pair h₀ h₁ _ =>
    evalOpGen_pipePairsAdjacent_fanout (evalOpGen_pipePairsAdjacent_fanout hadj h₀) h₁

theorem evalOpGen_uniqueAbsAt_fanout {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal},
      (∀ aid, Ω.UniqueAbsAt aid) → EvalOpGen tps Ω op v Ω' → ∀ aid, Ω'.UniqueAbsAt aid
  | _, _, _, _, huniq, .move _ _ _ _ hupd _ => fun aid => uniqueAbsAt_updateHole? (huniq aid) hupd
  | _, _, _, _, huniq, .copy _ _ | _, _, _, _, huniq, .const _ | _, _, _, _, huniq, .unit => huniq
  | _, _, _, _, huniq, .sumLeft he | _, _, _, _, huniq, .sumRight he =>
    evalOpGen_uniqueAbsAt_fanout huniq he
  | _, _, _, _, huniq, .pair h₀ h₁ _ =>
    evalOpGen_uniqueAbsAt_fanout (evalOpGen_uniqueAbsAt_fanout huniq h₀) h₁

theorem evalOpGen_substFanoutWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal},
      ErasedAbsEmptyVals tps θ Ω → (∀ aid, Ω.UniqueAbsAt aid) →
      EvalOpGen tps Ω op v Ω' →
      LLBCSharp.EvalOp .llbcSharp (substGStateFanoutWith expandRefMut loanOf tps θ Ω)
        (substGOperandSym θ op) (substGValWith expandRefMut loanOf θ v)
        (substGStateFanoutWith expandRefMut loanOf tps θ Ω')
  | Ω, Ω', .move p, _, her, huniqAll, .move hnoTvar hres hlook hvalid hupd hsize => by
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    have hbot : substGValWith expandRefMut loanOf θ (.bot p.ty) = .bot (substGPlaceSym θ p).ty := by
      simp [substGValWith, substGPlaceSym_ty θ hnoTvar]
    have hupdc := substGStateFanoutWith_updateHole? expandRefMut loanOf tps θ her huniq hupd
    rw [hbot] at hupdc
    refine LLBCSharp.EvalOp.move
      (resolvePlaceGen_substFanoutWith expandRefMut loanOf tps θ her huniqAll hres)
      (substGStateFanoutWith_lookupHole? expandRefMut loanOf tps θ her huniq hlook)
      (substGValWith_canMove expandRefMut loanOf θ hvalid)
      hupdc ?_
    rw [substGPlaceSym_ty θ hnoTvar]
    exact substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize)
  | _, _, _, _, her, huniqAll, .copy hread hcopy =>
    LLBCSharp.EvalOp.copy
      (readPlaceGen_substFanoutWith expandRefMut loanOf tps θ her huniqAll hread)
      (copyValGen_substFanoutWith expandRefMut loanOf hval hcopy)
  | _, _, _, _, _, _, .const l => by
    cases l <;> exact LLBCSharp.EvalOp.const _
  | _, _, _, _, _, _, .unit => LLBCSharp.EvalOp.const .unit
  | _, _, _, _, her, huniqAll, .sumLeft he =>
    LLBCSharp.EvalOp.sumLeft (evalOpGen_substFanoutWith expandRefMut loanOf hval her huniqAll he)
  | _, _, _, _, her, huniqAll, .sumRight he =>
    LLBCSharp.EvalOp.sumRight (evalOpGen_substFanoutWith expandRefMut loanOf hval her huniqAll he)
  | _, _, _, _, her, huniqAll, .pair h₀ h₁ hdisj => by
    have h₀' := evalOpGen_substFanoutWith expandRefMut loanOf hval her huniqAll h₀
    have her₁ := evalOpGen_erasedAbsEmptyVals_fanout tps θ her h₀
    have huniq₁ := evalOpGen_uniqueAbsAt_fanout huniqAll h₀
    have h₁' := evalOpGen_substFanoutWith expandRefMut loanOf hval her₁ huniq₁ h₁
    refine LLBCSharp.EvalOp.pair h₀' h₁' (fun σ hσ hmem => ?_)
    rw [substGValWith_containsSym] at hσ ⊢
    refine hdisj σ hσ (fun id w hlook => ?_)
    have hlookc := hmem id (substGValWith expandRefMut loanOf θ w)
    rw [substGStateFanoutWith_lookupIdent?, hlook, Option.map_some] at hlookc
    simpa [substGValWith_containsSym] using hlookc rfl

theorem evalOpGen_substFanout {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω' : GState} {op : GOperand} {v : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (he : EvalOpGen tps Ω op v Ω') :
    LLBCSharp.EvalOp .llbcSharp (substGStateFanout tps θ Ω)
      (substGOperandSym θ op) (substGVal θ v) (substGStateFanout tps θ Ω') :=
  evalOpGen_substFanoutWith false (fun _ => 0) hval her huniq he

/-- Fresh-loan disjointness wrt `loanOf` when `expandRefMut = true`. -/
def EvalRvalGen.freshLoansDisjFanout {tps : List TyParamDecl} (loanOf : LLBCSharp.SymId → LLBC.Loan) :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal}, EvalRvalGen tps Ω rv v Ω' → Prop
  | _, _, _, _, .mutBorrow (ℓ := ℓ) _ _ _ _ _ _ _ _ => ∀ σ, loanOf σ ≠ ℓ
  | _, _, _, _, .sharedBorrow (ℓ := ℓ) _ _ _ _ _ _ _ => ∀ σ, loanOf σ ≠ ℓ
  | _, _, _, _, .reservedBorrow (ℓ := ℓ) _ _ _ _ _ _ => ∀ σ, loanOf σ ≠ ℓ
  | _, _, _, _, _ => True

/-- Exact-type preservation side-condition for `sharedBorrow`/`reservedBorrow` when
    `expandRefMut = true` (identically `True` when `expandRefMut = false`). -/
def EvalRvalGen.exactTyForExpandFanout {tps : List TyParamDecl}
    (expandRefMut : Bool) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal}, EvalRvalGen tps Ω rv v Ω' → Prop
  | _, _, _, _, .sharedBorrow (v := v) _ _ _ _ _ _ _ =>
    expandRefMut = true → v.preservesExactTyFanout true θ = true
  | _, _, _, _, .reservedBorrow (v := v) _ _ _ _ _ _ =>
    expandRefMut = true → v.preservesExactTyFanout true θ = true
  | _, _, _, _, _ => True

theorem evalRvalGen_erasedAbsEmptyVals_fanout (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal},
      ErasedAbsEmptyVals tps θ Ω → EvalRvalGen tps Ω rv v Ω' → ErasedAbsEmptyVals tps θ Ω'
  | _, _, _, _, her, .op he => evalOpGen_erasedAbsEmptyVals_fanout tps θ her he
  | _, _, _, _, her, .mutBorrow _ hres _ _ _ hupd _ _ =>
    erasedAbsEmptyVals_updateHole? tps θ her
      (GHole.uniqueAbsIn_of_insideAbs_false _ (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide)))
      hupd
  | _, _, _, _, her, .sharedBorrow _ _ _ _ _ hupd huniq =>
    erasedAbsEmptyVals_updateHole? tps θ her huniq hupd
  | _, _, _, _, her, .reservedBorrow _ hres _ _ _ hupd =>
    erasedAbsEmptyVals_updateHole? tps θ her
      (GHole.uniqueAbsIn_of_insideAbs_false _ (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide)))
      hupd
  | _, _, _, _, her, .unOpNeg he | _, _, _, _, her, .unOpNot he =>
    evalOpGen_erasedAbsEmptyVals_fanout tps θ her he
  | _, _, _, _, her, .binOpAdd h₀ h₁ | _, _, _, _, her, .binOpSub h₀ h₁
  | _, _, _, _, her, .binOpMul h₀ h₁ | _, _, _, _, her, .binOpLe h₀ h₁
  | _, _, _, _, her, .binOpEq h₀ h₁ =>
    evalOpGen_erasedAbsEmptyVals_fanout tps θ (evalOpGen_erasedAbsEmptyVals_fanout tps θ her h₀) h₁

theorem evalRvalGen_pipePairsAdjacent_fanout {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal},
      PipePairsAdjacent Ω.abs → EvalRvalGen tps Ω rv v Ω' → PipePairsAdjacent Ω'.abs
  | _, _, _, _, hadj, .op he => evalOpGen_pipePairsAdjacent_fanout hadj he
  | _, _, _, _, hadj, .mutBorrow _ _ _ _ _ hupd _ _ => pipePairsAdjacent_updateHole? hadj hupd
  | _, _, _, _, hadj, .sharedBorrow _ _ _ _ _ hupd _ => pipePairsAdjacent_updateHole? hadj hupd
  | _, _, _, _, hadj, .reservedBorrow _ _ _ _ _ hupd => pipePairsAdjacent_updateHole? hadj hupd
  | _, _, _, _, hadj, .unOpNeg he | _, _, _, _, hadj, .unOpNot he =>
    evalOpGen_pipePairsAdjacent_fanout hadj he
  | _, _, _, _, hadj, .binOpAdd h₀ h₁ | _, _, _, _, hadj, .binOpSub h₀ h₁
  | _, _, _, _, hadj, .binOpMul h₀ h₁ | _, _, _, _, hadj, .binOpLe h₀ h₁
  | _, _, _, _, hadj, .binOpEq h₀ h₁ =>
    evalOpGen_pipePairsAdjacent_fanout (evalOpGen_pipePairsAdjacent_fanout hadj h₀) h₁

theorem evalRvalGen_uniqueAbsAt_fanout {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal},
      (∀ aid, Ω.UniqueAbsAt aid) → EvalRvalGen tps Ω rv v Ω' → ∀ aid, Ω'.UniqueAbsAt aid
  | _, _, _, _, huniq, .op he => evalOpGen_uniqueAbsAt_fanout huniq he
  | _, _, _, _, huniq, .mutBorrow _ _ _ _ _ hupd _ _ => fun aid => uniqueAbsAt_updateHole? (huniq aid) hupd
  | _, _, _, _, huniq, .sharedBorrow _ _ _ _ _ hupd _ => fun aid => uniqueAbsAt_updateHole? (huniq aid) hupd
  | _, _, _, _, huniq, .reservedBorrow _ _ _ _ _ hupd => fun aid => uniqueAbsAt_updateHole? (huniq aid) hupd
  | _, _, _, _, huniq, .unOpNeg he | _, _, _, _, huniq, .unOpNot he =>
    evalOpGen_uniqueAbsAt_fanout huniq he
  | _, _, _, _, huniq, .binOpAdd h₀ h₁ | _, _, _, _, huniq, .binOpSub h₀ h₁
  | _, _, _, _, huniq, .binOpMul h₀ h₁ | _, _, _, _, huniq, .binOpLe h₀ h₁
  | _, _, _, _, huniq, .binOpEq h₀ h₁ =>
    evalOpGen_uniqueAbsAt_fanout (evalOpGen_uniqueAbsAt_fanout huniq h₀) h₁

theorem evalRvalGen_substFanoutWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω' : GState} {rv : GRval} {v : GVal} (her : ErasedAbsEmptyVals tps θ Ω)
    (huniqAll : ∀ aid, Ω.UniqueAbsAt aid)
    (hr : EvalRvalGen tps Ω rv v Ω')
    (hf : expandRefMut = true → hr.freshLoansDisjFanout loanOf)
    (hty : hr.exactTyForExpandFanout expandRefMut θ) :
    LLBCSharp.EvalRval .llbcSharp (substGStateFanoutWith expandRefMut loanOf tps θ Ω)
      (substGRvalSym θ rv) (substGValWith expandRefMut loanOf θ v)
      (substGStateFanoutWith expandRefMut loanOf tps θ Ω') := by
  cases hr with
  | op he =>
    exact LLBCSharp.EvalRval.op (evalOpGen_substFanoutWith expandRefMut loanOf hval her huniqAll he)
  | mutBorrow _ hres hlook hvalid hfresh hupd hsize htyEq =>
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    exact LLBCSharp.EvalRval.mutBorrow
      (resolvePlaceGen_substFanoutWith expandRefMut loanOf tps θ her huniqAll hres)
      (substGStateFanoutWith_lookupHole? expandRefMut loanOf tps θ her huniq hlook)
      (substGValWith_canMove expandRefMut loanOf θ hvalid)
      (substGStateFanoutWith_freshLoan expandRefMut loanOf tps θ hf hfresh)
      (substGStateFanoutWith_updateHole? expandRefMut loanOf tps θ her huniq hupd)
      (substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize))
      (LLBCSharp.EqUpToRegions.trans (substGValWith_ty expandRefMut loanOf θ _)
        (eqUpToRegions_substGTySym_of_eqUpToRegions htyEq θ))
  | sharedBorrow _ hres hlook hvalid hloan hupd huniq =>
    dsimp only [substGValWith]
    cases expandRefMut
    · rw [← substGValWith_ty_eq_fanout false loanOf θ _ (GVal.preservesExactTyFanout_of_false θ _)]
      exact LLBCSharp.EvalRval.sharedBorrow
        (resolvePlaceGen_substFanoutWith false loanOf tps θ her huniqAll hres)
        (substGStateFanoutWith_lookupHole? false loanOf tps θ her huniq hlook)
        (substGValWith_canTakeImmBor false loanOf θ hvalid)
        (sharedLoanStepGen_substFanoutWith false loanOf tps θ (fun h => by cases h) hloan)
        (substGStateFanoutWith_updateHole? false loanOf tps θ her huniq hupd)
        (substGStateFanoutWith_uniqueAbsIn false loanOf tps θ
          (resolvePlaceGen_isRootedClean hres) huniq)
    · rw [← substGValWith_ty_eq_fanout true loanOf θ _ (hty rfl)]
      exact LLBCSharp.EvalRval.sharedBorrow
        (resolvePlaceGen_substFanoutWith true loanOf tps θ her huniqAll hres)
        (substGStateFanoutWith_lookupHole? true loanOf tps θ her huniq hlook)
        (substGValWith_canTakeImmBor true loanOf θ hvalid)
        (sharedLoanStepGen_substFanoutWith true loanOf tps θ hf hloan)
        (substGStateFanoutWith_updateHole? true loanOf tps θ her huniq hupd)
        (substGStateFanoutWith_uniqueAbsIn true loanOf tps θ
          (resolvePlaceGen_isRootedClean hres) huniq)
  | reservedBorrow _ hres hlook hvalid hloan hupd =>
    dsimp only [substGValWith]
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    cases expandRefMut
    · rw [← substGValWith_ty_eq_fanout false loanOf θ _ (GVal.preservesExactTyFanout_of_false θ _)]
      exact LLBCSharp.EvalRval.reservedBorrow
        (resolvePlaceGen_substFanoutWith false loanOf tps θ her huniqAll hres)
        (substGStateFanoutWith_lookupHole? false loanOf tps θ her huniq hlook)
        (substGValWith_canTakeImmBor false loanOf θ hvalid)
        (sharedLoanStepGen_substFanoutWith false loanOf tps θ (fun h => by cases h) hloan)
        (substGStateFanoutWith_updateHole? false loanOf tps θ her huniq hupd)
    · rw [← substGValWith_ty_eq_fanout true loanOf θ _ (hty rfl)]
      exact LLBCSharp.EvalRval.reservedBorrow
        (resolvePlaceGen_substFanoutWith true loanOf tps θ her huniqAll hres)
        (substGStateFanoutWith_lookupHole? true loanOf tps θ her huniq hlook)
        (substGValWith_canTakeImmBor true loanOf θ hvalid)
        (sharedLoanStepGen_substFanoutWith true loanOf tps θ hf hloan)
        (substGStateFanoutWith_updateHole? true loanOf tps θ her huniq hupd)
  | unOpNeg he =>
    exact LLBCSharp.EvalRval.unOpNeg
      (evalOpGen_substFanoutWith expandRefMut loanOf hval her huniqAll he)
  | unOpNot he =>
    exact LLBCSharp.EvalRval.unOpNot
      (evalOpGen_substFanoutWith expandRefMut loanOf hval her huniqAll he)
  | binOpAdd h₀ h₁ =>
    exact LLBCSharp.EvalRval.binOpAdd
      (evalOpGen_substFanoutWith expandRefMut loanOf hval her huniqAll h₀)
      (evalOpGen_substFanoutWith expandRefMut loanOf hval
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her h₀)
        (evalOpGen_uniqueAbsAt_fanout huniqAll h₀) h₁)
  | binOpSub h₀ h₁ =>
    exact LLBCSharp.EvalRval.binOpSub
      (evalOpGen_substFanoutWith expandRefMut loanOf hval her huniqAll h₀)
      (evalOpGen_substFanoutWith expandRefMut loanOf hval
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her h₀)
        (evalOpGen_uniqueAbsAt_fanout huniqAll h₀) h₁)
  | binOpMul h₀ h₁ =>
    exact LLBCSharp.EvalRval.binOpMul
      (evalOpGen_substFanoutWith expandRefMut loanOf hval her huniqAll h₀)
      (evalOpGen_substFanoutWith expandRefMut loanOf hval
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her h₀)
        (evalOpGen_uniqueAbsAt_fanout huniqAll h₀) h₁)
  | binOpLe h₀ h₁ =>
    exact LLBCSharp.EvalRval.binOpLe
      (evalOpGen_substFanoutWith expandRefMut loanOf hval her huniqAll h₀)
      (evalOpGen_substFanoutWith expandRefMut loanOf hval
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her h₀)
        (evalOpGen_uniqueAbsAt_fanout huniqAll h₀) h₁)
  | binOpEq h₀ h₁ =>
    exact LLBCSharp.EvalRval.binOpEq
      (evalOpGen_substFanoutWith expandRefMut loanOf hval her huniqAll h₀)
      (evalOpGen_substFanoutWith expandRefMut loanOf hval
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her h₀)
        (evalOpGen_uniqueAbsAt_fanout huniqAll h₀) h₁)

theorem evalRvalGen_substFanout {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω' : GState} {rv : GRval} {v : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniqAll : ∀ aid, Ω.UniqueAbsAt aid)
    (hr : EvalRvalGen tps Ω rv v Ω') :
    LLBCSharp.EvalRval .llbcSharp (substGStateFanout tps θ Ω) (substGRvalSym θ rv)
      (substGVal θ v) (substGStateFanout tps θ Ω') :=
  evalRvalGen_substFanoutWith false (fun _ => 0) hval her huniqAll hr
    (fun h => by cases h) (by cases hr <;> simp [EvalRvalGen.exactTyForExpandFanout])

theorem evalArgsGen_erasedAbsEmptyVals_fanout (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal},
      ErasedAbsEmptyVals tps θ Ω → EvalArgsGen tps Ω ops vs Ω' → ErasedAbsEmptyVals tps θ Ω'
  | _, _, _, _, her, .nil _ => her
  | _, _, _, _, her, .cons hhead htail =>
    evalArgsGen_erasedAbsEmptyVals_fanout tps θ
      (evalOpGen_erasedAbsEmptyVals_fanout tps θ her hhead) htail

theorem evalArgsGen_pipePairsAdjacent_fanout {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal},
      PipePairsAdjacent Ω.abs → EvalArgsGen tps Ω ops vs Ω' → PipePairsAdjacent Ω'.abs
  | _, _, _, _, hadj, .nil _ => hadj
  | _, _, _, _, hadj, .cons hhead htail =>
    evalArgsGen_pipePairsAdjacent_fanout (evalOpGen_pipePairsAdjacent_fanout hadj hhead) htail

theorem evalArgsGen_uniqueAbsAt_fanout {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal},
      (∀ aid, Ω.UniqueAbsAt aid) → EvalArgsGen tps Ω ops vs Ω' → ∀ aid, Ω'.UniqueAbsAt aid
  | _, _, _, _, huniq, .nil _ => huniq
  | _, _, _, _, huniq, .cons hhead htail =>
    evalArgsGen_uniqueAbsAt_fanout (evalOpGen_uniqueAbsAt_fanout huniq hhead) htail

theorem evalArgsGen_substFanoutWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal},
      ErasedAbsEmptyVals tps θ Ω → (∀ aid, Ω.UniqueAbsAt aid) →
      EvalArgsGen tps Ω ops vs Ω' →
      LLBCSharp.EvalArgs .llbcSharp (substGStateFanoutWith expandRefMut loanOf tps θ Ω)
        (ops.map (substGOperandSym θ)) (vs.map (substGValWith expandRefMut loanOf θ))
        (substGStateFanoutWith expandRefMut loanOf tps θ Ω')
  | _, _, _, _, _, _, .nil _ => LLBCSharp.EvalArgs.nil _
  | _, _, _, _, her, huniqAll, .cons hhead htail =>
    LLBCSharp.EvalArgs.cons
      (evalOpGen_substFanoutWith expandRefMut loanOf hval her huniqAll hhead)
      (evalArgsGen_substFanoutWith expandRefMut loanOf hval
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her hhead)
        (evalOpGen_uniqueAbsAt_fanout huniqAll hhead) htail)

theorem evalArgsGen_substFanout {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniqAll : ∀ aid, Ω.UniqueAbsAt aid)
    (ha : EvalArgsGen tps Ω ops vs Ω') :
    LLBCSharp.EvalArgs .llbcSharp (substGStateFanout tps θ Ω)
      (ops.map (substGOperandSym θ)) (vs.map (substGVal θ))
      (substGStateFanout tps θ Ω') :=
  evalArgsGen_substFanoutWith false (fun _ => 0) hval her huniqAll ha

/-! ## Section 2: `envTypesPreserved`, `GState.substSym`, and Invariant Preservation -/

/-- Strong state-environment type preservation invariant (reflexive and transitive across
    `State.update` steps that preserve `EqUpToRegions`). -/
def EnvTypesPreservedStrongFanout (Ω Ω' : LLBCSharp.State) : Prop :=
  (∀ id, (Ω id).isSome = true → (Ω' id).isSome = true) ∧
  (∀ id u u', Ω id = some u → Ω' id = some u' →
    LLBCSharp.EqUpToRegions (LLBCSharp.stateValTy Ω' u') (LLBCSharp.stateValTy Ω u))

theorem EnvTypesPreservedStrongFanout.refl (Ω : LLBCSharp.State) :
    EnvTypesPreservedStrongFanout Ω Ω :=
  ⟨fun _ h => h, fun _ _ _ hu hu' => by rw [hu] at hu'; cases hu'; exact LLBCSharp.EqUpToRegions.refl _⟩

theorem EnvTypesPreservedStrongFanout.trans {Ω₀ Ω₁ Ω₂ : LLBCSharp.State}
    (h₀₁ : EnvTypesPreservedStrongFanout Ω₀ Ω₁)
    (h₁₂ : EnvTypesPreservedStrongFanout Ω₁ Ω₂) :
    EnvTypesPreservedStrongFanout Ω₀ Ω₂ := by
  refine ⟨fun id h => h₁₂.1 id (h₀₁.1 id h), fun id u₀ u₂ hu₀ hu₂ => ?_⟩
  have h1 : (Ω₁ id).isSome = true := h₀₁.1 id (by simp [hu₀])
  rw [Option.isSome_iff_exists] at h1
  obtain ⟨u₁, hu₁⟩ := h1
  exact LLBCSharp.EqUpToRegions.trans (h₁₂.2 id u₁ u₂ hu₁ hu₂) (h₀₁.2 id u₀ u₁ hu₀ hu₁)

theorem EnvTypesPreservedStrongFanout.to_envTypesPreserved {Ω Ω' : LLBCSharp.State}
    (h : EnvTypesPreservedStrongFanout Ω Ω') : Ω.envTypesPreserved Ω' = Bool.true := by
  simp only [LLBCSharp.State.envTypesPreserved, List.all_eq_true]
  intro ⟨id, w⟩ hmem
  have hw : Ω id = some w :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF) (m := Ω.env) (k := id) (v := w)).mp hmem
  cases hw' : Ω' id with
  | none => rfl
  | some w' =>
    simp only [decide_eq_true_eq]
    exact h.2 id w w' hw hw'

theorem state_update_preserves_envTypesStrong_fanout {Ω Ω' : LLBCSharp.State} :
    ∀ {h : LLBCSharp.Hole} {v_old w : LLBCSharp.Val},
      Ω.lookup h = some v_old → Ω.update h w = some Ω' →
      LLBCSharp.EqUpToRegions w.ty v_old.ty →
      EnvTypesPreservedStrongFanout Ω Ω'
  | .id i, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update, Option.some.injEq] at hupd
    subst hupd
    refine ⟨fun id h => ?_, fun id u u' hu hu' => ?_⟩
    · by_cases hi : id = i
      · subst hi; simp
      · simpa [LLBCSharp.State.set_ne _ _ hi] using h
    · by_cases hi : id = i
      · subst hi
        have hu_eq : u = v_old := by rw [hlook] at hu; cases hu; rfl
        have hu'_eq : u' = w := by simp at hu'; exact hu'.symm
        subst hu_eq; subst hu'_eq
        simpa [LLBCSharp.stateValTy_eq] using hty
      · rw [LLBCSharp.State.set_ne _ _ hi, hu] at hu'
        cases hu'
        exact LLBCSharp.EqUpToRegions.refl _
  | .abs aid idx, _, _, _, hupd, _ => by
    simp only [LLBCSharp.State.update] at hupd
    cases hfind : Ω.findAbs? aid with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd
        subst hupd
        refine ⟨fun _ h => h, fun id u u' hu hu' => ?_⟩
        have hEq : u' = u := by
          change (Ω.updateAbsVals aid (A.vals.set idx _)) id = some u' at hu'
          rw [LLBCSharp.State.updateAbsVals_apply] at hu'
          rw [hu] at hu'; cases hu'; rfl
        subst hEq; exact LLBCSharp.EqUpToRegions.refl _
      · simp [hlt] at hupd
  | .step h .fst, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update] at hupd
    cases hsub : Ω.lookup h with
    | none => simp [hsub] at hlook
    | some vh =>
      rw [hsub] at hlook hupd
      cases vh with
      | pair v₀ v₁ =>
        simp only [Option.some.injEq] at hlook
        subst hlook
        exact state_update_preserves_envTypesStrong_fanout hsub hupd
          (LLBCSharp.EqUpToRegions.pair hty (.refl _))
      | _ => simp at hlook
  | .step h .snd, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update] at hupd
    cases hsub : Ω.lookup h with
    | none => simp [hsub] at hlook
    | some vh =>
      rw [hsub] at hlook hupd
      cases vh with
      | pair v₀ v₁ =>
        simp only [Option.some.injEq] at hlook
        subst hlook
        exact state_update_preserves_envTypesStrong_fanout hsub hupd
          (LLBCSharp.EqUpToRegions.pair (.refl _) hty)
      | _ => simp at hlook
  | .step h .left, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update] at hupd
    cases hsub : Ω.lookup h with
    | none => simp [hsub] at hlook
    | some vh =>
      rw [hsub] at hlook hupd
      cases vh with
      | left v₀ τ₁ =>
        simp only [Option.some.injEq] at hlook
        subst hlook
        exact state_update_preserves_envTypesStrong_fanout hsub hupd
          (LLBCSharp.EqUpToRegions.sum hty (.refl _))
      | _ => simp at hlook
  | .step h .right, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update] at hupd
    cases hsub : Ω.lookup h with
    | none => simp [hsub] at hlook
    | some vh =>
      rw [hsub] at hlook hupd
      cases vh with
      | right v₀ τ₀ =>
        simp only [Option.some.injEq] at hlook
        subst hlook
        exact state_update_preserves_envTypesStrong_fanout hsub hupd
          (LLBCSharp.EqUpToRegions.sum (.refl _) hty)
      | _ => simp at hlook
  | .step h .borrowMut, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update] at hupd
    cases hsub : Ω.lookup h with
    | none => simp [hsub] at hlook
    | some vh =>
      rw [hsub] at hlook hupd
      cases vh with
      | borrowMut ℓ v₀ =>
        simp only [Option.some.injEq] at hlook
        subst hlook
        exact state_update_preserves_envTypesStrong_fanout hsub hupd
          (LLBCSharp.EqUpToRegions.refMut 0 0 hty)
      | _ => simp at hlook
  | .step h .loanShr, v_old, w, hlook, hupd, hty => by
    simp only [LLBCSharp.State.lookup] at hlook
    simp only [LLBCSharp.State.update] at hupd
    cases hsub : Ω.lookup h with
    | none => simp [hsub] at hlook
    | some vh =>
      rw [hsub] at hlook hupd
      cases vh with
      | loanShr ℓ v₀ =>
        simp only [Option.some.injEq] at hlook
        subst hlook
        exact state_update_preserves_envTypesStrong_fanout hsub hupd hty
      | _ => simp at hlook

/-- Guard stating that every `.move` step in `EvalOpGen` preserves the hole's type up to regions. -/
def EvalOpGen.MoveTyEqFanout {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal}, EvalOpGen tps Ω op v Ω' → Prop
  | _, _, _, _, .move (p := p) (v := v) _ _ _ _ _ _ => v.ty.eqUpToRegions p.ty = true
  | _, _, _, _, .copy _ _ => True
  | _, _, _, _, .const _ => True
  | _, _, _, _, .unit => True
  | _, _, _, _, .sumLeft he => he.MoveTyEqFanout
  | _, _, _, _, .sumRight he => he.MoveTyEqFanout
  | _, _, _, _, .pair h₀ h₁ _ => h₀.MoveTyEqFanout ∧ h₁.MoveTyEqFanout

/-- Guard stating that every `.move` step in `EvalRvalGen` preserves the hole's type up to regions. -/
def EvalRvalGen.MoveTyEqFanout {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal}, EvalRvalGen tps Ω rv v Ω' → Prop
  | _, _, _, _, .op he => he.MoveTyEqFanout
  | _, _, _, _, .mutBorrow _ _ _ _ _ _ _ _ => True
  | _, _, _, _, .sharedBorrow _ _ _ _ _ _ _ => True
  | _, _, _, _, .reservedBorrow _ _ _ _ _ _ => True
  | _, _, _, _, .unOpNeg he => he.MoveTyEqFanout
  | _, _, _, _, .unOpNot he => he.MoveTyEqFanout
  | _, _, _, _, .binOpAdd h₀ h₁ => h₀.MoveTyEqFanout ∧ h₁.MoveTyEqFanout
  | _, _, _, _, .binOpSub h₀ h₁ => h₀.MoveTyEqFanout ∧ h₁.MoveTyEqFanout
  | _, _, _, _, .binOpMul h₀ h₁ => h₀.MoveTyEqFanout ∧ h₁.MoveTyEqFanout
  | _, _, _, _, .binOpLe h₀ h₁ => h₀.MoveTyEqFanout ∧ h₁.MoveTyEqFanout
  | _, _, _, _, .binOpEq h₀ h₁ => h₀.MoveTyEqFanout ∧ h₁.MoveTyEqFanout

/-- Guard stating that every `.move` step in `EvalArgsGen` preserves the hole's type up to regions. -/
def EvalArgsGen.MoveTyEqFanout {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal}, EvalArgsGen tps Ω ops vs Ω' → Prop
  | _, _, _, _, .nil _ => True
  | _, _, _, _, .cons hh ht => hh.MoveTyEqFanout ∧ ht.MoveTyEqFanout

theorem evalOpGen_envTypesPreservedStrong_fanout (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal} (he : EvalOpGen tps Ω op v Ω'),
      ErasedAbsEmptyVals tps θ Ω → (∀ aid, Ω.UniqueAbsAt aid) → he.MoveTyEqFanout →
      EnvTypesPreservedStrongFanout (substGStateFanout tps θ Ω) (substGStateFanout tps θ Ω')
  | Ω, Ω', .move p, v, .move hnoTvar hres hlook _ hupd _, her, _, hmt => by
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    have hbot : substGValWith false (fun _ => 0) θ (.bot p.ty) = .bot (substGPlaceSym θ p).ty := by
      simp [substGValWith, substGPlaceSym_ty θ hnoTvar]
    have hupdc := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq hupd
    rw [hbot] at hupdc
    have hlookc := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq hlook
    have hty : LLBCSharp.EqUpToRegions (LLBCSharp.Val.bot (substGPlaceSym θ p).ty).ty
        (substGValWith false (fun _ => 0) θ v).ty := by
      simp only [LLBCSharp.Val.ty]
      rw [substGPlaceSym_ty θ hnoTvar]
      exact LLBCSharp.EqUpToRegions.symm
        (LLBCSharp.EqUpToRegions.trans (substGValWith_ty false (fun _ => 0) θ v)
          (eqUpToRegions_substGTySym_of_eqUpToRegions hmt θ))
    exact state_update_preserves_envTypesStrong_fanout hlookc hupdc hty
  | _, _, _, _, .copy _ _, _, _, _ => EnvTypesPreservedStrongFanout.refl _
  | _, _, _, _, .const _, _, _, _ => EnvTypesPreservedStrongFanout.refl _
  | _, _, _, _, .unit, _, _, _ => EnvTypesPreservedStrongFanout.refl _
  | _, _, _, _, .sumLeft he, her, huniq, hmt =>
    evalOpGen_envTypesPreservedStrong_fanout tps θ he her huniq hmt
  | _, _, _, _, .sumRight he, her, huniq, hmt =>
    evalOpGen_envTypesPreservedStrong_fanout tps θ he her huniq hmt
  | _, _, _, _, .pair h₀ h₁ _, her, huniq, hmt =>
    EnvTypesPreservedStrongFanout.trans
      (evalOpGen_envTypesPreservedStrong_fanout tps θ h₀ her huniq hmt.1)
      (evalOpGen_envTypesPreservedStrong_fanout tps θ h₁
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her h₀)
        (evalOpGen_uniqueAbsAt_fanout huniq h₀) hmt.2)

theorem evalOpGen_envTypesPreserved_fanout (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {op : GOperand} {v : GVal} (he : EvalOpGen tps Ω op v Ω')
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hmt : he.MoveTyEqFanout) :
    (substGStateFanout tps θ Ω).envTypesPreserved (substGStateFanout tps θ Ω') = Bool.true :=
  (evalOpGen_envTypesPreservedStrong_fanout tps θ he her huniq hmt).to_envTypesPreserved

theorem evalRvalGen_envTypesPreservedStrong_fanout (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal} (hr : EvalRvalGen tps Ω rv v Ω'),
      ErasedAbsEmptyVals tps θ Ω → (∀ aid, Ω.UniqueAbsAt aid) → hr.MoveTyEqFanout →
      EnvTypesPreservedStrongFanout (substGStateFanout tps θ Ω) (substGStateFanout tps θ Ω')
  | _, _, _, _, .op he, her, huniq, hmt =>
    evalOpGen_envTypesPreservedStrong_fanout tps θ he her huniq hmt
  | Ω, _, _, _, .mutBorrow (τ := τ) (v := v) _ hres hlook _ _ hupd _ htyEq, her, _, _ => by
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    have hlookc := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq hlook
    have hupdc := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq hupd
    have hty : LLBCSharp.EqUpToRegions (substGValWith false (fun _ => 0) θ (.loanMut 0 τ)).ty
        (substGValWith false (fun _ => 0) θ v).ty := by
      dsimp only [substGValWith, LLBCSharp.Val.ty]
      exact LLBCSharp.EqUpToRegions.symm
        (LLBCSharp.EqUpToRegions.trans (substGValWith_ty false (fun _ => 0) θ v)
          (eqUpToRegions_substGTySym_of_eqUpToRegions htyEq θ))
    exact state_update_preserves_envTypesStrong_fanout hlookc hupdc hty
  | _, _, _, _, .sharedBorrow (v := v) _ _ hlook _ hloan hupd huniq, her, _, _ => by
    have hlookc := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq hlook
    have hupdc := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq hupd
    cases hloan with
    | reuse heq =>
      subst heq
      exact state_update_preserves_envTypesStrong_fanout hlookc hupdc (LLBCSharp.EqUpToRegions.refl _)
    | fresh _ _ =>
      exact state_update_preserves_envTypesStrong_fanout hlookc hupdc (LLBCSharp.EqUpToRegions.refl _)
  | Ω, _, _, _, .reservedBorrow (v := v) _ hres hlook _ hloan hupd, her, _, _ => by
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    have hlookc := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq hlook
    have hupdc := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq hupd
    cases hloan with
    | reuse heq =>
      subst heq
      exact state_update_preserves_envTypesStrong_fanout hlookc hupdc (LLBCSharp.EqUpToRegions.refl _)
    | fresh _ _ =>
      exact state_update_preserves_envTypesStrong_fanout hlookc hupdc (LLBCSharp.EqUpToRegions.refl _)
  | _, _, _, _, .unOpNeg he, her, huniq, hmt | _, _, _, _, .unOpNot he, her, huniq, hmt =>
    evalOpGen_envTypesPreservedStrong_fanout tps θ he her huniq hmt
  | _, _, _, _, .binOpAdd h₀ h₁, her, huniq, hmt | _, _, _, _, .binOpSub h₀ h₁, her, huniq, hmt
  | _, _, _, _, .binOpMul h₀ h₁, her, huniq, hmt | _, _, _, _, .binOpLe h₀ h₁, her, huniq, hmt
  | _, _, _, _, .binOpEq h₀ h₁, her, huniq, hmt =>
    EnvTypesPreservedStrongFanout.trans
      (evalOpGen_envTypesPreservedStrong_fanout tps θ h₀ her huniq hmt.1)
      (evalOpGen_envTypesPreservedStrong_fanout tps θ h₁
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her h₀)
        (evalOpGen_uniqueAbsAt_fanout huniq h₀) hmt.2)

theorem evalRvalGen_envTypesPreserved_fanout (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {rv : GRval} {v : GVal} (hr : EvalRvalGen tps Ω rv v Ω')
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hmt : hr.MoveTyEqFanout) :
    (substGStateFanout tps θ Ω).envTypesPreserved (substGStateFanout tps θ Ω') = Bool.true :=
  (evalRvalGen_envTypesPreservedStrong_fanout tps θ hr her huniq hmt).to_envTypesPreserved

theorem evalArgsGen_envTypesPreservedStrong_fanout (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal} (ha : EvalArgsGen tps Ω ops vs Ω'),
      ErasedAbsEmptyVals tps θ Ω → (∀ aid, Ω.UniqueAbsAt aid) → ha.MoveTyEqFanout →
      EnvTypesPreservedStrongFanout (substGStateFanout tps θ Ω) (substGStateFanout tps θ Ω')
  | _, _, _, _, .nil _, _, _, _ => EnvTypesPreservedStrongFanout.refl _
  | _, _, _, _, .cons hh ht, her, huniq, hmt =>
    EnvTypesPreservedStrongFanout.trans
      (evalOpGen_envTypesPreservedStrong_fanout tps θ hh her huniq hmt.1)
      (evalArgsGen_envTypesPreservedStrong_fanout tps θ ht
        (evalOpGen_erasedAbsEmptyVals_fanout tps θ her hh)
        (evalOpGen_uniqueAbsAt_fanout huniq hh) hmt.2)

theorem evalArgsGen_envTypesPreserved_fanout (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal} (ha : EvalArgsGen tps Ω ops vs Ω')
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hmt : ha.MoveTyEqFanout) :
    (substGStateFanout tps θ Ω).envTypesPreserved (substGStateFanout tps θ Ω') = Bool.true :=
  (evalArgsGen_envTypesPreservedStrong_fanout tps θ ha her huniq hmt).to_envTypesPreserved

theorem erasedAbsEmptyVals_substSym_fanout (tps : List TyParamDecl) (θ : TySubst) (Ω : GState)
    (σ : LLBCSharp.SymId) (w : GVal) (her : ErasedAbsEmptyVals tps θ Ω) :
    ErasedAbsEmptyVals tps θ (Ω.substSym σ w) := by
  intro B hB hBer
  simp only [GState.substSym, List.mem_map] at hB
  rcases hB with ⟨A, hA, rfl⟩
  have hAer : A.isErased tps θ = true := hBer
  have ⟨hvals, hprojs⟩ := her A hA hAer
  exact ⟨by simp [hvals], hprojs⟩

theorem pipePairsAdjacent_substSym_fanout {Ω : GState} (hadj : PipePairsAdjacent Ω.abs)
    (σ : LLBCSharp.SymId) (w : GVal) :
    PipePairsAdjacent (Ω.substSym σ w).abs := by
  dsimp only [GState.substSym]
  refine pipePairsAdjacent_map_of_shape _ ?_ hadj
  intro _ _; rfl

theorem uniqueAbsAt_substSym_fanout {Ω : GState} (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (σ : LLBCSharp.SymId) (w : GVal) :
    ∀ aid, (Ω.substSym σ w).UniqueAbsAt aid := by
  intro aid
  dsimp only [GState.UniqueAbsAt, GState.substSym]
  exact uniqueAbsAt_map_of_absId (f := fun A => { A with vals := A.vals.map (GVal.substSym σ w) })
    (fun _ => rfl) (huniq aid)

theorem erasedAbsEmptyVals_updatePlaceGen_fanout (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {p : GPlace} {w v_p : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (hu : UpdatePlaceGen Ω p w v_p Ω') :
    ErasedAbsEmptyVals tps θ Ω' := by
  rcases hu with ⟨_, hres, _, _, hupd, _, _, _, _⟩
  exact erasedAbsEmptyVals_updateHole? tps θ her
    (GHole.uniqueAbsIn_of_insideAbs_false Ω (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide)))
    hupd

theorem pipePairsAdjacent_updatePlaceGen_fanout {Ω Ω' : GState} {p : GPlace} {w v_p : GVal}
    (hadj : PipePairsAdjacent Ω.abs) (hu : UpdatePlaceGen Ω p w v_p Ω') :
    PipePairsAdjacent Ω'.abs := by
  rcases hu with ⟨_, _, _, _, hupd, _, _, _, _⟩
  exact pipePairsAdjacent_updateHole? hadj hupd

theorem uniqueAbsAt_updatePlaceGen_fanout {Ω Ω' : GState} {p : GPlace} {w v_p : GVal}
    (huniq : ∀ aid, Ω.UniqueAbsAt aid) (hu : UpdatePlaceGen Ω p w v_p Ω') :
    ∀ aid, Ω'.UniqueAbsAt aid := by
  rcases hu with ⟨_, _, _, _, hupd, _, _, _, _⟩
  exact fun aid => uniqueAbsAt_updateHole? (huniq aid) hupd

theorem erasedAbsEmptyVals_assign_fanout (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' Ω'' : GState} {p : GPlace} {rv : GRval} {v v_p : GVal} {u : LLBCSharp.Unnamed}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hrv : EvalRvalGen tps Ω rv v Ω')
    (hupd : UpdatePlaceGen Ω' p v v_p Ω'') :
    ErasedAbsEmptyVals tps θ (Ω''.setIdent (.unnamed u) v_p) :=
  erasedAbsEmptyVals_setIdent tps θ
    (erasedAbsEmptyVals_updatePlaceGen_fanout tps θ (evalRvalGen_erasedAbsEmptyVals_fanout tps θ her hrv) hupd)
    (.unnamed u) v_p

theorem pipePairsAdjacent_assign_fanout {Ω Ω' Ω'' : GState} {p : GPlace} {rv : GRval}
    {v v_p : GVal} {u : LLBCSharp.Unnamed} (hadj : PipePairsAdjacent Ω.abs)
    (hrv : EvalRvalGen tps Ω rv v Ω') (hupd : UpdatePlaceGen Ω' p v v_p Ω'') :
    PipePairsAdjacent (Ω''.setIdent (.unnamed u) v_p).abs :=
  pipePairsAdjacent_setIdent
    (pipePairsAdjacent_updatePlaceGen_fanout (evalRvalGen_pipePairsAdjacent_fanout hadj hrv) hupd)
    (.unnamed u) v_p

theorem uniqueAbsAt_assign_fanout {Ω Ω' Ω'' : GState} {p : GPlace} {rv : GRval}
    {v v_p : GVal} {u : LLBCSharp.Unnamed} (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hrv : EvalRvalGen tps Ω rv v Ω') (hupd : UpdatePlaceGen Ω' p v v_p Ω'') :
    ∀ aid, (Ω''.setIdent (.unnamed u) v_p).UniqueAbsAt aid :=
  fun aid => uniqueAbsAt_setIdent
    (uniqueAbsAt_updatePlaceGen_fanout (evalRvalGen_uniqueAbsAt_fanout huniq hrv) hupd aid)
    (.unnamed u) v_p

/-- Condition that `Ω` has no `.symB σ _` matching `σ_old`. -/
def GState.noSymBFanout (σ_old : LLBCSharp.SymId) (Ω : GState) : Prop :=
  (∀ id v, Ω.lookupIdent? id = some v → v.noSymB σ_old = true) ∧
  (∀ A ∈ Ω.abs, ∀ v ∈ A.vals, v.noSymB σ_old = true)

/-- Condition that every `.sym σ_old τ` in `Ω` has size matching `substGVal θ w`. -/
def GState.symSizeMatchesAtFanout (Ω : GState) (θ : TySubst) (σ_old : LLBCSharp.SymId)
    (w : GVal) : Prop :=
  (∀ id v, Ω.lookupIdent? id = some v → GVal.symSizeMatches false (fun _ => 0) θ σ_old w v = true) ∧
  (∀ A ∈ Ω.abs, ∀ v ∈ A.vals, GVal.symSizeMatches false (fun _ => 0) θ σ_old w v = true)

private theorem lookup_map_snd_fanout {α β γ : Type} [BEq α] [LawfulBEq α] (f : β → γ) (q : α) :
    ∀ xs : List (α × β), (xs.map fun (k, v) => (k, f v)).lookup q = (xs.lookup q).map f
  | [] => rfl
  | (k, v) :: rest => by
    simp only [List.map_cons, List.lookup]
    cases q == k
    · exact lookup_map_snd_fanout f q rest
    · rfl

private theorem interleavePairs_map_stmt {α β : Type} (g : α → β) :
    ∀ xs ys : List α, (interleavePairs xs ys).map g = interleavePairs (xs.map g) (ys.map g)
  | [], ys => by simp [interleavePairs]
  | x :: xs, [] => by simp [interleavePairs]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, interleavePairs, interleavePairs_map_stmt g xs ys]

private theorem substGAbsListFanoutAux_map_stmt (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) (f : GRegionAbs → GRegionAbs)
    (g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs) :
    ∀ xs : List GRegionAbs,
      (∀ B ∈ xs, substGRegionAbsFanout? expandRefMut loanOf tps θ metaList (f B) =
        (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList B).map g) →
      (∀ B₁ ∈ xs, ∀ B₂ ∈ xs, isFanoutPipeMainPair (f B₁) (f B₂) = isFanoutPipeMainPair B₁ B₂) →
      substGAbsListFanoutAux expandRefMut loanOf tps θ metaList (xs.map f) =
        (substGAbsListFanoutAux expandRefMut loanOf tps θ metaList xs).map g
  | [], _, _ => rfl
  | [B], hsub, _ => hsub B List.mem_cons_self
  | B₁ :: B₂ :: rest, hsub, hpair => by
    simp only [List.map_cons, substGAbsListFanoutAux]
    rw [hpair B₁ List.mem_cons_self B₂ (List.mem_cons_of_mem _ List.mem_cons_self)]
    split
    · rw [List.map_append, interleavePairs_map_stmt,
        hsub B₁ List.mem_cons_self, hsub B₂ (List.mem_cons_of_mem _ List.mem_cons_self),
        substGAbsListFanoutAux_map_stmt expandRefMut loanOf tps θ metaList f g rest
          (fun C hC => hsub C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)))
          (fun C₁ hC₁ C₂ hC₂ => hpair C₁ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₁))
            C₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₂)))]
    · rw [List.map_append, hsub B₁ List.mem_cons_self]
      exact congrArg (_ ++ ·)
        (substGAbsListFanoutAux_map_stmt expandRefMut loanOf tps θ metaList f g (B₂ :: rest)
          (fun C hC => hsub C (List.mem_cons_of_mem _ hC))
          (fun C₁ hC₁ C₂ hC₂ => hpair C₁ (List.mem_cons_of_mem _ hC₁) C₂ (List.mem_cons_of_mem _ hC₂)))
termination_by xs => xs.length

private theorem mkFanoutMeta_map_self_stmt (tps : List TyParamDecl) (θ : TySubst)
    (f : GRegionAbs → GRegionAbs)
    (hf : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ) :
    ∀ xs : List GRegionAbs, mkFanoutMeta tps θ (xs.map f) = mkFanoutMeta tps θ xs
  | [] => rfl
  | B :: Bs => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf B
    simp only [mkFanoutMeta, List.map_cons, List.filterMap_cons, h1, h2, h3, h4, h5]
    split
    · exact mkFanoutMeta_map_self_stmt tps θ f hf Bs
    · exact congrArg (_ :: ·) (mkFanoutMeta_map_self_stmt tps θ f hf Bs)

theorem substGStateFanout_substSym (tps : List TyParamDecl) (θ : TySubst) {Ω : GState}
    {σ_old : LLBCSharp.SymId} {w : GVal}
    (hnb : Ω.noSymBFanout σ_old) (hsz : Ω.symSizeMatchesAtFanout θ σ_old w) :
    substGStateFanout tps θ (Ω.substSym σ_old w) =
      (substGStateFanout tps θ Ω).substSym σ_old (substGVal θ w) := by
  apply LLBCSharp.State.ext
  · intro q
    dsimp only [substGStateFanout]
    rw [substGStateFanoutWith_lookupIdent?, LLBCSharp.State.substSym_apply,
      substGStateFanoutWith_lookupIdent?]
    dsimp only [GState.substSym, GState.lookupIdent?]
    rw [lookup_map_snd_fanout (GVal.substSym σ_old w) q Ω.env]
    cases hlook : Ω.env.lookup q with
    | none => rfl
    | some v =>
      simp only [Option.map_some]
      exact congrArg some
        (substGValWith_substSym false (fun _ => 0) θ σ_old w (hnb.1 q v hlook) (hsz.1 q v hlook))
  · dsimp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout,
      GState.substSym, LLBCSharp.State.substSym]
    let f : GRegionAbs → GRegionAbs := fun A => { A with vals := A.vals.map (GVal.substSym σ_old w) }
    have hf_meta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
        (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
        (f B).fanoutCount tps θ = B.fanoutCount tps θ := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [mkFanoutMeta_map_self_stmt tps θ f hf_meta]
    refine substGAbsListFanoutAux_map_stmt false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs)
      f (LLBCSharp.RegionAbs.substSym σ_old (substGVal θ w)) Ω.abs ?_ ?_
    · intro B hB
      have hOne : ∀ idx regs cOpt,
          substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) (f B) idx regs cOpt =
            (substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) B idx regs cOpt).substSym
              σ_old (substGVal θ w) := by
        intro idx regs cOpt
        dsimp only [substGRegionAbsOne, LLBCSharp.RegionAbs.substSym, fanoutExtraVals]
        have hFo : (f B).isFannedOut = B.isFannedOut := rfl
        rw [hFo]
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        cases (idx == 0)
        · rfl
        · dsimp only [f]
          simp only [↓reduceIte, List.map_map, Function.comp_def, LLBCSharp.RegionAbs.mk.injEq,
            true_and, and_true]
          apply List.map_congr_left
          intro v hv
          exact substGValWith_substSym false (fun _ => 0) θ σ_old w (hnb.2 B hB v hv) (hsz.2 B hB v hv)
      have hEr : (f B).isErased tps θ = B.isErased tps θ := rfl
      have hFo : (f B).isFannedOut = B.isFannedOut := rfl
      have hFr : (f B).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
      dsimp only [substGRegionAbsFanout?]
      rw [hEr, hFo, hFr]
      cases B.isErased tps θ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases B.isFannedOut
        · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq,
            and_true]
          exact hOne 0 (B.fanoutRegions tps θ) none
        · simp only [↓reduceIte, List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro ⟨c, idx⟩ _
          exact hOne idx [c] (some c)
      · rfl
    · intro B₁ _ B₂ _; rfl

/-! ## Section 3: Per-Constructor `SymEvalStmtGen → SymEvalStmtITree` Lowering -/

private theorem list_eq_singleton_headD_fanout {α : Type _} :
    ∀ (xs : List α) (d : α), xs.length = 1 → [xs.headD d] = xs
  | [_], _, _ => rfl
  | [], _, h => by simp at h
  | _ :: _ :: _, _, h => by simp at h

/-- Lower `SymEvalStmtGen.skip`. -/
theorem symEvalStmtGen_skip_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ .skip) [(.unit, substGStateFanout tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.skip (substGStateFanout tps θ Ω) k

/-- Lower `SymEvalStmtGen.ret`. -/
theorem symEvalStmtGen_ret_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ .ret) [(.ret, substGStateFanout tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.ret (substGStateFanout tps θ Ω) k

/-- Lower `SymEvalStmtGen.panic`. -/
theorem symEvalStmtGen_panic_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ .panic) [(.panic, substGStateFanout tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.panic (substGStateFanout tps θ Ω) k

/-- Lower `SymEvalStmtGen.abort`. -/
theorem symEvalStmtGen_abort_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (R := R) (substGStateFanout tps θ Ω)
      (substGStmtSym θ .abort) [] [] (fun _ => ITree.abort) :=
  LLBCSharp.SymEvalStmtITree.abort (substGStateFanout tps θ Ω)

/-- Lower `SymEvalStmtGen.brk`. -/
theorem symEvalStmtGen_brk_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (i : Nat) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ (.brk i)) [(.brk i, substGStateFanout tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.brk (substGStateFanout tps θ Ω) i k

/-- Lower `SymEvalStmtGen.cont`. -/
theorem symEvalStmtGen_cont_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (i : Nat) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ (.cont i)) [(.cont i, substGStateFanout tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.cont (substGStateFanout tps θ Ω) i k

/-- Lower `SymEvalStmtGen.output`. -/
theorem symEvalStmtGen_output_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω : GState} {p : GPlace} {v v' : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hread : ReadPlaceGen Ω .imm p v) (hcopy : CopyValGen tps Ω v v')
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ (.output p)) [(.unit, substGStateFanout tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.output
    (readPlaceGen_substFanout tps θ her huniq hread)
    (copyValGen_substFanout hval hcopy)

/-- Lower `SymEvalStmtGen.assign` into `SymEvalStmtITree.assign`. -/
theorem symEvalStmtGen_assign_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω' Ω'' : GState} {p : GPlace} {rv : GRval} {v v_p : GVal} {u : LLBCSharp.Unnamed}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hrv : EvalRvalGen tps Ω rv v Ω') (hupd : UpdatePlaceGen Ω' p v v_p Ω'')
    (hfresh : Ω''.lookupIdent? (.unnamed u) = none)
    (htys_rv : (substGStateFanout tps θ Ω).envTypesPreserved (substGStateFanout tps θ Ω') = Bool.true)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ (.assign p rv))
      [(.unit, substGStateFanout tps θ (Ω''.setIdent (.unnamed u) v_p))] [k]
      (LLBCSharp.applyAssignITree (substGStateFanout tps θ Ω) (substGPlaceSym θ p)
        (substGRvalSym θ rv) (substGVal θ v) (substGVal θ v_p) u k) := by
  have her' := evalRvalGen_erasedAbsEmptyVals_fanout tps θ her hrv
  have huniq' := evalRvalGen_uniqueAbsAt_fanout huniq hrv
  have hrv_c := evalRvalGen_substFanout hval her huniq hrv
  obtain ⟨hc, hres_c, hlook_c, hover_c, hupd_c, hsize_p, hsize_v, hty_p_eq, hty_v_eq⟩ :=
    updatePlaceGen_substFanout tps θ her' huniq' hupd
  have hfresh_c : (substGStateFanout tps θ Ω'') (.unnamed u) = none := by
    simp [substGStateFanout, substGStateFanoutWith_lookupIdent?, hfresh]
  have hty_v : LLBCSharp.EqUpToRegions
      (LLBCSharp.stateValTy (substGStateFanout tps θ Ω') (substGVal θ v)) (substGPlaceSym θ p).ty := by
    rw [LLBCSharp.eqUpToRegions_stateValTy_iff]
    exact hty_v_eq
  have hty_p : ∀ _ : (substGVal θ v_p).isBot = Bool.false ∨ ∀ id, hc ≠ .id id,
      LLBCSharp.eraseTyData (LLBCSharp.stateValTy (substGStateFanout tps θ Ω') (substGVal θ v_p)) =
        LLBCSharp.eraseTyData (substGPlaceSym θ p).ty := by
    intro _
    rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]
    exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_p_eq
  have hty_bor : ∀ _ : hc.insideBorrowedValue = Bool.true,
      LLBCSharp.EqUpToRegions (substGVal θ v).ty (substGVal θ v_p).ty := fun _ =>
    LLBCSharp.EqUpToRegions.trans hty_v_eq hty_p_eq.symm
  dsimp only [substGStateFanout] at *
  rw [substGStateFanoutWith_setIdent]
  exact LLBCSharp.SymEvalStmtITree.assign hrv_c hres_c hlook_c hover_c hupd_c hfresh_c
    hsize_p hsize_v htys_rv hty_v hty_p hty_bor

/-- Lower `SymEvalStmtGen.ifTrue`. -/
theorem symEvalStmtGen_ifTrue_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω' : GState} {op : GOperand} {s₀ s₁ : GStmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hcond : EvalOpGen tps Ω op (.lit (.bool true)) Ω')
    (htys : (substGStateFanout tps θ Ω).envTypesPreserved (substGStateFanout tps θ Ω') = Bool.true)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω')
      (substGStmtSym θ s₀) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ (.ite op s₀ s₁)) S K k := by
  have hcond_c := evalOpGen_substFanout hval her huniq hcond
  exact LLBCSharp.SymEvalStmtITree.ifTrue hcond_c heval htys

/-- Lower `SymEvalStmtGen.ifFalse`. -/
theorem symEvalStmtGen_ifFalse_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω' : GState} {op : GOperand} {s₀ s₁ : GStmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hcond : EvalOpGen tps Ω op (.lit (.bool false)) Ω')
    (htys : (substGStateFanout tps θ Ω).envTypesPreserved (substGStateFanout tps θ Ω') = Bool.true)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω')
      (substGStmtSym θ s₁) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ (.ite op s₀ s₁)) S K k := by
  have hcond_c := evalOpGen_substFanout hval her huniq hcond
  exact LLBCSharp.SymEvalStmtITree.ifFalse hcond_c heval htys

/-- Lower `SymEvalStmtGen.ifSymbolic` into `SymEvalStmtITree.ifSymbolic`. -/
theorem symEvalStmtGen_ifSymbolic_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω' : GState} {op : GOperand} {v : GVal} {σ : LLBCSharp.SymId} {s₀ s₁ : GStmt}
    {S₀ S₁ : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K₀ K₁ : List (LLBCSharp.ContITree E R)} {k₀ k₁ : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hcond : EvalOpGen tps Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
    (hnb : Ω'.noSymBFanout σ)
    (hsz₀ : Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool true)))
    (hsz₁ : Ω'.symSizeMatchesAtFanout θ σ (.lit (.bool false)))
    (htys : (substGStateFanout tps θ Ω).envTypesPreserved (substGStateFanout tps θ Ω') = Bool.true)
    (heval₀ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (substGStateFanout tps θ (Ω'.substSym σ (.lit (.bool true)))) (substGStmtSym θ s₀) S₀ K₀ k₀)
    (heval₁ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (substGStateFanout tps θ (Ω'.substSym σ (.lit (.bool false)))) (substGStmtSym θ s₁) S₁ K₁ k₁) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ (.ite op s₀ s₁)) (S₀ ++ S₁) (K₀ ++ K₁)
      (fun ρ => ITree.bind (LLBCSharp.translateOperandITree (substGStateFanout tps θ Ω) (substGOperandSym θ op) ρ) fun
        | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub) := by
  have hcond_c := evalOpGen_substFanout hval her huniq hcond
  have hsym_c : (substGVal θ v).stripLoans = .sym σ .bool := by
    change (substGValWith false (fun _ => 0) θ v).stripLoans = .sym σ .bool
    rw [substGValWith_stripLoans, hsym]; rfl
  rw [substGStateFanout_substSym tps θ hnb hsz₀] at heval₀
  rw [substGStateFanout_substSym tps θ hnb hsz₁] at heval₁
  exact LLBCSharp.SymEvalStmtITree.ifSymbolic hcond_c hsym_c heval₀ heval₁ htys

/-- Lower `SymEvalStmtGen.matchSumLeft` into `SymEvalStmtITree.matchSum`. -/
theorem symEvalStmtGen_matchSumLeft_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {p : GPlace} {s₀ s₁ : GStmt} {v w : GVal} {τ₁ : GTy}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hread : ReadPlaceGen Ω .imm p v) (hleft : v.stripLoans = .left w τ₁)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ s₀) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ (.matchSum p s₀ s₁)) S K k := by
  have hread_c := readPlaceGen_substFanout tps θ her huniq hread
  have hleft_c : (substGVal θ v).stripLoans = .left (substGVal θ w) (substGTySym θ τ₁) := by
    change (substGValWith false (fun _ => 0) θ v).stripLoans = _
    rw [substGValWith_stripLoans, hleft]; rfl
  exact LLBCSharp.SymEvalStmtITree.matchSum hread_c
    (Or.inl ⟨substGVal θ w, substGTySym θ τ₁, hleft_c, rfl⟩) heval

/-- Lower `SymEvalStmtGen.matchSumRight` into `SymEvalStmtITree.matchSum`. -/
theorem symEvalStmtGen_matchSumRight_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {p : GPlace} {s₀ s₁ : GStmt} {v w : GVal} {τ₀ : GTy}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hread : ReadPlaceGen Ω .imm p v) (hright : v.stripLoans = .right τ₀ w)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ s₁) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ (.matchSum p s₀ s₁)) S K k := by
  have hread_c := readPlaceGen_substFanout tps θ her huniq hread
  have hright_c : (substGVal θ v).stripLoans = .right (substGVal θ w) (substGTySym θ τ₀) := by
    change (substGValWith false (fun _ => 0) θ v).stripLoans = _
    rw [substGValWith_stripLoans, hright]; rfl
  exact LLBCSharp.SymEvalStmtITree.matchSum hread_c
    (Or.inr ⟨substGVal θ w, substGTySym θ τ₀, hright_c, rfl⟩) heval

/-- Lower `SymEvalStmtGen.seq`. -/
theorem symEvalStmtGen_seq_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {s₀ s₁ : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
    {K₀ K : List (LLBCSharp.ContITree E R)} {k₀ : LLBCSharp.ContITree E R}
    (heval₀ : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ s₀) (S₀.map fun p => (p.1, substGStateFanout tps θ p.2)) K₀ k₀)
    (hcont : LLBCSharp.SymEvalContITree prog fnEnv
      (S₀.map fun p => (p.1, substGStateFanout tps θ p.2))
      (substGStmtSym θ s₁)
      (S.map fun p => (p.1, substGStateFanout tps θ p.2)) K K₀) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ (.seq s₀ s₁))
      (S.map fun p => (p.1, substGStateFanout tps θ p.2)) K k₀ :=
  LLBCSharp.SymEvalStmtITree.seq heval₀ hcont

/-- Lower `SymEvalContGen.nil`. -/
theorem symEvalContGen_nil_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (_tps : List TyParamDecl) (θ : TySubst) (s : GStmt) :
    LLBCSharp.SymEvalContITree prog fnEnv (R := R) [] (substGStmtSym θ s) [] [] [] :=
  LLBCSharp.SymEvalContITree.nil (substGStmtSym θ s)

/-- Lower `SymEvalContGen.consUnit`. -/
theorem symEvalContGen_consUnit_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {rest S₁ S_rest : List (LLBCSharp.Outcome × GState)} {s : GStmt}
    {K₁ K_rest K₀_rest : List (LLBCSharp.ContITree E R)} {k_unit : LLBCSharp.ContITree E R}
    (heval₁ : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ s) (S₁.map fun p => (p.1, substGStateFanout tps θ p.2)) K₁ k_unit)
    (hrest : LLBCSharp.SymEvalContITree prog fnEnv
      (rest.map fun p => (p.1, substGStateFanout tps θ p.2)) (substGStmtSym θ s)
      (S_rest.map fun p => (p.1, substGStateFanout tps θ p.2)) K_rest K₀_rest) :
    LLBCSharp.SymEvalContITree prog fnEnv
      (((.unit, Ω) :: rest).map fun p => (p.1, substGStateFanout tps θ p.2))
      (substGStmtSym θ s)
      ((S₁ ++ S_rest).map fun p => (p.1, substGStateFanout tps θ p.2))
      (K₁ ++ K_rest) (k_unit :: K₀_rest) := by
  have hc := LLBCSharp.SymEvalContITree.consUnit heval₁ hrest
  rw [← List.map_append] at hc
  exact hc

/-- Lower `SymEvalContGen.consOther`. -/
theorem symEvalContGen_consOther_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    {r : LLBCSharp.Outcome} {Ω : GState} {rest S_rest : List (LLBCSharp.Outcome × GState)}
    {s : GStmt} {K_rest K₀_rest : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (hne : r ≠ .unit)
    (hrest : LLBCSharp.SymEvalContITree prog fnEnv
      (rest.map fun p => (p.1, substGStateFanout tps θ p.2)) (substGStmtSym θ s)
      (S_rest.map fun p => (p.1, substGStateFanout tps θ p.2)) K_rest K₀_rest) :
    LLBCSharp.SymEvalContITree prog fnEnv
      (((r, Ω) :: rest).map fun p => (p.1, substGStateFanout tps θ p.2))
      (substGStmtSym θ s)
      (((r, Ω) :: S_rest).map fun p => (p.1, substGStateFanout tps θ p.2))
      (k :: K_rest) (k :: K₀_rest) :=
  LLBCSharp.SymEvalContITree.consNonUnit hne hrest

/-- Lower `SymEvalStmtGen.join` parameterized by a `StateRelGen → StateRelITree` callback. -/
theorem symEvalStmtGen_join_fanout_lower {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {s : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
    {K₀ K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ s) (S₀.map fun p => (p.1, substGStateFanout tps θ p.2)) K₀ k)
    (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
    (hjoin : ∀ (i : Nat) (hi : i < S₀.length),
      ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        LLBCSharp.StateRelITree
          (substGStateFanout tps θ (S₀[i]'hi).2)
          (substGStateFanout tps θ (S[j]'hj).2)
          (K[j]'(by omega)) (K₀[i]'(by omega)))
    (hback : ∀ r Ω₁, (r, Ω₁) ∈ S →
      ∃ Ω₀', ∃ k₁ k₀ : LLBCSharp.ContITree E R, (r, Ω₀') ∈ S₀ ∧
        LLBCSharp.StateRelITree
          (substGStateFanout tps θ Ω₀') (substGStateFanout tps θ Ω₁) k₁ k₀) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateFanout tps θ Ω)
      (substGStmtSym θ s) (S.map fun p => (p.1, substGStateFanout tps θ p.2)) K k := by
  refine LLBCSharp.SymEvalStmtITree.join heval (by simp [hlen₀]) (by simp [hlen]) ?_ ?_
  · intro i hi
    have hi₀ : i < S₀.length := by simpa using hi
    obtain ⟨j, hj, hout, hrel⟩ := hjoin i hi₀
    exact ⟨j, by simpa using hj, by simpa using hout, by simpa using hrel⟩
  · intro r Ω₁_c hr_mem
    simp only [List.mem_map] at hr_mem
    rcases hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩
    cases hEq
    obtain ⟨Ω₀', k₁, k₀, hp_mem, hrel⟩ := hback r' Ω₁ hq_mem
    exact ⟨substGStateFanout tps θ Ω₀', k₁, k₀, List.mem_map.mpr ⟨(r', Ω₀'), hp_mem, rfl⟩, hrel⟩

/-- Combined generic state invariant preserved across fan-out symbolic evaluation:
    erased abstractions have empty `vals`/`projs`, `(pipe, main)` pairs stay adjacent,
    and every `AbsId` occurs at most once. -/
def FanoutStmtInv (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) : Prop :=
  ErasedAbsEmptyVals tps θ Ω ∧ PipePairsAdjacent Ω.abs ∧ (∀ aid, Ω.UniqueAbsAt aid)

mutual
/-- Local obligation ensuring `FanoutStmtInv` is preserved across every `reorg`,
    `callSymbolic`, `postReorg`, `join`, and `postSplitPendingAndClear` node of `d`. -/
def SymEvalStmtGen.invPreservedFanout {tps : List TyParamDecl} {gprog : GProg}
    {gexterns : List GFunSig} (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg (Ω₀ := Ω₀) (Ω₁ := Ω₁) _ heval =>
    (FanoutStmtInv tps θ Ω₀ → FanoutStmtInv tps θ Ω₁) ∧ heval.invPreservedFanout θ
  | _, _, _, .skip _ | _, _, _, .output _ _ | _, _, _, .assign _ _ _
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _
  | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .seq heval₀ hcont => heval₀.invPreservedFanout θ ∧ hcont.invPreservedFanout θ
  | _, _, _, .ifTrue _ heval | _, _, _, .ifFalse _ heval
  | _, _, _, .matchSumLeft _ _ heval | _, _, _, .matchSumRight _ _ heval =>
    heval.invPreservedFanout θ
  | _, _, _, .ifSymbolic _ _ heval₀ heval₁ =>
    heval₀.invPreservedFanout θ ∧ heval₁.invPreservedFanout θ
  | _, _, _, .callSymbolic (Ω_n := Ω_n) (Ω' := Ω') (v_p := v_p) (u := u) .. =>
    FanoutStmtInv tps θ Ω_n → FanoutStmtInv tps θ (Ω'.setIdent (.unnamed u) v_p)
  | _, _, _, .callSymbolicWithPanic (Ω_n := Ω_n) (Ω_panic_abs := Ω_panic_abs)
      (Ω' := Ω') (v_p := v_p) (u := u) _ _ _ _ _ _ _ _ _ _ _ _ hunw =>
    (FanoutStmtInv tps θ Ω_n →
      FanoutStmtInv tps θ (Ω'.setIdent (.unnamed u) v_p) ∧
      FanoutStmtInv tps θ Ω_panic_abs) ∧
    hunw.invPreservedFanout θ
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval _ _ =>
    heval.invPreservedFanout θ ∧
      (∀ q ∈ S, ∃ p ∈ S₀, FanoutStmtInv tps θ p.2 → FanoutStmtInv tps θ q.2)
  | _, _, _, .join (S₀ := S₀) (S := S) heval _ _ =>
    heval.invPreservedFanout θ ∧
      (∀ q ∈ S, ∃ p ∈ S₀, FanoutStmtInv tps θ p.2 → FanoutStmtInv tps θ q.2)
  | _, _, _, .postSplitPendingAndClear (Ω := Ω) (Ω₂ := Ω₂) (aid := aid) (pre := pre) (suf := suf)
      (τ_in := τ_in) (v_gb := v_gb) (targets := targets) heval .. =>
    heval.invPreservedFanout θ ∧
      (FanoutStmtInv tps θ Ω →
        FanoutStmtInv tps θ ((updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf)))

/-- Local obligation ensuring `FanoutStmtInv` is preserved across `SymEvalContGen`. -/
def SymEvalContGen.invPreservedFanout {tps : List TyParamDecl} {gprog : GProg}
    {gexterns : List GFunSig} (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit heval hrest => heval.invPreservedFanout θ ∧ hrest.invPreservedFanout θ
  | _, _, _, .consOther _ hrest => hrest.invPreservedFanout θ
end

mutual
theorem symEvalStmtGen_inv_fanout {tps : List TyParamDecl} {gprog : GProg}
    {gexterns : List GFunSig} (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S),
      FanoutStmtInv tps θ Ω → d.invPreservedFanout θ →
      ∀ p ∈ S, FanoutStmtInv tps θ p.2
  | _, _, _, .reorg _ heval, hinv, hv =>
    symEvalStmtGen_inv_fanout θ heval (hv.1 hinv) hv.2
  | _, _, _, .skip _, hinv, _ => fun p hp => by
    rw [List.mem_singleton] at hp; subst hp; exact hinv
  | _, _, _, .seq heval₀ hcont, hinv, hv =>
    symEvalContGen_inv_fanout θ hcont (symEvalStmtGen_inv_fanout θ heval₀ hinv hv.1) hv.2
  | _, _, _, .ifTrue hcond heval, ⟨her, hadj, huniq⟩, hv =>
    symEvalStmtGen_inv_fanout θ heval
      ⟨evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond,
       evalOpGen_pipePairsAdjacent_fanout hadj hcond,
       evalOpGen_uniqueAbsAt_fanout huniq hcond⟩ hv
  | _, _, _, .ifFalse hcond heval, ⟨her, hadj, huniq⟩, hv =>
    symEvalStmtGen_inv_fanout θ heval
      ⟨evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond,
       evalOpGen_pipePairsAdjacent_fanout hadj hcond,
       evalOpGen_uniqueAbsAt_fanout huniq hcond⟩ hv
  | _, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) hcond _ heval₀ heval₁, ⟨her, hadj, huniq⟩, hv =>
    fun p hp => by
      have her' := evalOpGen_erasedAbsEmptyVals_fanout tps θ her hcond
      have hadj' := evalOpGen_pipePairsAdjacent_fanout hadj hcond
      have huniq' := evalOpGen_uniqueAbsAt_fanout huniq hcond
      have hinv₀ : FanoutStmtInv tps θ (Ω'.substSym σ (.lit (.bool true))) :=
        ⟨erasedAbsEmptyVals_substSym_fanout tps θ Ω' σ (.lit (.bool true)) her',
         pipePairsAdjacent_substSym_fanout hadj' σ (.lit (.bool true)),
         uniqueAbsAt_substSym_fanout huniq' σ (.lit (.bool true))⟩
      have hinv₁ : FanoutStmtInv tps θ (Ω'.substSym σ (.lit (.bool false))) :=
        ⟨erasedAbsEmptyVals_substSym_fanout tps θ Ω' σ (.lit (.bool false)) her',
         pipePairsAdjacent_substSym_fanout hadj' σ (.lit (.bool false)),
         uniqueAbsAt_substSym_fanout huniq' σ (.lit (.bool false))⟩
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · exact symEvalStmtGen_inv_fanout θ heval₀ hinv₀ hv.1 p hp
      · exact symEvalStmtGen_inv_fanout θ heval₁ hinv₁ hv.2 p hp
  | _, _, _, .matchSumLeft _ _ heval, hinv, hv =>
    symEvalStmtGen_inv_fanout θ heval hinv hv
  | _, _, _, .matchSumRight _ _ heval, hinv, hv =>
    symEvalStmtGen_inv_fanout θ heval hinv hv
  | _, _, _, .output _ _, hinv, _ => fun p hp => by
    rw [List.mem_singleton] at hp; subst hp; exact hinv
  | _, _, _, .assign hrv hupd _, ⟨her, hadj, huniq⟩, _ => fun p hp => by
    rw [List.mem_singleton] at hp; subst hp
    exact ⟨erasedAbsEmptyVals_assign_fanout tps θ her hrv hupd,
      pipePairsAdjacent_assign_fanout hadj hrv hupd,
      uniqueAbsAt_assign_fanout huniq hrv hupd⟩
  | _, _, _, .ret _, hinv, _ | _, _, _, .panic _, hinv, _
  | _, _, _, .brk _ _, hinv, _ | _, _, _, .cont _ _, hinv, _ => fun p hp => by
    rw [List.mem_singleton] at hp; subst hp; exact hinv
  | _, _, _, .abort _, _, _ => fun _ hp => by cases hp
  | _, _, _, .callSymbolic _ _ _ _ _ _ _ hargs _ _ _ _, ⟨her, hadj, huniq⟩, hv => fun p hp => by
    rw [List.mem_singleton] at hp; subst hp
    exact hv ⟨evalArgsGen_erasedAbsEmptyVals_fanout tps θ her hargs,
      evalArgsGen_pipePairsAdjacent_fanout hadj hargs,
      evalArgsGen_uniqueAbsAt_fanout huniq hargs⟩
  | _, _, _, .callSymbolicWithPanic _ _ _ _ _ _ _ hargs _ _ _ _ hunw,
      ⟨her, hadj, huniq⟩, hv => fun p hp => by
    have hinv_n : FanoutStmtInv tps θ _ :=
      ⟨evalArgsGen_erasedAbsEmptyVals_fanout tps θ her hargs,
       evalArgsGen_pipePairsAdjacent_fanout hadj hargs,
       evalArgsGen_uniqueAbsAt_fanout huniq hargs⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (hv.1 hinv_n).1
    · exact symEvalStmtGen_inv_fanout θ hunw (hv.1 hinv_n).2 hv.2 p hp
  | _, _, _, .postReorg heval _ _, hinv, hv => fun q hq => by
    have hS₀ := symEvalStmtGen_inv_fanout θ heval hinv hv.1
    obtain ⟨p, hp, himp⟩ := hv.2 q hq
    exact himp (hS₀ p hp)
  | _, _, _, .join heval _ _, hinv, hv => fun q hq => by
    have hS₀ := symEvalStmtGen_inv_fanout θ heval hinv hv.1
    obtain ⟨p, hp, himp⟩ := hv.2 q hq
    exact himp (hS₀ p hp)
  | _, _, _, .postSplitPendingAndClear heval .., hinv, hv =>
    fun p hp => by
      rw [List.mem_singleton] at hp; subst hp
      exact hv.2 (symEvalStmtGen_inv_fanout θ heval hinv hv.1 _ List.mem_cons_self)

theorem symEvalContGen_inv_fanout {tps : List TyParamDecl} {gprog : GProg}
    {gexterns : List GFunSig} (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S),
      (∀ p ∈ S₀, FanoutStmtInv tps θ p.2) → c.invPreservedFanout θ →
      ∀ p ∈ S, FanoutStmtInv tps θ p.2
  | _, _, _, .nil _, _, _ => fun _ hp => by cases hp
  | _, _, _, .consUnit heval hrest, hinv, hv => fun p hp => by
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact symEvalStmtGen_inv_fanout θ heval (hinv _ List.mem_cons_self) hv.1 p hp
    · exact symEvalContGen_inv_fanout θ hrest (fun q hq => hinv q (List.mem_cons_of_mem _ hq)) hv.2 p hp
  | _, _, _, .consOther _ hrest, hinv, hv => fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hinv _ List.mem_cons_self
    · exact symEvalContGen_inv_fanout θ hrest (fun q hq => hinv q (List.mem_cons_of_mem _ hq)) hv p hp
end

end LeanDev.LLBCSharp.Generic
