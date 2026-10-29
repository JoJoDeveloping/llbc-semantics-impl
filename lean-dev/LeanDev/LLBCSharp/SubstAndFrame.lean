/-
  Identifier Substitution and Framing (`Appendix D.1`, Lemmas D.1–D.4 of arXiv:2404.02680):
  - Identifier renaming/substitution (`IdSubst`) on `Val`, `RegionAbs`, `Hole`, `State`
  - Lemma D.1 (`StateRel.applySubst`): Preservation of `StateRel` (`≤`) under injective `IdSubst`
  - Lemma D.2 (`EvalOp.applySubst`, `EvalRval.applySubst`, `Reorg.applySubst`,
    `StepEvalStmt.applySubst`, `SymEvalStmt.applySubst`, `InstSig.applySubst`,
    `InitSym.applySubst`, `FinalSym.applySubst`, `BorrowChecks.renameVars`):
    Preservation of evaluation, reorganization, and borrow-checking under injective `IdSubst`
  - Concrete symbolic-value instantiation (`State.substSym` for plain values of matching size)
  - Disjoint state union (`State.union`) algebra and lookup/update lemmas
  - Frame condition `LeFramable Ω Ω' Ω_f` and Lemma D.3 (`StateRel.frame`)
  - Lemma D.4 (`EvalOp.frame`, `EvalRval.frame`, `Reorg.frame`, `StepEvalStmt.frame`, `SymEvalStmt.frame`)
-/
import LeanDev.LLBCSharp.HoleLemmas
import LeanDev.LLBCSharp.Simulation

namespace LeanDev.LLBCSharp

/-! ## Part 1: Identifier Renaming / Substitution (`IdSubst`) -/

/-- Substitution / renaming of loan identifiers, symbolic value identifiers,
    region abstraction identifiers, anonymous variables, and named program variables. -/
structure IdSubst where
  loan : Loan → Loan := id
  sym : SymId → SymId := id
  absId : AbsId → AbsId := id
  unnamed : Unnamed → Unnamed := id
  var : Var → Var := id

namespace IdSubst

/-- Identity substitution. -/
def idSubst : IdSubst := {}

/-- Composition of two identifier substitutions (`(sub₂.comp sub₁)` applies `sub₁` then `sub₂`). -/
def comp (sub₂ sub₁ : IdSubst) : IdSubst where
  loan := sub₂.loan ∘ sub₁.loan
  sym := sub₂.sym ∘ sub₁.sym
  absId := sub₂.absId ∘ sub₁.absId
  unnamed := sub₂.unnamed ∘ sub₁.unnamed
  var := sub₂.var ∘ sub₁.var

/-- An `IdSubst` is injective when all five component maps are injective. -/
structure Injective (sub : IdSubst) : Prop where
  loan : Function.Injective sub.loan
  sym : Function.Injective sub.sym
  absId : Function.Injective sub.absId
  unnamed : Function.Injective sub.unnamed
  var : Function.Injective sub.var

theorem Injective.idSubst : idSubst.Injective where
  loan := Function.injective_id
  sym := Function.injective_id
  absId := Function.injective_id
  unnamed := Function.injective_id
  var := Function.injective_id

theorem Injective.comp {sub₂ sub₁ : IdSubst}
    (h₂ : sub₂.Injective) (h₁ : sub₁.Injective) :
    (sub₂.comp sub₁).Injective where
  loan := h₂.loan.comp h₁.loan
  sym := h₂.sym.comp h₁.sym
  absId := h₂.absId.comp h₁.absId
  unnamed := h₂.unnamed.comp h₁.unnamed
  var := h₂.var.comp h₁.var

/-- Apply an `IdSubst` to an environment identifier (`Ident`). -/
def applyIdent (sub : IdSubst) : Ident → Ident
  | .var x => .var (sub.var x)
  | .unnamed u => .unnamed (sub.unnamed u)

@[simp]
theorem applyIdent_var (sub : IdSubst) (x : Var) :
    sub.applyIdent (.var x) = .var (sub.var x) := rfl

@[simp]
theorem applyIdent_unnamed (sub : IdSubst) (u : Unnamed) :
    sub.applyIdent (.unnamed u) = .unnamed (sub.unnamed u) := rfl

@[simp]
theorem applyIdent_idSubst (id : Ident) :
    idSubst.applyIdent id = id := by
  cases id <;> rfl

@[simp]
theorem applyIdent_comp (sub₂ sub₁ : IdSubst) (id : Ident) :
    (sub₂.comp sub₁).applyIdent id = sub₂.applyIdent (sub₁.applyIdent id) := by
  cases id <;> rfl

theorem Injective.applyIdent {sub : IdSubst} (h : sub.Injective) :
    Function.Injective sub.applyIdent := by
  intro i₁ i₂ heq
  cases i₁ <;> cases i₂ <;> simp [IdSubst.applyIdent] at heq
  · exact congrArg Ident.var (h.var heq)
  · exact congrArg Ident.unnamed (h.unnamed heq)

/-- Substitution that only renames program variables via `ren : Var → Var`. -/
def ofVar (ren : Var → Var) : IdSubst where
  var := ren

theorem Injective.ofVar {ren : Var → Var} (hren : Function.Injective ren) :
    (ofVar ren).Injective where
  loan := Function.injective_id
  sym := Function.injective_id
  absId := Function.injective_id
  unnamed := Function.injective_id
  var := hren

/-- Substitution that shifts program variables by `shiftVar k`. -/
def ofShiftVar (k : Nat) : IdSubst :=
  ofVar (shiftVar k)

theorem Injective.ofShiftVar (k : Nat) : (ofShiftVar k).Injective :=
  Injective.ofVar (fun _ _ h => (shiftVar_inj k).mp h)

end IdSubst

/-- Apply an identifier substitution `sub` to a value `v`. -/
def Val.applySubst (sub : IdSubst) : Val → Val
  | .lit l => .lit l
  | .bot τ => .bot τ
  | .left v τ₁ => .left (v.applySubst sub) τ₁
  | .right v τ₀ => .right (v.applySubst sub) τ₀
  | .pair v₀ v₁ => .pair (v₀.applySubst sub) (v₁.applySubst sub)
  | .loanMut ℓ τ => .loanMut (sub.loan ℓ) τ
  | .borrowMut ℓ v => .borrowMut (sub.loan ℓ) (v.applySubst sub)
  | .loanShr ℓ v => .loanShr (sub.loan ℓ) (v.applySubst sub)
  | .borrowShr ℓ => .borrowShr (sub.loan ℓ)
  | .borrowRes ℓ => .borrowRes (sub.loan ℓ)
  | .sym σ τ => .sym (sub.sym σ) τ
  | .ignored τ => .ignored τ

@[simp]
theorem Val.applySubst_ty (sub : IdSubst) (v : Val) :
    (v.applySubst sub).ty = v.ty := by
  induction v with
  | lit l => cases l <;> rfl
  | left v τ₁ ih => simp [Val.applySubst, Val.ty, ih]
  | right v τ₀ ih => simp [Val.applySubst, Val.ty, ih]
  | pair v₀ v₁ ih₀ ih₁ => simp [Val.applySubst, Val.ty, ih₀, ih₁]
  | bot _ | loanMut _ _ | sym _ _ | ignored _ | borrowShr _ | borrowRes _ => rfl
  | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.applySubst, Val.ty, ih]

@[simp]
theorem Val.applySubst_idSubst (v : Val) :
    v.applySubst IdSubst.idSubst = v := by
  unfold IdSubst.idSubst
  induction v <;> simp [Val.applySubst, *]

@[simp]
theorem Val.applySubst_comp (sub₂ sub₁ : IdSubst) (v : Val) :
    v.applySubst (sub₂.comp sub₁) = (v.applySubst sub₁).applySubst sub₂ := by
  unfold IdSubst.comp
  induction v <;> simp [Val.applySubst, *]

theorem Val.applySubst_ofVar (ren : Var → Var) (v : Val) :
    v.applySubst (IdSubst.ofVar ren) = v := by
  unfold IdSubst.ofVar
  induction v <;> simp [Val.applySubst, *]

@[simp]
theorem Val.sizeof_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).sizeof = v.sizeof := by
  induction v <;> simp [Val.applySubst, Val.sizeof, *]

@[simp]
theorem Val.isConcrete_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).isConcrete = v.isConcrete := by
  induction v <;> simp [Val.applySubst, Val.isConcrete, *]

@[simp]
theorem Val.canTakeMutBor_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).canTakeMutBor = v.canTakeMutBor := by
  induction v <;> simp [Val.applySubst, Val.canTakeMutBor, *]

@[simp]
theorem Val.canTakeImmBor_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).canTakeImmBor = v.canTakeImmBor := by
  induction v <;> simp [Val.applySubst, Val.canTakeImmBor, *]

@[simp]
theorem Val.canEndMutBor_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).canEndMutBor = v.canEndMutBor := by
  induction v <;> simp [Val.applySubst, Val.canEndMutBor, *]

@[simp]
theorem Val.hasOuterLoan_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).hasOuterLoan = v.hasOuterLoan := by
  induction v <;> simp [Val.applySubst, Val.hasOuterLoan, *]

@[simp]
theorem Val.canOverwriteInAssign_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).canOverwriteInAssign = v.canOverwriteInAssign := by
  simp [Val.canOverwriteInAssign]

@[simp]
theorem Val.hasNoLoansOrBorrows_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).hasNoLoansOrBorrows = v.hasNoLoansOrBorrows := by
  induction v <;> simp [Val.applySubst, Val.hasNoLoansOrBorrows, *]

@[simp]
theorem Val.hasNoBorrows_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).hasNoBorrows = v.hasNoBorrows := by
  induction v <;> simp [Val.applySubst, Val.hasNoBorrows, *]

@[simp]
theorem Val.hasNoBorrowsOrBot_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).hasNoBorrowsOrBot = v.hasNoBorrowsOrBot := by
  induction v <;> simp [Val.applySubst, Val.hasNoBorrowsOrBot, *]

@[simp]
theorem Val.isPlainVal_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).isPlainVal = v.isPlainVal := by
  induction v <;> simp [Val.applySubst, Val.isPlainVal, *]

@[simp]
theorem Val.hasPlainTy_applySubst (sub : IdSubst) (v : Val) (τ : Ty) :
    (v.applySubst sub).hasPlainTy τ = v.hasPlainTy τ := by
  induction v generalizing τ <;> cases τ <;> simp [Val.applySubst, Val.hasPlainTy, *]

@[simp]
theorem Val.allLoansShr_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).allLoansShr = v.allLoansShr.map sub.loan := by
  induction v <;> simp [Val.applySubst, Val.allLoansShr, List.map_append, *]

@[simp]
theorem Val.isAnonClearable_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).isAnonClearable = v.isAnonClearable := by
  induction v <;> simp [Val.applySubst, Val.isAnonClearable, *]

@[simp]
theorem Val.isIntOrSymInt_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).isIntOrSymInt = v.isIntOrSymInt := by
  cases v with
  | lit l => cases l <;> rfl
  | sym _ τ => cases τ <;> rfl
  | _ => rfl

@[simp]
theorem Val.stripLoans_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).stripLoans = v.stripLoans.applySubst sub := by
  induction v <;> simp [Val.applySubst, Val.stripLoans, *]

@[simp]
theorem Val.flattenProjInput_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).flattenProjInput = (v.flattenProjInput).map (Val.applySubst sub) := by
  induction v <;> simp [Val.applySubst, Val.flattenProjInput, *]

private theorem beq_apply_of_injective {α : Type} [DecidableEq α] {f : α → α}
    (hf : Function.Injective f) (a b : α) :
    (f a == f b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have h' : f a ≠ f b := fun heq => h (hf heq)
    simp [beq_false_of_ne h, beq_false_of_ne h']

theorem Val.containsLoan_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (v : Val) (ℓ : Loan) :
    (v.applySubst sub).containsLoan (sub.loan ℓ) = v.containsLoan ℓ := by
  induction v <;> simp [Val.applySubst, Val.containsLoan, beq_apply_of_injective hloan, *]

theorem Val.containsLoan_of_applySubst {sub : IdSubst} {v : Val} {ℓ' : Loan}
    (h : (v.applySubst sub).containsLoan ℓ' = Bool.true) :
    ∃ ℓ, sub.loan ℓ = ℓ' ∧ v.containsLoan ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => simp [Val.applySubst, Val.containsLoan] at h
  | left v _ ih | right v _ ih =>
    simp [Val.applySubst, Val.containsLoan] at h
    obtain ⟨ℓ, rfl, hℓ⟩ := ih h
    exact ⟨ℓ, rfl, hℓ⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.applySubst, Val.containsLoan, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨ℓ, rfl, hℓ⟩ := ih₀ h₀
      exact ⟨ℓ, rfl, by simp [Val.containsLoan, hℓ]⟩
    · obtain ⟨ℓ, rfl, hℓ⟩ := ih₁ h₁
      exact ⟨ℓ, rfl, by simp [Val.containsLoan, hℓ]⟩
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ =>
    simp [Val.applySubst, Val.containsLoan] at h
    exact ⟨ℓ, h.symm, by simp [Val.containsLoan]⟩
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp [Val.applySubst, Val.containsLoan, Bool.or_eq_true] at h
    rcases h with hℓ | hv
    · exact ⟨ℓ, hℓ.symm, by simp [Val.containsLoan]⟩
    · obtain ⟨ℓ₀, rfl, hℓ₀⟩ := ih hv
      exact ⟨ℓ₀, rfl, by simp [Val.containsLoan, hℓ₀]⟩

theorem Val.containsBorrowShrRes_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (v : Val) (ℓ : Loan) :
    (v.applySubst sub).containsBorrowShrRes (sub.loan ℓ) = v.containsBorrowShrRes ℓ := by
  induction v <;> simp [Val.applySubst, Val.containsBorrowShrRes, beq_apply_of_injective hloan, *]

private theorem Val.containsLoanShr_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (v : Val) (ℓ : Loan) :
    (v.applySubst sub).containsLoanShr (sub.loan ℓ) = v.containsLoanShr ℓ := by
  induction v <;> simp [Val.applySubst, Val.containsLoanShr, beq_apply_of_injective hloan, *]

private theorem Val.containsLoanMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (v : Val) (ℓ : Loan) :
    (v.applySubst sub).containsLoanMut (sub.loan ℓ) = v.containsLoanMut ℓ := by
  induction v <;> simp [Val.applySubst, Val.containsLoanMut, beq_apply_of_injective hloan, *]

private theorem Val.containsLoanMut_of_applySubst {sub : IdSubst} {v : Val} {ℓ' : Loan}
    (h : (v.applySubst sub).containsLoanMut ℓ' = Bool.true) :
    ∃ ℓ, sub.loan ℓ = ℓ' ∧ v.containsLoanMut ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.applySubst, Val.containsLoanMut] at h
  | loanMut ℓ _ =>
    simp [Val.applySubst, Val.containsLoanMut] at h
    exact ⟨ℓ, h.symm, by simp [Val.containsLoanMut]⟩
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [Val.applySubst, Val.containsLoanMut] at h
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.applySubst, Val.containsLoanMut, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨ℓ, rfl, hℓ⟩ := ih₀ h₀
      exact ⟨ℓ, rfl, by simp [Val.containsLoanMut, hℓ]⟩
    · obtain ⟨ℓ, rfl, hℓ⟩ := ih₁ h₁
      exact ⟨ℓ, rfl, by simp [Val.containsLoanMut, hℓ]⟩

private theorem Val.containsBorrowMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (v : Val) (ℓ : Loan) :
    (v.applySubst sub).containsBorrowMut (sub.loan ℓ) = v.containsBorrowMut ℓ := by
  induction v <;> simp [Val.applySubst, Val.containsBorrowMut, beq_apply_of_injective hloan, *]

private theorem Val.countBorrowMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (v : Val) (ℓ : Loan) :
    (v.applySubst sub).countBorrowMut (sub.loan ℓ) = v.countBorrowMut ℓ := by
  induction v <;> simp [Val.applySubst, Val.countBorrowMut, beq_apply_of_injective hloan, *]

theorem Val.containsBorrowShrRes_of_applySubst {sub : IdSubst} {v : Val} {ℓ' : Loan}
    (h : (v.applySubst sub).containsBorrowShrRes ℓ' = Bool.true) :
    ∃ ℓ, sub.loan ℓ = ℓ' ∧ v.containsBorrowShrRes ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.applySubst, Val.containsBorrowShrRes] at h
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [Val.applySubst, Val.containsBorrowShrRes] at h
    obtain ⟨ℓ, rfl, hℓ⟩ := ih h
    exact ⟨ℓ, rfl, hℓ⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.applySubst, Val.containsBorrowShrRes, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨ℓ, rfl, hℓ⟩ := ih₀ h₀
      exact ⟨ℓ, rfl, by simp [Val.containsBorrowShrRes, hℓ]⟩
    · obtain ⟨ℓ, rfl, hℓ⟩ := ih₁ h₁
      exact ⟨ℓ, rfl, by simp [Val.containsBorrowShrRes, hℓ]⟩
  | borrowShr ℓ | borrowRes ℓ =>
    simp [Val.applySubst, Val.containsBorrowShrRes] at h
    exact ⟨ℓ, h.symm, by simp [Val.containsBorrowShrRes]⟩

theorem Val.containsSym_applySubst {sub : IdSubst} (hsym : Function.Injective sub.sym)
    (v : Val) (σ : SymId) :
    (v.applySubst sub).containsSym (sub.sym σ) = v.containsSym σ := by
  induction v <;> simp [Val.applySubst, Val.containsSym, beq_apply_of_injective hsym, *]

theorem Val.containsSym_of_applySubst {sub : IdSubst} {v : Val} {σ' : SymId}
    (h : (v.applySubst sub).containsSym σ' = Bool.true) :
    ∃ σ, sub.sym σ = σ' ∧ v.containsSym σ = Bool.true := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.applySubst, Val.containsSym] at h
  | sym σ _ =>
    simp [Val.applySubst, Val.containsSym] at h
    exact ⟨σ, h.symm, by simp [Val.containsSym]⟩
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [Val.applySubst, Val.containsSym] at h
    obtain ⟨σ, rfl, hσ⟩ := ih h
    exact ⟨σ, rfl, hσ⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.applySubst, Val.containsSym, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨σ, rfl, hσ⟩ := ih₀ h₀
      exact ⟨σ, rfl, by simp [Val.containsSym, hσ]⟩
    · obtain ⟨σ, rfl, hσ⟩ := ih₁ h₁
      exact ⟨σ, rfl, by simp [Val.containsSym, hσ]⟩

theorem Val.substLoan_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.applySubst sub).substLoan (sub.loan ℓ_new) (sub.loan ℓ_old) =
      (v.substLoan ℓ_new ℓ_old).applySubst sub := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih =>
    simp [Val.applySubst, Val.substLoan, ih]
  | pair _ _ ih₀ ih₁ =>
    simp [Val.applySubst, Val.substLoan, ih₀, ih₁]
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ =>
    simp only [Val.applySubst, Val.substLoan, beq_apply_of_injective hloan]
    cases (ℓ == ℓ_old) <;> rfl
  | borrowMut ℓ _ ih | loanShr ℓ _ ih =>
    simp only [Val.applySubst, Val.substLoan, beq_apply_of_injective hloan, ih]
    cases (ℓ == ℓ_old) <;> rfl

theorem Val.substSym_applySubst {sub : IdSubst} (hsym : Function.Injective sub.sym)
    (v : Val) (σ : SymId) (w : Val) :
    Val.substSym (sub.sym σ) (w.applySubst sub) (v.applySubst sub) =
      (Val.substSym σ w v).applySubst sub := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.applySubst, Val.substSym, ih]
  | pair _ _ ih₀ ih₁ =>
    simp [Val.applySubst, Val.substSym, ih₀, ih₁]
  | sym σ' τ =>
    simp only [Val.applySubst, Val.substSym, beq_apply_of_injective hsym, Val.sizeof_applySubst]
    cases ((σ' == σ) && (w.sizeof == τ.sizeof)) <;> rfl

/-- Apply an identifier substitution `sub` to a region abstraction `A`. -/
def RegionAbs.applySubst (sub : IdSubst) (A : RegionAbs) : RegionAbs where
  absId := sub.absId A.absId
  regions := A.regions
  vals := A.vals.map (Val.applySubst sub)

@[simp]
theorem RegionAbs.applySubst_absId (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).absId = sub.absId A.absId := rfl

@[simp]
theorem RegionAbs.applySubst_regions (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).regions = A.regions := rfl

@[simp]
theorem RegionAbs.applySubst_vals (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).vals = A.vals.map (Val.applySubst sub) := rfl

@[simp]
theorem RegionAbs.applySubst_idSubst (A : RegionAbs) :
    A.applySubst IdSubst.idSubst = A := by
  have hfun : Val.applySubst IdSubst.idSubst = id := funext Val.applySubst_idSubst
  cases A
  simp only [RegionAbs.applySubst, hfun, List.map_id]
  rfl

@[simp]
theorem RegionAbs.applySubst_comp (sub₂ sub₁ : IdSubst) (A : RegionAbs) :
    A.applySubst (sub₂.comp sub₁) = (A.applySubst sub₁).applySubst sub₂ := by
  cases A
  simp only [RegionAbs.applySubst, IdSubst.comp, Function.comp_apply, List.map_map,
    RegionAbs.mk.injEq, true_and]
  congr 1
  funext v
  exact Val.applySubst_comp sub₂ sub₁ v

theorem RegionAbs.containsLoan_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (A : RegionAbs) (ℓ : Loan) :
    (A.applySubst sub).containsLoan (sub.loan ℓ) = A.containsLoan ℓ := by
  simp [RegionAbs.containsLoan, RegionAbs.applySubst, List.any_map, Function.comp_def,
    Val.containsLoan_applySubst hloan]

theorem RegionAbs.containsLoan_of_applySubst {sub : IdSubst} {A : RegionAbs} {ℓ' : Loan}
    (h : (A.applySubst sub).containsLoan ℓ' = Bool.true) :
    ∃ ℓ, sub.loan ℓ = ℓ' ∧ A.containsLoan ℓ = Bool.true := by
  simp only [RegionAbs.containsLoan, RegionAbs.applySubst, List.any_map, List.any_eq_true,
    Function.comp_apply] at h
  obtain ⟨v, hv, hcon⟩ := h
  obtain ⟨ℓ, rfl, hℓ⟩ := Val.containsLoan_of_applySubst hcon
  exact ⟨ℓ, rfl, by simp [RegionAbs.containsLoan, List.any_eq_true]; exact ⟨v, hv, hℓ⟩⟩

theorem RegionAbs.containsBorrowShrRes_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (A : RegionAbs) (ℓ : Loan) :
    (A.applySubst sub).containsBorrowShrRes (sub.loan ℓ) = A.containsBorrowShrRes ℓ := by
  simp [RegionAbs.containsBorrowShrRes, RegionAbs.applySubst, List.any_map, Function.comp_def,
    Val.containsBorrowShrRes_applySubst hloan]

private theorem RegionAbs.containsLoanShr_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (A : RegionAbs) (ℓ : Loan) :
    (A.applySubst sub).containsLoanShr (sub.loan ℓ) = A.containsLoanShr ℓ := by
  simp [RegionAbs.containsLoanShr, RegionAbs.applySubst, List.any_map, Function.comp_def,
    Val.containsLoanShr_applySubst hloan]

private theorem RegionAbs.containsLoanMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (A : RegionAbs) (ℓ : Loan) :
    (A.applySubst sub).containsLoanMut (sub.loan ℓ) = A.containsLoanMut ℓ := by
  simp [RegionAbs.containsLoanMut, RegionAbs.applySubst, List.any_map, Function.comp_def,
    Val.containsLoanMut_applySubst hloan]

private theorem RegionAbs.containsLoanMut_of_applySubst {sub : IdSubst} {A : RegionAbs} {ℓ' : Loan}
    (h : (A.applySubst sub).containsLoanMut ℓ' = Bool.true) :
    ∃ ℓ, sub.loan ℓ = ℓ' ∧ A.containsLoanMut ℓ = Bool.true := by
  simp only [RegionAbs.containsLoanMut, RegionAbs.applySubst, List.any_map, List.any_eq_true,
    Function.comp_apply] at h
  obtain ⟨v, hv, hcon⟩ := h
  obtain ⟨ℓ, rfl, hℓ⟩ := Val.containsLoanMut_of_applySubst hcon
  exact ⟨ℓ, rfl, by simp [RegionAbs.containsLoanMut, List.any_eq_true]; exact ⟨v, hv, hℓ⟩⟩

private theorem RegionAbs.containsBorrowMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (A : RegionAbs) (ℓ : Loan) :
    (A.applySubst sub).containsBorrowMut (sub.loan ℓ) = A.containsBorrowMut ℓ := by
  simp [RegionAbs.containsBorrowMut, RegionAbs.applySubst, List.any_map, Function.comp_def,
    Val.containsBorrowMut_applySubst hloan]

private theorem RegionAbs.countBorrowMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (A : RegionAbs) (ℓ : Loan) :
    (A.applySubst sub).countBorrowMut (sub.loan ℓ) = A.countBorrowMut ℓ := by
  simp [RegionAbs.countBorrowMut, RegionAbs.applySubst, List.map_map, Function.comp_def,
    Val.countBorrowMut_applySubst hloan]

theorem RegionAbs.containsBorrowShrRes_of_applySubst {sub : IdSubst} {A : RegionAbs} {ℓ' : Loan}
    (h : (A.applySubst sub).containsBorrowShrRes ℓ' = Bool.true) :
    ∃ ℓ, sub.loan ℓ = ℓ' ∧ A.containsBorrowShrRes ℓ = Bool.true := by
  simp only [RegionAbs.containsBorrowShrRes, RegionAbs.applySubst, List.any_map, List.any_eq_true,
    Function.comp_apply] at h
  obtain ⟨v, hv, hcon⟩ := h
  obtain ⟨ℓ, rfl, hℓ⟩ := Val.containsBorrowShrRes_of_applySubst hcon
  exact ⟨ℓ, rfl, by simp [RegionAbs.containsBorrowShrRes, List.any_eq_true]; exact ⟨v, hv, hℓ⟩⟩

theorem RegionAbs.containsSym_applySubst {sub : IdSubst} (hsym : Function.Injective sub.sym)
    (A : RegionAbs) (σ : SymId) :
    (A.applySubst sub).containsSym (sub.sym σ) = A.containsSym σ := by
  simp [RegionAbs.containsSym, RegionAbs.applySubst, List.any_map, Function.comp_def,
    Val.containsSym_applySubst hsym]

theorem RegionAbs.containsSym_of_applySubst {sub : IdSubst} {A : RegionAbs} {σ' : SymId}
    (h : (A.applySubst sub).containsSym σ' = Bool.true) :
    ∃ σ, sub.sym σ = σ' ∧ A.containsSym σ = Bool.true := by
  simp only [RegionAbs.containsSym, RegionAbs.applySubst, List.any_map, List.any_eq_true,
    Function.comp_apply] at h
  obtain ⟨v, hv, hcon⟩ := h
  obtain ⟨σ, rfl, hσ⟩ := Val.containsSym_of_applySubst hcon
  exact ⟨σ, rfl, by simp [RegionAbs.containsSym, List.any_eq_true]; exact ⟨v, hv, hσ⟩⟩

theorem RegionAbs.substLoan_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (A : RegionAbs) (ℓ_new ℓ_old : Loan) :
    (A.applySubst sub).substLoan (sub.loan ℓ_new) (sub.loan ℓ_old) =
      (A.substLoan ℓ_new ℓ_old).applySubst sub := by
  cases A
  simp [RegionAbs.applySubst, RegionAbs.substLoan, List.map_map, Function.comp_def,
    Val.substLoan_applySubst hloan]

theorem RegionAbs.substSym_applySubst {sub : IdSubst} (hsym : Function.Injective sub.sym)
    (A : RegionAbs) (σ : SymId) (w : Val) :
    (A.applySubst sub).substSym (sub.sym σ) (w.applySubst sub) =
      (A.substSym σ w).applySubst sub := by
  cases A
  simp [RegionAbs.applySubst, RegionAbs.substSym, List.map_map, Function.comp_def,
    Val.substSym_applySubst hsym]

/-- Apply an identifier substitution `sub` to a `HoleRoot`. -/
def HoleRoot.applySubst (sub : IdSubst) : HoleRoot → HoleRoot
  | .id i => .id (sub.applyIdent i)
  | .abs absId idx => .abs (sub.absId absId) idx

/-- Apply an identifier substitution `sub` to a `Hole`. -/
def Hole.applySubst (sub : IdSubst) : Hole → Hole
  | .id i => .id (sub.applyIdent i)
  | .abs absId idx => .abs (sub.absId absId) idx
  | .step h δ => .step (h.applySubst sub) δ

@[simp]
theorem Hole.root_applySubst (sub : IdSubst) (h : Hole) :
    (h.applySubst sub).root = h.root.applySubst sub := by
  induction h <;> simp [Hole.applySubst, Hole.root, HoleRoot.applySubst, *]

@[simp]
theorem Hole.insideAbs_applySubst (sub : IdSubst) (h : Hole) :
    (h.applySubst sub).insideAbs = h.insideAbs := by
  induction h <;> simp [Hole.applySubst, Hole.insideAbs, *]

@[simp]
theorem Hole.insideBorrowedValue_applySubst (sub : IdSubst) (h : Hole) :
    (h.applySubst sub).insideBorrowedValue = h.insideBorrowedValue := by
  induction h <;> simp [Hole.applySubst, Hole.insideBorrowedValue, *]

@[simp]
theorem Hole.insideSharedValue_applySubst (sub : IdSubst) (h : Hole) :
    (h.applySubst sub).insideSharedValue = h.insideSharedValue := by
  induction h <;> simp [Hole.applySubst, Hole.insideSharedValue, *]

@[simp]
theorem Hole.absId?_applySubst (sub : IdSubst) (h : Hole) :
    (h.applySubst sub).absId? = h.absId?.map sub.absId := by
  induction h <;> simp [Hole.applySubst, Hole.absId?, *]

/-- Apply an identifier substitution `sub` to a state `Ω`. -/
def State.applySubst (Ω : State) (sub : IdSubst) : State where
  env := Iris.Std.PartialMap.map (M := StateF) (Val.applySubst sub)
    (Iris.Std.FiniteMap.kmap (M := StateF) (M' := StateF) sub.applyIdent Ω.env)
  abs := Ω.abs.map (RegionAbs.applySubst sub)

@[simp]
theorem State.applySubst_abs (Ω : State) (sub : IdSubst) :
    (Ω.applySubst sub).abs = Ω.abs.map (RegionAbs.applySubst sub) := rfl

theorem get?_kmap_applyIdent {sub : IdSubst} (hinj : Function.Injective sub.applyIdent)
    (env : Env) (i : Ident) :
    Iris.Std.PartialMap.get? (M := StateF)
      (Iris.Std.FiniteMap.kmap (M := StateF) (M' := StateF) sub.applyIdent env)
      (sub.applyIdent i) =
      Iris.Std.PartialMap.get? (M := StateF) env i := by
  have hnodup : Iris.Std.NoDupKeys
      ((Iris.Std.FiniteMap.toList (M := StateF) env).map fun kv => (sub.applyIdent kv.1, kv.2)) :=
    Iris.Std.LawfulFiniteMap.noDupKeys_map_key hinj
      (Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := StateF) (m := env))
  cases hget : Iris.Std.PartialMap.get? (M := StateF) env i with
  | some v =>
    have hmem : (i, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) env :=
      Iris.Std.LawfulFiniteMap.toList_get.mpr hget
    have hmem' : (sub.applyIdent i, v) ∈ (Iris.Std.FiniteMap.toList (M := StateF) env).map
        (fun kv => (sub.applyIdent kv.1, kv.2)) := by
      rw [List.mem_map]
      exact ⟨(i, v), hmem, rfl⟩
    exact Iris.Std.LawfulPartialMap.get?_ofList_some hmem' hnodup
  | none =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_none ?_ hnodup
    rintro ⟨v, hv⟩
    rw [List.mem_map] at hv
    obtain ⟨⟨k, v'⟩, hk, heq⟩ := hv
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hk_id, rfl⟩
    have hk_eq : k = i := hinj hk_id
    subst hk_eq
    have hget' : Iris.Std.PartialMap.get? (M := StateF) env k = some v' :=
      Iris.Std.LawfulFiniteMap.toList_get.mp hk
    rw [hget] at hget'
    contradiction

theorem get?_kmap_of_some {sub : IdSubst} (hinj : Function.Injective sub.applyIdent)
    {env : Env} {id' : Ident} {v : Val}
    (hget : Iris.Std.PartialMap.get? (M := StateF)
      (Iris.Std.FiniteMap.kmap (M := StateF) (M' := StateF) sub.applyIdent env) id' = some v) :
    ∃ i, sub.applyIdent i = id' ∧ Iris.Std.PartialMap.get? (M := StateF) env i = some v := by
  have hnodup : Iris.Std.NoDupKeys
      ((Iris.Std.FiniteMap.toList (M := StateF) env).map fun kv => (sub.applyIdent kv.1, kv.2)) :=
    Iris.Std.LawfulFiniteMap.noDupKeys_map_key hinj
      (Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := StateF) (m := env))
  by_cases hex : ∃ i, sub.applyIdent i = id'
  · obtain ⟨i, rfl⟩ := hex
    rw [get?_kmap_applyIdent hinj] at hget
    exact ⟨i, rfl, hget⟩
  · have hnone : Iris.Std.PartialMap.get? (M := StateF)
        (Iris.Std.FiniteMap.kmap (M := StateF) (M' := StateF) sub.applyIdent env) id' = none := by
      refine Iris.Std.LawfulPartialMap.get?_ofList_none (M := StateF) ?_ hnodup
      rintro ⟨v', hv'⟩
      rw [List.mem_map] at hv'
      obtain ⟨⟨k, _⟩, _, heq⟩ := hv'
      simp only [Prod.mk.injEq] at heq
      exact hex ⟨k, heq.1⟩
    rw [hnone] at hget
    contradiction

@[simp]
theorem State.applySubst_apply {sub : IdSubst} (hinj : sub.Injective) (Ω : State) (i : Ident) :
    (Ω.applySubst sub) (sub.applyIdent i) = (Ω i).map (Val.applySubst sub) := by
  change Iris.Std.PartialMap.get? (M := StateF) (Ω.applySubst sub).env (sub.applyIdent i) = _
  simp only [State.applySubst, Iris.Std.LawfulPartialMap.get?_map,
    get?_kmap_applyIdent hinj.applyIdent]
  rfl

theorem State.applySubst_apply_of_some {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {id' : Ident} {w : Val}
    (hlook : (Ω.applySubst sub) id' = some w) :
    ∃ i v, sub.applyIdent i = id' ∧ Ω i = some v ∧ v.applySubst sub = w := by
  change Iris.Std.PartialMap.get? (M := StateF) (Ω.applySubst sub).env id' = some w at hlook
  simp only [State.applySubst, Iris.Std.LawfulPartialMap.get?_map, Option.map_eq_some_iff] at hlook
  obtain ⟨v, hget, rfl⟩ := hlook
  obtain ⟨i, rfl, hi⟩ := get?_kmap_of_some hinj.applyIdent hget
  exact ⟨i, v, rfl, hi, rfl⟩

@[simp]
theorem State.applySubst_idSubst (Ω : State) :
    Ω.applySubst IdSubst.idSubst = Ω := by
  apply State.ext
  · intro i
    have h := Ω.applySubst_apply IdSubst.Injective.idSubst i
    have hfun : Val.applySubst IdSubst.idSubst = id := funext Val.applySubst_idSubst
    simpa [hfun] using h
  · have hfun : RegionAbs.applySubst IdSubst.idSubst = id := funext RegionAbs.applySubst_idSubst
    simp [hfun]

theorem State.applySubst_set {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (id : Ident) (v : Val) :
    (Ω.set id v).applySubst sub =
      (Ω.applySubst sub).set (sub.applyIdent id) (v.applySubst sub) := by
  apply State.ext
  · intro id'
    by_cases hex : ∃ i, sub.applyIdent i = id'
    · obtain ⟨i, rfl⟩ := hex
      simp only [State.applySubst_apply hinj, State.set_apply,
        beq_apply_of_injective hinj.applyIdent]
      split <;> rfl
    · simp only [State.set_apply]
      have hne : (id' == sub.applyIdent id) = Bool.false :=
        beq_false_of_ne (fun h => hex ⟨id, h.symm⟩)
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h₁ : ((Ω.set id v).applySubst sub) id' with
      | none =>
        cases h₂ : (Ω.applySubst sub) id' with
        | none => rfl
        | some w =>
          obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj h₂
          exact False.elim (hex ⟨i, hi⟩)
      | some w =>
        obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj h₁
        exact False.elim (hex ⟨i, hi⟩)
  · rfl

theorem State.applySubst_erase {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (id : Ident) :
    (Ω.erase id).applySubst sub =
      (Ω.applySubst sub).erase (sub.applyIdent id) := by
  apply State.ext
  · intro id'
    by_cases hex : ∃ i, sub.applyIdent i = id'
    · obtain ⟨i, rfl⟩ := hex
      simp only [State.applySubst_apply hinj, State.erase_apply,
        beq_apply_of_injective hinj.applyIdent]
      split <;> rfl
    · simp only [State.erase_apply]
      have hne : (id' == sub.applyIdent id) = Bool.false :=
        beq_false_of_ne (fun h => hex ⟨id, h.symm⟩)
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h₁ : ((Ω.erase id).applySubst sub) id' with
      | none =>
        cases h₂ : (Ω.applySubst sub) id' with
        | none => rfl
        | some w =>
          obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj h₂
          exact False.elim (hex ⟨i, hi⟩)
      | some w =>
        obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj h₁
        exact False.elim (hex ⟨i, hi⟩)
  · rfl

@[simp]
theorem State.applySubst_empty {sub : IdSubst} (hinj : sub.Injective) :
    State.empty.applySubst sub = State.empty := by
  apply State.ext
  · intro id'
    simp only [State.empty_apply]
    cases h : (State.empty.applySubst sub) id' with
    | none => rfl
    | some w =>
      obtain ⟨i, _, _, hi, _⟩ := State.applySubst_apply_of_some hinj h
      simp at hi
  · rfl

theorem State.applySubst_pushAbs (Ω : State) (sub : IdSubst) (A : RegionAbs) :
    (Ω.pushAbs A).applySubst sub = (Ω.applySubst sub).pushAbs (A.applySubst sub) := by
  cases Ω
  simp [State.pushAbs, State.applySubst]

theorem State.applySubst_pushAbsList (Ω : State) (sub : IdSubst) (As : List RegionAbs) :
    (Ω.pushAbsList As).applySubst sub = (Ω.applySubst sub).pushAbsList (As.map (RegionAbs.applySubst sub)) := by
  cases Ω
  simp [State.pushAbsList, State.applySubst]

theorem State.applySubst_removeAbs {sub : IdSubst} (habs : Function.Injective sub.absId)
    (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).applySubst sub = (Ω.applySubst sub).removeAbs (sub.absId absId) := by
  cases Ω with
  | mk env abs =>
    simp only [State.removeAbs, State.applySubst, State.mk.injEq, true_and]
    rw [List.filter_map]
    have hpred : ((fun A => A.absId != sub.absId absId) ∘ RegionAbs.applySubst sub) =
        (fun A => A.absId != absId) := by
      funext A
      simp [RegionAbs.applySubst, bne, beq_apply_of_injective habs]
    rw [hpred]

theorem State.applySubst_updateAbsVals {sub : IdSubst} (habs : Function.Injective sub.absId)
    (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').applySubst sub =
      (Ω.applySubst sub).updateAbsVals (sub.absId absId) (vals'.map (Val.applySubst sub)) := by
  cases Ω
  simp only [State.updateAbsVals, State.applySubst, List.map_map, State.mk.injEq, true_and]
  congr 1
  funext A
  simp only [Function.comp_apply, RegionAbs.applySubst_absId, beq_apply_of_injective habs]
  split <;> rfl

theorem State.findAbs?_applySubst {sub : IdSubst} (habs : Function.Injective sub.absId)
    (Ω : State) (absId : AbsId) :
    (Ω.applySubst sub).findAbs? (sub.absId absId) =
      (Ω.findAbs? absId).map (RegionAbs.applySubst sub) := by
  simp only [State.findAbs?, State.applySubst_abs]
  induction Ω.abs with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map_cons, List.find?_cons, RegionAbs.applySubst_absId,
      beq_apply_of_injective habs]
    cases (A.absId == absId)
    · exact ih
    · rfl

theorem State.substLoan_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (ℓ_new ℓ_old : Loan) :
    (Ω.applySubst sub).substLoan (sub.loan ℓ_new) (sub.loan ℓ_old) =
      (Ω.substLoan ℓ_new ℓ_old).applySubst sub := by
  apply State.ext
  · intro id'
    simp only [State.substLoan_apply]
    by_cases hex : ∃ i, sub.applyIdent i = id'
    · obtain ⟨i, rfl⟩ := hex
      simp [State.applySubst_apply hinj, Option.map_map, Function.comp_def,
        Val.substLoan_applySubst hinj.loan]
    · cases h₁ : (Ω.applySubst sub) id' with
      | none =>
        cases h₂ : ((Ω.substLoan ℓ_new ℓ_old).applySubst sub) id' with
        | none => rfl
        | some w =>
          obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj h₂
          exact False.elim (hex ⟨i, hi⟩)
      | some w =>
        obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj h₁
        exact False.elim (hex ⟨i, hi⟩)
  · simp [State.substLoan, State.applySubst, List.map_map, Function.comp_def,
      RegionAbs.substLoan_applySubst hinj.loan]

theorem State.substSym_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (σ : SymId) (w : Val) :
    (Ω.applySubst sub).substSym (sub.sym σ) (w.applySubst sub) =
      (Ω.substSym σ w).applySubst sub := by
  apply State.ext
  · intro id'
    simp only [State.substSym_apply]
    by_cases hex : ∃ i, sub.applyIdent i = id'
    · obtain ⟨i, rfl⟩ := hex
      simp [State.applySubst_apply hinj, Option.map_map, Function.comp_def,
        Val.substSym_applySubst hinj.sym]
    · cases h₁ : (Ω.applySubst sub) id' with
      | none =>
        cases h₂ : ((Ω.substSym σ w).applySubst sub) id' with
        | none => rfl
        | some v' =>
          obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj h₂
          exact False.elim (hex ⟨i, hi⟩)
      | some v' =>
        obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj h₁
        exact False.elim (hex ⟨i, hi⟩)
  · simp [State.substSym, State.applySubst, List.map_map, Function.comp_def,
      RegionAbs.substSym_applySubst hinj.sym]

theorem State.lookup_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (h : Hole) :
    (Ω.applySubst sub).lookup (h.applySubst sub) = (Ω.lookup h).map (Val.applySubst sub) := by
  induction h with
  | id i =>
    simp [Hole.applySubst, State.lookup, State.applySubst_apply hinj]
  | abs absId idx =>
    simp only [Hole.applySubst, State.lookup, State.findAbs?_applySubst hinj.absId]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A =>
      simp [RegionAbs.applySubst]
  | step h₀ δ ih =>
    cases δ <;> simp only [Hole.applySubst, State.lookup, ih] <;>
      (cases Ω.lookup h₀ with
      | none => rfl
      | some v => cases v <;> rfl)

theorem State.lookup_applySubst_of_eq {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) :
    (Ω.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
  rw [State.lookup_applySubst hinj, hlook]; rfl

theorem State.update_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    (Ω.applySubst sub).update (h.applySubst sub) (w.applySubst sub) =
      some (Ω'.applySubst sub) := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    simp [Hole.applySubst, State.update, State.applySubst_set hinj]
  | abs absId idx =>
    simp only [Hole.applySubst, State.update, State.findAbs?_applySubst hinj.absId] at hupd ⊢
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hupd
    | some A =>
      simp only [hA, Option.map_some, RegionAbs.applySubst_vals, List.length_map] at hupd ⊢
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd ⊢
        subst hupd
        rw [State.applySubst_updateAbsVals hinj.absId, List.map_set]
      · simp [hlt] at hupd
  | step h₀ δ ih =>
    have hlook_eq := State.lookup_applySubst hinj Ω h₀
    cases δ <;> simp only [Hole.applySubst, State.update] at hupd ⊢ <;>
      rw [hlook_eq] <;>
      (cases hlook : Ω.lookup h₀ with
      | none => rw [hlook] at hupd; contradiction
      | some v =>
        rw [hlook] at hupd
        cases v <;> dsimp only [Option.map, Val.applySubst] at hupd ⊢ <;>
          first | contradiction | exact ih hupd)

theorem State.lookupAll_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {hs : List Hole} {v : Val}
    (hlooks : Ω.lookupAll hs v) :
    (Ω.applySubst sub).lookupAll (hs.map (Hole.applySubst sub)) (v.applySubst sub) := by
  intro h' hh'
  rw [List.mem_map] at hh'
  obtain ⟨h, hh, rfl⟩ := hh'
  rw [State.lookup_applySubst hinj, hlooks h hh]
  rfl

theorem State.updateAll_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω Ω' : State} {hs : List Hole} {w : Val}
    (hupds : Ω.updateAll hs w = some Ω') :
    (Ω.applySubst sub).updateAll (hs.map (Hole.applySubst sub)) (w.applySubst sub) =
      some (Ω'.applySubst sub) := by
  induction hs generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds ⊢
    subst hupds; rfl
  | cons h hs ih =>
    simp only [List.map_cons, State.updateAll] at hupds ⊢
    cases hupd₁ : Ω.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      rw [State.update_applySubst hinj hupd₁]
      exact ih hupds

theorem State.containsLoan_applySubst_iff {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (ℓ : Loan) :
    (Ω.applySubst sub).containsLoan (sub.loan ℓ) ↔ Ω.containsLoan ℓ := by
  constructor
  · rintro (⟨id', w, hlook, hcon⟩ | ⟨A', hA', hcon⟩)
    · obtain ⟨id, v, rfl, hid, rfl⟩ := State.applySubst_apply_of_some hinj hlook
      rw [Val.containsLoan_applySubst hinj.loan] at hcon
      exact Or.inl ⟨id, v, hid, hcon⟩
    · rw [State.applySubst_abs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      rw [RegionAbs.containsLoan_applySubst hinj.loan] at hcon
      exact Or.inr ⟨A, hA, hcon⟩
  · rintro (⟨id, v, hid, hcon⟩ | ⟨A, hA, hcon⟩)
    · refine Or.inl ⟨sub.applyIdent id, v.applySubst sub, ?_, ?_⟩
      · simp [State.applySubst_apply hinj, hid]
      · rwa [Val.containsLoan_applySubst hinj.loan]
    · refine Or.inr ⟨A.applySubst sub, ?_, ?_⟩
      · rw [State.applySubst_abs, List.mem_map]
        exact ⟨A, hA, rfl⟩
      · rwa [RegionAbs.containsLoan_applySubst hinj.loan]

theorem State.FreshLoan.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ℓ : Loan} (hfresh : Ω.FreshLoan ℓ) :
    (Ω.applySubst sub).FreshLoan (sub.loan ℓ) := by
  intro hcon
  exact hfresh ((Ω.containsLoan_applySubst_iff hinj ℓ).mp hcon)

theorem State.containsSym_applySubst_iff {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (σ : SymId) :
    (Ω.applySubst sub).containsSym (sub.sym σ) ↔ Ω.containsSym σ := by
  constructor
  · rintro (⟨id', w, hlook, hcon⟩ | ⟨A', hA', hcon⟩)
    · obtain ⟨id, v, rfl, hid, rfl⟩ := State.applySubst_apply_of_some hinj hlook
      rw [Val.containsSym_applySubst hinj.sym] at hcon
      exact Or.inl ⟨id, v, hid, hcon⟩
    · rw [State.applySubst_abs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      rw [RegionAbs.containsSym_applySubst hinj.sym] at hcon
      exact Or.inr ⟨A, hA, hcon⟩
  · rintro (⟨id, v, hid, hcon⟩ | ⟨A, hA, hcon⟩)
    · refine Or.inl ⟨sub.applyIdent id, v.applySubst sub, ?_, ?_⟩
      · simp [State.applySubst_apply hinj, hid]
      · rwa [Val.containsSym_applySubst hinj.sym]
    · refine Or.inr ⟨A.applySubst sub, ?_, ?_⟩
      · rw [State.applySubst_abs, List.mem_map]
        exact ⟨A, hA, rfl⟩
      · rwa [RegionAbs.containsSym_applySubst hinj.sym]

theorem State.FreshSym.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {σ : SymId} (hfresh : Ω.FreshSym σ) :
    (Ω.applySubst sub).FreshSym (sub.sym σ) := by
  intro hcon
  exact hfresh ((Ω.containsSym_applySubst_iff hinj σ).mp hcon)

theorem State.FreshAbsId.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {absId : AbsId} (hfresh : Ω.FreshAbsId absId) :
    (Ω.applySubst sub).FreshAbsId (sub.absId absId) := by
  rintro ⟨A', hA', hEq⟩
  rw [State.applySubst_abs, List.mem_map] at hA'
  obtain ⟨A, hA, rfl⟩ := hA'
  exact hfresh ⟨A, hA, hinj.absId hEq⟩

theorem State.containsBorrowShrRes_applySubst_iff {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (ℓ : Loan) :
    (Ω.applySubst sub).containsBorrowShrRes (sub.loan ℓ) ↔ Ω.containsBorrowShrRes ℓ := by
  constructor
  · rintro (⟨id', w, hlook, hcon⟩ | ⟨A', hA', hcon⟩)
    · obtain ⟨id, v, rfl, hid, rfl⟩ := State.applySubst_apply_of_some hinj hlook
      rw [Val.containsBorrowShrRes_applySubst hinj.loan] at hcon
      exact Or.inl ⟨id, v, hid, hcon⟩
    · rw [State.applySubst_abs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      rw [RegionAbs.containsBorrowShrRes_applySubst hinj.loan] at hcon
      exact Or.inr ⟨A, hA, hcon⟩
  · rintro (⟨id, v, hid, hcon⟩ | ⟨A, hA, hcon⟩)
    · refine Or.inl ⟨sub.applyIdent id, v.applySubst sub, ?_, ?_⟩
      · simp [State.applySubst_apply hinj, hid]
      · rwa [Val.containsBorrowShrRes_applySubst hinj.loan]
    · refine Or.inr ⟨A.applySubst sub, ?_, ?_⟩
      · rw [State.applySubst_abs, List.mem_map]
        exact ⟨A, hA, rfl⟩
      · rwa [RegionAbs.containsBorrowShrRes_applySubst hinj.loan]

theorem State.not_containsBorrowShrRes_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ℓ : Loan} (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    ¬ (Ω.applySubst sub).containsBorrowShrRes (sub.loan ℓ) := by
  intro hcon
  exact hno ((Ω.containsBorrowShrRes_applySubst_iff hinj ℓ).mp hcon)

private theorem State.containsLoanShr_applySubst_iff {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (ℓ : Loan) :
    (Ω.applySubst sub).containsLoanShr (sub.loan ℓ) ↔ Ω.containsLoanShr ℓ := by
  constructor
  · rintro (⟨id', w, hlook, hcon⟩ | ⟨A', hA', hcon⟩)
    · obtain ⟨id, v, rfl, hid, rfl⟩ := State.applySubst_apply_of_some hinj hlook
      rw [Val.containsLoanShr_applySubst hinj.loan] at hcon
      exact Or.inl ⟨id, v, hid, hcon⟩
    · rw [State.applySubst_abs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      rw [RegionAbs.containsLoanShr_applySubst hinj.loan] at hcon
      exact Or.inr ⟨A, hA, hcon⟩
  · rintro (⟨id, v, hid, hcon⟩ | ⟨A, hA, hcon⟩)
    · refine Or.inl ⟨sub.applyIdent id, v.applySubst sub, ?_, ?_⟩
      · simp [State.applySubst_apply hinj, hid]
      · rwa [Val.containsLoanShr_applySubst hinj.loan]
    · refine Or.inr ⟨A.applySubst sub, ?_, ?_⟩
      · rw [State.applySubst_abs, List.mem_map]
        exact ⟨A, hA, rfl⟩
      · rwa [RegionAbs.containsLoanShr_applySubst hinj.loan]

private theorem State.not_containsLoanShr_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ℓ : Loan} (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ (Ω.applySubst sub).containsLoanShr (sub.loan ℓ) := by
  intro hcon
  exact hno ((Ω.containsLoanShr_applySubst_iff hinj ℓ).mp hcon)

private theorem State.uniqueAbsAt_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (absId : AbsId) :
    (Ω.applySubst sub).UniqueAbsAt (sub.absId absId) ↔ Ω.UniqueAbsAt absId := by
  simp only [State.UniqueAbsAt, State.applySubst_abs, List.countP_map]
  have hfn : ((fun B : RegionAbs => B.absId == sub.absId absId) ∘ RegionAbs.applySubst sub) =
      (fun B : RegionAbs => B.absId == absId) := by
    funext B
    simp [RegionAbs.applySubst_absId, beq_apply_of_injective hinj.absId]
  rw [hfn]

private theorem Hole.uniqueAbsIn_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (h : Hole) (Ω : State) :
    (h.applySubst sub).UniqueAbsIn (Ω.applySubst sub) ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  rw [Hole.absId?_applySubst]
  cases h.absId? with
  | none => exact Iff.rfl
  | some a => exact State.uniqueAbsAt_applySubst hinj Ω a

private theorem State.containsLoanMut_applySubst_iff {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (ℓ : Loan) :
    (Ω.applySubst sub).containsLoanMut (sub.loan ℓ) ↔ Ω.containsLoanMut ℓ := by
  constructor
  · rintro (⟨id', w, hlook, hcon⟩ | ⟨A', hA', hcon⟩)
    · obtain ⟨id, v, rfl, hid, rfl⟩ := State.applySubst_apply_of_some hinj hlook
      rw [Val.containsLoanMut_applySubst hinj.loan] at hcon
      exact Or.inl ⟨id, v, hid, hcon⟩
    · rw [State.applySubst_abs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      rw [RegionAbs.containsLoanMut_applySubst hinj.loan] at hcon
      exact Or.inr ⟨A, hA, hcon⟩
  · rintro (⟨id, v, hid, hcon⟩ | ⟨A, hA, hcon⟩)
    · refine Or.inl ⟨sub.applyIdent id, v.applySubst sub, ?_, ?_⟩
      · simp [State.applySubst_apply hinj, hid]
      · rwa [Val.containsLoanMut_applySubst hinj.loan]
    · refine Or.inr ⟨A.applySubst sub, ?_, ?_⟩
      · rw [State.applySubst_abs, List.mem_map]
        exact ⟨A, hA, rfl⟩
      · rwa [RegionAbs.containsLoanMut_applySubst hinj.loan]

private theorem State.not_containsLoanMut_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ℓ : Loan} (hno : ¬ Ω.containsLoanMut ℓ) :
    ¬ (Ω.applySubst sub).containsLoanMut (sub.loan ℓ) := by
  intro hcon
  exact hno ((Ω.containsLoanMut_applySubst_iff hinj ℓ).mp hcon)

private theorem State.containsBorrowMut_applySubst_iff {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (ℓ : Loan) :
    (Ω.applySubst sub).containsBorrowMut (sub.loan ℓ) ↔ Ω.containsBorrowMut ℓ := by
  constructor
  · rintro (⟨id', w, hlook, hcon⟩ | ⟨A', hA', hcon⟩)
    · obtain ⟨id, v, rfl, hid, rfl⟩ := State.applySubst_apply_of_some hinj hlook
      rw [Val.containsBorrowMut_applySubst hinj.loan] at hcon
      exact Or.inl ⟨id, v, hid, hcon⟩
    · rw [State.applySubst_abs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      rw [RegionAbs.containsBorrowMut_applySubst hinj.loan] at hcon
      exact Or.inr ⟨A, hA, hcon⟩
  · rintro (⟨id, v, hid, hcon⟩ | ⟨A, hA, hcon⟩)
    · refine Or.inl ⟨sub.applyIdent id, v.applySubst sub, ?_, ?_⟩
      · simp [State.applySubst_apply hinj, hid]
      · rwa [Val.containsBorrowMut_applySubst hinj.loan]
    · refine Or.inr ⟨A.applySubst sub, ?_, ?_⟩
      · rw [State.applySubst_abs, List.mem_map]
        exact ⟨A, hA, rfl⟩
      · rwa [RegionAbs.containsBorrowMut_applySubst hinj.loan]

private theorem State.not_containsBorrowMut_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ℓ : Loan} (hno : ¬ Ω.containsBorrowMut ℓ) :
    ¬ (Ω.applySubst sub).containsBorrowMut (sub.loan ℓ) := by
  intro hcon
  exact hno ((Ω.containsBorrowMut_applySubst_iff hinj ℓ).mp hcon)

private theorem State.absCountBorrowMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (Ω : State) (ℓ : Loan) :
    (Ω.applySubst sub).absCountBorrowMut (sub.loan ℓ) = Ω.absCountBorrowMut ℓ := by
  simp [State.absCountBorrowMut, State.applySubst_abs, List.map_map, Function.comp_def,
    RegionAbs.countBorrowMut_applySubst hloan]

private theorem State.AtMostOneBorrowMut.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ℓ : Loan} (h : Ω.AtMostOneBorrowMut ℓ) :
    (Ω.applySubst sub).AtMostOneBorrowMut (sub.loan ℓ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id' w hlook
    obtain ⟨id, v, rfl, hid, rfl⟩ := State.applySubst_apply_of_some hinj hlook
    rw [Val.countBorrowMut_applySubst hinj.loan]
    exact h.1 id v hid
  · intro id₁' id₂' w₁ w₂ hne h₁ h₂ hb₁
    obtain ⟨id₁, v₁, rfl, hid₁, rfl⟩ := State.applySubst_apply_of_some hinj h₁
    obtain ⟨id₂, v₂, rfl, hid₂, rfl⟩ := State.applySubst_apply_of_some hinj h₂
    rw [Val.containsBorrowMut_applySubst hinj.loan] at hb₁ ⊢
    exact h.2.1 id₁ id₂ v₁ v₂ (fun heq => hne (congrArg sub.applyIdent heq)) hid₁ hid₂ hb₁
  · rw [State.absCountBorrowMut_applySubst hinj.loan]
    exact h.2.2.1
  · rintro ⟨⟨id', w, hlook, hb⟩, hcnt⟩
    obtain ⟨id, v, rfl, hid, rfl⟩ := State.applySubst_apply_of_some hinj hlook
    rw [Val.containsBorrowMut_applySubst hinj.loan] at hb
    rw [State.absCountBorrowMut_applySubst hinj.loan] at hcnt
    exact h.2.2.2 ⟨⟨id, v, hid, hb⟩, hcnt⟩

private theorem State.ValidSubstLoan.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ℓ : Loan} (h : Ω.ValidSubstLoan ℓ) :
    (Ω.applySubst sub).ValidSubstLoan (sub.loan ℓ) := by
  rcases h with ⟨hlm, hamo, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · exact Or.inl ⟨(Ω.containsLoanMut_applySubst_iff hinj ℓ).mpr hlm,
      hamo.applySubst hinj,
      State.not_containsLoanShr_applySubst hinj hnls,
      State.not_containsBorrowShrRes_applySubst hinj hnbr⟩
  · exact Or.inr ⟨(Ω.containsLoanShr_applySubst_iff hinj ℓ).mpr hls,
      State.not_containsLoanMut_applySubst hinj hnlm,
      State.not_containsBorrowMut_applySubst hinj hnbm⟩

private theorem nodup_map_of_injective {α β : Type _} {f : α → β}
    (hf : Function.Injective f) {l : List α} (h : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp h with ⟨hnot, hnodup⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnodup⟩
    intro hmem
    obtain ⟨a', ha', heq⟩ := List.mem_map.mp hmem
    exact hnot (hf heq ▸ ha')

private theorem SharedReborrowVal.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {v v_k v_f : Val} (h : SharedReborrowVal Ω v v_k v_f) :
    SharedReborrowVal (Ω.applySubst sub) (v.applySubst sub) (v_k.applySubst sub) (v_f.applySubst sub) := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ => exact .borrowShr (sub.loan ℓ)
  | sym hplain hfresh hsize hty =>
    exact .sym (by simpa using hplain) (hfresh.applySubst hinj) (by simpa using hsize) (by simp [hty])
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | @pair a a_k a_f b b_k b_f _ _ hdisj ih₁ ih₂ =>
    refine .pair ih₁ ih₂ (fun σ' => ?_)
    by_cases hcon : (a_f.applySubst sub).containsSym σ' = Bool.true
    · obtain ⟨σ, rfl, hσ⟩ := Val.containsSym_of_applySubst hcon
      rcases hdisj σ with h₁ | h₂
      · rw [h₁] at hσ; cases hσ
      · right; rwa [Val.containsSym_applySubst hinj.sym]
    · left; exact Bool.not_eq_true _ |>.mp hcon
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_fresh _ ih => exact .loanShr_fresh ih

private theorem RewriteBorrowShr.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) :
    RewriteBorrowShr (sub.loan ℓ₀) (sub.loan ℓ₁) (Ω₀.applySubst sub) (Ω₁.applySubst sub) := by
  induction hrew with
  | refl => exact .refl _
  | @step Ω_b Ω_c h _ hlook hupd huniq ih =>
    have hlook' : (Ω_b.applySubst sub).lookup (h.applySubst sub) = some (.borrowShr (sub.loan ℓ₀)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    exact .step ih hlook' (State.update_applySubst hinj hupd)
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_b).mpr huniq)

private theorem RewriteBorrowShrRes.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) :
    RewriteBorrowShrRes (sub.loan ℓ₀) (sub.loan ℓ₁) (Ω₀.applySubst sub) (Ω₁.applySubst sub) := by
  induction hrew with
  | refl => exact .refl _
  | @stepShr Ω_b Ω_c h _ hlook hupd huniq ih =>
    have hlook' : (Ω_b.applySubst sub).lookup (h.applySubst sub) = some (.borrowShr (sub.loan ℓ₀)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    exact .stepShr ih hlook' (State.update_applySubst hinj hupd)
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_b).mpr huniq)
  | @stepRes Ω_b Ω_c h _ hlook hupd huniq ih =>
    have hlook' : (Ω_b.applySubst sub).lookup (h.applySubst sub) = some (.borrowRes (sub.loan ℓ₀)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    exact .stepRes ih hlook' (State.update_applySubst hinj hupd)
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_b).mpr huniq)

/-! ## Part 2: Lemmas D.1 & D.2 — Preservation of `StateRel`, Reorganization, and Evaluation under `IdSubst` -/

theorem flatMap_vals_map_applySubst (sub : IdSubst) (As : List RegionAbs) :
    (As.map (RegionAbs.applySubst sub)).flatMap RegionAbs.vals =
      (As.flatMap RegionAbs.vals).map (Val.applySubst sub) := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp [List.map_append, ih]

theorem ToAbs.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ToAbs (v.applySubst sub) (As.map (RegionAbs.applySubst sub)) := by
  induction h with
  | empty hplain =>
    exact ToAbs.empty (by simpa using hplain)
  | plain absId regions hplain =>
    exact ToAbs.plain (sub.absId absId) regions (by simpa using hplain)
  | sumLeft _ ih =>
    exact ToAbs.sumLeft ih
  | sumRight _ ih =>
    exact ToAbs.sumRight ih
  | pair _ _ hdisj ih_l ih_r =>
    rw [List.map_append]
    refine ToAbs.pair ih_l ih_r ?_
    intro id' hid_l hid_r
    simp only [List.map_map, List.mem_map, Function.comp_apply, RegionAbs.applySubst_absId] at hid_l hid_r
    obtain ⟨A_l, hA_l, rfl⟩ := hid_l
    obtain ⟨A_r, hA_r, heq⟩ := hid_r
    have hEqId : A_l.absId = A_r.absId := hinj.absId heq.symm
    exact hdisj A_l.absId (List.mem_map_of_mem hA_l) (hEqId ▸ List.mem_map_of_mem hA_r)
  | sharedBorrow absId regions ℓ =>
    exact ToAbs.sharedBorrow (sub.absId absId) regions (sub.loan ℓ)
  | sharedLoan absId regions ℓ v₀ =>
    exact ToAbs.sharedLoan (sub.absId absId) regions (sub.loan ℓ) (v₀.applySubst sub)
  | mutLoan absId regions ℓ τ =>
    exact ToAbs.mutLoan (sub.absId absId) regions (sub.loan ℓ) τ
  | @mutBorrow ℓ v₀ As₀ absId regions τ hnoBorBot _ hnotMem hsize hty ih =>
    simp only [List.map_cons, List.map_nil, Val.applySubst, RegionAbs.applySubst,
      ← flatMap_vals_map_applySubst]
    refine ToAbs.mutBorrow (sub.absId absId) regions (by simpa using hnoBorBot) ih ?_
      (by simpa using hsize) (by simp [hty])
    intro hmem
    simp only [List.map_map, List.mem_map, Function.comp_apply, RegionAbs.applySubst_absId] at hmem
    obtain ⟨A, hA, heq⟩ := hmem
    exact hnotMem (hinj.absId heq ▸ List.mem_map_of_mem hA)

theorem MergeAbs.applySubst (sub : IdSubst)
    {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) :
    MergeAbs (A₀.applySubst sub) (A₁.applySubst sub) (A.applySubst sub) := by
  induction h with
  | union A₀ A₁ absId =>
    have hmerge := MergeAbs.union (A₀.applySubst sub) (A₁.applySubst sub) (sub.absId absId)
    simpa [RegionAbs.applySubst, List.map_append] using hmerge
  | @mutCancel A₀ A₁ A ℓ τ τ' pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ hsize ih =>
    have hvals₀' : (A₀.applySubst sub).vals =
        pre₀.map (Val.applySubst sub) ++ [.loanMut (sub.loan ℓ) τ] ++ suf₀.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals₀, List.map_append, Val.applySubst]
    have hvals₁' : (A₁.applySubst sub).vals =
        pre₁.map (Val.applySubst sub) ++ [.borrowMut (sub.loan ℓ) (.ignored τ')] ++ suf₁.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals₁, List.map_append, Val.applySubst]
    refine MergeAbs.mutCancel hvals₀' hvals₁' ?_ hsize
    simpa [RegionAbs.applySubst, List.map_append] using ih
  | @sharedCancel A₀ A₁ A ℓ v pre₁ suf₁ hloan hvals₁ _ ih =>
    have hloan' : .loanShr (sub.loan ℓ) (v.applySubst sub) ∈ (A₀.applySubst sub).vals := by
      simp only [RegionAbs.applySubst_vals, List.mem_map]
      exact ⟨.loanShr ℓ v, hloan, rfl⟩
    have hvals₁' : (A₁.applySubst sub).vals =
        pre₁.map (Val.applySubst sub) ++ [.borrowShr (sub.loan ℓ)] ++ suf₁.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals₁, List.map_append, Val.applySubst]
    refine MergeAbs.sharedCancel hloan' hvals₁' ?_
    simpa [RegionAbs.applySubst, List.map_append] using ih

/-- **Lemma D.1 (`StateRel.applySubst`)**:
    For any injective identifier substitution `sub`, if `Ω_l ≤ Ω_r`, then
    `Ω_l.applySubst sub ≤ Ω_r.applySubst sub`. -/
theorem StateRel.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r) :
    StateRel (Ω_l.applySubst sub) (Ω_r.applySubst sub) := by
  induction hrel with
  | refl Ω =>
    exact StateRel.refl (Ω.applySubst sub)
  | trans _ _ ih₁ ih₂ =>
    exact StateRel.trans ih₁ ih₂
  | @toSymbolic Ω_l Ω_r h v σ τ hlook hplain hfresh hupd hsize hty huniq =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    exact StateRel.toSymbolic hlook' (by simpa using hplain) (hfresh.applySubst hinj)
      hupd' (by simpa using hsize) (by simp [hty])
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq)
  | @moveValue Ω_l Ω₁ h v u τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hfresh' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    rw [State.applySubst_set hinj]
    exact StateRel.moveValue hlook' (by simpa using hnoOuter)
      (by simpa using hnotInBor) (by simpa using hnotInAbs)
      hupd' hfresh' (by simpa using hsize)
  | @toAbs Ω_l u v As hlook htoAbs _ hfresh =>
    have hlook' : (Ω_l.applySubst sub) (.unnamed (sub.unnamed u)) = some (v.applySubst sub) := by
      have happ := Ω_l.applySubst_apply hinj (.unnamed u)
      simpa [hlook] using happ
    have htoAbs' := htoAbs.applySubst hinj
    have hfresh' : ∀ A' ∈ As.map (RegionAbs.applySubst sub), (Ω_l.applySubst sub).FreshAbsId A'.absId := by
      intro A' hA'
      rw [List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      exact (hfresh A hA).applySubst hinj
    rw [State.applySubst_pushAbsList, State.applySubst_erase hinj]
    exact StateRel.toAbs hlook' htoAbs' htoAbs'.nodup_absId hfresh'
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hA₀' : (Ω_l.applySubst sub).findAbs? (A₀.applySubst sub).absId = some (A₀.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA₀]
    have hA₁' : (Ω_l.applySubst sub).findAbs? (A₁.applySubst sub).absId = some (A₁.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA₁]
    have hne' : (A₀.applySubst sub).absId ≠ (A₁.applySubst sub).absId :=
      fun h => hne (hinj.absId h)
    have huniq₀' : (Ω_l.applySubst sub).UniqueAbsAt (A₀.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A₀.absId).mpr huniq₀
    have huniq₁' : (Ω_l.applySubst sub).UniqueAbsAt (A₁.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A₁.absId).mpr huniq₁
    have hfreshAbs' :
        (((Ω_l.applySubst sub).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshAbsId
          (A.applySubst sub).absId := by
      have hf := hfreshAbs.applySubst hinj
      simpa [RegionAbs.applySubst_absId, State.applySubst_removeAbs hinj.absId] using hf
    have hnoDupShr' : ∀ ℓ' : Loan,
        (A₁.applySubst sub).containsBorrowShrRes ℓ' = Bool.true →
        (A.applySubst sub).containsBorrowShrRes ℓ' = Bool.false →
          ¬ (((Ω_l.applySubst sub).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).containsLoanShr ℓ' := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hb₁⟩ := RegionAbs.containsBorrowShrRes_of_applySubst h₁
      rw [RegionAbs.containsBorrowShrRes_applySubst hinj.loan] at h₂
      have hno := State.not_containsLoanShr_applySubst hinj (hnoDupShr ℓ hb₁ h₂)
      simpa [RegionAbs.applySubst_absId, State.applySubst_removeAbs hinj.absId] using hno
    have hnoDupMut' : ∀ ℓ' : Loan,
        (A₀.applySubst sub).containsLoanMut ℓ' = Bool.true →
        (A.applySubst sub).containsLoanMut ℓ' = Bool.false →
          (((Ω_l.applySubst sub).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshLoan ℓ' ∧
          (A.applySubst sub).containsLoan ℓ' = Bool.false := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hlm₀⟩ := RegionAbs.containsLoanMut_of_applySubst h₁
      rw [RegionAbs.containsLoanMut_applySubst hinj.loan] at h₂
      obtain ⟨hf, hA⟩ := hnoDupMut ℓ hlm₀ h₂
      refine ⟨?_, ?_⟩
      · have hf' := hf.applySubst hinj
        simpa [RegionAbs.applySubst_absId, State.applySubst_removeAbs hinj.absId] using hf'
      · rwa [RegionAbs.containsLoan_applySubst hinj.loan]
    rw [State.applySubst_pushAbs, State.applySubst_removeAbs hinj.absId,
      State.applySubst_removeAbs hinj.absId]
    exact StateRel.mergeAbs hA₀' hA₁' hne' (hmerge.applySubst sub)
      huniq₀' huniq₁' hfreshAbs' hnoDupShr' hnoDupMut'
  | @clearAbs Ω_l A hA hempty huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hempty' : (A.applySubst sub).vals = [] := by
      simp [RegionAbs.applySubst, hempty]
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId]
    exact StateRel.clearAbs hA' hempty' huniq'
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hfreshAnon' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    rw [State.applySubst_set hinj]
    exact StateRel.freshMutLoan hlook' (hfreshLoan.applySubst hinj) hupd' hfreshAnon'
      (by simpa using hsize) (by simpa using hnotInShr) (by simpa using hnotInAbs)
  | @freshSharedLoan Ω_l Ω_r h v ℓ hlook hfreshLoan hupd hnotLoanShr huniq =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hnotLoanShr' : ∀ ℓ₀ w, v.applySubst sub ≠ .loanShr ℓ₀ w := by
      intro ℓ₀ w heq; cases v <;> simp [Val.applySubst] at heq; exact hnotLoanShr _ _ rfl
    exact StateRel.freshSharedLoan hlook' (hfreshLoan.applySubst hinj) hupd' hnotLoanShr'
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq)
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowMut (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hfreshAnon' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    rw [State.applySubst_set hinj]
    exact StateRel.reborrowMutBorrow hlook' (hfreshLoan.applySubst hinj) hupd' hfreshAnon'
      (by simpa using hsize) ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq)
  | @freshSharedBorrow Ω_l h ℓ v u hlook hfreshAnon =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hfreshAnon' : (Ω_l.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω_l.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    rw [State.applySubst_set hinj]
    exact StateRel.freshSharedBorrow hlook' hfreshAnon'
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ v v_keep v_fresh absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq =>
    have hlook' : (Ω_l.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hnoMut' : Ω₁.applySubst sub = Ω₂.applySubst sub ∨
        (¬ (Ω₂.applySubst sub).containsBorrowShrRes (sub.loan ℓ₀) →
          (Ω₂.applySubst sub).FreshLoan (sub.loan ℓ₀)) := by
      rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor'
        exact (hfn (fun hb => hnoBor' ((Ω₂.containsBorrowShrRes_applySubst_iff hinj ℓ₀).mpr hb))).applySubst hinj
    have hnodupInner' : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]
      exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner' : ∀ Ω_c', (Ω_l.applySubst sub).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      rw [hupd_c_sub] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      exact ⟨State.not_containsLoanShr_applySubst hinj h₁,
        State.not_containsLoanMut_applySubst hinj h₂,
        State.not_containsBorrowMut_applySubst hinj h₃⟩
    rw [State.applySubst_pushAbs]
    exact StateRel.reborrowSharedLoan hlook' (hpart.applySubst hinj)
      (hfreshLoan.applySubst hinj) (hfreshAbs.applySubst hinj)
      hupd' (State.not_containsLoanShr_applySubst hinj hnoLoanShr) (hrew.applySubst hinj)
      hnoMut' hnodupInner' huniqInner' ((Hole.uniqueAbsIn_applySubst hinj h_loan Ω_l).mpr huniq)
  | @absEndSharedLoan Ω_l Ω_r h ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    exact StateRel.absEndSharedLoan (by simpa using hinAbs) hlook'
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor) hupd'
      (hfreshLoan.applySubst hinj) ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq)
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf hA hvals hloan huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.borrowShr (sub.loan ℓ), .borrowShr (sub.loan ℓ)] ++
          suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append, Val.applySubst]
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hloan' : ∃ h_l' v_l', (Ω_l.applySubst sub).lookup h_l' = some (.loanShr (sub.loan ℓ) v_l') :=
      ⟨h_l.applySubst sub, v_l.applySubst sub, State.lookup_applySubst_of_eq hinj hlook_l⟩
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    have hstep := StateRel.absEndDupSharedBorrow hA' hvals' hloan' huniq'
    simpa [List.map_append, Val.applySubst] using hstep
  | @reborrowSharedBorrow Ω_l Ω₁ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq =>
    have hloan' : (Ω_l.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hloan]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hnodupInner' : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]
      exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner' : ∀ Ω_c', (Ω_l.applySubst sub).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      rw [hupd_c_sub] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      exact ⟨State.not_containsLoanShr_applySubst hinj h₁,
        State.not_containsLoanMut_applySubst hinj h₂,
        State.not_containsBorrowMut_applySubst hinj h₃⟩
    rw [State.applySubst_pushAbs]
    exact StateRel.reborrowSharedBorrow hloan' (hpart.applySubst hinj)
      (hfreshLoan.applySubst hinj) (hfreshAbs.applySubst hinj) hupd' (hrew.applySubst hinj)
      hnodupInner' huniqInner' ((Hole.uniqueAbsIn_applySubst hinj h_loan Ω_l).mpr huniq)
  | @splitSharedLoan Ω_l Ω₁ Ω_r h_loan ℓ₀ ℓ₁ v hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq =>
    have hlook' : (Ω_l.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hnoInner' :
        (v.applySubst sub).containsLoanShr (sub.loan ℓ₀) = Bool.false ∧
        (v.applySubst sub).containsLoanMut (sub.loan ℓ₀) = Bool.false ∧
        (v.applySubst sub).containsBorrowMut (sub.loan ℓ₀) = Bool.false := by
      rw [Val.containsLoanShr_applySubst hinj.loan, Val.containsLoanMut_applySubst hinj.loan,
        Val.containsBorrowMut_applySubst hinj.loan]
      exact hnoInner
    have hnoOuter' : ∀ Ω_c', (Ω_l.applySubst sub).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ¬ Ω_c'.containsLoanShr (sub.loan ℓ₀) ∧ ¬ Ω_c'.containsLoanMut (sub.loan ℓ₀) ∧
        ¬ Ω_c'.containsBorrowMut (sub.loan ℓ₀) := by
      intro Ω_c' hupd_c'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      rw [hupd_c_sub] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := hnoOuter Ω_c hupd_c
      exact ⟨State.not_containsLoanShr_applySubst hinj h₁,
        State.not_containsLoanMut_applySubst hinj h₂,
        State.not_containsBorrowMut_applySubst hinj h₃⟩
    exact StateRel.splitSharedLoan (by simpa using hinShr) hlook'
      (hfreshLoan.applySubst hinj) hupd' hnoInner' hnoOuter' (hrew.applySubst hinj)
      ((Hole.uniqueAbsIn_applySubst hinj h_loan Ω_l).mpr huniq)
  | @absClearValue Ω_l A v pre suf hA hplain hvals huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [v.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append]
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    have hstep := StateRel.absClearValue hA' (by simpa using hplain) hvals' huniq'
    simpa [List.map_append] using hstep
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.pair (v₀.applySubst sub) (v₁.applySubst sub)] ++
          suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append, Val.applySubst]
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    have hstep := StateRel.absDeconstructPair hA' hvals'
      (by simpa using hplain₀) (by simpa using hplain₁) huniq'
    simpa [List.map_append] using hstep
  | @absDeconstructSum Ω_l A w v τ pre suf hA hw hvals hplain huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hw' : w.applySubst sub = .left (v.applySubst sub) τ ∨
        w.applySubst sub = .right (v.applySubst sub) τ := by
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [w.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append]
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    have hstep := StateRel.absDeconstructSum hA' hw' hvals' (by simpa using hplain) huniq'
    simpa [List.map_append] using hstep
  | @anonValue Ω_l u v hfreshAnon hclear =>
    have hfreshAnon' : (Ω_l.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω_l.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    rw [State.applySubst_set hinj]
    exact StateRel.anonValue hfreshAnon' (by simpa using hclear)
  | @absPerm Ω_l A vals' hA hperm huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hperm' : (A.applySubst sub).vals.Perm (vals'.map (Val.applySubst sub)) :=
      hperm.map (Val.applySubst sub)
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    exact StateRel.absPerm hA' hperm' huniq'
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    rw [← State.substLoan_applySubst hinj]
    exact StateRel.substLoan (hfresh.applySubst hinj) (hvalid.applySubst hinj)

/-! ### Lemma D.2: Place Resolution, Read, Copy, Operand/Rvalue Evaluation, and Reorganization under `IdSubst` -/

theorem State.inDom_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (x : Var) :
    (Ω.applySubst sub).inDom (sub.var x) ↔ Ω.inDom x := by
  simp only [State.inDom]
  have happ := Ω.applySubst_apply hinj (.var x)
  simp only [IdSubst.applyIdent_var] at happ
  rw [happ, Option.isSome_map]

theorem ResolvePlace.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ResolvePlace (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub) := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => ResolvePlace (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub))
    (fun k p h _ => ResolvePlaceIn (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub))
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base ((Ω.inDom_applySubst hinj _).mpr hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_applySubst_of_eq hinj hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hfst)
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_applySubst_of_eq hinj hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_applySubst_of_eq hinj hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_applySubst_of_eq hinj hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_applySubst_of_eq hinj hlook) (State.lookup_applySubst_of_eq hinj hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_applySubst_of_eq hinj hlook)

theorem ResolvePlaceIn.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlaceIn Ω k p h) :
    ResolvePlaceIn (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub) := by
  refine @ResolvePlaceIn.rec Ω
    (fun k p h _ => ResolvePlace (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub))
    (fun k p h _ => ResolvePlaceIn (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub))
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base ((Ω.inDom_applySubst hinj _).mpr hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_applySubst_of_eq hinj hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hfst)
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_applySubst_of_eq hinj hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_applySubst_of_eq hinj hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_applySubst_of_eq hinj hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_applySubst_of_eq hinj hlook) (State.lookup_applySubst_of_eq hinj hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_applySubst_of_eq hinj hlook)

theorem ResolvePlace.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ResolvePlace (Ω.applySubst sub) k p (h.applySubst sub) := by
  have h' := hres.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Place.renameVars_id] at h'

theorem ReadPlace.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace Ω k p v) :
    ReadPlace (Ω.applySubst sub) k (p.renameVars sub.var) (v.applySubst sub) := by
  rcases hread with ⟨hres, hlook, hsize⟩
  exact ReadPlace.mk (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hsize)

theorem ReadPlace.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {Ω : State} {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace Ω k p v) :
    ReadPlace (Ω.applySubst sub) k p (v.applySubst sub) := by
  have h' := hread.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Place.renameVars_id] at h'

theorem CopyVal.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') :
    CopyVal m (Ω.applySubst sub) (v.applySubst sub) (v'.applySubst sub) := by
  induction hcopy with
  | scalar l => exact CopyVal.scalar l
  | sharedBorrow ℓ => exact CopyVal.sharedBorrow (sub.loan ℓ)
  | sharedLoan _ ih => exact CopyVal.sharedLoan ih
  | sumLeft _ ih => exact CopyVal.sumLeft ih
  | sumRight _ ih => exact CopyVal.sumRight ih
  | pair _ _ hdisj ih₀ ih₁ =>
    refine CopyVal.pair ih₀ ih₁ (fun σ' hv₀' => ?_)
    obtain ⟨σ, rfl, hv₀⟩ := Val.containsSym_of_applySubst hv₀'
    rw [Val.containsSym_applySubst hinj.sym]
    exact hdisj σ hv₀
  | sym hm hfresh => exact CopyVal.sym hm (hfresh.applySubst hinj)

theorem EvalOp.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') :
    EvalOp m (Ω.applySubst sub) (op.renameVars sub.var) (v.applySubst sub) (Ω'.applySubst sub) := by
  induction heval with
  | @move Ω Ω' p h v hres hlook hvalid hupd hsize =>
    have hupd' := State.update_applySubst hinj hupd
    simp only [Val.applySubst, ← Place.ty_renameVars sub.var p] at hupd'
    exact EvalOp.move (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid) hupd' (by simpa using hsize)
  | copy hread hcopy =>
    exact EvalOp.copy (hread.applySubst hinj) (hcopy.applySubst hinj)
  | const l =>
    exact EvalOp.const l
  | sumLeft _ ih =>
    exact EvalOp.sumLeft ih
  | sumRight _ ih =>
    exact EvalOp.sumRight ih
  | @pair Ω₀ Ω₁ Ω₂ op₀ op₁ v₀ v₁ _ _ hdisj ih₀ ih₁ =>
    refine EvalOp.pair ih₀ ih₁ ?_
    intro σ' hv₀' hno'
    obtain ⟨σ, rfl, hv₀⟩ := Val.containsSym_of_applySubst hv₀'
    have hno : ∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false := by
      intro id w hid
      have happ : (Ω₁.applySubst sub) (sub.applyIdent id) = some (w.applySubst sub) := by
        simp [State.applySubst_apply hinj, hid]
      rw [← Val.containsSym_applySubst hinj.sym]
      exact hno' (sub.applyIdent id) (w.applySubst sub) happ
    rw [Val.containsSym_applySubst hinj.sym]
    exact hdisj σ hv₀ hno

theorem EvalOp.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') :
    EvalOp m (Ω.applySubst sub) op (v.applySubst sub) (Ω'.applySubst sub) := by
  have h' := heval.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Operand.renameVars_id] at h'

theorem SharedLoanStep.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {v v' : Val} {ℓ : Loan}
    (hstep : SharedLoanStep Ω v v' ℓ) :
    SharedLoanStep (Ω.applySubst sub) (v.applySubst sub) (v'.applySubst sub) (sub.loan ℓ) := by
  rcases hstep with ⟨v'', rfl, rfl⟩ | ⟨hne, hfresh, rfl⟩
  · exact Or.inl ⟨v''.applySubst sub, rfl, rfl⟩
  · refine Or.inr ⟨?_, hfresh.applySubst hinj, rfl⟩
    intro ℓ₀ v'' heq
    cases v <;> simp [Val.applySubst] at heq
    rename_i ℓ₁ w
    exact hne ℓ₁ w rfl

theorem EvalRval.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω rv v Ω') :
    EvalRval m (Ω.applySubst sub) (rv.renameVars sub.var) (v.applySubst sub) (Ω'.applySubst sub) := by
  induction heval with
  | op heval =>
    exact EvalRval.op (heval.applySubst hinj)
  | mutBorrow hres hlook hvalid hfresh hupd hsize =>
    exact EvalRval.mutBorrow (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid) (hfresh.applySubst hinj) (State.update_applySubst hinj hupd)
      (by simpa using hsize)
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    exact EvalRval.sharedBorrow (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid) (hloan.applySubst hinj) (State.update_applySubst hinj hupd)
      ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
  | reservedBorrow hres hlook hvalid hloan hupd =>
    exact EvalRval.reservedBorrow (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid) (hloan.applySubst hinj) (State.update_applySubst hinj hupd)
  | unOpNeg heval =>
    exact EvalRval.unOpNeg (heval.applySubst hinj)
  | unOpNot heval =>
    exact EvalRval.unOpNot (heval.applySubst hinj)
  | binOpAdd heval₀ heval₁ =>
    exact EvalRval.binOpAdd (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | binOpSub heval₀ heval₁ =>
    exact EvalRval.binOpSub (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | binOpMul heval₀ heval₁ =>
    exact EvalRval.binOpMul (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | binOpLe heval₀ heval₁ =>
    exact EvalRval.binOpLe (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | binOpEq heval₀ heval₁ =>
    exact EvalRval.binOpEq (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | unOpNegSym hm heval hfresh =>
    exact EvalRval.unOpNegSym hm (heval.applySubst hinj) (hfresh.applySubst hinj)
  | unOpNotSym hm heval hfresh =>
    exact EvalRval.unOpNotSym hm (heval.applySubst hinj) (hfresh.applySubst hinj)
  | binOpArithSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    exact EvalRval.binOpArithSym hm hbop (heval₀.applySubst hinj) (heval₁.applySubst hinj)
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym) (hfresh.applySubst hinj)
  | binOpCmpSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    exact EvalRval.binOpCmpSym hm hbop (heval₀.applySubst hinj) (heval₁.applySubst hinj)
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym) (hfresh.applySubst hinj)

theorem EvalRval.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω rv v Ω') :
    EvalRval m (Ω.applySubst sub) rv (v.applySubst sub) (Ω'.applySubst sub) := by
  have h' := heval.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Rval.renameVars_id] at h'

theorem ReleaseAbsVals.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') :
    ReleaseAbsVals (Ω.applySubst sub) (vs.map (Val.applySubst sub)) (Ω'.applySubst sub) := by
  induction hrel with
  | nil Ω =>
    exact ReleaseAbsVals.nil (Ω.applySubst sub)
  | plain hplain _ ih =>
    exact ReleaseAbsVals.plain (by simpa using hplain) ih
  | @sharedBorrow Ω Ω' ℓ vs u hfresh _ ih =>
    have hfresh' : (Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    rw [State.applySubst_set hinj] at ih
    exact ReleaseAbsVals.sharedBorrow hfresh' ih
  | @mutBorrow Ω Ω' ℓ v' vs u σ τ hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hfreshAnon' : (Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    rw [State.applySubst_set hinj] at ih
    exact ReleaseAbsVals.mutBorrow hfreshAnon' (hfreshSym.applySubst hinj) ih
      (by simpa using hsize) (by simp [hty]) (by simpa using hv')

theorem Reorg.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State}
    (hreorg : Reorg m Ω Ω') :
    Reorg m (Ω.applySubst sub) (Ω'.applySubst sub) := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    exact Reorg.endMutBorrow (State.lookup_applySubst_of_eq hinj hloan)
      (State.lookup_applySubst_of_eq hinj hbor) (by simpa using hnotInBor)
      (by simpa using hnotInAbs) (by simpa using hvalid)
      (State.update_applySubst hinj hupd₁) (State.update_applySubst hinj hupd₂)
      (by simpa using hsize) (by simpa using hplain_abs)
      ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
  | @endSharedReservedBorrow Ω Ω' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hv' : v.applySubst sub = .borrowShr (sub.loan ℓ) ∨
        v.applySubst sub = .borrowRes (sub.loan ℓ) := by
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact Reorg.endSharedReservedBorrow (State.lookup_applySubst_of_eq hinj hlook) hv'
      (by simpa using hnotInBor) (by simpa using hnotInAbs)
      (State.lookup_applySubst_of_eq hinj hloan) (State.update_applySubst hinj hupd)
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact Reorg.endSharedLoan (State.lookup_applySubst_of_eq hinj hlook)
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
      (State.update_applySubst hinj hupd)
      (fun hin => (hfres_abs (by simpa using hin)).applySubst hinj)
      ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact Reorg.activateReserved (State.lookup_applySubst_of_eq hinj hloan)
      (State.lookup_applySubst_of_eq hinj hbor) (by simpa using hloanNotAbs)
      (by simpa using hborNotAbs) (by simpa using hvalid) (by simpa using hnotInShr)
      (State.update_applySubst hinj hclear₁) (State.update_applySubst hinj hclear₂)
      (hnoLoan.applySubst hinj) (State.update_applySubst hinj hupd₁)
      (State.update_applySubst hinj hupd₂) (by simpa using hsize)
  | @expandPair Ω Ω' h σ σ₀ σ₁ τ₀ τ₁ hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    have hne' : sub.sym σ₀ ≠ sub.sym σ₁ := fun heq => hne (hinj.sym heq)
    exact Reorg.expandPair hm (State.lookup_applySubst_of_eq hinj hlook)
      (hfresh₀.applySubst hinj) (hfresh₁.applySubst hinj) hne'
      (State.update_applySubst hinj hupd)
      ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
  | @endAbstraction Ω Ω' A hm hA hrel huniq =>
    have hA' : (Ω.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hrel' := hrel.applySubst hinj
    have huniq' : (Ω.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId] at hrel'
    exact Reorg.endAbstraction hm hA' hrel' huniq'
  | seq _ _ ih₁ ih₂ =>
    exact Reorg.seq ih₁ ih₂
  | none Ω =>
    exact Reorg.none (Ω.applySubst sub)

/-! ### Lemma D.2 (Continued): Statement Evaluation, Signature Projections, and `BorrowChecks` under `IdSubst` -/

theorem MatchBranch.applySubst (sub : IdSubst) {v : Val} {s₀ s₁ s : Stmt}
    (hbranch : MatchBranch v s₀ s₁ s) :
    MatchBranch (v.applySubst sub) (s₀.renameVars sub.var) (s₁.renameVars sub.var) (s.renameVars sub.var) := by
  rcases hbranch with ⟨v', τ₁, hstrip, rfl⟩ | ⟨v', τ₀, hstrip, rfl⟩
  · refine Or.inl ⟨v'.applySubst sub, τ₁, ?_, rfl⟩
    rw [Val.stripLoans_applySubst, hstrip]
    rfl
  · refine Or.inr ⟨v'.applySubst sub, τ₀, ?_, rfl⟩
    rw [Val.stripLoans_applySubst, hstrip]
    rfl

theorem MatchBranch.applySubst_idVar (sub : IdSubst) {v : Val} {s₀ s₁ s : Stmt}
    (hbranch : MatchBranch v s₀ s₁ s) :
    MatchBranch (v.applySubst sub) s₀ s₁ s := by
  rcases hbranch with ⟨v', τ₁, hstrip, rfl⟩ | ⟨v', τ₀, hstrip, rfl⟩
  · refine Or.inl ⟨v'.applySubst sub, τ₁, ?_, rfl⟩
    rw [Val.stripLoans_applySubst, hstrip]
    rfl
  · refine Or.inr ⟨v'.applySubst sub, τ₀, ?_, rfl⟩
    rw [Val.stripLoans_applySubst, hstrip]
    rfl

theorem InitVars.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω Ω' : State} {xs : List (Var × Ty)}
    (hinit : InitVars Ω xs Ω') :
    InitVars (Ω.applySubst sub) (xs.map (fun (x, τ) => (sub.var x, τ))) (Ω'.applySubst sub) := by
  induction hinit with
  | nil Ω =>
    exact InitVars.nil (Ω.applySubst sub)
  | @cons Ω Ω' x τ xs hfresh _ ih =>
    have hfresh' : (Ω.applySubst sub) (.var (sub.var x)) = none := by
      have happ := Ω.applySubst_apply hinj (.var x)
      simpa [hfresh] using happ
    rw [State.applySubst_set hinj] at ih
    exact InitVars.cons hfresh' ih

theorem InitVars.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {Ω Ω' : State} {xs : List (Var × Ty)}
    (hinit : InitVars Ω xs Ω') :
    InitVars (Ω.applySubst sub) xs (Ω'.applySubst sub) := by
  have h' := hinit.applySubst hinj
  have hmap : xs.map (fun (x, τ) => (sub.var x, τ)) = xs := by
    clear hinit h'
    rw [hvar]
    induction xs with
    | nil => rfl
    | cons p tl ih => rcases p with ⟨x, τ⟩; rw [List.map_cons, ih]; rfl
  rwa [hmap] at h'

theorem PassArgs.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hpass : PassArgs m Ω xs ops Ω') :
    PassArgs m (Ω.applySubst sub)
      (xs.map (fun (x, τ) => (sub.var x, τ)))
      (ops.map (Operand.renameVars sub.var))
      (Ω'.applySubst sub) := by
  induction hpass with
  | nil Ω =>
    exact PassArgs.nil (Ω.applySubst sub)
  | @cons Ω₀ Ω₁ Ω₂ x τ xs op ops v hop hfresh _ hsize ih =>
    have hfresh' : (Ω₁.applySubst sub) (.var (sub.var x)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.var x)
      simpa [hfresh] using happ
    rw [State.applySubst_set hinj] at ih
    exact PassArgs.cons (hop.applySubst hinj) hfresh' ih (by simpa using hsize)

theorem PassArgs.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hpass : PassArgs m Ω xs ops Ω') :
    PassArgs m (Ω.applySubst sub) xs ops (Ω'.applySubst sub) := by
  have h' := hpass.applySubst hinj
  have hmap₁ : xs.map (fun (x, τ) => (sub.var x, τ)) = xs := by
    clear hpass h'
    rw [hvar]
    induction xs with
    | nil => rfl
    | cons p tl ih => rcases p with ⟨x, τ⟩; rw [List.map_cons, ih]; rfl
  have hmap₂ : ops.map (Operand.renameVars sub.var) = ops := by
    clear hpass h'
    have hid : (id : Var → Var) = (fun x => x) := rfl
    rw [hvar, hid]
    induction ops with
    | nil => rfl
    | cons op tl ih => rw [List.map_cons, Operand.renameVars_id op, ih]
  rwa [hmap₁, hmap₂] at h'

theorem DropVars.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)}
    (hdrop : DropVars m Ω xs Ω') :
    DropVars m (Ω.applySubst sub) (xs.map (fun (x, τ) => (sub.var x, τ))) (Ω'.applySubst sub) := by
  induction hdrop with
  | nil Ω =>
    exact DropVars.nil (Ω.applySubst sub)
  | @cons Ω₀ Ω₁ Ω₂ x τ xs h v_p u hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    have hfresh' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    rw [State.applySubst_erase hinj, State.applySubst_set hinj] at ih
    exact DropVars.cons (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hoverwrite) (State.update_applySubst hinj hupd)
      hfresh' ih (by simpa using hsize_p)

theorem DropVars.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)}
    (hdrop : DropVars m Ω xs Ω') :
    DropVars m (Ω.applySubst sub) xs (Ω'.applySubst sub) := by
  have h' := hdrop.applySubst hinj
  have hmap : xs.map (fun (x, τ) => (sub.var x, τ)) = xs := by
    clear hdrop h'
    rw [hvar]
    induction xs with
    | nil => rfl
    | cons p tl ih => rcases p with ⟨x, τ⟩; rw [List.map_cons, ih]; rfl
  rwa [hmap] at h'

theorem PopReturn.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hpop : PopReturn m Ω retVar retTy dest Ω') :
    PopReturn m (Ω.applySubst sub) (sub.var retVar) retTy (dest.renameVars sub.var) (Ω'.applySubst sub) := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    rename_i Ω₁ Ω₂ h v_ret v_p u
    have hres' := hres.applySubst hinj
    have hlook' := State.lookup_applySubst_of_eq hinj hlook
    have hupd' := State.update_applySubst hinj hupd
    rw [State.applySubst_erase hinj] at hres' hlook' hupd'
    have hfresh' : (Ω₂.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₂.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    rw [State.applySubst_set hinj]
    exact PopReturn.mk (hmove.applySubst hinj) hres' hlook'
      (by simpa using hoverwrite) hupd' hfresh'
      (by simpa [Place.ty_renameVars] using hsize_p)
      (by simpa [Place.ty_renameVars] using hsize_v)

theorem PopReturn.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hpop : PopReturn m Ω retVar retTy dest Ω') :
    PopReturn m (Ω.applySubst sub) retVar retTy dest (Ω'.applySubst sub) := by
  have h' := hpop.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Place.renameVars_id] at h'

theorem EvalArgs.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω ops vs Ω') :
    EvalArgs m (Ω.applySubst sub)
      (ops.map (Operand.renameVars sub.var))
      (vs.map (Val.applySubst sub))
      (Ω'.applySubst sub) := by
  induction hargs with
  | nil Ω =>
    exact EvalArgs.nil (Ω.applySubst sub)
  | cons hhead _ ih =>
    exact EvalArgs.cons (hhead.applySubst hinj) ih

/-- Apply an identifier substitution `sub` to a `StepResult`. -/
def StepResult.applySubst (sub : IdSubst) : StepResult → StepResult
  | .done r Ω => .done r (Ω.applySubst sub)
  | .div => .div

@[simp]
theorem StepResult.applySubst_done (sub : IdSubst) (r : Outcome) (Ω : State) :
    (StepResult.done r Ω).applySubst sub = .done r (Ω.applySubst sub) := rfl

@[simp]
theorem StepResult.applySubst_div (sub : IdSubst) :
    StepResult.div.applySubst sub = .div := rfl

theorem State.freshVarShift_applySubst_of_var_id {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) (Ω : State) :
    (Ω.applySubst sub).freshVarShift = Ω.freshVarShift := by
  apply State.freshVarShift_eq_of_var_dom_iff
  intro x
  have hdom := Ω.inDom_applySubst hinj x
  simp only [State.inDom, hvar, id_eq] at hdom
  exact hdom

/-- **Lemma D.2 (Step-Indexed Statement Evaluation)**:
    If `sub` is injective and preserves named program variables (`sub.var = id`),
    then `Ω ⊢_m s ⇝^n res` implies `sub(Ω) ⊢_m s ⇝^n sub(res)`. -/
theorem StepEvalStmt.applySubst {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {prog : Prog} {n : Nat}
    {Ω : State} {s : Stmt} {res : StepResult}
    (heval : StepEvalStmt m prog n Ω s res) :
    StepEvalStmt m prog n (Ω.applySubst sub) s (res.applySubst sub) := by
  induction heval with
  | zero Ω s =>
    exact StepEvalStmt.zero (Ω.applySubst sub) s
  | reorg hreorg _ ih =>
    exact StepEvalStmt.reorg (hreorg.applySubst hinj) ih
  | skip n Ω =>
    exact StepEvalStmt.skip n (Ω.applySubst sub)
  | seqUnit _ _ ih₀ ih₁ =>
    exact StepEvalStmt.seqUnit ih₀ ih₁
  | seqPropagate hr _ ih₀ =>
    exact StepEvalStmt.seqPropagate hr ih₀
  | seqDiv _ ih₀ =>
    exact StepEvalStmt.seqDiv ih₀
  | ifTrue hcond _ ih =>
    exact StepEvalStmt.ifTrue (hcond.applySubst_idVar hinj hvar) ih
  | ifFalse hcond _ ih =>
    exact StepEvalStmt.ifFalse (hcond.applySubst_idVar hinj hvar) ih
  | matchSum hread hbranch _ ih =>
    exact StepEvalStmt.matchSum (hread.applySubst_idVar hinj hvar) (hbranch.applySubst_idVar sub) ih
  | output hread hcopy =>
    exact StepEvalStmt.output (hread.applySubst_idVar hinj hvar) (hcopy.applySubst hinj)
  | @assign n Ω Ω' Ω'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    have hfresh' : (Ω''.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω''.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    rw [StepResult.applySubst_done, State.applySubst_set hinj]
    exact StepEvalStmt.assign (hrv.applySubst_idVar hinj hvar) (hres.applySubst_idVar hinj hvar)
      (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hoverwrite)
      (State.update_applySubst hinj hupd) hfresh'
      (by simpa using hsize_p) (by simpa using hsize_v)
  | ret n Ω =>
    exact StepEvalStmt.ret n (Ω.applySubst sub)
  | panic n Ω =>
    exact StepEvalStmt.panic n (Ω.applySubst sub)
  | brk n Ω i =>
    exact StepEvalStmt.brk n (Ω.applySubst sub) i
  | cont n Ω i =>
    exact StepEvalStmt.cont n (Ω.applySubst sub) i
  | loopBreakInner _ ih =>
    exact StepEvalStmt.loopBreakInner ih
  | loopBreakOuter _ ih =>
    exact StepEvalStmt.loopBreakOuter ih
  | loopContinueInner _ _ ih₁ ih₂ =>
    exact StepEvalStmt.loopContinueInner ih₁ ih₂
  | loopContinueOuter _ ih =>
    exact StepEvalStmt.loopContinueOuter ih
  | loopPanic _ ih =>
    exact StepEvalStmt.loopPanic ih
  | loopReturn _ ih =>
    exact StepEvalStmt.loopReturn ih
  | loopDiv _ ih =>
    exact StepEvalStmt.loopDiv ih
  | @callRet n Ω₀ Ω₁ Ω₂ Ω₃ Ω₄ Ω₅ dest fnName args fd hfd hargs hinit hbody hdrop hpop ih =>
    have hshift := State.freshVarShift_applySubst_of_var_id hinj hvar Ω₀
    have hargs' := hargs.applySubst_idVar hinj hvar
    have hinit' := hinit.applySubst_idVar hinj hvar
    have hdrop' := hdrop.applySubst_idVar hinj hvar
    have hpop' := hpop.applySubst_idVar hinj hvar
    rw [← hshift] at hargs' hinit' ih hdrop' hpop'
    exact StepEvalStmt.callRet hfd hargs' hinit' ih hdrop' hpop'
  | @callPanic n Ω₀ Ω₁ Ω₂ Ω₃ dest fnName args fd hfd hargs hinit hbody ih =>
    have hshift := State.freshVarShift_applySubst_of_var_id hinj hvar Ω₀
    have hargs' := hargs.applySubst_idVar hinj hvar
    have hinit' := hinit.applySubst_idVar hinj hvar
    rw [← hshift] at hargs' hinit' ih
    exact StepEvalStmt.callPanic hfd hargs' hinit' ih
  | @callDiv n Ω₀ Ω₁ Ω₂ dest fnName args fd hfd hargs hinit hbody ih =>
    have hshift := State.freshVarShift_applySubst_of_var_id hinj hvar Ω₀
    have hargs' := hargs.applySubst_idVar hinj hvar
    have hinit' := hinit.applySubst_idVar hinj hvar
    rw [← hshift] at hargs' hinit' ih
    exact StepEvalStmt.callDiv hfd hargs' hinit' ih

theorem AbsMap.containsLoan_applySubst_iff {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (A : RegionVar → List Val) (ℓ : Loan) :
    AbsMap.containsLoan (fun ρ => (A ρ).map (Val.applySubst sub)) (sub.loan ℓ) ↔
      AbsMap.containsLoan A ℓ := by
  simp only [AbsMap.containsLoan, List.mem_map]
  constructor
  · rintro ⟨ρ, _, ⟨w, hw, rfl⟩, hcont⟩
    exact ⟨ρ, w, hw, by rwa [← Val.containsLoan_applySubst hloan w ℓ]⟩
  · rintro ⟨ρ, w, hw, hcont⟩
    exact ⟨ρ, w.applySubst sub, ⟨w, hw, rfl⟩, by rwa [Val.containsLoan_applySubst hloan w ℓ]⟩

theorem AbsMap.containsSym_applySubst_iff {sub : IdSubst} (hsym : Function.Injective sub.sym)
    (A : RegionVar → List Val) (σ : SymId) :
    AbsMap.containsSym (fun ρ => (A ρ).map (Val.applySubst sub)) (sub.sym σ) ↔
      AbsMap.containsSym A σ := by
  simp only [AbsMap.containsSym, List.mem_map]
  constructor
  · rintro ⟨ρ, _, ⟨w, hw, rfl⟩, hcont⟩
    exact ⟨ρ, w, hw, by rwa [← Val.containsSym_applySubst hsym w σ]⟩
  · rintro ⟨ρ, w, hw, hcont⟩
    exact ⟨ρ, w.applySubst sub, ⟨w, hw, rfl⟩, by rwa [Val.containsSym_applySubst hsym w σ]⟩

theorem ProjInput.applySubst (sub : IdSubst) {ρ : RegionVar} {v v' : Val} {τ : Ty}
    (hproj : ProjInput ρ v τ v') :
    ProjInput ρ (v.applySubst sub) τ (v'.applySubst sub) := by
  induction hproj with
  | ignore hnoReg => exact ProjInput.ignore hnoReg
  | pair _ _ ih₀ ih₁ => exact ProjInput.pair ih₀ ih₁
  | shared hnoBor => exact ProjInput.shared hnoBor
  | «mut» hnoBor => exact ProjInput.mut (by simpa using hnoBor)

theorem ProjInputs.applySubst (sub : IdSubst) {ρ : RegionVar} {vs vs' : List Val} {τs : List Ty}
    (hproj : ProjInputs ρ vs τs vs') :
    ProjInputs ρ (vs.map (Val.applySubst sub)) τs (vs'.map (Val.applySubst sub)) := by
  induction hproj with
  | nil => exact ProjInputs.nil
  | cons hhead _ ih => exact ProjInputs.cons (hhead.applySubst sub) ih

theorem WellTypedArg.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (htyped : WellTypedArg Ω regions v τ) :
    WellTypedArg (Ω.applySubst sub) regions (v.applySubst sub) τ := by
  induction htyped with
  | symbolic hnoBor hplain hsize hty =>
    exact WellTypedArg.symbolic hnoBor (by simpa using hplain) (by simpa using hsize) (by simp [hty])
  | pair _ _ ih₀ ih₁ =>
    exact WellTypedArg.pair ih₀ ih₁
  | shared hmem hnoBor hloan hplain hsize hty =>
    exact WellTypedArg.shared hmem hnoBor (State.lookup_applySubst_of_eq hinj hloan)
      (by simpa using hplain) (by simpa using hsize) (by simp [hty])
  | «mut» hmem hnoBor hplain hsize hty =>
    exact WellTypedArg.mut hmem hnoBor (by simpa using hplain) (by simpa using hsize) (by simp [hty])

theorem ProjOutput.containsSym_image {sub : IdSubst}
    {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A) {σ' : SymId}
    (h : (v.applySubst sub).containsSym σ' = Bool.true ∨
      AbsMap.containsSym (fun ρ => (A ρ).map (Val.applySubst sub)) σ') :
    ∃ σ, sub.sym σ = σ' := by
  induction hproj with
  | @symbolic τ σ _ _ =>
    rcases h with hsym | ⟨ρ, w, hw, _⟩
    · simp only [Val.applySubst, Val.containsSym, beq_iff_eq] at hsym
      exact ⟨σ, hsym.symm⟩
    · simp at hw
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ _ _ _ ih₀ ih₁ =>
    rcases h with hsym | ⟨ρ, w, hw, hwsym⟩
    · simp only [Val.applySubst, Val.containsSym, Bool.or_eq_true] at hsym
      rcases hsym with h₀ | h₁
      · exact ih₀ (Or.inl h₀)
      · exact ih₁ (Or.inl h₁)
    · simp only [List.map_append, List.mem_append] at hw
      rcases hw with hw₀ | hw₁
      · exact ih₀ (Or.inr ⟨ρ, w, hw₀, hwsym⟩)
      · exact ih₁ (Or.inr ⟨ρ, w, hw₁, hwsym⟩)
  | @shared ρ τ σ ℓ _ _ _ =>
    rcases h with hsym | ⟨ρ', w, hw, hwsym⟩
    · simp [Val.applySubst, Val.containsSym] at hsym
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
        subst hw
        simp only [Val.applySubst, Val.containsSym, beq_iff_eq] at hwsym
        exact ⟨σ, hwsym.symm⟩
      · simp [hρ] at hw
  | @«mut» ρ τ σ ℓ _ _ _ =>
    rcases h with hsym | ⟨ρ', w, hw, _⟩
    · simp only [Val.applySubst, Val.containsSym, beq_iff_eq] at hsym
      exact ⟨σ, hsym.symm⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
        subst hw
        simp [Val.applySubst, Val.containsSym] at *
      · simp [hρ] at hw

theorem ProjOutput.containsLoan_image {sub : IdSubst}
    {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A) {ℓ' : Loan}
    (h : (v.applySubst sub).containsLoan ℓ' = Bool.true ∨
      AbsMap.containsLoan (fun ρ => (A ρ).map (Val.applySubst sub)) ℓ') :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction hproj with
  | symbolic _ _ =>
    rcases h with hloan | ⟨ρ, w, hw, _⟩
    · simp [Val.applySubst, Val.containsLoan] at hloan
    · simp at hw
  | pair _ _ _ ih₀ ih₁ =>
    rcases h with hloan | ⟨ρ, w, hw, hwloan⟩
    · simp only [Val.applySubst, Val.containsLoan, Bool.or_eq_true] at hloan
      rcases hloan with h₀ | h₁
      · exact ih₀ (Or.inl h₀)
      · exact ih₁ (Or.inl h₁)
    · simp only [List.map_append, List.mem_append] at hw
      rcases hw with hw₀ | hw₁
      · exact ih₀ (Or.inr ⟨ρ, w, hw₀, hwloan⟩)
      · exact ih₁ (Or.inr ⟨ρ, w, hw₁, hwloan⟩)
  | @shared ρ τ σ ℓ _ _ _ =>
    rcases h with hloan | ⟨ρ', w, hw, hwloan⟩
    · simp only [Val.applySubst, Val.containsLoan, beq_iff_eq] at hloan
      exact ⟨ℓ, hloan.symm⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
        subst hw
        simp only [Val.applySubst, Val.containsLoan, Bool.or_false, beq_iff_eq] at hwloan
        exact ⟨ℓ, hwloan.symm⟩
      · simp [hρ] at hw
  | @«mut» ρ τ σ ℓ _ _ _ =>
    rcases h with hloan | ⟨ρ', w, hw, hwloan⟩
    · simp only [Val.applySubst, Val.containsLoan, Bool.or_false, beq_iff_eq] at hloan
      exact ⟨ℓ, hloan.symm⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
        subst hw
        simp only [Val.applySubst, Val.containsLoan, beq_iff_eq] at hwloan
        exact ⟨ℓ, hwloan.symm⟩
      · simp [hρ] at hw

theorem DisjProjOutput.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω₀ : State} {τ₀ : Ty} {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val}
    (h₀ : ProjOutput Ω₀ τ₀ v₀ A₀)
    (hdisj : DisjProjOutput v₀ A₀ v₁ A₁) :
    DisjProjOutput
      (v₀.applySubst sub) (fun ρ => (A₀ ρ).map (Val.applySubst sub))
      (v₁.applySubst sub) (fun ρ => (A₁ ρ).map (Val.applySubst sub)) := by
  refine ⟨?_, ?_⟩
  · intro σ' hσ'
    obtain ⟨σ, rfl⟩ := h₀.containsSym_image hσ'
    have hσ : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ := by
      rcases hσ' with h₁ | h₂
      · exact Or.inl (by rwa [← Val.containsSym_applySubst hinj.sym v₀ σ])
      · exact Or.inr ((AbsMap.containsSym_applySubst_iff hinj.sym A₀ σ).mp h₂)
    obtain ⟨hv₁, hA₁⟩ := hdisj.1 σ hσ
    refine ⟨?_, ?_⟩
    · rwa [Val.containsSym_applySubst hinj.sym v₁ σ]
    · rwa [AbsMap.containsSym_applySubst_iff hinj.sym A₁ σ]
  · intro ℓ' hℓ'
    obtain ⟨ℓ, rfl⟩ := h₀.containsLoan_image hℓ'
    have hℓ : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ := by
      rcases hℓ' with h₁ | h₂
      · exact Or.inl (by rwa [← Val.containsLoan_applySubst hinj.loan v₀ ℓ])
      · exact Or.inr ((AbsMap.containsLoan_applySubst_iff hinj.loan A₀ ℓ).mp h₂)
    obtain ⟨hv₁, hA₁⟩ := hdisj.2 ℓ hℓ
    refine ⟨?_, ?_⟩
    · rwa [Val.containsLoan_applySubst hinj.loan v₁ ℓ]
    · rwa [AbsMap.containsLoan_applySubst_iff hinj.loan A₁ ℓ]

theorem ProjOutput.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A) :
    ProjOutput (Ω.applySubst sub) τ (v.applySubst sub) (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  induction hproj with
  | symbolic hnoBor hfresh =>
    exact ProjOutput.symbolic hnoBor (hfresh.applySubst hinj)
  | pair h₀ _ hdisj ih₀ ih₁ =>
    have hp := ProjOutput.pair ih₀ ih₁ (hdisj.applySubst hinj h₀)
    simpa [Val.applySubst, List.map_append] using hp
  | @shared ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.loanShr ℓ (Val.sym σ τ)] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.loanShr (sub.loan ℓ) (Val.sym (sub.sym σ) τ)] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact ProjOutput.shared hnoBor (hfreshSym.applySubst hinj) (hfreshLoan.applySubst hinj)
  | @«mut» ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.loanMut ℓ τ] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.loanMut (sub.loan ℓ) τ] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact ProjOutput.mut hnoBor (hfreshSym.applySubst hinj) (hfreshLoan.applySubst hinj)

theorem DisjProjOutputList.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τ : Ty} {v₀ : Val} {A₀ : RegionVar → List Val}
    {vs₁ : List Val} {A₁ : RegionVar → List Val}
    (h₀ : ProjOutput Ω τ v₀ A₀)
    (hdisj : DisjProjOutputList v₀ A₀ vs₁ A₁) :
    DisjProjOutputList
      (v₀.applySubst sub) (fun ρ => (A₀ ρ).map (Val.applySubst sub))
      (vs₁.map (Val.applySubst sub)) (fun ρ => (A₁ ρ).map (Val.applySubst sub)) := by
  refine ⟨?_, ?_⟩
  · intro σ' hσ'
    obtain ⟨σ, rfl⟩ := h₀.containsSym_image hσ'
    have hσ : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ := by
      rcases hσ' with h₁ | h₂
      · exact Or.inl (by rwa [← Val.containsSym_applySubst hinj.sym v₀ σ])
      · exact Or.inr ((AbsMap.containsSym_applySubst_iff hinj.sym A₀ σ).mp h₂)
    obtain ⟨hvs₁, hA₁⟩ := hdisj.1 σ hσ
    refine ⟨?_, ?_⟩
    · simp only [List.any_map]
      have hfn : (fun v : Val => (v.applySubst sub).containsSym (sub.sym σ)) =
          (fun v : Val => v.containsSym σ) := by
        ext v
        exact Val.containsSym_applySubst hinj.sym v σ
      simpa [Function.comp_def, hfn] using hvs₁
    · rwa [AbsMap.containsSym_applySubst_iff hinj.sym A₁ σ]
  · intro ℓ' hℓ'
    obtain ⟨ℓ, rfl⟩ := h₀.containsLoan_image hℓ'
    have hℓ : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ := by
      rcases hℓ' with h₁ | h₂
      · exact Or.inl (by rwa [← Val.containsLoan_applySubst hinj.loan v₀ ℓ])
      · exact Or.inr ((AbsMap.containsLoan_applySubst_iff hinj.loan A₀ ℓ).mp h₂)
    obtain ⟨hvs₁, hA₁⟩ := hdisj.2 ℓ hℓ
    refine ⟨?_, ?_⟩
    · simp only [List.any_map]
      have hfn : (fun v : Val => (v.applySubst sub).containsLoan (sub.loan ℓ)) =
          (fun v : Val => v.containsLoan ℓ) := by
        ext v
        exact Val.containsLoan_applySubst hinj.loan v ℓ
      simpa [Function.comp_def, hfn] using hvs₁
    · rwa [AbsMap.containsLoan_applySubst_iff hinj.loan A₁ ℓ]

theorem ProjOutputList.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τs : List Ty} {vs : List Val} {A : RegionVar → List Val}
    (hproj : ProjOutputList Ω τs vs A) :
    ProjOutputList (Ω.applySubst sub) τs (vs.map (Val.applySubst sub))
      (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  induction hproj with
  | nil =>
    exact ProjOutputList.nil
  | cons hhead _ hdisj ih_tail =>
    have hc := ProjOutputList.cons (hhead.applySubst hinj) ih_tail (hdisj.applySubst hinj hhead)
    simpa [List.map_append] using hc

theorem InitExtern.containsLoan_image {sub : IdSubst}
    {Ω : State} {τ : Ty} {A : RegionVar → List Val}
    (hinit : InitExtern Ω τ A) {ℓ' : Loan}
    (h : AbsMap.containsLoan (fun ρ => (A ρ).map (Val.applySubst sub)) ℓ') :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction hinit with
  | symbolic _ =>
    rcases h with ⟨ρ, w, hw, _⟩
    simp at hw
  | pair _ _ _ ih₀ ih₁ =>
    rcases h with ⟨ρ, w, hw, hwloan⟩
    simp only [List.map_append, List.mem_append] at hw
    rcases hw with hw₀ | hw₁
    · exact ih₀ ⟨ρ, w, hw₀, hwloan⟩
    · exact ih₁ ⟨ρ, w, hw₁, hwloan⟩
  | @shared ρ τ ℓ _ _ =>
    rcases h with ⟨ρ', w, hw, hwloan⟩
    by_cases hρ : ρ' == ρ
    · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
      subst hw
      simp only [Val.applySubst, Val.containsLoan, beq_iff_eq] at hwloan
      exact ⟨ℓ, hwloan.symm⟩
    · simp [hρ] at hw
  | @«mut» ρ τ ℓ _ _ =>
    rcases h with ⟨ρ', w, hw, hwloan⟩
    by_cases hρ : ρ' == ρ
    · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
      subst hw
      simp only [Val.applySubst, Val.containsLoan, Bool.or_false, beq_iff_eq] at hwloan
      exact ⟨ℓ, hwloan.symm⟩
    · simp [hρ] at hw

theorem DisjAbsLoan.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τ : Ty} {A₀ A₁ : RegionVar → List Val}
    (h₀ : InitExtern Ω τ A₀)
    (hdisj : DisjAbsLoan A₀ A₁) :
    DisjAbsLoan
      (fun ρ => (A₀ ρ).map (Val.applySubst sub))
      (fun ρ => (A₁ ρ).map (Val.applySubst sub)) := by
  intro ℓ' hℓ'
  obtain ⟨ℓ, rfl⟩ := h₀.containsLoan_image hℓ'
  have hℓ : AbsMap.containsLoan A₀ ℓ :=
    (AbsMap.containsLoan_applySubst_iff hinj.loan A₀ ℓ).mp hℓ'
  rw [AbsMap.containsLoan_applySubst_iff hinj.loan A₁ ℓ]
  exact hdisj ℓ hℓ

theorem InitExtern.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τ : Ty} {A : RegionVar → List Val}
    (hinit : InitExtern Ω τ A) :
    InitExtern (Ω.applySubst sub) τ (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  induction hinit with
  | symbolic hnoBor =>
    exact InitExtern.symbolic hnoBor
  | pair h₀ _ hdisj ih₀ ih₁ =>
    have hp := InitExtern.pair ih₀ ih₁ (hdisj.applySubst hinj h₀)
    simpa [List.map_append] using hp
  | @shared ρ τ ℓ hnoBor hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.borrowShr ℓ] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.borrowShr (sub.loan ℓ)] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact InitExtern.shared hnoBor (hfreshLoan.applySubst hinj)
  | @«mut» ρ τ ℓ hnoBor hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.borrowMut ℓ (Val.ignored τ)] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.borrowMut (sub.loan ℓ) (Val.ignored τ)] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact InitExtern.mut hnoBor (hfreshLoan.applySubst hinj)

theorem InitExternList.containsLoan_image {sub : IdSubst}
    {Ω : State} {τs : List Ty} {A : RegionVar → List Val}
    (hinit : InitExternList Ω τs A) {ℓ' : Loan}
    (h : AbsMap.containsLoan (fun ρ => (A ρ).map (Val.applySubst sub)) ℓ') :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction hinit with
  | nil =>
    rcases h with ⟨ρ, w, hw, _⟩
    simp at hw
  | cons hhead _ _ ih =>
    rcases h with ⟨ρ, w, hw, hwloan⟩
    simp only [List.map_append, List.mem_append] at hw
    rcases hw with hw₀ | hw₁
    · exact hhead.containsLoan_image ⟨ρ, w, hw₀, hwloan⟩
    · exact ih ⟨ρ, w, hw₁, hwloan⟩

theorem InitExternList.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τs : List Ty} {A : RegionVar → List Val}
    (hinit : InitExternList Ω τs A) :
    InitExternList (Ω.applySubst sub) τs (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  induction hinit with
  | nil =>
    exact InitExternList.nil
  | cons hhead _ hdisj ih_tail =>
    have hc := InitExternList.cons (hhead.applySubst hinj) ih_tail (hdisj.applySubst hinj hhead)
    simpa [List.map_append] using hc

private theorem flatMap_flattenProjInput_applySubst (sub : IdSubst) (vs : List Val) :
    (vs.map (Val.applySubst sub)).flatMap Val.flattenProjInput =
      (vs.flatMap Val.flattenProjInput).map (Val.applySubst sub) := by
  induction vs with
  | nil => rfl
  | cons v tl ih =>
    simp [List.flatMap_cons, Val.flattenProjInput_applySubst, List.map_append, ih]

private theorem zip_map_abs_applySubst (sub : IdSubst) (absIds : List AbsId) (regions : List RegionVar)
    (f : RegionVar → List Val) :
    (((absIds.map sub.absId).zip regions).map (fun (a, ρ) =>
      { absId := a, regions := [ρ], vals := (f ρ).map (Val.applySubst sub) : RegionAbs })) =
    ((absIds.zip regions).map (fun (a, ρ) =>
      { absId := a, regions := [ρ], vals := f ρ : RegionAbs })).map (RegionAbs.applySubst sub) := by
  induction absIds generalizing regions with
  | nil => rfl
  | cons a as ih =>
    cases regions with
    | nil => rfl
    | cons ρ ρs =>
      simp [RegionAbs.applySubst, ih ρs]

private theorem containsBorrowShrRes_image_loan (sub : IdSubst) (v : Val) {ℓ' : Loan}
    (hbor' : (v.applySubst sub).containsBorrowShrRes ℓ' = Bool.true) :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction v with
  | borrowShr ℓ₀ | borrowRes ℓ₀ =>
    simp only [Val.applySubst, Val.containsBorrowShrRes, beq_iff_eq] at hbor'
    exact ⟨ℓ₀, hbor'.symm⟩
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.applySubst, Val.containsBorrowShrRes] at hbor'
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    exact ih hbor'
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.applySubst, Val.containsBorrowShrRes, Bool.or_eq_true] at hbor'
    rcases hbor' with h₀ | h₁
    · exact ih₀ h₀
    · exact ih₁ h₁

theorem InstSig.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    InstSig (Ω.applySubst sub) regions paramTys (argVals.map (Val.applySubst sub))
      retTy (As.map (RegionAbs.applySubst sub)) (v_out.applySubst sub) := by
  cases hinst with
  | @mk A_in A_out absIds v_out hlen hnodupAbs hfreshAbs htyped hin hout hshrValid =>
    have hlen' : (absIds.map sub.absId).length = regions.length := by simp [hlen]
    have hnodup' : (absIds.map sub.absId).Nodup := nodup_map_of_injective hinj.absId hnodupAbs
    have hfreshAbs' : ∀ a ∈ absIds.map sub.absId, (Ω.applySubst sub).FreshAbsId a := by
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact (hfreshAbs a₀ ha₀).applySubst hinj
    have htyped' : List.Forall₂ (WellTypedArg (Ω.applySubst sub) regions)
        (argVals.map (Val.applySubst sub)) paramTys := by
      clear hin hshrValid
      induction htyped with
      | nil => exact List.Forall₂.nil
      | cons hhead _ ih => exact List.Forall₂.cons (hhead.applySubst hinj) ih
    have hin' : ∀ ρ ∈ regions, ProjInputs ρ (argVals.map (Val.applySubst sub)) paramTys
        ((A_in ρ).map (Val.applySubst sub)) :=
      fun ρ hρ => (hin ρ hρ).applySubst sub
    have hout' := hout.applySubst hinj
    have hshrValid' : ∀ v' ∈ argVals.map (Val.applySubst sub), ∀ ℓ',
        v'.containsBorrowShrRes ℓ' = Bool.true →
        ∃ h' v_shr', (Ω.applySubst sub).lookup h' = some (.loanShr ℓ' v_shr') := by
      intro v' hv' ℓ' hbor'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
      obtain ⟨ℓ, rfl⟩ := containsBorrowShrRes_image_loan sub v hbor'
      have hbor : v.containsBorrowShrRes ℓ = Bool.true := by
        rwa [← Val.containsBorrowShrRes_applySubst hinj.loan v ℓ]
      obtain ⟨h, v_shr, hlook⟩ := hshrValid v hv ℓ hbor
      exact ⟨h.applySubst sub, v_shr.applySubst sub, State.lookup_applySubst_of_eq hinj hlook⟩
    have hmk := InstSig.mk hlen' hnodup' hfreshAbs' htyped' hin' hout' hshrValid'
    have hvals : ∀ ρ, ((A_in ρ).map (Val.applySubst sub)).flatMap Val.flattenProjInput ++
        (A_out ρ).map (Val.applySubst sub) =
        ((A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ).map (Val.applySubst sub) := by
      intro ρ
      rw [flatMap_flattenProjInput_applySubst, List.map_append]
    have hmap_eq : (((absIds.map sub.absId).zip regions).map (fun (a, ρ) =>
        { absId := a
          regions := [ρ]
          vals := ((A_in ρ).map (Val.applySubst sub)).flatMap Val.flattenProjInput ++
            (A_out ρ).map (Val.applySubst sub) : RegionAbs })) =
      ((absIds.zip regions).map (fun (a, ρ) =>
        { absId := a
          regions := [ρ]
          vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ : RegionAbs })).map
        (RegionAbs.applySubst sub) := by
      simp only [hvals]
      exact zip_map_abs_applySubst sub absIds regions
        (fun ρ => (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ)
    rwa [hmap_eq] at hmk

/-- **Lemma D.2 (Symbolic Statement Evaluation `SymEvalStmt`)**:
    Preservation of `Ω ⊢_{llbc#} s ⇝ S` under any injective `IdSubst` (renaming program
    variables in `s` via `sub.var`). -/
theorem SymEvalStmt.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {prog : Prog} {Ω : State} {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S) :
    SymEvalStmt prog (Ω.applySubst sub) (s.renameVars sub.var)
      (S.map (fun (r, Ω') => (r, Ω'.applySubst sub))) := by
  refine @SymEvalStmt.rec prog
    (fun Ω s S _ =>
      SymEvalStmt prog (Ω.applySubst sub) (s.renameVars sub.var)
        (S.map (fun (r, Ω') => (r, Ω'.applySubst sub))))
    (fun S₀ s₁ S _ =>
      SymEvalCont prog (S₀.map (fun (r, Ω') => (r, Ω'.applySubst sub)))
        (s₁.renameVars sub.var)
        (S.map (fun (r, Ω') => (r, Ω'.applySubst sub))))
    (fun S_body s S _ =>
      SymEvalLoopCont prog (S_body.map (fun (r, Ω') => (r, Ω'.applySubst sub)))
        (s.renameVars sub.var)
        (S.map (fun (r, Ω') => (r, Ω'.applySubst sub))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    Ω s S heval
  · -- reorg
    intro Ω₀ Ω₁ s S hreorg _ ih
    exact SymEvalStmt.reorg (hreorg.applySubst hinj) ih
  · -- skip
    intro Ω
    exact SymEvalStmt.skip (Ω.applySubst sub)
  · -- seq
    intro Ω s₀ s₁ S₀ S _ _ ih₀ ih_cont
    exact SymEvalStmt.seq ih₀ ih_cont
  · -- ifTrue
    intro Ω Ω' op s₀ s₁ S hcond _ ih
    exact SymEvalStmt.ifTrue (hcond.applySubst hinj) ih
  · -- ifFalse
    intro Ω Ω' op s₀ s₁ S hcond _ ih
    exact SymEvalStmt.ifFalse (hcond.applySubst hinj) ih
  · -- ifSymbolic
    intro Ω Ω' op v σ s₀ s₁ S₀ S₁ hcond hsym _ _ ih₀ ih₁
    have hsym' : (v.applySubst sub).stripLoans = .sym (sub.sym σ) .bool := by
      rw [Val.stripLoans_applySubst, hsym]; rfl
    have heq₀ : (Ω'.substSym σ .true).applySubst sub = (Ω'.applySubst sub).substSym (sub.sym σ) .true := by
      simpa [Val.applySubst] using (State.substSym_applySubst hinj Ω' σ .true).symm
    have heq₁ : (Ω'.substSym σ .false).applySubst sub = (Ω'.applySubst sub).substSym (sub.sym σ) .false := by
      simpa [Val.applySubst] using (State.substSym_applySubst hinj Ω' σ .false).symm
    rw [heq₀] at ih₀
    rw [heq₁] at ih₁
    rw [List.map_append]
    exact SymEvalStmt.ifSymbolic (hcond.applySubst hinj) hsym' ih₀ ih₁
  · -- matchSum
    intro Ω p s₀ s₁ s v S hread hbranch _ ih
    exact SymEvalStmt.matchSum (hread.applySubst hinj) (hbranch.applySubst sub) ih
  · -- matchSymbolic
    intro Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁
    have hsym' : (v.applySubst sub).stripLoans = .sym (sub.sym σ) (.sum τ₀ τ₁) := by
      rw [Val.stripLoans_applySubst, hsym]; rfl
    have heq₀ : (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)).applySubst sub =
        (Ω.applySubst sub).substSym (sub.sym σ) (.left (.sym (sub.sym σ₀) τ₀) τ₁) := by
      simpa [Val.applySubst] using (State.substSym_applySubst hinj Ω σ (.left (.sym σ₀ τ₀) τ₁)).symm
    have heq₁ : (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)).applySubst sub =
        (Ω.applySubst sub).substSym (sub.sym σ) (.right (.sym (sub.sym σ₁) τ₁) τ₀) := by
      simpa [Val.applySubst] using (State.substSym_applySubst hinj Ω σ (.right (.sym σ₁ τ₁) τ₀)).symm
    rw [heq₀] at ih₀
    rw [heq₁] at ih₁
    rw [List.map_append]
    exact SymEvalStmt.matchSymbolic (hread.applySubst hinj) hsym'
      (hfresh₀.applySubst hinj) (hfresh₁.applySubst hinj) ih₀ ih₁
  · -- output
    intro Ω p v v' hread hcopy
    exact SymEvalStmt.output (hread.applySubst hinj) (hcopy.applySubst hinj)
  · -- assign
    intro Ω Ω' Ω'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v
    have hfresh' : (Ω''.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω''.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    simp only [List.map, State.applySubst_set hinj]
    exact SymEvalStmt.assign (hrv.applySubst hinj) (hres.applySubst hinj)
      (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hoverwrite)
      (State.update_applySubst hinj hupd) hfresh'
      (by simpa [Place.ty_renameVars] using hsize_p)
      (by simpa [Place.ty_renameVars] using hsize_v)
  · -- ret
    intro Ω
    exact SymEvalStmt.ret (Ω.applySubst sub)
  · -- panic
    intro Ω
    exact SymEvalStmt.panic (Ω.applySubst sub)
  · -- brk
    intro Ω i
    exact SymEvalStmt.brk (Ω.applySubst sub) i
  · -- cont
    intro Ω i
    exact SymEvalStmt.cont (Ω.applySubst sub) i
  · -- loop
    intro Ω s S_body S _ _ ih_body ih_cont
    exact SymEvalStmt.loop ih_body ih_cont
  · -- callSymbolic
    intro Ω₀ Ω_n Ω_abs Ω' dest fnName args fd argVals As v_out v_p h u
      hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
    have hfresh' : (Ω'.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω'.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have habs' : Ω_abs.applySubst sub = (Ω_n.applySubst sub).pushAbsList (As.map (RegionAbs.applySubst sub)) := by
      rw [habs, State.applySubst_pushAbsList]
    simp only [List.map, State.applySubst_set hinj]
    exact SymEvalStmt.callSymbolic hfd (hargs.applySubst hinj) (hinst.applySubst hinj)
      habs' (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hoverwrite) (State.update_applySubst hinj hupd) hfresh'
      (by simpa [Place.ty_renameVars] using hsize_p)
      (by simpa [Place.ty_renameVars] using hsize_v)
  · -- join
    intro Ω s S₀ S _ hjoin hback ih
    refine SymEvalStmt.join ih ?_ ?_
    · intro r Ω₀' hmem₀
      obtain ⟨⟨r', Ω₀⟩, hmem₀_orig, hEq⟩ := List.mem_map.mp hmem₀
      cases hEq
      obtain ⟨Ω₁, hmem₁, hrel⟩ := hjoin r Ω₀ hmem₀_orig
      exact ⟨Ω₁.applySubst sub, List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω'.applySubst sub)) hmem₁,
        hrel.applySubst hinj⟩
    · intro r Ω₁' hmem₁
      obtain ⟨⟨r', Ω₁⟩, hmem₁_orig, hEq⟩ := List.mem_map.mp hmem₁
      cases hEq
      obtain ⟨Ω₀, hmem₀, hrel⟩ := hback r Ω₁ hmem₁_orig
      exact ⟨Ω₀.applySubst sub, List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω'.applySubst sub)) hmem₀,
        hrel.applySubst hinj⟩
  · -- loopFixpoint
    intro Ω₀ Ω_inv s S_body S_exit S hinit _ hinv hexit _ ih_body ih_cont
    refine SymEvalStmt.loopFixpoint (hinit.applySubst hinj) ih_body ?_ ?_ ih_cont
    · intro r Ω' hmem
      obtain ⟨⟨r', Ω_b⟩, hmem_b, hEq⟩ := List.mem_map.mp hmem
      cases hEq
      rcases hinv r Ω_b hmem_b with ⟨rfl, hrel⟩ | hex
      · exact Or.inl ⟨rfl, hrel.applySubst hinj⟩
      · exact Or.inr (List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω'.applySubst sub)) hex)
    · intro r Ω' hmem
      obtain ⟨⟨r', Ω_e⟩, hmem_e, hEq⟩ := List.mem_map.mp hmem
      cases hEq
      exact List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω'.applySubst sub)) (hexit r Ω_e hmem_e)
  · -- SymEvalCont.nil
    intro s₁
    exact SymEvalCont.nil (s₁.renameVars sub.var)
  · -- SymEvalCont.consUnit
    intro Ω rest S₁ S_rest s₁ _ _ ih₁ ih_rest
    rw [List.map_append]
    exact SymEvalCont.consUnit ih₁ ih_rest
  · -- SymEvalCont.consNonUnit
    intro r Ω rest S_rest s₁ hr _ ih_rest
    exact SymEvalCont.consNonUnit hr ih_rest
  · -- SymEvalLoopCont.nil
    intro s
    exact SymEvalLoopCont.nil (s.renameVars sub.var)
  · -- SymEvalLoopCont.consBreakInner
    intro Ω rest S_rest s _ ih_rest
    exact SymEvalLoopCont.consBreakInner ih_rest
  · -- SymEvalLoopCont.consBreakOuter
    intro i Ω rest S_rest s _ ih_rest
    exact SymEvalLoopCont.consBreakOuter ih_rest
  · -- SymEvalLoopCont.consContinueInner
    intro Ω rest S_loop S_rest s _ _ ih_loop ih_rest
    rw [List.map_append]
    exact SymEvalLoopCont.consContinueInner ih_loop ih_rest
  · -- SymEvalLoopCont.consContinueOuter
    intro i Ω rest S_rest s _ ih_rest
    exact SymEvalLoopCont.consContinueOuter ih_rest
  · -- SymEvalLoopCont.consPanic
    intro Ω rest S_rest s _ ih_rest
    exact SymEvalLoopCont.consPanic ih_rest
  · -- SymEvalLoopCont.consReturn
    intro Ω rest S_rest s _ ih_rest
    exact SymEvalLoopCont.consReturn ih_rest

theorem SymEvalStmt.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {prog : Prog} {Ω : State} {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S) :
    SymEvalStmt prog (Ω.applySubst sub) s
      (S.map (fun (r, Ω') => (r, Ω'.applySubst sub))) := by
  have h' := heval.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Stmt.renameVars_id] at h'

theorem State.bindVars_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (binds : List (Var × Val)) :
    (Ω.bindVars binds).applySubst sub =
      (Ω.applySubst sub).bindVars (binds.map (fun (x, v) => (sub.var x, v.applySubst sub))) := by
  induction binds generalizing Ω with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨x, v⟩
    simp only [State.bindVars, List.map_cons, ih, State.applySubst_set hinj, IdSubst.applyIdent_var]

theorem State.bindBotVars_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (vars : List (Var × Ty)) :
    (Ω.bindBotVars vars).applySubst sub =
      (Ω.applySubst sub).bindBotVars (vars.map (fun (x, τ) => (sub.var x, τ))) := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨x, τ⟩
    simp only [State.bindBotVars, List.map_cons, ih, State.applySubst_set hinj,
      Val.applySubst, IdSubst.applyIdent_var]

private theorem zip_map_fst_map (ren : Var → Var) (sv : Val → Val)
    (params : List (Var × Ty)) (vals : List Val) :
    (((params.map (fun (x, τ) => (ren x, τ))).map Prod.fst).zip (vals.map sv)) =
      ((params.map Prod.fst).zip vals).map (fun (x, v) => (ren x, sv v)) := by
  induction params generalizing vals with
  | nil => rfl
  | cons p ps ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      rcases p with ⟨x, τ⟩
      simp only [List.map_cons, List.zip_cons_cons, ih vs]

theorem FunDecl.initSymState_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (fd : FunDecl) (paramVals : List Val) (A_in : List RegionAbs) :
    (fd.initSymState paramVals A_in).applySubst sub =
      (fd.renameVars sub.var).initSymState
        (paramVals.map (Val.applySubst sub))
        (A_in.map (RegionAbs.applySubst sub)) := by
  simp only [FunDecl.initSymState, FunDecl.renameVars,
    State.applySubst_pushAbsList, State.applySubst_set hinj,
    State.bindBotVars_applySubst hinj, State.bindVars_applySubst hinj,
    State.applySubst_empty hinj, Val.applySubst, IdSubst.applyIdent_var, zip_map_fst_map]

theorem FunDecl.finalSymState_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (fd : FunDecl) (v_out : Val) (A_sig : List RegionAbs) :
    (fd.finalSymState v_out A_sig).applySubst sub =
      (fd.renameVars sub.var).finalSymState
        (v_out.applySubst sub)
        (A_sig.map (RegionAbs.applySubst sub)) := by
  simp only [FunDecl.finalSymState, FunDecl.renameVars,
    State.applySubst_pushAbsList, State.applySubst_set hinj,
    State.bindBotVars_applySubst hinj, State.applySubst_empty hinj, IdSubst.applyIdent_var]

theorem InitSym.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    InitSym (fd.renameVars sub.var)
      (absIds.map sub.absId)
      (fun ρ => (A_ext ρ).map (Val.applySubst sub))
      (paramVals.map (Val.applySubst sub))
      (Ω₀.applySubst sub) := by
  cases hinit with
  | mk hlenAbs hnodupAbs hext hparams hdisjExtParams hA_in hnodupVars hnodupRegions =>
    rename_i A_out_params A_in
    have hparams_snd : (fd.renameVars sub.var).params.map Prod.snd = fd.params.map Prod.snd := by
      simp [FunDecl.renameVars, List.map_map]
    have hregions : (fd.renameVars sub.var).regions = fd.regions := rfl
    have hlenAbs' : (absIds.map sub.absId).length = (fd.renameVars sub.var).regions.length := by
      simp [hlenAbs, hregions]
    have hnodupAbs' : (absIds.map sub.absId).Nodup := nodup_map_of_injective hinj.absId hnodupAbs
    have hext' : InitExternList State.empty ((fd.renameVars sub.var).params.map Prod.snd)
        (fun ρ => (A_ext ρ).map (Val.applySubst sub)) := by
      rw [hparams_snd, ← State.applySubst_empty hinj]
      exact hext.applySubst hinj
    have hparams' : ProjOutputList State.empty ((fd.renameVars sub.var).params.map Prod.snd)
        (paramVals.map (Val.applySubst sub))
        (fun ρ => (A_out_params ρ).map (Val.applySubst sub)) := by
      rw [hparams_snd, ← State.applySubst_empty hinj]
      exact hparams.applySubst hinj
    have hdisj' : ∀ ℓ', AbsMap.containsLoan (fun ρ => (A_ext ρ).map (Val.applySubst sub)) ℓ' →
        ((paramVals.map (Val.applySubst sub)).any (fun v => v.containsLoan ℓ')) = Bool.false ∧
        ¬ AbsMap.containsLoan (fun ρ => (A_out_params ρ).map (Val.applySubst sub)) ℓ' := by
      intro ℓ' hℓ'
      obtain ⟨ℓ, rfl⟩ := hext.containsLoan_image hℓ'
      have hℓ : AbsMap.containsLoan A_ext ℓ :=
        (AbsMap.containsLoan_applySubst_iff hinj.loan A_ext ℓ).mp hℓ'
      obtain ⟨hpv, hAout⟩ := hdisjExtParams ℓ hℓ
      refine ⟨?_, ?_⟩
      · simp only [List.any_map]
        have hfn : (fun v : Val => (v.applySubst sub).containsLoan (sub.loan ℓ)) =
            (fun v : Val => v.containsLoan ℓ) := by
          ext v
          exact Val.containsLoan_applySubst hinj.loan v ℓ
        simpa [Function.comp_def, hfn] using hpv
      · rwa [AbsMap.containsLoan_applySubst_iff hinj.loan A_out_params ℓ]
    have hA_in' : A_in.map (RegionAbs.applySubst sub) =
        ((absIds.map sub.absId).zip (fd.renameVars sub.var).regions).map (fun (a, ρ) =>
          { absId := a
            regions := [ρ]
            vals := (A_ext ρ).map (Val.applySubst sub) ++ (A_out_params ρ).map (Val.applySubst sub) }) := by
      rw [hA_in, hregions]
      have hzip := (zip_map_abs_applySubst sub absIds fd.regions
        (fun ρ => A_ext ρ ++ A_out_params ρ)).symm
      simpa [List.map_append] using hzip
    have hnodupVars' : ((fd.renameVars sub.var).retVar ::
        ((fd.renameVars sub.var).params.map Prod.fst ++
          (fd.renameVars sub.var).locals.map Prod.fst)).Nodup := by
      have hvars_eq : (fd.renameVars sub.var).retVar ::
          ((fd.renameVars sub.var).params.map Prod.fst ++
            (fd.renameVars sub.var).locals.map Prod.fst) =
          (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).map sub.var := by
        simp [FunDecl.renameVars, List.map_append, List.map_map, Function.comp_def]
      rw [hvars_eq]
      exact nodup_map_of_injective hinj.var hnodupVars
    rw [FunDecl.initSymState_applySubst hinj]
    exact InitSym.mk hlenAbs' hnodupAbs' hext' hparams' hdisj' hA_in' hnodupVars' hnodupRegions

theorem FinalSym.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) :
    FinalSym (fd.renameVars sub.var)
      (absIds.map sub.absId)
      (fun ρ => (A_ext ρ).map (Val.applySubst sub))
      (Ω₀.applySubst sub)
      (Ω'.applySubst sub)
      (Ω₁.applySubst sub) := by
  cases hfinal with
  | mk hret₀ hret' hA_sig =>
    rename_i v_out A_out_ret A_sig
    have hretTy : (fd.renameVars sub.var).retTy = fd.retTy := rfl
    have hregions : (fd.renameVars sub.var).regions = fd.regions := rfl
    have hret₀' : ProjOutput (Ω₀.applySubst sub) (fd.renameVars sub.var).retTy
        (v_out.applySubst sub) (fun ρ => (A_out_ret ρ).map (Val.applySubst sub)) := by
      rw [hretTy]; exact hret₀.applySubst hinj
    have hret'' : ProjOutput (Ω'.applySubst sub) (fd.renameVars sub.var).retTy
        (v_out.applySubst sub) (fun ρ => (A_out_ret ρ).map (Val.applySubst sub)) := by
      rw [hretTy]; exact hret'.applySubst hinj
    have hA_sig' : A_sig.map (RegionAbs.applySubst sub) =
        ((absIds.map sub.absId).zip (fd.renameVars sub.var).regions).map (fun (a, ρ) =>
          { absId := a
            regions := [ρ]
            vals := (A_out_ret ρ).map (Val.applySubst sub) ++ (A_ext ρ).map (Val.applySubst sub) }) := by
      rw [hA_sig, hregions]
      have hzip := (zip_map_abs_applySubst sub absIds fd.regions
        (fun ρ => A_out_ret ρ ++ A_ext ρ)).symm
      simpa [List.map_append] using hzip
    rw [FunDecl.finalSymState_applySubst hinj]
    exact FinalSym.mk hret₀' hret'' hA_sig'

theorem FunBorrowSpec.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {fd : FunDecl} {Ω₀ Ω' Ω₁ : State}
    (hspec : FunBorrowSpec fd Ω₀ Ω' Ω₁) :
    FunBorrowSpec (fd.renameVars sub.var) (Ω₀.applySubst sub) (Ω'.applySubst sub) (Ω₁.applySubst sub) := by
  rcases hspec with ⟨hinit, hfinal⟩
  exact ⟨hinit.applySubst hinj, hfinal.applySubst hinj⟩

/-- **Lemma D.2 (`BorrowChecks.renameVars`)**:
    If `fd` borrow-checks in `prog` and `ren : Var → Var` is injective, then `fd.renameVars ren`
    also borrow-checks in `prog`. -/
theorem BorrowChecks.renameVars {prog : Prog} {fd : FunDecl} {ren : Var → Var}
    (hren : Function.Injective ren) (hbc : BorrowChecks prog fd) :
    BorrowChecks prog (fd.renameVars ren) := by
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, hinit, heval, hbranches⟩ := hbc
  let sub : IdSubst := IdSubst.ofVar ren
  have hinj : sub.Injective := IdSubst.Injective.ofVar hren
  have hbody : (fd.renameVars ren).body = fd.body.renameVars sub.var := rfl
  refine ⟨absIds.map sub.absId,
    fun ρ => (A_ext ρ).map (Val.applySubst sub),
    paramVals.map (Val.applySubst sub),
    Ω₀.applySubst sub,
    S.map (fun (r, Ω') => (r, Ω'.applySubst sub)),
    hinit.applySubst hinj,
    hbody ▸ heval.applySubst hinj,
    ?_⟩
  intro res' hres'
  obtain ⟨⟨r, Ω'⟩, hmem, rfl⟩ := List.mem_map.mp hres'
  rcases hbranches (r, Ω') hmem with ⟨Ω'', hEq⟩ | ⟨Ω'', Ω₁, hEq, hfinal, hrel⟩
  · injection hEq with hr hΩ
    subst hr; subst hΩ
    exact Or.inl ⟨Ω'.applySubst sub, rfl⟩
  · injection hEq with hr hΩ
    subst hr; subst hΩ
    exact Or.inr ⟨Ω'.applySubst sub, Ω₁.applySubst sub, rfl,
      hfinal.applySubst hinj, hrel.applySubst hinj⟩

/-- **Lemma D.2 (`BorrowChecks.shiftVars`)**:
    Shifting all declared and body variables of `fd` by `k` preserves `BorrowChecks prog`. -/
theorem BorrowChecks.shiftVars {prog : Prog} {fd : FunDecl} (k : Nat)
    (hbc : BorrowChecks prog fd) :
    BorrowChecks prog (fd.shiftVars k) := by
  rw [FunDecl.shiftVars_eq_renameVars]
  exact hbc.renameVars (IdSubst.Injective.ofShiftVar k).var

/-! ### Concrete / Plain Symbolic-Value Instantiation (`State.substSym`) -/

@[simp]
theorem Val.substSym_eq_self_of_isConcrete {v : Val} (hv : v.isConcrete = Bool.true)
    (σ : SymId) (w : Val) :
    Val.substSym σ w v = v :=
  Val.substSym_of_not_containsSym (Val.containsSym_false_of_isConcrete hv σ) w

@[simp]
theorem State.findAbs?_substSym (Ω : State) (σ : SymId) (w : Val) (absId : AbsId) :
    (Ω.substSym σ w).findAbs? absId = (Ω.findAbs? absId).map (RegionAbs.substSym σ w) := by
  simp only [State.findAbs?, State.substSym]
  induction Ω.abs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hId : (B.substSym σ w).absId = B.absId := rfl
    rw [hId]
    cases B.absId == absId
    · exact ih
    · rfl

theorem State.lookup_substSym {Ω : State} {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (σ : SymId) (w : Val) :
    (Ω.substSym σ w).lookup h = some (Val.substSym σ w v) := by
  induction h generalizing v with
  | id i =>
    simp only [State.lookup] at hlook ⊢
    simp [hlook]
  | abs absId idx =>
    simp only [State.lookup, State.findAbs?_substSym] at hlook ⊢
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      simp [RegionAbs.substSym, hlook]
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      simp [ih hpair, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      simp [ih hpair, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      simp [ih hleft, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      simp [ih hright, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      simp [ih hbor, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      simp [ih hloan, Val.substSym]

theorem State.update_substSym {Ω Ω' : State} {h : Hole} {v : Val}
    (hupd : Ω.update h v = some Ω') (σ : SymId) (w : Val) :
    (Ω.substSym σ w).update h (Val.substSym σ w v) = some (Ω'.substSym σ w) := by
  induction h generalizing v Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd ⊢
    subst hupd
    apply State.ext
    · intro i'
      by_cases heq : i' = i
      · subst heq; simp
      · have hbeq : (i' == i) = Bool.false := beq_false_of_ne heq
        simp [hbeq]
    · rfl
  | abs absId idx =>
    simp only [State.update, State.findAbs?_substSym] at hupd ⊢
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind, Option.map_some, RegionAbs.substSym, List.length_map] at hupd ⊢
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp only [hlt, ↓reduceIte, Option.some.injEq]
      apply State.ext
      · intro i; rfl
      · simp only [State.updateAbsVals, State.substSym, List.map_map]
        congr 1
        ext B
        by_cases hB : B.absId = absId
        · simp [RegionAbs.substSym, hB, List.map_set]
        · simp [RegionAbs.substSym, hB]
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd ⊢
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rw [State.lookup_substSym hpair σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rw [State.lookup_substSym hpair σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i v₀ τ₁ hleft
      rw [State.lookup_substSym hleft σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i v₀ τ₀ hright
      rw [State.lookup_substSym hright σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      rw [State.lookup_substSym hbor σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      rw [State.lookup_substSym hloan σ w]
      exact ih hupd

theorem State.update_lookup_self_of_not_insideAbs_eq {Ω : State} {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some w) :
    Ω.update h w = some Ω := by
  induction h generalizing w with
  | id i =>
    simp only [State.lookup] at hlook
    simp only [State.update, Option.some.injEq]
    apply State.ext
    · intro i'
      by_cases heq : i' = i
      · subst heq; simp [hlook]
      · have hbeq : (i' == i) = Bool.false := beq_false_of_ne heq
        simp [hbeq]
    · rfl
  | abs _ _ =>
    simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update]
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hnotAbs hpair
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hnotAbs hpair
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hnotAbs hleft
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hnotAbs hright
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      exact ih hnotAbs hbor
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      exact ih hnotAbs hloan

/-- If `σ` is fresh in `Ω`, replacing the value `w` at hole `h` (outside region abstractions)
    with `.sym σ τ` (where `w.sizeof = τ.sizeof`) and then substituting `w` for `σ` recovers `Ω` identically. -/
theorem State.substSym_update_sym_of_freshSym {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId} {τ : Ty}
    (hnotAbs : h.insideAbs = Bool.false)
    (hfresh : Ω.FreshSym σ) (hlook : Ω.lookup h = some w)
    (hupd : Ω.update h (.sym σ τ) = some Ω') (hsize : w.sizeof = τ.sizeof := by rfl) :
    Ω'.substSym σ w = Ω := by
  have hupd_sym := State.update_substSym hupd σ w
  rw [State.substSym_of_freshSym hfresh w] at hupd_sym
  simp only [Val.substSym, beq_self_eq_true, hsize, Bool.and_self, ↓reduceIte] at hupd_sym
  rw [State.update_lookup_self_of_not_insideAbs_eq hnotAbs hlook] at hupd_sym
  exact Option.some.inj hupd_sym.symm

/-! ## Part 3: `State.union` and `State.Disjoint` Algebra, Commutation, and Framing -/

theorem State.applySubst_comp {sub₂ sub₁ : IdSubst}
    (hinj₂ : sub₂.Injective) (hinj₁ : sub₁.Injective) (Ω : State) :
    Ω.applySubst (sub₂.comp sub₁) = (Ω.applySubst sub₁).applySubst sub₂ := by
  have hinj_comp : (sub₂.comp sub₁).Injective := hinj₂.comp hinj₁
  apply State.ext
  · intro id''
    by_cases hex₂ : ∃ id', sub₂.applyIdent id' = id''
    · obtain ⟨id', rfl⟩ := hex₂
      rw [State.applySubst_apply hinj₂]
      by_cases hex₁ : ∃ i, sub₁.applyIdent i = id'
      · obtain ⟨i, rfl⟩ := hex₁
        have hcomp_id : sub₂.applyIdent (sub₁.applyIdent i) = (sub₂.comp sub₁).applyIdent i :=
          (IdSubst.applyIdent_comp sub₂ sub₁ i).symm
        rw [hcomp_id, State.applySubst_apply hinj_comp, State.applySubst_apply hinj₁,
          Option.map_map]
        cases Ω i <;> simp [Val.applySubst_comp]
      · cases h₁ : (Ω.applySubst sub₁) id' with
        | none =>
          simp only [Option.map_none]
          cases h₂ : (Ω.applySubst (sub₂.comp sub₁)) (sub₂.applyIdent id') with
          | none => rfl
          | some w =>
            obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj_comp h₂
            rw [IdSubst.applyIdent_comp] at hi
            exact False.elim (hex₁ ⟨i, hinj₂.applyIdent hi⟩)
        | some w =>
          obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj₁ h₁
          exact False.elim (hex₁ ⟨i, hi⟩)
    · cases h₁ : ((Ω.applySubst sub₁).applySubst sub₂) id'' with
      | none =>
        cases h₂ : (Ω.applySubst (sub₂.comp sub₁)) id'' with
        | none => rfl
        | some w =>
          obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj_comp h₂
          rw [IdSubst.applyIdent_comp] at hi
          exact False.elim (hex₂ ⟨sub₁.applyIdent i, hi⟩)
      | some w =>
        obtain ⟨id', _, hid', _, _⟩ := State.applySubst_apply_of_some hinj₂ h₁
        exact False.elim (hex₂ ⟨id', hid'⟩)
  · simp [List.map_map, Function.comp_def, RegionAbs.applySubst_comp]

theorem State.Disjoint.symm {Ω₁ Ω₂ : State} (h : Ω₁.Disjoint Ω₂) : Ω₂.Disjoint Ω₁ :=
  ⟨fun id => (h.1 id).symm, fun absId => (h.2 absId).symm⟩

@[simp]
theorem State.union_abs (Ω₁ Ω₂ : State) :
    (Ω₁.union Ω₂).abs = Ω₁.abs ++ Ω₂.abs := rfl

private theorem foldr_set_apply_of_not_mem (xs : List (Ident × Val)) (Ω₁ : State) (i : Ident)
    (hnot : ∀ v, (i, v) ∉ xs) :
    (xs.foldr (fun (id, v) acc => acc.set id v) Ω₁) i = Ω₁ i := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, w⟩
    simp only [List.foldr_cons, State.set_apply]
    have hne : i ≠ k := fun heq => by
      subst heq
      exact hnot w (.head tl)
    rw [beq_false_of_ne hne]
    exact ih (fun v hv => hnot v (.tail (k, w) hv))

private theorem foldr_set_apply_of_mem (xs : List (Ident × Val)) (Ω₁ : State) (i : Ident) (v : Val)
    (hmem : (i, v) ∈ xs)
    (huniq : ∀ w₁ w₂, (i, w₁) ∈ xs → (i, w₂) ∈ xs → w₁ = w₂) :
    (xs.foldr (fun (id, v) acc => acc.set id v) Ω₁) i = some v := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, w⟩
    simp only [List.foldr_cons, State.set_apply]
    by_cases heq : i = k
    · subst heq
      have hvw : v = w := huniq v w hmem (.head tl)
      simp [hvw]
    · rw [beq_false_of_ne heq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd; exact False.elim (heq rfl)
      · exact ih htl (fun w₁ w₂ h₁ h₂ => huniq w₁ w₂ (.tail (k, w) h₁) (.tail (k, w) h₂))

@[simp]
theorem State.union_apply (Ω₁ Ω₂ : State) (i : Ident) :
    (Ω₁.union Ω₂) i = (Ω₂ i).or (Ω₁ i) := by
  change ((Iris.Std.FiniteMap.toList (M := StateF) Ω₂.env).foldr
    (fun (id, v) acc => acc.set id v) Ω₁) i = (Ω₂ i).or (Ω₁ i)
  cases h₂ : Ω₂ i with
  | none =>
    simp only [Option.none_or]
    apply foldr_set_apply_of_not_mem
    intro v hmem
    have hget : Ω₂ i = some v :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₂.env) (k := i) (v := v)).mp hmem
    rw [h₂] at hget
    contradiction
  | some v =>
    simp only [Option.some_or]
    apply foldr_set_apply_of_mem _ _ _ v
    · exact (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₂.env) (k := i) (v := v)).mpr h₂
    · intro w₁ w₂ h₁ h₂
      have hg₁ : Ω₂ i = some w₁ :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₂.env) (k := i) (v := w₁)).mp h₁
      have hg₂ : Ω₂ i = some w₂ :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₂.env) (k := i) (v := w₂)).mp h₂
      rw [hg₁] at hg₂
      exact Option.some.inj hg₂

theorem State.union_apply_of_right_some {Ω₁ Ω₂ : State} {i : Ident} {v : Val}
    (h : Ω₂ i = some v) : (Ω₁.union Ω₂) i = some v := by
  simp [h]

theorem State.union_apply_of_right_none {Ω₁ Ω₂ : State} {i : Ident}
    (h : Ω₂ i = none) : (Ω₁.union Ω₂) i = Ω₁ i := by
  simp [h]

theorem State.union_apply_of_left_some {Ω₁ Ω₂ : State} {i : Ident} {v : Val}
    (hdisj : Ω₁ i = none ∨ Ω₂ i = none) (h : Ω₁ i = some v) :
    (Ω₁.union Ω₂) i = some v := by
  rcases hdisj with h₁ | h₂
  · rw [h] at h₁; contradiction
  · simp [h, h₂]

theorem State.union_apply_of_left_none {Ω₁ Ω₂ : State} {i : Ident}
    (h : Ω₁ i = none) : (Ω₁.union Ω₂) i = Ω₂ i := by
  cases h₂ : Ω₂ i <;> simp [h, h₂]

theorem State.union_env_comm_of_disjoint {Ω₁ Ω₂ : State}
    (hdisj : ∀ id : Ident, Ω₁ id = none ∨ Ω₂ id = none) (i : Ident) :
    (Ω₁.union Ω₂) i = (Ω₂.union Ω₁) i := by
  rcases hdisj i with h₁ | h₂
  · simp [h₁]
  · simp [h₂]

theorem State.union_comm_of_disjoint_of_abs_nil {Ω₁ Ω₂ : State}
    (hdisj : ∀ id : Ident, Ω₁ id = none ∨ Ω₂ id = none)
    (habs : Ω₁.abs = [] ∨ Ω₂.abs = []) :
    Ω₁.union Ω₂ = Ω₂.union Ω₁ := by
  apply State.ext
  · exact State.union_env_comm_of_disjoint hdisj
  · rcases habs with h₁ | h₂
    · simp [h₁]
    · simp [h₂]

theorem State.union_set_right (Ω₁ Ω₂ : State) (id : Ident) (v : Val) :
    Ω₁.union (Ω₂.set id v) = (Ω₁.union Ω₂).set id v := by
  apply State.ext
  · intro i
    simp only [State.union_apply, State.set_apply]
    split <;> rfl
  · rfl

theorem State.union_set_left {Ω₁ Ω₂ : State} {id : Ident} (hnone : Ω₂ id = none) (v : Val) :
    (Ω₁.set id v).union Ω₂ = (Ω₁.union Ω₂).set id v := by
  apply State.ext
  · intro i
    simp only [State.union_apply, State.set_apply]
    by_cases h : i == id
    · have heq := eq_of_beq h; subst heq
      simp [hnone]
    · simp [h]
  · rfl

theorem State.union_erase_ (Ω₁ Ω₂ : State) (id : Ident) :
    (Ω₁.erase id).union (Ω₂.erase id) = (Ω₁.union Ω₂).erase id := by
  apply State.ext
  · intro i
    simp only [State.union_apply, State.erase_apply]
    split <;> rfl
  · rfl

theorem State.union_erase_right {Ω₁ Ω₂ : State} {id : Ident} (hnone : Ω₁ id = none) :
    Ω₁.union (Ω₂.erase id) = (Ω₁.union Ω₂).erase id := by
  apply State.ext
  · intro i
    simp only [State.union_apply, State.erase_apply]
    by_cases h : i == id
    · have heq := eq_of_beq h; subst heq
      simp [hnone]
    · simp [h]
  · rfl

theorem State.union_erase_left {Ω₁ Ω₂ : State} {id : Ident} (hnone : Ω₂ id = none) :
    (Ω₁.erase id).union Ω₂ = (Ω₁.union Ω₂).erase id := by
  apply State.ext
  · intro i
    simp only [State.union_apply, State.erase_apply]
    by_cases h : i == id
    · have heq := eq_of_beq h; subst heq
      simp [hnone]
    · simp [h]
  · rfl

theorem State.union_pushAbs_right (Ω₁ Ω₂ : State) (A : RegionAbs) :
    Ω₁.union (Ω₂.pushAbs A) = (Ω₁.union Ω₂).pushAbs A := by
  apply State.ext
  · intro i; simp
  · simp [State.pushAbs, List.append_assoc]

theorem State.union_pushAbsList_right (Ω₁ Ω₂ : State) (As : List RegionAbs) :
    Ω₁.union (Ω₂.pushAbsList As) = (Ω₁.union Ω₂).pushAbsList As := by
  apply State.ext
  · intro i; simp
  · simp [State.pushAbsList, List.append_assoc]

theorem State.union_pushAbs_left_of_abs_nil {Ω₁ Ω₂ : State} (habs : Ω₂.abs = []) (A : RegionAbs) :
    (Ω₁.pushAbs A).union Ω₂ = (Ω₁.union Ω₂).pushAbs A := by
  apply State.ext
  · intro i; simp
  · simp [State.pushAbs, habs]

theorem State.union_pushAbsList_left_of_abs_nil {Ω₁ Ω₂ : State} (habs : Ω₂.abs = []) (As : List RegionAbs) :
    (Ω₁.pushAbsList As).union Ω₂ = (Ω₁.union Ω₂).pushAbsList As := by
  apply State.ext
  · intro i; simp
  · simp [State.pushAbsList, habs]

@[simp]
theorem State.findAbs?_union (Ω₁ Ω₂ : State) (absId : AbsId) :
    (Ω₁.union Ω₂).findAbs? absId = (Ω₁.findAbs? absId).or (Ω₂.findAbs? absId) := by
  simp [State.findAbs?, List.find?_append]

theorem State.not_freshAbsId_of_findAbs?_some {Ω : State} {absId : AbsId} {A : RegionAbs}
    (hfind : Ω.findAbs? absId = some A) :
    ¬ Ω.FreshAbsId absId := by
  simp only [State.findAbs?] at hfind
  have hmem := List.mem_of_find?_eq_some hfind
  have hbeq := List.find?_some hfind
  exact fun hfresh => hfresh ⟨A, hmem, eq_of_beq hbeq⟩

theorem State.findAbs?_eq_none_of_freshAbsId {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    Ω.findAbs? absId = none := by
  cases h : Ω.findAbs? absId with
  | none => rfl
  | some A => exact False.elim (State.not_freshAbsId_of_findAbs?_some h hfresh)

theorem State.findAbs?_union_right {Ω₁ Ω₂ : State} {absId : AbsId}
    (hfresh₁ : Ω₁.FreshAbsId absId) :
    (Ω₁.union Ω₂).findAbs? absId = Ω₂.findAbs? absId := by
  simp [State.findAbs?_eq_none_of_freshAbsId hfresh₁]

theorem State.findAbs?_union_left {Ω₁ Ω₂ : State} {absId : AbsId} {A : RegionAbs}
    (hfind₁ : Ω₁.findAbs? absId = some A) :
    (Ω₁.union Ω₂).findAbs? absId = some A := by
  simp [hfind₁]

private theorem list_map_eq_self {α : Type} {f : α → α} {xs : List α}
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp [h hd (.head tl), ih (fun x hx => h x (.tail hd hx))]

theorem State.updateAbsVals_of_freshAbsId {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (vals' : List Val) :
    Ω.updateAbsVals absId vals' = Ω := by
  apply State.ext
  · intro _; rfl
  · simp only [State.updateAbsVals]
    apply list_map_eq_self
    intro A hA
    have hne : A.absId ≠ absId := fun heq => hfresh ⟨A, hA, heq⟩
    simp [beq_false_of_ne hne]

theorem State.removeAbs_of_freshAbsId {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    Ω.removeAbs absId = Ω := by
  apply State.ext
  · intro _; rfl
  · simp only [State.removeAbs, List.filter_eq_self]
    intro A hA
    have hne : A.absId ≠ absId := fun heq => hfresh ⟨A, hA, heq⟩
    simp [hne]

theorem State.union_updateAbsVals (Ω₁ Ω₂ : State) (absId : AbsId) (vals' : List Val) :
    (Ω₁.union Ω₂).updateAbsVals absId vals' =
      (Ω₁.updateAbsVals absId vals').union (Ω₂.updateAbsVals absId vals') := by
  apply State.ext
  · intro i; simp
  · simp [State.updateAbsVals, List.map_append]

theorem State.union_updateAbsVals_right {Ω₁ Ω₂ : State} {absId : AbsId}
    (hfresh₁ : Ω₁.FreshAbsId absId) (vals' : List Val) :
    (Ω₁.union Ω₂).updateAbsVals absId vals' =
      Ω₁.union (Ω₂.updateAbsVals absId vals') := by
  rw [State.union_updateAbsVals, State.updateAbsVals_of_freshAbsId hfresh₁]

theorem State.union_updateAbsVals_left {Ω₁ Ω₂ : State} {absId : AbsId}
    (hfresh₂ : Ω₂.FreshAbsId absId) (vals' : List Val) :
    (Ω₁.union Ω₂).updateAbsVals absId vals' =
      (Ω₁.updateAbsVals absId vals').union Ω₂ := by
  rw [State.union_updateAbsVals, State.updateAbsVals_of_freshAbsId hfresh₂]

theorem State.union_removeAbs (Ω₁ Ω₂ : State) (absId : AbsId) :
    (Ω₁.union Ω₂).removeAbs absId =
      (Ω₁.removeAbs absId).union (Ω₂.removeAbs absId) := by
  apply State.ext
  · intro i; simp
  · simp [State.removeAbs, List.filter_append]

theorem State.union_removeAbs_right {Ω₁ Ω₂ : State} {absId : AbsId}
    (hfresh₁ : Ω₁.FreshAbsId absId) :
    (Ω₁.union Ω₂).removeAbs absId = Ω₁.union (Ω₂.removeAbs absId) := by
  rw [State.union_removeAbs, State.removeAbs_of_freshAbsId hfresh₁]

theorem State.union_removeAbs_left {Ω₁ Ω₂ : State} {absId : AbsId}
    (hfresh₂ : Ω₂.FreshAbsId absId) :
    (Ω₁.union Ω₂).removeAbs absId = (Ω₁.removeAbs absId).union Ω₂ := by
  rw [State.union_removeAbs, State.removeAbs_of_freshAbsId hfresh₂]

theorem Val.substLoan_eq_self_of_containsLoan_false {v : Val} {ℓ_new ℓ_old : Loan}
    (hnot : v.containsLoan ℓ_old = Bool.false) :
    v.substLoan ℓ_new ℓ_old = v := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.containsLoan] at hnot
    simp [Val.substLoan, ih hnot]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.containsLoan, Bool.or_eq_false_iff] at hnot
    simp [Val.substLoan, ih₀ hnot.1, ih₁ hnot.2]
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ =>
    simp only [Val.containsLoan] at hnot
    have hne : (ℓ == ℓ_old) = Bool.false := by
      rw [BEq.comm]; exact hnot
    simp [Val.substLoan, hne]
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hnot
    have hne : (ℓ == ℓ_old) = Bool.false := by
      rw [BEq.comm]; exact hnot.1
    simp [Val.substLoan, hne, ih hnot.2]

theorem State.substLoan_of_freshLoan {Ω : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_old) :
    Ω.substLoan ℓ_new ℓ_old = Ω := by
  apply State.ext
  · intro i
    simp only [State.substLoan_apply]
    cases h : Ω i with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.some.injEq]
      apply Val.substLoan_eq_self_of_containsLoan_false
      cases hcon : v.containsLoan ℓ_old with
      | false => rfl
      | true => exact False.elim (hfresh (Or.inl ⟨i, v, h, hcon⟩))
  · simp only [State.substLoan]
    apply list_map_eq_self
    intro A hA
    cases A
    simp only [RegionAbs.substLoan, RegionAbs.mk.injEq, true_and]
    apply list_map_eq_self
    intro v hv
    apply Val.substLoan_eq_self_of_containsLoan_false
    cases hcon : v.containsLoan ℓ_old with
    | false => rfl
    | true =>
      refine False.elim (hfresh (Or.inr ⟨_, hA, ?_⟩))
      simp only [RegionAbs.containsLoan, List.any_eq_true]
      exact ⟨v, hv, hcon⟩

theorem State.union_substLoan (Ω₁ Ω₂ : State) (ℓ_new ℓ_old : Loan) :
    (Ω₁.union Ω₂).substLoan ℓ_new ℓ_old =
      (Ω₁.substLoan ℓ_new ℓ_old).union (Ω₂.substLoan ℓ_new ℓ_old) := by
  apply State.ext
  · intro i
    simp only [State.substLoan_apply, State.union_apply]
    cases Ω₂ i <;> cases Ω₁ i <;> rfl
  · simp [State.substLoan, List.map_append]

theorem State.union_substLoan_right {Ω₁ Ω₂ : State} {ℓ_new ℓ_old : Loan}
    (hfresh₁ : Ω₁.FreshLoan ℓ_old) :
    (Ω₁.union Ω₂).substLoan ℓ_new ℓ_old =
      Ω₁.union (Ω₂.substLoan ℓ_new ℓ_old) := by
  rw [State.union_substLoan, State.substLoan_of_freshLoan hfresh₁]

theorem State.union_substLoan_left {Ω₁ Ω₂ : State} {ℓ_new ℓ_old : Loan}
    (hfresh₂ : Ω₂.FreshLoan ℓ_old) :
    (Ω₁.union Ω₂).substLoan ℓ_new ℓ_old =
      (Ω₁.substLoan ℓ_new ℓ_old).union Ω₂ := by
  rw [State.union_substLoan, State.substLoan_of_freshLoan hfresh₂]

theorem State.union_substSym (Ω₁ Ω₂ : State) (σ : SymId) (w : Val) :
    (Ω₁.union Ω₂).substSym σ w =
      (Ω₁.substSym σ w).union (Ω₂.substSym σ w) := by
  apply State.ext
  · intro i
    simp only [State.substSym_apply, State.union_apply]
    cases Ω₂ i <;> cases Ω₁ i <;> rfl
  · simp [State.substSym, List.map_append]

theorem State.union_substSym_right {Ω₁ Ω₂ : State} {σ : SymId} (hfresh₁ : Ω₁.FreshSym σ) (w : Val) :
    (Ω₁.union Ω₂).substSym σ w = Ω₁.union (Ω₂.substSym σ w) := by
  rw [State.union_substSym, State.substSym_of_freshSym hfresh₁ w]

theorem State.union_substSym_left {Ω₁ Ω₂ : State} {σ : SymId} (hfresh₂ : Ω₂.FreshSym σ) (w : Val) :
    (Ω₁.union Ω₂).substSym σ w = (Ω₁.substSym σ w).union Ω₂ := by
  rw [State.union_substSym, State.substSym_of_freshSym hfresh₂ w]

/-- A hole `h` is disjoint from a frame state `Ω_f` if its root identifier or region abstraction ID
    is absent from `Ω_f`. -/
def Hole.DisjointFrom (h : Hole) (Ω_f : State) : Prop :=
  match h.root with
  | .id i => Ω_f i = none
  | .abs absId _ => Ω_f.FreshAbsId absId

@[simp]
theorem Hole.DisjointFrom_id (i : Ident) (Ω_f : State) :
    (Hole.id i).DisjointFrom Ω_f ↔ Ω_f i = none := Iff.rfl

@[simp]
theorem Hole.DisjointFrom_abs (absId : AbsId) (idx : Nat) (Ω_f : State) :
    (Hole.abs absId idx).DisjointFrom Ω_f ↔ Ω_f.FreshAbsId absId := Iff.rfl

@[simp]
theorem Hole.DisjointFrom_step (h : Hole) (δ : ValStep) (Ω_f : State) :
    (Hole.step h δ).DisjointFrom Ω_f ↔ h.DisjointFrom Ω_f := Iff.rfl

theorem Hole.DisjointFrom.of_lookup_right {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₂.lookup h = some v) :
    h.DisjointFrom Ω₁ := by
  obtain ⟨v₀, hv₀⟩ := State.lookup_root_isSome hlook
  unfold Hole.DisjointFrom
  cases hr : h.root with
  | id i =>
    rw [hr] at hv₀
    simp only [Hole.ofRoot, State.lookup] at hv₀
    rcases hdisj.1 i with h₁ | h₂
    · exact h₁
    · rw [h₂] at hv₀; contradiction
  | abs absId idx =>
    rw [hr] at hv₀
    simp only [Hole.ofRoot, State.lookup] at hv₀
    cases hfind : Ω₂.findAbs? absId with
    | none => simp [hfind] at hv₀
    | some A =>
      rcases hdisj.2 absId with h₁ | h₂
      · exact h₁
      · exact False.elim (State.not_freshAbsId_of_findAbs?_some hfind h₂)

theorem Hole.DisjointFrom.of_lookup_left {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₁.lookup h = some v) :
    h.DisjointFrom Ω₂ :=
  Hole.DisjointFrom.of_lookup_right hdisj.symm hlook

theorem State.lookup_union_right_of_disjointFrom {Ω₁ Ω₂ : State} {h : Hole}
    (hdisj : h.DisjointFrom Ω₁) :
    (Ω₁.union Ω₂).lookup h = Ω₂.lookup h := by
  induction h with
  | id i =>
    simp only [Hole.DisjointFrom_id] at hdisj
    simp [State.lookup, State.union_apply_of_left_none hdisj]
  | abs absId idx =>
    simp only [Hole.DisjointFrom_abs] at hdisj
    simp [State.lookup, State.findAbs?_union_right hdisj]
  | step h δ ih =>
    have hlook := ih hdisj
    cases δ <;> simp [State.lookup, hlook]

theorem State.lookup_union_left_of_disjointFrom {Ω₁ Ω₂ : State} {h : Hole}
    (hdisj : h.DisjointFrom Ω₂) :
    (Ω₁.union Ω₂).lookup h = Ω₁.lookup h := by
  induction h with
  | id i =>
    simp only [Hole.DisjointFrom_id] at hdisj
    simp [State.lookup, State.union_apply_of_right_none hdisj]
  | abs absId idx =>
    simp only [Hole.DisjointFrom_abs] at hdisj
    simp [State.lookup, State.findAbs?_eq_none_of_freshAbsId hdisj]
  | step h δ ih =>
    have hlook := ih hdisj
    cases δ <;> simp [State.lookup, hlook]

theorem State.lookup_union_right {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₂.lookup h = some v) :
    (Ω₁.union Ω₂).lookup h = some v := by
  rw [State.lookup_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hlook), hlook]

theorem State.lookup_union_left {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₁.lookup h = some v) :
    (Ω₁.union Ω₂).lookup h = some v := by
  rw [State.lookup_union_left_of_disjointFrom (Hole.DisjointFrom.of_lookup_left hdisj hlook), hlook]

theorem State.update_union_right_of_disjointFrom {Ω₁ Ω₂ Ω₂' : State} {h : Hole} {w : Val}
    (hdisj : h.DisjointFrom Ω₁) (hupd : Ω₂.update h w = some Ω₂') :
    (Ω₁.union Ω₂).update h w = some (Ω₁.union Ω₂') := by
  induction h generalizing w Ω₂' with
  | id i =>
    simp only [ State.update, Option.some.injEq] at hupd ⊢
    subst hupd
    exact (State.union_set_right Ω₁ Ω₂ i w).symm
  | abs absId idx =>
    simp only [Hole.DisjointFrom_abs] at hdisj
    simp only [State.update, State.findAbs?_union_right hdisj] at hupd ⊢
    cases hfind : Ω₂.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd ⊢
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp [hlt, State.union_updateAbsVals_right hdisj]
  | step h δ ih =>
    have hlook_eq := State.lookup_union_right_of_disjointFrom (h := h) (Ω₂ := Ω₂) hdisj
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [hlook_eq]
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd

theorem State.update_union_left_of_disjointFrom {Ω₁ Ω₁' Ω₂ : State} {h : Hole} {w : Val}
    (hdisj : h.DisjointFrom Ω₂) (hupd : Ω₁.update h w = some Ω₁') :
    (Ω₁.union Ω₂).update h w = some (Ω₁'.union Ω₂) := by
  induction h generalizing w Ω₁' with
  | id i =>
    simp only [Hole.DisjointFrom_id] at hdisj
    simp only [State.update, Option.some.injEq] at hupd ⊢
    subst hupd
    exact (State.union_set_left hdisj w).symm
  | abs absId idx =>
    simp only [Hole.DisjointFrom_abs] at hdisj
    have hnone₂ : Ω₂.findAbs? absId = none := State.findAbs?_eq_none_of_freshAbsId hdisj
    simp only [State.update, State.findAbs?_union, hnone₂, Option.or_none] at hupd ⊢
    cases hfind : Ω₁.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd ⊢
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp [hlt, State.union_updateAbsVals_left hdisj]
  | step h δ ih =>
    have hlook_eq := State.lookup_union_left_of_disjointFrom (h := h) (Ω₁ := Ω₁) hdisj
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [hlook_eq]
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd

theorem State.update_union_right {Ω₁ Ω₂ Ω₂' : State} {h : Hole} {v w : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₂.lookup h = some v) (hupd : Ω₂.update h w = some Ω₂') :
    (Ω₁.union Ω₂).update h w = some (Ω₁.union Ω₂') :=
  State.update_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hlook) hupd

theorem State.update_union_left {Ω₁ Ω₁' Ω₂ : State} {h : Hole} {v w : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₁.lookup h = some v) (hupd : Ω₁.update h w = some Ω₁') :
    (Ω₁.union Ω₂).update h w = some (Ω₁'.union Ω₂) :=
  State.update_union_left_of_disjointFrom (Hole.DisjointFrom.of_lookup_left hdisj hlook) hupd

theorem State.FreshAbsId.update_iff {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (absId : AbsId) :
    Ω'.FreshAbsId absId ↔ Ω.FreshAbsId absId := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    exact Iff.rfl
  | abs a idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? a with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      constructor
      · intro hfresh ⟨B, hB, hEq⟩
        refine hfresh ⟨if B.absId == a then { B with vals := A.vals.set idx w } else B, ?_, ?_⟩
        · simp only [State.updateAbsVals, List.mem_map]
          exact ⟨B, hB, rfl⟩
        · split <;> exact hEq
      · intro hfresh ⟨B', hB', hEq⟩
        simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        refine hfresh ⟨B, hB, ?_⟩
        split at hEq <;> exact hEq
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd

theorem State.Disjoint.update_right {Ω₁ Ω₂ Ω₂' : State} {h : Hole} {v w : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₂.lookup h = some v) (hupd : Ω₂.update h w = some Ω₂') :
    Ω₁.Disjoint Ω₂' := by
  refine ⟨fun id => ?_, fun absId => ?_⟩
  · rw [State.update_eq_none_iff hlook hupd id]
    exact hdisj.1 id
  · rw [State.FreshAbsId.update_iff hupd absId]
    exact hdisj.2 absId

theorem State.Disjoint.update_left {Ω₁ Ω₁' Ω₂ : State} {h : Hole} {v w : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₁.lookup h = some v) (hupd : Ω₁.update h w = some Ω₁') :
    Ω₁'.Disjoint Ω₂ :=
  (hdisj.symm.update_right hlook hupd).symm

theorem State.lookupAll_union_right {Ω₁ Ω₂ : State} {hs : List Hole} {v : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlooks : Ω₂.lookupAll hs v) :
    (Ω₁.union Ω₂).lookupAll hs v := by
  intro h hh
  exact State.lookup_union_right hdisj (hlooks h hh)

theorem State.lookupAll_union_left {Ω₁ Ω₂ : State} {hs : List Hole} {v : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlooks : Ω₁.lookupAll hs v) :
    (Ω₁.union Ω₂).lookupAll hs v := by
  intro h hh
  exact State.lookup_union_left hdisj (hlooks h hh)

theorem State.updateAll_union_right_of_disjointFrom {Ω₁ Ω₂ Ω₂' : State} {hs : List Hole} {w : Val}
    (hdisj : ∀ h ∈ hs, h.DisjointFrom Ω₁) (hupds : Ω₂.updateAll hs w = some Ω₂') :
    (Ω₁.union Ω₂).updateAll hs w = some (Ω₁.union Ω₂') := by
  induction hs generalizing Ω₂ with
  | nil =>
    simp [State.updateAll] at hupds ⊢
    subst hupds; rfl
  | cons h hs ih =>
    simp only [State.updateAll] at hupds ⊢
    cases hupd₁ : Ω₂.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₂_mid =>
      simp only [hupd₁] at hupds
      rw [State.update_union_right_of_disjointFrom (hdisj h (.head hs)) hupd₁]
      exact ih (fun h' hh' => hdisj h' (.tail h hh')) hupds

theorem State.updateAll_union_left_of_disjointFrom {Ω₁ Ω₁' Ω₂ : State} {hs : List Hole} {w : Val}
    (hdisj : ∀ h ∈ hs, h.DisjointFrom Ω₂) (hupds : Ω₁.updateAll hs w = some Ω₁') :
    (Ω₁.union Ω₂).updateAll hs w = some (Ω₁'.union Ω₂) := by
  induction hs generalizing Ω₁ with
  | nil =>
    simp [State.updateAll] at hupds ⊢
    subst hupds; rfl
  | cons h hs ih =>
    simp only [State.updateAll] at hupds ⊢
    cases hupd₁ : Ω₁.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁_mid =>
      simp only [hupd₁] at hupds
      rw [State.update_union_left_of_disjointFrom (hdisj h (.head hs)) hupd₁]
      exact ih (fun h' hh' => hdisj h' (.tail h hh')) hupds

theorem State.updateAll_union_right {Ω₁ Ω₂ Ω₂' : State} {hs : List Hole} {v w : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlooks : Ω₂.lookupAll hs v) (hupds : Ω₂.updateAll hs w = some Ω₂') :
    (Ω₁.union Ω₂).updateAll hs w = some (Ω₁.union Ω₂') :=
  State.updateAll_union_right_of_disjointFrom
    (fun h hh => Hole.DisjointFrom.of_lookup_right hdisj (hlooks h hh)) hupds

theorem State.updateAll_union_left {Ω₁ Ω₁' Ω₂ : State} {hs : List Hole} {v w : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlooks : Ω₁.lookupAll hs v) (hupds : Ω₁.updateAll hs w = some Ω₁') :
    (Ω₁.union Ω₂).updateAll hs w = some (Ω₁'.union Ω₂) :=
  State.updateAll_union_left_of_disjointFrom
    (fun h hh => Hole.DisjointFrom.of_lookup_left hdisj (hlooks h hh)) hupds

theorem State.FreshLoan.union {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h₁ : Ω₁.FreshLoan ℓ) (h₂ : Ω₂.FreshLoan ℓ) :
    (Ω₁.union Ω₂).FreshLoan ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.union_apply] at hlook
    cases hget₂ : Ω₂ id with
    | some v₂ =>
      rw [hget₂, Option.some_or, Option.some.injEq] at hlook
      subst hlook
      exact h₂ (Or.inl ⟨id, v₂, hget₂, hcon⟩)
    | none =>
      rw [hget₂, Option.none_or] at hlook
      exact h₁ (Or.inl ⟨id, v, hlook, hcon⟩)
  · simp only [State.union_abs, List.mem_append] at hA
    rcases hA with hA₁ | hA₂
    · exact h₁ (Or.inr ⟨A, hA₁, hcon⟩)
    · exact h₂ (Or.inr ⟨A, hA₂, hcon⟩)

theorem State.FreshSym.union {Ω₁ Ω₂ : State} {σ : SymId}
    (h₁ : Ω₁.FreshSym σ) (h₂ : Ω₂.FreshSym σ) :
    (Ω₁.union Ω₂).FreshSym σ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.union_apply] at hlook
    cases hget₂ : Ω₂ id with
    | some v₂ =>
      rw [hget₂, Option.some_or, Option.some.injEq] at hlook
      subst hlook
      exact h₂ (Or.inl ⟨id, v₂, hget₂, hcon⟩)
    | none =>
      rw [hget₂, Option.none_or] at hlook
      exact h₁ (Or.inl ⟨id, v, hlook, hcon⟩)
  · simp only [State.union_abs, List.mem_append] at hA
    rcases hA with hA₁ | hA₂
    · exact h₁ (Or.inr ⟨A, hA₁, hcon⟩)
    · exact h₂ (Or.inr ⟨A, hA₂, hcon⟩)

theorem State.FreshAbsId.union {Ω₁ Ω₂ : State} {absId : AbsId}
    (h₁ : Ω₁.FreshAbsId absId) (h₂ : Ω₂.FreshAbsId absId) :
    (Ω₁.union Ω₂).FreshAbsId absId := by
  rintro ⟨A, hA, hEq⟩
  simp only [State.union_abs, List.mem_append] at hA
  rcases hA with hA₁ | hA₂
  · exact h₁ ⟨A, hA₁, hEq⟩
  · exact h₂ ⟨A, hA₂, hEq⟩

theorem State.not_containsBorrowShrRes_union {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h₁ : ¬ Ω₁.containsBorrowShrRes ℓ) (h₂ : ¬ Ω₂.containsBorrowShrRes ℓ) :
    ¬ (Ω₁.union Ω₂).containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.union_apply] at hlook
    cases hget₂ : Ω₂ id with
    | some v₂ =>
      rw [hget₂, Option.some_or, Option.some.injEq] at hlook
      subst hlook
      exact h₂ (Or.inl ⟨id, v₂, hget₂, hcon⟩)
    | none =>
      rw [hget₂, Option.none_or] at hlook
      exact h₁ (Or.inl ⟨id, v, hlook, hcon⟩)
  · simp only [State.union_abs, List.mem_append] at hA
    rcases hA with hA₁ | hA₂
    · exact h₁ (Or.inr ⟨A, hA₁, hcon⟩)
    · exact h₂ (Or.inr ⟨A, hA₂, hcon⟩)

theorem Val.containsBorrowShrRes_false_of_hasNoBorrows {v : Val}
    (hno : v.hasNoBorrows = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih | loanShr _ v ih =>
    simp [Val.hasNoBorrows] at hno
    exact ih hno
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.hasNoBorrows] at hno
    simp [Val.containsBorrowShrRes, ih₀ hno.1, ih₁ hno.2]
  | borrowMut _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.hasNoBorrows] at hno

theorem State.not_containsBorrowShrRes_of_not_containsAnyBorrow {Ω : State}
    (hno : ¬ Ω.containsAnyBorrow) (ℓ : Loan) :
    ¬ Ω.containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · refine hno (Or.inl ⟨id, v, hlook, ?_⟩)
    cases hbor : v.hasNoBorrows with
    | false => rfl
    | true =>
      rw [Val.containsBorrowShrRes_false_of_hasNoBorrows hbor ℓ] at hcon
      contradiction
  · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    refine hno (Or.inr ⟨A, hA, v, hv, ?_⟩)
    cases hbor : v.hasNoBorrows with
    | false => rfl
    | true =>
      rw [Val.containsBorrowShrRes_false_of_hasNoBorrows hbor ℓ] at hcon_v
      contradiction

/-! ## Part 4A: Collision-Avoiding `IdSubst` and Lemma D.3 (`StateRel.frame`) -/

/-- Decidable check for whether loan `ℓ` occurs in `Ω`. -/
def State.hasLoanB (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun kv => kv.2.containsLoan ℓ) ||
  Ω.abs.any (fun A => A.containsLoan ℓ)

theorem State.hasLoanB_eq_true_iff (Ω : State) (ℓ : Loan) :
    Ω.hasLoanB ℓ = Bool.true ↔ Ω.containsLoan ℓ := by
  simp only [State.hasLoanB, State.containsLoan, Bool.or_eq_true, List.any_eq_true, Prod.exists]
  constructor
  · rintro (⟨id, v, hmem, hcon⟩ | ⟨A, hA, hcon⟩)
    · have hlook : Ω id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
      exact Or.inl ⟨id, v, hlook, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩
  · rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
    · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hlook
      exact Or.inl ⟨id, v, hmem, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩

theorem State.hasLoanB_eq_false_iff (Ω : State) (ℓ : Loan) :
    Ω.hasLoanB ℓ = Bool.false ↔ Ω.FreshLoan ℓ := by
  rw [← Bool.not_eq_true, State.hasLoanB_eq_true_iff]
  rfl

/-- Decidable check for whether symbolic value `σ` occurs in `Ω`. -/
def State.hasSymB (Ω : State) (σ : SymId) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun kv => kv.2.containsSym σ) ||
  Ω.abs.any (fun A => A.containsSym σ)

theorem State.hasSymB_eq_true_iff (Ω : State) (σ : SymId) :
    Ω.hasSymB σ = Bool.true ↔ Ω.containsSym σ := by
  simp only [State.hasSymB, State.containsSym, Bool.or_eq_true, List.any_eq_true, Prod.exists]
  constructor
  · rintro (⟨id, v, hmem, hcon⟩ | ⟨A, hA, hcon⟩)
    · have hlook : Ω id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
      exact Or.inl ⟨id, v, hlook, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩
  · rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
    · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hlook
      exact Or.inl ⟨id, v, hmem, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩

theorem State.hasSymB_eq_false_iff (Ω : State) (σ : SymId) :
    Ω.hasSymB σ = Bool.false ↔ Ω.FreshSym σ := by
  rw [← Bool.not_eq_true, State.hasSymB_eq_true_iff]
  rfl

/-- Decidable check for whether region abstraction ID `absId` occurs in `Ω.abs`. -/
def State.hasAbsIdB (Ω : State) (absId : AbsId) : Bool :=
  Ω.abs.any (fun A => A.absId == absId)

theorem State.hasAbsIdB_eq_true_iff (Ω : State) (absId : AbsId) :
    Ω.hasAbsIdB absId = Bool.true ↔ Ω.containsAbsId absId := by
  simp [State.hasAbsIdB, State.containsAbsId]

theorem State.hasAbsIdB_eq_false_iff (Ω : State) (absId : AbsId) :
    Ω.hasAbsIdB absId = Bool.false ↔ Ω.FreshAbsId absId := by
  rw [← Bool.not_eq_true, State.hasAbsIdB_eq_true_iff]
  rfl

/-- Decidable check for whether anonymous variable `.unnamed u` is bound in `Ω`. -/
def State.hasUnnamedB (Ω : State) (u : Unnamed) : Bool :=
  (Ω (.unnamed u)).isSome

theorem Val.le_maxLoan_of_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.true) :
    ℓ ≤ v.maxLoan := by
  cases hle : Nat.decLe ℓ v.maxLoan with
  | isTrue hle' => exact hle'
  | isFalse hgt =>
    have hlt : v.maxLoan < ℓ := Nat.lt_of_not_le hgt
    rw [Val.containsLoan_false_of_maxLoan_lt hlt] at h
    contradiction

theorem Val.le_maxSym_of_containsSym {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.true) :
    σ ≤ v.maxSym := by
  cases hle : Nat.decLe σ v.maxSym with
  | isTrue hle' => exact hle'
  | isFalse hgt =>
    have hlt : v.maxSym < σ := Nat.lt_of_not_le hgt
    rw [Val.containsSym_false_of_maxSym_lt hlt] at h
    contradiction

/-- Maximum loan identifier occurring anywhere in `Ω` (or `0` if none). -/
def State.maxLoan (Ω : State) : Nat :=
  max
    ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun kv acc => max kv.2.maxLoan acc) 0)
    (Ω.abs.foldr (fun A acc => max (A.vals.foldr (fun v acc' => max v.maxLoan acc') 0) acc) 0)

private theorem foldr_val_maxLoan_le {vs : List Val} {v : Val} (hv : v ∈ vs) :
    v.maxLoan ≤ vs.foldr (fun v acc => max v.maxLoan acc) 0 := by
  induction vs with
  | nil => nomatch hv
  | cons hd tl ih =>
    rcases List.mem_cons.mp hv with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private theorem foldr_abs_maxLoan_le {As : List RegionAbs} {A : RegionAbs} {v : Val}
    (hA : A ∈ As) (hv : v ∈ A.vals) :
    v.maxLoan ≤ As.foldr (fun A acc => max (A.vals.foldr (fun v acc' => max v.maxLoan acc') 0) acc) 0 := by
  induction As with
  | nil => nomatch hA
  | cons hd tl ih =>
    rcases List.mem_cons.mp hA with rfl | htl
    · exact Nat.le_trans (foldr_val_maxLoan_le hv) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private theorem foldr_env_maxLoan_le {xs : List (Ident × Val)} {id : Ident} {v : Val}
    (hmem : (id, v) ∈ xs) :
    v.maxLoan ≤ xs.foldr (fun kv acc => max kv.2.maxLoan acc) 0 := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem State.le_maxLoan_of_containsLoan {Ω : State} {ℓ : Loan}
    (h : Ω.containsLoan ℓ) :
    ℓ ≤ Ω.maxLoan := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hlook
    exact Nat.le_trans (Val.le_maxLoan_of_containsLoan hcon)
      (Nat.le_trans (foldr_env_maxLoan_le hmem) (Nat.le_max_left _ _))
  · simp only [RegionAbs.containsLoan, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    exact Nat.le_trans (Val.le_maxLoan_of_containsLoan hcon_v)
      (Nat.le_trans (foldr_abs_maxLoan_le hA hv) (Nat.le_max_right _ _))

theorem State.freshLoan_of_maxLoan_lt {Ω : State} {ℓ : Loan}
    (h : Ω.maxLoan < ℓ) :
    Ω.FreshLoan ℓ := by
  intro hcon
  exact Nat.not_lt_of_ge (State.le_maxLoan_of_containsLoan hcon) h

/-- Maximum symbolic ID occurring anywhere in `Ω` (or `0` if none). -/
def State.maxSym (Ω : State) : Nat :=
  max
    ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun kv acc => max kv.2.maxSym acc) 0)
    (Ω.abs.foldr (fun A acc => max (A.vals.foldr (fun v acc' => max v.maxSym acc') 0) acc) 0)

private theorem foldr_val_maxSym_le {vs : List Val} {v : Val} (hv : v ∈ vs) :
    v.maxSym ≤ vs.foldr (fun v acc => max v.maxSym acc) 0 := by
  induction vs with
  | nil => nomatch hv
  | cons hd tl ih =>
    rcases List.mem_cons.mp hv with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private theorem foldr_abs_maxSym_le {As : List RegionAbs} {A : RegionAbs} {v : Val}
    (hA : A ∈ As) (hv : v ∈ A.vals) :
    v.maxSym ≤ As.foldr (fun A acc => max (A.vals.foldr (fun v acc' => max v.maxSym acc') 0) acc) 0 := by
  induction As with
  | nil => nomatch hA
  | cons hd tl ih =>
    rcases List.mem_cons.mp hA with rfl | htl
    · exact Nat.le_trans (foldr_val_maxSym_le hv) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private theorem foldr_env_maxSym_le {xs : List (Ident × Val)} {id : Ident} {v : Val}
    (hmem : (id, v) ∈ xs) :
    v.maxSym ≤ xs.foldr (fun kv acc => max kv.2.maxSym acc) 0 := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem State.le_maxSym_of_containsSym {Ω : State} {σ : SymId}
    (h : Ω.containsSym σ) :
    σ ≤ Ω.maxSym := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hlook
    exact Nat.le_trans (Val.le_maxSym_of_containsSym hcon)
      (Nat.le_trans (foldr_env_maxSym_le hmem) (Nat.le_max_left _ _))
  · simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    exact Nat.le_trans (Val.le_maxSym_of_containsSym hcon_v)
      (Nat.le_trans (foldr_abs_maxSym_le hA hv) (Nat.le_max_right _ _))

theorem State.freshSym_of_maxSym_lt {Ω : State} {σ : SymId}
    (h : Ω.maxSym < σ) :
    Ω.FreshSym σ := by
  intro hcon
  exact Nat.not_lt_of_ge (State.le_maxSym_of_containsSym hcon) h

/-- Maximum region abstraction ID occurring in `Ω.abs` (or `0` if none). -/
def State.maxAbsId (Ω : State) : Nat :=
  Ω.abs.foldr (fun A acc => max A.absId acc) 0

private theorem foldr_abs_maxAbsId_le {As : List RegionAbs} {A : RegionAbs}
    (hA : A ∈ As) :
    A.absId ≤ As.foldr (fun A acc => max A.absId acc) 0 := by
  induction As with
  | nil => nomatch hA
  | cons hd tl ih =>
    rcases List.mem_cons.mp hA with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem State.le_maxAbsId_of_containsAbsId {Ω : State} {absId : AbsId}
    (h : Ω.containsAbsId absId) :
    absId ≤ Ω.maxAbsId := by
  obtain ⟨A, hA, rfl⟩ := h
  exact foldr_abs_maxAbsId_le hA

theorem State.freshAbsId_of_maxAbsId_lt {Ω : State} {absId : AbsId}
    (h : Ω.maxAbsId < absId) :
    Ω.FreshAbsId absId := by
  intro hcon
  exact Nat.not_lt_of_ge (State.le_maxAbsId_of_containsAbsId hcon) h

theorem State.le_maxUnnamed_of_isSome {Ω : State} {u : Unnamed}
    (h : (Ω (.unnamed u)).isSome = Bool.true) :
    u ≤ Ω.maxUnnamed := by
  cases hle : Nat.decLe u Ω.maxUnnamed with
  | isTrue hle' => exact hle'
  | isFalse hgt =>
    have hlt : Ω.maxUnnamed < u := Nat.lt_of_not_le hgt
    rw [Ω.unnamed_eq_none_of_maxUnnamed_lt hlt] at h
    contradiction

/-- Generic injective shift that fixes `x` when `keep x = true` and shifts `x` by `+ B` otherwise. -/
def shiftDisjoint (keep : Nat → Bool) (B : Nat) (x : Nat) : Nat :=
  if keep x then x else x + B

theorem shiftDisjoint_injective {keep : Nat → Bool} {B : Nat}
    (hbound : ∀ x, keep x = Bool.true → x < B) :
    Function.Injective (shiftDisjoint keep B) := by
  intro x y hxy
  unfold shiftDisjoint at hxy
  by_cases hx : keep x = Bool.true <;> by_cases hy : keep y = Bool.true
  · simp [hx, hy] at hxy; exact hxy
  · simp [hx, hy] at hxy
    have hlt : x < B := hbound x hx
    omega
  · simp [hx, hy] at hxy
    have hlt : y < B := hbound y hy
    omega
  · simp [hx, hy] at hxy; omega

theorem shiftDisjoint_eq_self {keep : Nat → Bool} (B : Nat) {x : Nat}
    (hx : keep x = Bool.true) :
    shiftDisjoint keep B x = x := by
  simp [shiftDisjoint, hx]

theorem shiftDisjoint_forall {keep : Nat → Bool} {B : Nat} {P : Nat → Prop}
    (hkeep : ∀ x, keep x = Bool.true → P x)
    (hgt : ∀ x, B ≤ x → P x) (x : Nat) :
    P (shiftDisjoint keep B x) := by
  unfold shiftDisjoint
  by_cases hx : keep x = Bool.true
  · simp [hx]; exact hkeep x hx
  · simp [hx]; exact hgt (x + B) (by omega)

/-- Collision-avoiding substitution `IdSubst.avoiding Ω_l Ω_r Ω_f` that fixes all identifiers
    occurring in `Ω_l` or `Ω_r` and shifts all other loan, symbolic, abstraction, and unnamed
    identifiers above `Ω_l`, `Ω_r`, and `Ω_f`. -/
def IdSubst.avoiding (Ω_l Ω_r Ω_f : State) : IdSubst where
  loan := shiftDisjoint (fun ℓ => Ω_l.hasLoanB ℓ || Ω_r.hasLoanB ℓ)
    (max Ω_l.maxLoan (max Ω_r.maxLoan Ω_f.maxLoan) + 1)
  sym := shiftDisjoint (fun σ => Ω_l.hasSymB σ || Ω_r.hasSymB σ)
    (max Ω_l.maxSym (max Ω_r.maxSym Ω_f.maxSym) + 1)
  absId := shiftDisjoint (fun a => Ω_l.hasAbsIdB a || Ω_r.hasAbsIdB a)
    (max Ω_l.maxAbsId (max Ω_r.maxAbsId Ω_f.maxAbsId) + 1)
  unnamed := shiftDisjoint (fun u => Ω_l.hasUnnamedB u || Ω_r.hasUnnamedB u)
    (max Ω_l.maxUnnamed (max Ω_r.maxUnnamed Ω_f.maxUnnamed) + 1)
  var := id

private theorem lt_max3_succ_of_le_first {x a b c : Nat} (h : x ≤ a) :
    x < max a (max b c) + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_max_left a (max b c)))

private theorem lt_max3_succ_of_le_second {x a b c : Nat} (h : x ≤ b) :
    x < max a (max b c) + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_trans (Nat.le_max_left b c) (Nat.le_max_right a (max b c))))

private theorem lt_of_max3_succ_le_third {x a b c : Nat} (h : max a (max b c) + 1 ≤ x) :
    c < x :=
  Nat.lt_of_lt_of_le
    (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right b c) (Nat.le_max_right a (max b c))))
    h

theorem IdSubst.Injective.avoiding (Ω_l Ω_r Ω_f : State) :
    (IdSubst.avoiding Ω_l Ω_r Ω_f).Injective where
  loan := by
    apply shiftDisjoint_injective
    intro ℓ h
    simp only [Bool.or_eq_true, State.hasLoanB_eq_true_iff] at h
    rcases h with h₁ | h₂
    · exact lt_max3_succ_of_le_first (State.le_maxLoan_of_containsLoan h₁)
    · exact lt_max3_succ_of_le_second (State.le_maxLoan_of_containsLoan h₂)
  sym := by
    apply shiftDisjoint_injective
    intro σ h
    simp only [Bool.or_eq_true, State.hasSymB_eq_true_iff] at h
    rcases h with h₁ | h₂
    · exact lt_max3_succ_of_le_first (State.le_maxSym_of_containsSym h₁)
    · exact lt_max3_succ_of_le_second (State.le_maxSym_of_containsSym h₂)
  absId := by
    apply shiftDisjoint_injective
    intro a h
    simp only [Bool.or_eq_true, State.hasAbsIdB_eq_true_iff] at h
    rcases h with h₁ | h₂
    · exact lt_max3_succ_of_le_first (State.le_maxAbsId_of_containsAbsId h₁)
    · exact lt_max3_succ_of_le_second (State.le_maxAbsId_of_containsAbsId h₂)
  unnamed := by
    apply shiftDisjoint_injective
    intro u h
    simp only [Bool.or_eq_true, State.hasUnnamedB] at h
    rcases h with h₁ | h₂
    · exact lt_max3_succ_of_le_first (State.le_maxUnnamed_of_isSome h₁)
    · exact lt_max3_succ_of_le_second (State.le_maxUnnamed_of_isSome h₂)
  var := Function.injective_id

theorem Val.applySubst_eq_self {sub : IdSubst} {v : Val}
    (hloan : ∀ ℓ, v.containsLoan ℓ = Bool.true → sub.loan ℓ = ℓ)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → sub.sym σ = σ) :
    v.applySubst sub = v := by
  induction v with
  | lit _ | bot _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.applySubst, ih hloan hsym]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.applySubst,
      ih₀ (fun ℓ h => hloan ℓ (by simp [Val.containsLoan, h]))
          (fun σ h => hsym σ (by simp [Val.containsSym, h])),
      ih₁ (fun ℓ h => hloan ℓ (by simp [Val.containsLoan, h]))
          (fun σ h => hsym σ (by simp [Val.containsSym, h]))]
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ =>
    simp [Val.applySubst, hloan ℓ (by simp [Val.containsLoan])]
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp [Val.applySubst,
      hloan ℓ (by simp [Val.containsLoan]),
      ih (fun ℓ' h => hloan ℓ' (by simp [Val.containsLoan, h])) hsym]
  | sym σ _ =>
    simp [Val.applySubst, hsym σ (by simp [Val.containsSym])]

theorem State.applySubst_eq_self {sub : IdSubst} {Ω : State}
    (hinj : sub.Injective)
    (hvar : sub.var = id)
    (hunnamed : ∀ u : Unnamed, (Ω (.unnamed u)).isSome = Bool.true → sub.unnamed u = u)
    (habs : ∀ A ∈ Ω.abs, sub.absId A.absId = A.absId)
    (hloan : ∀ ℓ : Loan, Ω.containsLoan ℓ → sub.loan ℓ = ℓ)
    (hsym : ∀ σ : SymId, Ω.containsSym σ → sub.sym σ = σ) :
    Ω.applySubst sub = Ω := by
  have hid : ∀ i : Ident, (Ω i).isSome = Bool.true → sub.applyIdent i = i := by
    intro i hi
    cases i with
    | var x => simp [IdSubst.applyIdent, hvar]
    | unnamed u => simp [IdSubst.applyIdent, hunnamed u hi]
  apply State.ext
  · intro i
    cases hget : Ω i with
    | some v =>
      have hi_eq : sub.applyIdent i = i := hid i (by simp [hget])
      have hv_eq : v.applySubst sub = v :=
        Val.applySubst_eq_self
          (fun ℓ h => hloan ℓ (Or.inl ⟨i, v, hget, h⟩))
          (fun σ h => hsym σ (Or.inl ⟨i, v, hget, h⟩))
      have h := Ω.applySubst_apply hinj i
      rw [hi_eq, hget, Option.map_some, hv_eq] at h
      exact h
    | none =>
      cases hget' : (Ω.applySubst sub) i with
      | none => rfl
      | some w =>
        obtain ⟨i₀, v₀, hi₀, hget₀, _⟩ := State.applySubst_apply_of_some hinj hget'
        have hi₀_eq : sub.applyIdent i₀ = i₀ := hid i₀ (by simp [hget₀])
        rw [hi₀_eq] at hi₀
        subst hi₀
        rw [hget] at hget₀
        contradiction
  · simp only [State.applySubst_abs]
    apply list_map_eq_self
    intro A hA
    cases A with
    | mk absId regions vals =>
      simp only [RegionAbs.applySubst, RegionAbs.mk.injEq, habs _ hA, true_and]
      apply list_map_eq_self
      intro v hv
      exact Val.applySubst_eq_self
        (fun ℓ h => hloan ℓ (Or.inr ⟨_, hA, by simp [RegionAbs.containsLoan, List.any_eq_true]; exact ⟨v, hv, h⟩⟩))
        (fun σ h => hsym σ (Or.inr ⟨_, hA, by simp [RegionAbs.containsSym, List.any_eq_true]; exact ⟨v, hv, h⟩⟩))

@[simp]
theorem State.applySubst_avoiding_left (Ω_l Ω_r Ω_f : State) :
    Ω_l.applySubst (IdSubst.avoiding Ω_l Ω_r Ω_f) = Ω_l := by
  apply State.applySubst_eq_self (IdSubst.Injective.avoiding Ω_l Ω_r Ω_f) rfl
  · intro u hu
    unfold IdSubst.avoiding; simp only
    exact shiftDisjoint_eq_self _ (by simp [State.hasUnnamedB, hu])
  · intro A hA
    unfold IdSubst.avoiding; simp only
    refine shiftDisjoint_eq_self _ ?_
    simp only [Bool.or_eq_true, State.hasAbsIdB_eq_true_iff]
    exact Or.inl ⟨A, hA, rfl⟩
  · intro ℓ hℓ
    unfold IdSubst.avoiding; simp only
    refine shiftDisjoint_eq_self _ ?_
    simp only [Bool.or_eq_true, State.hasLoanB_eq_true_iff]
    exact Or.inl hℓ
  · intro σ hσ
    unfold IdSubst.avoiding; simp only
    refine shiftDisjoint_eq_self _ ?_
    simp only [Bool.or_eq_true, State.hasSymB_eq_true_iff]
    exact Or.inl hσ

@[simp]
theorem State.applySubst_avoiding_right (Ω_l Ω_r Ω_f : State) :
    Ω_r.applySubst (IdSubst.avoiding Ω_l Ω_r Ω_f) = Ω_r := by
  apply State.applySubst_eq_self (IdSubst.Injective.avoiding Ω_l Ω_r Ω_f) rfl
  · intro u hu
    unfold IdSubst.avoiding; simp only
    exact shiftDisjoint_eq_self _ (by simp [State.hasUnnamedB, hu])
  · intro A hA
    unfold IdSubst.avoiding; simp only
    refine shiftDisjoint_eq_self _ ?_
    simp only [Bool.or_eq_true, State.hasAbsIdB_eq_true_iff]
    exact Or.inr ⟨A, hA, rfl⟩
  · intro ℓ hℓ
    unfold IdSubst.avoiding; simp only
    refine shiftDisjoint_eq_self _ ?_
    simp only [Bool.or_eq_true, State.hasLoanB_eq_true_iff]
    exact Or.inr hℓ
  · intro σ hσ
    unfold IdSubst.avoiding; simp only
    refine shiftDisjoint_eq_self _ ?_
    simp only [Bool.or_eq_true, State.hasSymB_eq_true_iff]
    exact Or.inr hσ

/-- Frame condition `LeFramable Ω_l Ω_r Ω_f` for framing a state `Ω_f` across `StateRel Ω_l Ω_r`
    (Lemma D.3 of arXiv:2404.02680):
    1. `Ω_f.Disjoint Ω_l` and `Ω_f.Disjoint Ω_r` (disjoint domains and region abstraction IDs);
    2. `Framable Ω_f Ω_l` and `Framable Ω_f Ω_r` (`¬ Ω_f.containsAnyBorrow` and disjoint loans);
    3. `∀ σ, Ω_l.containsSym σ → Ω_f.FreshSym σ` and `∀ σ, Ω_r.containsSym σ → Ω_f.FreshSym σ`. -/
structure LeFramable (Ω_l Ω_r Ω_f : State) : Prop where
  disj_left : Ω_f.Disjoint Ω_l
  disj_right : Ω_f.Disjoint Ω_r
  framable_left : Framable Ω_f Ω_l
  framable_right : Framable Ω_f Ω_r
  freshSym_left : ∀ σ : SymId, Ω_l.containsSym σ → Ω_f.FreshSym σ
  freshSym_right : ∀ σ : SymId, Ω_r.containsSym σ → Ω_f.FreshSym σ

/-- Invariant satisfied by a collision-avoiding substitution `sub` with respect to `Ω_l` and `Ω_f`. -/
structure SubstAvoidsFrame (sub : IdSubst) (Ω_l Ω_f : State) : Prop where
  inj : sub.Injective
  var_eq : sub.var = id
  freshLoan : ∀ ℓ : Loan, Ω_f.FreshLoan (sub.loan ℓ)
  freshSym : ∀ σ : SymId, Ω_f.FreshSym (sub.sym σ)
  freshAbsId : ∀ absId : AbsId, Ω_f.FreshAbsId (sub.absId absId)
  freshUnnamed : ∀ u : Unnamed, Ω_f (.unnamed (sub.unnamed u)) = none
  disj_var : ∀ x : Var, Ω_f (.var x) = none ∨ Ω_l (.var x) = none
  noBorrow : ¬ Ω_f.containsAnyBorrow

theorem SubstAvoidsFrame.of_leFramable {Ω_l Ω_r Ω_f : State}
    (hframe : LeFramable Ω_l Ω_r Ω_f) :
    SubstAvoidsFrame (IdSubst.avoiding Ω_l Ω_r Ω_f) Ω_l Ω_f where
  inj := IdSubst.Injective.avoiding Ω_l Ω_r Ω_f
  var_eq := rfl
  freshLoan := by
    intro ℓ
    unfold IdSubst.avoiding; simp only
    apply shiftDisjoint_forall
    · intro ℓ' h
      simp only [Bool.or_eq_true, State.hasLoanB_eq_true_iff] at h
      rcases h with h₁ | h₂
      · exact fun hcon_f => hframe.framable_left.2 ℓ' hcon_f h₁
      · exact fun hcon_f => hframe.framable_right.2 ℓ' hcon_f h₂
    · intro ℓ' hge
      exact State.freshLoan_of_maxLoan_lt (lt_of_max3_succ_le_third hge)
  freshSym := by
    intro σ
    unfold IdSubst.avoiding; simp only
    apply shiftDisjoint_forall
    · intro σ' h
      simp only [Bool.or_eq_true, State.hasSymB_eq_true_iff] at h
      rcases h with h₁ | h₂
      · exact hframe.freshSym_left σ' h₁
      · exact hframe.freshSym_right σ' h₂
    · intro σ' hge
      exact State.freshSym_of_maxSym_lt (lt_of_max3_succ_le_third hge)
  freshAbsId := by
    intro a
    unfold IdSubst.avoiding; simp only
    apply shiftDisjoint_forall
    · intro a' h
      simp only [Bool.or_eq_true, State.hasAbsIdB_eq_true_iff] at h
      rcases h with h₁ | h₂
      · rcases hframe.disj_left.2 a' with hf | hl
        · exact hf
        · exact False.elim (hl h₁)
      · rcases hframe.disj_right.2 a' with hf | hr
        · exact hf
        · exact False.elim (hr h₂)
    · intro a' hge
      exact State.freshAbsId_of_maxAbsId_lt (lt_of_max3_succ_le_third hge)
  freshUnnamed := by
    intro u
    unfold IdSubst.avoiding; simp only
    apply shiftDisjoint_forall (P := fun u' => Ω_f (.unnamed u') = none)
    · intro u' h
      simp only [Bool.or_eq_true, State.hasUnnamedB, Option.isSome_iff_ne_none] at h
      rcases h with h₁ | h₂
      · rcases hframe.disj_left.1 (.unnamed u') with hf | hl
        · exact hf
        · exact False.elim (h₁ hl)
      · rcases hframe.disj_right.1 (.unnamed u') with hf | hr
        · exact hf
        · exact False.elim (h₂ hr)
    · intro u' hge
      exact Ω_f.unnamed_eq_none_of_maxUnnamed_lt (lt_of_max3_succ_le_third hge)
  disj_var := fun x => hframe.disj_left.1 (.var x)
  noBorrow := hframe.framable_left.1

theorem SubstAvoidsFrame.disjoint {sub : IdSubst} {Ω_l Ω_f Ω₁ : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hdom : ∀ x : Var, Ω₁ (.var x) = none ↔ Ω_l (.var x) = none) :
    Ω_f.Disjoint (Ω₁.applySubst sub) := by
  refine ⟨fun id' => ?_, fun absId' => ?_⟩
  · cases id' with
    | var x =>
      rcases havoid.disj_var x with hf | hl
      · exact Or.inl hf
      · right
        have h₁ : Ω₁ (.var x) = none := (hdom x).mpr hl
        have h := Ω₁.applySubst_apply havoid.inj (.var x)
        simp only [IdSubst.applyIdent, havoid.var_eq, id_eq, h₁, Option.map_none] at h
        exact h
    | unnamed u' =>
      cases hget : (Ω₁.applySubst sub) (.unnamed u') with
      | none => exact Or.inr rfl
      | some w =>
        obtain ⟨i₀, _, hi₀, _, _⟩ := State.applySubst_apply_of_some havoid.inj hget
        cases i₀ with
        | var x₀ => simp [IdSubst.applyIdent] at hi₀
        | unnamed u₀ =>
          simp only [IdSubst.applyIdent, Ident.unnamed.injEq] at hi₀
          subst hi₀
          exact Or.inl (havoid.freshUnnamed u₀)
  · by_cases hex : ∃ A ∈ Ω₁.abs, sub.absId A.absId = absId'
    · obtain ⟨A, _, rfl⟩ := hex
      exact Or.inl (havoid.freshAbsId A.absId)
    · right
      rintro ⟨A', hA', hEq⟩
      simp only [State.applySubst_abs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      exact hex ⟨A, hA, hEq⟩

private theorem State.not_containsLoanShr_union {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h₁ : ¬ Ω₁.containsLoanShr ℓ) (h₂ : ¬ Ω₂.containsLoanShr ℓ) :
    ¬ (Ω₁.union Ω₂).containsLoanShr ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.union_apply] at hlook
    cases hget₂ : Ω₂ id with
    | some v₂ =>
      rw [hget₂, Option.some_or, Option.some.injEq] at hlook
      subst hlook
      exact h₂ (Or.inl ⟨id, v₂, hget₂, hcon⟩)
    | none =>
      rw [hget₂, Option.none_or] at hlook
      exact h₁ (Or.inl ⟨id, v, hlook, hcon⟩)
  · simp only [State.union_abs, List.mem_append] at hA
    rcases hA with hA₁ | hA₂
    · exact h₁ (Or.inr ⟨A, hA₁, hcon⟩)
    · exact h₂ (Or.inr ⟨A, hA₂, hcon⟩)

private theorem State.not_containsLoanMut_union {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h₁ : ¬ Ω₁.containsLoanMut ℓ) (h₂ : ¬ Ω₂.containsLoanMut ℓ) :
    ¬ (Ω₁.union Ω₂).containsLoanMut ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.union_apply] at hlook
    cases hget₂ : Ω₂ id with
    | some v₂ =>
      rw [hget₂, Option.some_or, Option.some.injEq] at hlook
      subst hlook
      exact h₂ (Or.inl ⟨id, v₂, hget₂, hcon⟩)
    | none =>
      rw [hget₂, Option.none_or] at hlook
      exact h₁ (Or.inl ⟨id, v, hlook, hcon⟩)
  · simp only [State.union_abs, List.mem_append] at hA
    rcases hA with hA₁ | hA₂
    · exact h₁ (Or.inr ⟨A, hA₁, hcon⟩)
    · exact h₂ (Or.inr ⟨A, hA₂, hcon⟩)

private theorem State.not_containsBorrowMut_union {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h₁ : ¬ Ω₁.containsBorrowMut ℓ) (h₂ : ¬ Ω₂.containsBorrowMut ℓ) :
    ¬ (Ω₁.union Ω₂).containsBorrowMut ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.union_apply] at hlook
    cases hget₂ : Ω₂ id with
    | some v₂ =>
      rw [hget₂, Option.some_or, Option.some.injEq] at hlook
      subst hlook
      exact h₂ (Or.inl ⟨id, v₂, hget₂, hcon⟩)
    | none =>
      rw [hget₂, Option.none_or] at hlook
      exact h₁ (Or.inl ⟨id, v, hlook, hcon⟩)
  · simp only [State.union_abs, List.mem_append] at hA
    rcases hA with hA₁ | hA₂
    · exact h₁ (Or.inr ⟨A, hA₁, hcon⟩)
    · exact h₂ (Or.inr ⟨A, hA₂, hcon⟩)

private theorem State.not_containsLoanMut_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsLoanMut ℓ :=
  fun h => hfresh (State.containsLoan_of_containsLoanMut h)

private theorem State.not_containsBorrowMut_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowMut ℓ :=
  fun h => hfresh (State.containsLoan_of_containsBorrowMut h)

private theorem State.containsLoanShr_union_right {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h : Ω₂.containsLoanShr ℓ) : (Ω₁.union Ω₂).containsLoanShr ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAls⟩
  · exact Or.inl ⟨id, v, State.union_apply_of_right_some hid, hv⟩
  · exact Or.inr ⟨A, List.mem_append_right _ hA, hAls⟩

private theorem State.containsLoanMut_union_right {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h : Ω₂.containsLoanMut ℓ) : (Ω₁.union Ω₂).containsLoanMut ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAlm⟩
  · exact Or.inl ⟨id, v, State.union_apply_of_right_some hid, hv⟩
  · exact Or.inr ⟨A, List.mem_append_right _ hA, hAlm⟩

private theorem Val.containsLoan_of_containsBorrowShrRes {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | lit _ | bot | sym _ _ | ignored _ | loanMut _ _ => simp [Val.containsBorrowShrRes] at h
  | borrowShr ℓ' | borrowRes ℓ' =>
    simp [Val.containsBorrowShrRes] at h
    simp [Val.containsLoan, h]
  | left v _ | right v _ | borrowMut _ v =>
    simp only [Val.containsBorrowShrRes] at h
    simp [Val.containsLoan, ‹_ → _› h]
  | loanShr ℓ' v ih =>
    simp only [Val.containsBorrowShrRes] at h
    simp [Val.containsLoan, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    rcases h with h₀ | h₁ <;> simp [Val.containsLoan, *]

private theorem RegionAbs.containsLoan_of_containsBorrowShrRes {A : RegionAbs} {ℓ : Loan}
    (h : A.containsBorrowShrRes ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at h
  obtain ⟨v, hv, hb⟩ := h
  simp only [RegionAbs.containsLoan, List.any_eq_true]
  exact ⟨v, hv, Val.containsLoan_of_containsBorrowShrRes hb⟩

private theorem State.not_containsBorrowShrRes_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hid, hv⟩ | ⟨A, hA, hAb⟩)
  · exact hfresh (Or.inl ⟨id, v, hid, Val.containsLoan_of_containsBorrowShrRes hv⟩)
  · exact hfresh (Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsBorrowShrRes hAb⟩)

private theorem State.absCountBorrowMut_eq_zero_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : Ω.absCountBorrowMut ℓ = 0 := by
  simp only [State.absCountBorrowMut]
  have hall : ∀ A ∈ Ω.abs, A.countBorrowMut ℓ = 0 := by
    intro A hA
    apply Classical.byContradiction
    intro hne
    have hpos : 1 ≤ A.countBorrowMut ℓ := Nat.pos_of_ne_zero hne
    have hbm := RegionAbs.containsBorrowMut_iff_countBorrowMut_pos.mpr hpos
    exact hfresh (State.containsLoan_of_containsBorrowMut (Or.inr ⟨A, hA, hbm⟩))
  suffices hsum : ∀ L : List RegionAbs, (∀ A ∈ L, A.countBorrowMut ℓ = 0) →
      (L.map (RegionAbs.countBorrowMut ℓ)).sum = 0 from hsum Ω.abs hall
  intro L hL
  induction L with
  | nil => rfl
  | cons A As ih =>
    simp [hL A (List.mem_cons_self ..), ih (fun B hB => hL B (List.mem_cons_of_mem _ hB))]

private theorem State.AtMostOneBorrowMut.union_of_freshLoan {Ω₁ Ω₂ : State} {ℓ : Loan}
    (hfresh : Ω₁.FreshLoan ℓ) (hamo : Ω₂.AtMostOneBorrowMut ℓ) :
    (Ω₁.union Ω₂).AtMostOneBorrowMut ℓ := by
  have habs : (Ω₁.union Ω₂).absCountBorrowMut ℓ = Ω₂.absCountBorrowMut ℓ := by
    simp only [State.absCountBorrowMut, State.union_abs, List.map_append, List.sum_append]
    have hz := State.absCountBorrowMut_eq_zero_of_freshLoan hfresh
    simp only [State.absCountBorrowMut] at hz
    omega
  have hno₁ : ∀ id v, Ω₁ id = some v → v.containsBorrowMut ℓ = Bool.false := by
    intro id v hid
    cases hb : v.containsBorrowMut ℓ
    · rfl
    · exact False.elim (hfresh (State.containsLoan_of_containsBorrowMut (Or.inl ⟨id, v, hid, hb⟩)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id v hlook
    simp only [State.union_apply] at hlook
    cases hget₂ : Ω₂ id with
    | some v₂ =>
      rw [hget₂, Option.some_or, Option.some.injEq] at hlook
      subst hlook
      exact hamo.1 id v₂ hget₂
    | none =>
      rw [hget₂, Option.none_or] at hlook
      rw [Val.countBorrowMut_eq_zero_of_containsBorrowMut_false (hno₁ id v hlook)]
      omega
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hb₁
    simp only [State.union_apply] at h₁ h₂
    cases hget₁ : Ω₂ id₁ with
    | none =>
      rw [hget₁, Option.none_or] at h₁
      rw [hno₁ id₁ v₁ h₁] at hb₁; cases hb₁
    | some w₁ =>
      rw [hget₁, Option.some_or, Option.some.injEq] at h₁
      subst h₁
      cases hget₂ : Ω₂ id₂ with
      | none =>
        rw [hget₂, Option.none_or] at h₂
        exact hno₁ id₂ v₂ h₂
      | some w₂ =>
        rw [hget₂, Option.some_or, Option.some.injEq] at h₂
        subst h₂
        exact hamo.2.1 id₁ id₂ w₁ w₂ hne hget₁ hget₂ hb₁
  · rw [habs]; exact hamo.2.2.1
  · rintro ⟨⟨id, v, hlook, hb⟩, hcnt⟩
    rw [habs] at hcnt
    simp only [State.union_apply] at hlook
    cases hget₂ : Ω₂ id with
    | none =>
      rw [hget₂, Option.none_or] at hlook
      rw [hno₁ id v hlook] at hb; cases hb
    | some v₂ =>
      rw [hget₂, Option.some_or, Option.some.injEq] at hlook
      subst hlook
      exact hamo.2.2.2 ⟨⟨id, v₂, hget₂, hb⟩, hcnt⟩

private theorem State.ValidSubstLoan.union_of_freshLoan {Ω₁ Ω₂ : State} {ℓ : Loan}
    (hfresh : Ω₁.FreshLoan ℓ) (hval : Ω₂.ValidSubstLoan ℓ) :
    (Ω₁.union Ω₂).ValidSubstLoan ℓ := by
  rcases hval with ⟨hlm, hamo, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · exact Or.inl ⟨State.containsLoanMut_union_right hlm,
      hamo.union_of_freshLoan hfresh,
      State.not_containsLoanShr_union (State.not_containsLoanShr_of_freshLoan hfresh) hnls,
      State.not_containsBorrowShrRes_union (State.not_containsBorrowShrRes_of_freshLoan hfresh) hnbr⟩
  · exact Or.inr ⟨State.containsLoanShr_union_right hls,
      State.not_containsLoanMut_union (State.not_containsLoanMut_of_freshLoan hfresh) hnlm,
      State.not_containsBorrowMut_union (State.not_containsBorrowMut_of_freshLoan hfresh) hnbm⟩

private theorem State.uniqueAbsAt_union_right {Ω₁ Ω₂ : State} {absId : AbsId}
    (hfresh : Ω₁.FreshAbsId absId) :
    (Ω₁.union Ω₂).UniqueAbsAt absId ↔ Ω₂.UniqueAbsAt absId := by
  simp only [State.UniqueAbsAt, State.union_abs, List.countP_append]
  have hzero : Ω₁.abs.countP (fun B => B.absId == absId) = 0 := by
    rw [List.countP_eq_zero]
    intro B hB
    simp only [beq_iff_eq]
    intro hEq
    exact hfresh ⟨B, hB, hEq⟩
  omega

private theorem State.containsAbsId_of_lookup_absId? {Ω : State} {h : Hole} {v : Val} {a : AbsId}
    (hlook : Ω.lookup h = some v) (ha : h.absId? = some a) :
    Ω.containsAbsId a := by
  induction h generalizing v with
  | id _ => simp [Hole.absId?] at ha
  | abs a' idx =>
    simp only [Hole.absId?, Option.some.injEq] at ha
    subst ha
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? a' with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [State.findAbs?] at hfind
      obtain ⟨hprop, _⟩ := List.find?_eq_some_iff_append.mp hfind
      exact ⟨A, List.mem_of_find?_eq_some hfind, beq_iff_eq.mp hprop⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; exact ih hp ha
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; exact ih hp ha
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hp; exact ih hp ha
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hp; exact ih hp ha
    · split at hlook <;> try contradiction
      rename_i ℓ u₀ hp; exact ih hp ha
    · split at hlook <;> try contradiction
      rename_i ℓ u₀ hp; exact ih hp ha

private theorem Hole.uniqueAbsIn_union_right {Ω₁ Ω₂ : State} (hdisj : Ω₁.Disjoint Ω₂)
    {h : Hole} {v : Val} (hlook : Ω₂.lookup h = some v) :
    h.UniqueAbsIn (Ω₁.union Ω₂) ↔ h.UniqueAbsIn Ω₂ := by
  unfold Hole.UniqueAbsIn
  cases ha : h.absId? with
  | none => exact Iff.rfl
  | some a =>
    rcases hdisj.2 a with hf | h₂
    · exact State.uniqueAbsAt_union_right hf
    · exact False.elim (h₂ (State.containsAbsId_of_lookup_absId? hlook ha))

private theorem Hole.uniqueAbsIn_frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f Ω_a : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f) {h : Hole} (huniq : h.UniqueAbsIn Ω_a) :
    (h.applySubst sub).UniqueAbsIn (Ω_f.union (Ω_a.applySubst sub)) := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  rw [Hole.absId?_applySubst]
  cases ha : h.absId? with
  | none => trivial
  | some a =>
    rw [ha] at huniq
    simp only [Option.map_some]
    rw [State.uniqueAbsAt_union_right (havoid.freshAbsId a)]
    exact (State.uniqueAbsAt_applySubst havoid.inj Ω_a a).mpr huniq

private theorem SharedReborrowVal.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {Ω_a : State} {v v_k v_f : Val} (h : SharedReborrowVal Ω_a v v_k v_f) :
    SharedReborrowVal (Ω_f.union (Ω_a.applySubst sub))
      (v.applySubst sub) (v_k.applySubst sub) (v_f.applySubst sub) := by
  have hinj := havoid.inj
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ => exact .borrowShr (sub.loan ℓ)
  | sym hplain hfresh hsize hty =>
    exact .sym (by simpa using hplain)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst hinj))
      (by simpa using hsize) (by simp [hty])
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | @pair a a_k a_f b b_k b_f _ _ hdisj ih₁ ih₂ =>
    refine .pair ih₁ ih₂ (fun σ' => ?_)
    by_cases hcon : (a_f.applySubst sub).containsSym σ' = Bool.true
    · obtain ⟨σ, rfl, hσ⟩ := Val.containsSym_of_applySubst hcon
      rcases hdisj σ with h₁ | h₂
      · rw [h₁] at hσ; cases hσ
      · right; rwa [Val.containsSym_applySubst hinj.sym]
    · left; exact Bool.not_eq_true _ |>.mp hcon
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_fresh _ ih => exact .loanShr_fresh ih

private theorem RewriteBorrowShr.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {ℓ₀ ℓ₁ : Loan} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω_a Ω_b)
    (hdom : ∀ x : Var, Ω_a (.var x) = none ↔ Ω_l (.var x) = none) :
    RewriteBorrowShr (sub.loan ℓ₀) (sub.loan ℓ₁)
      (Ω_f.union (Ω_a.applySubst sub)) (Ω_f.union (Ω_b.applySubst sub)) := by
  have hinj := havoid.inj
  induction hrew with
  | refl => exact .refl _
  | @step Ω_mid Ω_next h hprev hlook hupd huniq ih =>
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hprev.eq_none_iff (.var x)).symm.trans (hdom x)
    have hdisj := havoid.disjoint hdom_mid
    have hlook_sub : (Ω_mid.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowShr (sub.loan ℓ₀)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub := State.update_applySubst hinj hupd
    exact .step ih (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)

private theorem RewriteBorrowShrRes.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {ℓ₀ ℓ₁ : Loan} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω_a Ω_b)
    (hdom : ∀ x : Var, Ω_a (.var x) = none ↔ Ω_l (.var x) = none) :
    RewriteBorrowShrRes (sub.loan ℓ₀) (sub.loan ℓ₁)
      (Ω_f.union (Ω_a.applySubst sub)) (Ω_f.union (Ω_b.applySubst sub)) := by
  have hinj := havoid.inj
  induction hrew with
  | refl => exact .refl _
  | @stepShr Ω_mid Ω_next h hprev hlook hupd huniq ih =>
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hprev.eq_none_iff (.var x)).symm.trans (hdom x)
    have hdisj := havoid.disjoint hdom_mid
    have hlook_sub : (Ω_mid.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowShr (sub.loan ℓ₀)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub := State.update_applySubst hinj hupd
    exact .stepShr ih (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)
  | @stepRes Ω_mid Ω_next h hprev hlook hupd huniq ih =>
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hprev.eq_none_iff (.var x)).symm.trans (hdom x)
    have hdisj := havoid.disjoint hdom_mid
    have hlook_sub : (Ω_mid.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowRes (sub.loan ℓ₀)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub := State.update_applySubst hinj hupd
    exact .stepRes ih (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)

theorem StateRel.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {Ω₁ Ω₂ : State} (hrel : StateRel Ω₁ Ω₂)
    (hdom : ∀ x : Var, Ω₁ (.var x) = none ↔ Ω_l (.var x) = none) :
    StateRel (Ω_f.union (Ω₁.applySubst sub)) (Ω_f.union (Ω₂.applySubst sub)) := by
  have hinj := havoid.inj
  induction hrel with
  | refl Ω =>
    exact StateRel.refl _
  | @trans Ω_a Ω_mid Ω_b h₁ _ ih₁ ih₂ =>
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (h₁.var_eq_none_iff x).symm.trans (hdom x)
    exact StateRel.trans (ih₁ hdom) (ih₂ hdom_mid)
  | @toSymbolic Ω_a Ω_b h v σ τ hlook hplain hfresh hupd hsize hty huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.sym (sub.sym σ) τ) =
        some (Ω_b.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfresh_u := State.FreshSym.union (havoid.freshSym σ) (hfresh.applySubst hinj)
    exact StateRel.toSymbolic hlook_u (by simp [hplain]) hfresh_u hupd_u (by simp [hsize]) (by simp [hty])
      (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)
  | @moveValue Ω_a Ω_mid h v u τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.bot τ) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfresh_sub : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfresh] using Ω_mid.applySubst_apply hinj (.unnamed u)
    have hfresh_u : (Ω_f.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfresh_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.moveValue hlook_u (by simp [hnoOuter]) (by simp [hnotInBor]) (by simp [hnotInAbs])
      hupd_u hfresh_u (by simp [hsize])
  | @toAbs Ω_a u v As hlook htoAbs hnodup hfresh =>
    have hlook_sub : (Ω_a.applySubst sub) (.unnamed (sub.unnamed u)) = some (v.applySubst sub) := by
      simpa [IdSubst.applyIdent, hlook] using Ω_a.applySubst_apply hinj (.unnamed u)
    have hlook_u : (Ω_f.union (Ω_a.applySubst sub)) (.unnamed (sub.unnamed u)) = some (v.applySubst sub) :=
      State.union_apply_of_right_some hlook_sub
    rw [State.applySubst_pushAbsList, State.applySubst_erase hinj, IdSubst.applyIdent,
      State.union_pushAbsList_right, State.union_erase_right (havoid.freshUnnamed u)]
    refine StateRel.toAbs hlook_u (htoAbs.applySubst hinj) ?_ ?_
    · have hcomp : RegionAbs.absId ∘ RegionAbs.applySubst sub = sub.absId ∘ RegionAbs.absId := rfl
      rw [List.map_map, hcomp, ← List.map_map]
      exact nodup_map_of_injective hinj.absId hnodup
    · intro A' hA'
      rw [List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      exact State.FreshAbsId.union (havoid.freshAbsId A.absId) ((hfresh A hA).applySubst hinj)
  | @mergeAbs Ω_a A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hA₀_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A₀.absId) = some (A₀.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA₀]; rfl
    have hA₁_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A₁.absId) = some (A₁.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA₁]; rfl
    have hA₀_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A₀.applySubst sub).absId = some (A₀.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A₀.absId)]
      exact hA₀_sub
    have hA₁_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A₁.applySubst sub).absId = some (A₁.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A₁.absId)]
      exact hA₁_sub
    have huniq₀_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A₀.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A₀.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A₀.absId).mpr huniq₀
    have huniq₁_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A₁.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A₁.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A₁.absId).mpr huniq₁
    have hrem_eq :
        (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId) =
          Ω_f.union (((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).applySubst sub) := by
      rw [RegionAbs.applySubst_absId, RegionAbs.applySubst_absId,
        State.union_removeAbs_right (havoid.freshAbsId A₀.absId),
        State.union_removeAbs_right (havoid.freshAbsId A₁.absId),
        State.applySubst_removeAbs hinj.absId, State.applySubst_removeAbs hinj.absId]
    have hfreshAbs_u :
        (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshAbsId
          (A.applySubst sub).absId := by
      rw [hrem_eq, RegionAbs.applySubst_absId]
      exact State.FreshAbsId.union (havoid.freshAbsId A.absId) (hfreshAbs.applySubst hinj)
    have hnoDupShr_u : ∀ ℓ' : Loan,
        (A₁.applySubst sub).containsBorrowShrRes ℓ' = Bool.true →
        (A.applySubst sub).containsBorrowShrRes ℓ' = Bool.false →
          ¬ (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).containsLoanShr ℓ' := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hb₁⟩ := RegionAbs.containsBorrowShrRes_of_applySubst h₁
      rw [RegionAbs.containsBorrowShrRes_applySubst hinj.loan] at h₂
      rw [hrem_eq]
      exact State.not_containsLoanShr_union
        (State.not_containsLoanShr_of_freshLoan (havoid.freshLoan ℓ))
        (State.not_containsLoanShr_applySubst hinj (hnoDupShr ℓ hb₁ h₂))
    have hnoDupMut_u : ∀ ℓ' : Loan,
        (A₀.applySubst sub).containsLoanMut ℓ' = Bool.true →
        (A.applySubst sub).containsLoanMut ℓ' = Bool.false →
          (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshLoan ℓ' ∧
          (A.applySubst sub).containsLoan ℓ' = Bool.false := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hlm₀⟩ := RegionAbs.containsLoanMut_of_applySubst h₁
      rw [RegionAbs.containsLoanMut_applySubst hinj.loan] at h₂
      obtain ⟨hf, hA⟩ := hnoDupMut ℓ hlm₀ h₂
      rw [hrem_eq]
      exact ⟨State.FreshLoan.union (havoid.freshLoan ℓ) (hf.applySubst hinj),
        by rwa [RegionAbs.containsLoan_applySubst hinj.loan]⟩
    rw [State.applySubst_pushAbs, State.applySubst_removeAbs hinj.absId, State.applySubst_removeAbs hinj.absId,
      State.union_pushAbs_right,
      ← State.union_removeAbs_right (havoid.freshAbsId A₁.absId),
      ← State.union_removeAbs_right (havoid.freshAbsId A₀.absId)]
    exact StateRel.mergeAbs hA₀_u hA₁_u (fun h => hne (hinj.absId h)) (hmerge.applySubst sub)
      huniq₀_u huniq₁_u hfreshAbs_u hnoDupShr_u hnoDupMut_u
  | @clearAbs Ω_a A hA hempty huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId, ← State.union_removeAbs_right (havoid.freshAbsId A.absId)]
    exact StateRel.clearAbs hA_u (by simp [RegionAbs.applySubst, hempty]) huniq_u
  | @freshMutLoan Ω_a Ω_mid h v ℓ τ u hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.loanMut (sub.loan ℓ) τ) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (havoid.freshLoan ℓ) (hfreshLoan.applySubst hinj)
    have hfreshAnon_sub : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_mid.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.freshMutLoan hlook_u hfreshLoan_u hupd_u hfreshAnon_u (by simp [hsize])
      (by simp [hnotInShr]) (by simp [hnotInAbs])
  | @freshSharedLoan Ω_a Ω_b h v ℓ hlook hfreshLoan hupd hnotLoanShr huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.loanShr (sub.loan ℓ) (v.applySubst sub)) =
        some (Ω_b.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (havoid.freshLoan ℓ) (hfreshLoan.applySubst hinj)
    have hnotLoanShr_u : ∀ ℓ₀ w, v.applySubst sub ≠ .loanShr ℓ₀ w := by
      intro ℓ₀ w heq; cases v <;> simp [Val.applySubst] at heq; exact hnotLoanShr _ _ rfl
    exact StateRel.freshSharedLoan hlook_u hfreshLoan_u hupd_u hnotLoanShr_u
      (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)
  | @reborrowMutBorrow Ω_a Ω_mid h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowMut (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.borrowMut (sub.loan ℓ₁) (v.applySubst sub)) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (havoid.freshLoan ℓ₁) (hfreshLoan.applySubst hinj)
    have hfreshAnon_sub : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_mid.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.reborrowMutBorrow hlook_u hfreshLoan_u hupd_u hfreshAnon_u (by simp [hsize])
      (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)
  | @freshSharedBorrow Ω_a h ℓ v u hlook hfreshAnon =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hfreshAnon_sub : (Ω_a.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_a.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_a.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.freshSharedBorrow hlook_u hfreshAnon_u
  | @reborrowSharedLoan Ω_a Ω_mid Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h_loan.applySubst sub)
        (.loanShr (sub.loan ℓ₁) (v_fresh.applySubst sub)) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (havoid.freshLoan ℓ₁) (hfreshLoan.applySubst hinj)
    have hfreshAbs_u := State.FreshAbsId.union (havoid.freshAbsId absId) (hfreshAbs.applySubst hinj)
    have hnoLoanShr_u := State.not_containsLoanShr_union
      (State.not_containsLoanShr_of_freshLoan (havoid.freshLoan ℓ₀))
      (State.not_containsLoanShr_applySubst hinj hnoLoanShr)
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (State.update_eq_none_iff hlook hupd (.var x)).trans (hdom x)
    have hrew_u := hrew.frame_applySubst_of_avoids havoid hdom_mid
    have hnoMut_u : Ω_f.union (Ω_mid.applySubst sub) = Ω_f.union (Ω_end.applySubst sub) ∨
        (¬ (Ω_f.union (Ω_end.applySubst sub)).containsBorrowShrRes (sub.loan ℓ₀) →
          (Ω_f.union (Ω_end.applySubst sub)).FreshLoan (sub.loan ℓ₀)) := by
      rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor_u
        have hnoBor_end : ¬ Ω_end.containsBorrowShrRes ℓ₀ := by
          intro hb
          have hb_sub : (Ω_end.applySubst sub).containsBorrowShrRes (sub.loan ℓ₀) :=
            (Ω_end.containsBorrowShrRes_applySubst_iff hinj ℓ₀).mpr hb
          apply hnoBor_u
          rcases hb_sub with ⟨id, w, hid, hw⟩ | ⟨B, hB, hBw⟩
          · exact Or.inl ⟨id, w, State.union_apply_of_right_some hid, hw⟩
          · exact Or.inr ⟨B, List.mem_append_right _ hB, hBw⟩
        exact State.FreshLoan.union (havoid.freshLoan ℓ₀) ((hfn hnoBor_end).applySubst hinj)
    have hnodupInner_u : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]
      exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner_u : ∀ Ω_c', (Ω_f.union (Ω_a.applySubst sub)).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      have hupd_c_u := State.update_union_right hdisj hlook_sub hupd_c_sub
      rw [hupd_c_u] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      exact ⟨State.not_containsLoanShr_union
          (State.not_containsLoanShr_of_freshLoan (havoid.freshLoan ℓ_in))
          (State.not_containsLoanShr_applySubst hinj h₁),
        State.not_containsLoanMut_union
          (State.not_containsLoanMut_of_freshLoan (havoid.freshLoan ℓ_in))
          (State.not_containsLoanMut_applySubst hinj h₂),
        State.not_containsBorrowMut_union
          (State.not_containsBorrowMut_of_freshLoan (havoid.freshLoan ℓ_in))
          (State.not_containsBorrowMut_applySubst hinj h₃)⟩
    rw [State.applySubst_pushAbs, State.union_pushAbs_right]
    exact StateRel.reborrowSharedLoan hlook_u (hpart.frame_applySubst_of_avoids havoid)
      hfreshLoan_u hfreshAbs_u hupd_u hnoLoanShr_u hrew_u
      hnoMut_u hnodupInner_u huniqInner_u
      (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)
  | @absEndSharedLoan Ω_a Ω_b h ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (v.applySubst sub) =
        some (Ω_b.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hnoBor_u := State.not_containsBorrowShrRes_union
      (State.not_containsBorrowShrRes_of_not_containsAnyBorrow havoid.noBorrow (sub.loan ℓ))
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
    have hfreshLoan_u := State.FreshLoan.union (havoid.freshLoan ℓ) (hfreshLoan.applySubst hinj)
    exact StateRel.absEndSharedLoan (by simp [hinAbs]) hlook_u hnoBor_u hupd_u hfreshLoan_u
      (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)
  | @absEndDupSharedBorrow Ω_a A ℓ pre suf hA hvals hloan huniq =>
    have hdisj := havoid.disjoint hdom
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.borrowShr (sub.loan ℓ), .borrowShr (sub.loan ℓ)] ++
        suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, Val.applySubst]
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hloan_u : ∃ h_l' v_l', (Ω_f.union (Ω_a.applySubst sub)).lookup h_l' = some (.loanShr (sub.loan ℓ) v_l') :=
      ⟨h_l.applySubst sub, v_l.applySubst sub,
        State.lookup_union_right hdisj (State.lookup_applySubst_of_eq hinj hlook_l)⟩
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRel.absEndDupSharedBorrow hA_u hvals' hloan_u huniq_u
    simpa [RegionAbs.applySubst, Val.applySubst, List.map_append] using hstep
  | @reborrowSharedBorrow Ω_a Ω_mid Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub : (Ω_a.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hloan]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h_loan.applySubst sub)
        (.loanShr (sub.loan ℓ₀) (v_keep.applySubst sub)) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hloan_u := State.lookup_union_right hdisj hloan_sub
    have hupd_u := State.update_union_right hdisj hloan_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (havoid.freshLoan ℓ₁) (hfreshLoan.applySubst hinj)
    have hfreshAbs_u := State.FreshAbsId.union (havoid.freshAbsId absId) (hfreshAbs.applySubst hinj)
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (State.update_eq_none_iff hloan hupd (.var x)).trans (hdom x)
    have hrew_u := hrew.frame_applySubst_of_avoids havoid hdom_mid
    have hnodupInner_u : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]
      exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner_u : ∀ Ω_c', (Ω_f.union (Ω_a.applySubst sub)).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      have hupd_c_u := State.update_union_right hdisj hloan_sub hupd_c_sub
      rw [hupd_c_u] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      exact ⟨State.not_containsLoanShr_union
          (State.not_containsLoanShr_of_freshLoan (havoid.freshLoan ℓ_in))
          (State.not_containsLoanShr_applySubst hinj h₁),
        State.not_containsLoanMut_union
          (State.not_containsLoanMut_of_freshLoan (havoid.freshLoan ℓ_in))
          (State.not_containsLoanMut_applySubst hinj h₂),
        State.not_containsBorrowMut_union
          (State.not_containsBorrowMut_of_freshLoan (havoid.freshLoan ℓ_in))
          (State.not_containsBorrowMut_applySubst hinj h₃)⟩
    rw [State.applySubst_pushAbs, State.union_pushAbs_right]
    exact StateRel.reborrowSharedBorrow hloan_u (hpart.frame_applySubst_of_avoids havoid)
      hfreshLoan_u hfreshAbs_u hupd_u hrew_u hnodupInner_u huniqInner_u
      (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)
  | @splitSharedLoan Ω_a Ω_mid Ω_end h_loan ℓ₀ ℓ₁ v hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h_loan.applySubst sub)
        (.loanShr (sub.loan ℓ₀) (.loanShr (sub.loan ℓ₁) (v.applySubst sub))) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (havoid.freshLoan ℓ₁) (hfreshLoan.applySubst hinj)
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (State.update_eq_none_iff hlook hupd (.var x)).trans (hdom x)
    have hrew_u := hrew.frame_applySubst_of_avoids havoid hdom_mid
    have hnoInner_u :
        (v.applySubst sub).containsLoanShr (sub.loan ℓ₀) = Bool.false ∧
        (v.applySubst sub).containsLoanMut (sub.loan ℓ₀) = Bool.false ∧
        (v.applySubst sub).containsBorrowMut (sub.loan ℓ₀) = Bool.false := by
      rw [Val.containsLoanShr_applySubst hinj.loan, Val.containsLoanMut_applySubst hinj.loan,
        Val.containsBorrowMut_applySubst hinj.loan]
      exact hnoInner
    have hnoOuter_u : ∀ Ω_c', (Ω_f.union (Ω_a.applySubst sub)).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ¬ Ω_c'.containsLoanShr (sub.loan ℓ₀) ∧ ¬ Ω_c'.containsLoanMut (sub.loan ℓ₀) ∧
        ¬ Ω_c'.containsBorrowMut (sub.loan ℓ₀) := by
      intro Ω_c' hupd_c'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      have hupd_c_u := State.update_union_right hdisj hlook_sub hupd_c_sub
      rw [hupd_c_u] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := hnoOuter Ω_c hupd_c
      exact ⟨State.not_containsLoanShr_union
          (State.not_containsLoanShr_of_freshLoan (havoid.freshLoan ℓ₀))
          (State.not_containsLoanShr_applySubst hinj h₁),
        State.not_containsLoanMut_union
          (State.not_containsLoanMut_of_freshLoan (havoid.freshLoan ℓ₀))
          (State.not_containsLoanMut_applySubst hinj h₂),
        State.not_containsBorrowMut_union
          (State.not_containsBorrowMut_of_freshLoan (havoid.freshLoan ℓ₀))
          (State.not_containsBorrowMut_applySubst hinj h₃)⟩
    exact StateRel.splitSharedLoan (by simp [hinShr]) hlook_u hfreshLoan_u hupd_u
      hnoInner_u hnoOuter_u hrew_u (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)
  | @absClearValue Ω_a A v pre suf hA hplain hvals huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [v.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals]
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRel.absClearValue hA_u (by simp [hplain]) hvals' huniq_u
    simpa [RegionAbs.applySubst, List.map_append] using hstep
  | @absDeconstructPair Ω_a A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.pair (v₀.applySubst sub) (v₁.applySubst sub)] ++
        suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, Val.applySubst]
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRel.absDeconstructPair hA_u hvals' (by simp [hplain₀]) (by simp [hplain₁]) huniq_u
    simpa [RegionAbs.applySubst, List.map_append] using hstep
  | @absDeconstructSum Ω_a A w v τ pre suf hA hw hvals hplain huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hw' : w.applySubst sub = .left (v.applySubst sub) τ ∨
        w.applySubst sub = .right (v.applySubst sub) τ := by
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [w.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals]
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRel.absDeconstructSum hA_u hw' hvals' (by simp [hplain]) huniq_u
    simpa [RegionAbs.applySubst, List.map_append] using hstep
  | @anonValue Ω_a u v hfreshAnon hclear =>
    have hfreshAnon_sub : (Ω_a.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_a.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_a.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.anonValue hfreshAnon_u (by simp [hclear])
  | @absPerm Ω_a A vals' hA hperm huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    exact StateRel.absPerm hA_u (hperm.map (Val.applySubst sub)) huniq_u
  | @substLoan Ω_a ℓ_new ℓ_old hfresh hvalid =>
    rw [← State.substLoan_applySubst hinj, ← State.union_substLoan_right (havoid.freshLoan ℓ_old)]
    exact StateRel.substLoan
      (State.FreshLoan.union (havoid.freshLoan ℓ_new) (hfresh.applySubst hinj))
      ((hvalid.applySubst hinj).union_of_freshLoan (havoid.freshLoan ℓ_old))

/-- **Lemma D.3 (Frame Rule for `StateRel`, left-union form)**:
    If `StateRel Ω_l Ω_r` and `LeFramable Ω_l Ω_r Ω_f`, then
    `StateRel (Ω_f.union Ω_l) (Ω_f.union Ω_r)`. -/
theorem StateRel.frame_left {Ω_l Ω_r Ω_f : State}
    (hrel : StateRel Ω_l Ω_r) (hframe : LeFramable Ω_l Ω_r Ω_f) :
    StateRel (Ω_f.union Ω_l) (Ω_f.union Ω_r) := by
  have havoid := SubstAvoidsFrame.of_leFramable hframe
  have h := StateRel.frame_applySubst_of_avoids havoid hrel (fun _ => Iff.rfl)
  simpa using h

/-- **Lemma D.3 (Frame Rule for `StateRel`, right-union form when `Ω_f.abs = []`)**:
    If `StateRel Ω_l Ω_r`, `LeFramable Ω_l Ω_r Ω_f`, and `Ω_f.abs = []`, then
    `StateRel (Ω_l.union Ω_f) (Ω_r.union Ω_f)`. -/
theorem StateRel.frame {Ω_l Ω_r Ω_f : State}
    (hrel : StateRel Ω_l Ω_r) (hframe : LeFramable Ω_l Ω_r Ω_f) (habs : Ω_f.abs = []) :
    StateRel (Ω_l.union Ω_f) (Ω_r.union Ω_f) := by
  rw [State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_left.1 id).symm) (Or.inr habs),
      State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_right.1 id).symm) (Or.inr habs)]
  exact StateRel.frame_left hrel hframe

/-! ## Part 4B: Frame Rules for Place Resolution, Expression Evaluation, Reorganization, and Statements (Lemma D.4) -/

theorem State.inDom_union_right {Ω₁ Ω₂ : State} {x : Var} (h : Ω₂.inDom x) :
    (Ω₁.union Ω₂).inDom x := by
  simp only [State.inDom, Option.isSome_iff_exists] at h ⊢
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by simp [hv]⟩

theorem State.inDom_union_left {Ω₁ Ω₂ : State} (hdisj : Ω₁.Disjoint Ω₂) {x : Var}
    (h : Ω₁.inDom x) :
    (Ω₁.union Ω₂).inDom x := by
  simp only [State.inDom, Option.isSome_iff_exists] at h ⊢
  obtain ⟨v, hv⟩ := h
  rcases hdisj.1 (.var x) with h₁ | h₂
  · rw [hv] at h₁; contradiction
  · exact ⟨v, by simp [hv, h₂]⟩

/-- **Lemma D.4 (Frame Rule for `ResolvePlace`, left-union form)**:
    If `Ω_f.Disjoint Ω` and `ResolvePlace Ω k p h`, then `ResolvePlace (Ω_f.union Ω) k p h`. -/
theorem ResolvePlace.frame_left {Ω Ω_f : State} (hdisj : Ω_f.Disjoint Ω)
    {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ResolvePlace (Ω_f.union Ω) k p h := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => ResolvePlace (Ω_f.union Ω) k p h)
    (fun k p h _ => ResolvePlaceIn (Ω_f.union Ω) k p h)
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base (State.inDom_union_right hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_union_right hdisj hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_union_right hdisj hlook) hfst
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_union_right hdisj hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_union_right hdisj hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_union_right hdisj hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_union_right hdisj hlook) (State.lookup_union_right hdisj hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_union_right hdisj hlook)

/-- **Lemma D.4 (Frame Rule for `ResolvePlaceIn`, left-union form)**:
    If `Ω_f.Disjoint Ω` and `ResolvePlaceIn Ω k p h`, then `ResolvePlaceIn (Ω_f.union Ω) k p h`. -/
theorem ResolvePlaceIn.frame_left {Ω Ω_f : State} (hdisj : Ω_f.Disjoint Ω)
    {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlaceIn Ω k p h) :
    ResolvePlaceIn (Ω_f.union Ω) k p h := by
  refine @ResolvePlaceIn.rec Ω
    (fun k p h _ => ResolvePlace (Ω_f.union Ω) k p h)
    (fun k p h _ => ResolvePlaceIn (Ω_f.union Ω) k p h)
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base (State.inDom_union_right hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_union_right hdisj hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_union_right hdisj hlook) hfst
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_union_right hdisj hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_union_right hdisj hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_union_right hdisj hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_union_right hdisj hlook) (State.lookup_union_right hdisj hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_union_right hdisj hlook)

/-- **Lemma D.4 (Frame Rule for `ResolvePlace`, right-union form)**:
    If `Ω_f.Disjoint Ω` and `ResolvePlace Ω k p h`, then `ResolvePlace (Ω.union Ω_f) k p h`. -/
theorem ResolvePlace.frame {Ω Ω_f : State} (hdisj : Ω_f.Disjoint Ω)
    {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ResolvePlace (Ω.union Ω_f) k p h := by
  have hdisj' := hdisj.symm
  refine @ResolvePlace.rec Ω
    (fun k p h _ => ResolvePlace (Ω.union Ω_f) k p h)
    (fun k p h _ => ResolvePlaceIn (Ω.union Ω_f) k p h)
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base (State.inDom_union_left hdisj' hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_union_left hdisj' hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_union_left hdisj' hlook) hfst
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_union_left hdisj' hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_union_left hdisj' hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_union_left hdisj' hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_union_left hdisj' hlook) (State.lookup_union_left hdisj' hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_union_left hdisj' hlook)

/-- **Lemma D.4 (Frame Rule for `ResolvePlaceIn`, right-union form)**:
    If `Ω_f.Disjoint Ω` and `ResolvePlaceIn Ω k p h`, then `ResolvePlaceIn (Ω.union Ω_f) k p h`. -/
theorem ResolvePlaceIn.frame {Ω Ω_f : State} (hdisj : Ω_f.Disjoint Ω)
    {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlaceIn Ω k p h) :
    ResolvePlaceIn (Ω.union Ω_f) k p h := by
  have hdisj' := hdisj.symm
  refine @ResolvePlaceIn.rec Ω
    (fun k p h _ => ResolvePlace (Ω.union Ω_f) k p h)
    (fun k p h _ => ResolvePlaceIn (Ω.union Ω_f) k p h)
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base (State.inDom_union_left hdisj' hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_union_left hdisj' hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_union_left hdisj' hlook) hfst
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_union_left hdisj' hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_union_left hdisj' hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_union_left hdisj' hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_union_left hdisj' hlook) (State.lookup_union_left hdisj' hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_union_left hdisj' hlook)

/-- **Lemma D.4 (Frame Rule for `ReadPlace`, left-union form)**:
    If `Ω_f.Disjoint Ω` and `ReadPlace Ω k p v`, then `ReadPlace (Ω_f.union Ω) k p v`. -/
theorem ReadPlace.frame_left {Ω Ω_f : State} (hdisj : Ω_f.Disjoint Ω)
    {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace Ω k p v) :
    ReadPlace (Ω_f.union Ω) k p v := by
  rcases hread with ⟨hres, hlook, hsize⟩
  exact ReadPlace.mk (hres.frame_left hdisj) (State.lookup_union_right hdisj hlook) hsize

/-- **Lemma D.4 (Frame Rule for `ReadPlace`, right-union form)**:
    If `Ω_f.Disjoint Ω` and `ReadPlace Ω k p v`, then `ReadPlace (Ω.union Ω_f) k p v`. -/
theorem ReadPlace.frame {Ω Ω_f : State} (hdisj : Ω_f.Disjoint Ω)
    {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace Ω k p v) :
    ReadPlace (Ω.union Ω_f) k p v := by
  rcases hread with ⟨hres, hlook, hsize⟩
  exact ReadPlace.mk (hres.frame hdisj) (State.lookup_union_left hdisj.symm hlook) hsize

/-- **Lemma D.4 (Frame Rule for `CopyVal`, left-union form)**:
    If `CopyVal m Ω v v'` and all symbolic values in `v'` are fresh in `Ω_f`, then
    `CopyVal m (Ω_f.union Ω) v v'`. -/
theorem CopyVal.frame_left {m : SymMode} {Ω Ω_f : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v')
    (hfresh : ∀ σ : SymId, v'.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    CopyVal m (Ω_f.union Ω) v v' := by
  induction hcopy with
  | scalar l => exact CopyVal.scalar l
  | sharedBorrow ℓ => exact CopyVal.sharedBorrow ℓ
  | sharedLoan _ ih => exact CopyVal.sharedLoan (ih hfresh)
  | sumLeft _ ih =>
    exact CopyVal.sumLeft (ih (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | sumRight _ ih =>
    exact CopyVal.sumRight (ih (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | pair _ _ hdisj ih₀ ih₁ =>
    exact CopyVal.pair
      (ih₀ (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
      (ih₁ (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
      hdisj
  | @sym σ σ' τ hm hfreshΩ =>
    exact CopyVal.sym hm (State.FreshSym.union (hfresh σ' (by simp [Val.containsSym])) hfreshΩ)

/-- **Lemma D.4 (Frame Rule for `CopyVal`, right-union form)**:
    If `CopyVal m Ω v v'` and all symbolic values in `v'` are fresh in `Ω_f`, then
    `CopyVal m (Ω.union Ω_f) v v'`. -/
theorem CopyVal.frame {m : SymMode} {Ω Ω_f : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v')
    (hfresh : ∀ σ : SymId, v'.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    CopyVal m (Ω.union Ω_f) v v' := by
  induction hcopy with
  | scalar l => exact CopyVal.scalar l
  | sharedBorrow ℓ => exact CopyVal.sharedBorrow ℓ
  | sharedLoan _ ih => exact CopyVal.sharedLoan (ih hfresh)
  | sumLeft _ ih =>
    exact CopyVal.sumLeft (ih (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | sumRight _ ih =>
    exact CopyVal.sumRight (ih (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | pair _ _ hdisj ih₀ ih₁ =>
    exact CopyVal.pair
      (ih₀ (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
      (ih₁ (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
      hdisj
  | @sym σ σ' τ hm hfreshΩ =>
    exact CopyVal.sym hm (State.FreshSym.union hfreshΩ (hfresh σ' (by simp [Val.containsSym])))

theorem CopyVal.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') :
    CopyVal m (Ω_f.union (Ω.applySubst sub)) (v.applySubst sub) (v'.applySubst sub) := by
  induction hcopy with
  | scalar l => exact CopyVal.scalar l
  | sharedBorrow ℓ => exact CopyVal.sharedBorrow (sub.loan ℓ)
  | sharedLoan _ ih => exact CopyVal.sharedLoan ih
  | sumLeft _ ih => exact CopyVal.sumLeft ih
  | sumRight _ ih => exact CopyVal.sumRight ih
  | pair _ _ hdisj ih₀ ih₁ =>
    refine CopyVal.pair ih₀ ih₁ (fun σ' hv₀' => ?_)
    obtain ⟨σ, rfl, hv₀⟩ := Val.containsSym_of_applySubst hv₀'
    rw [Val.containsSym_applySubst havoid.inj.sym]
    exact hdisj σ hv₀
  | @sym σ σ' τ hm hfresh =>
    exact CopyVal.sym hm (State.FreshSym.union (havoid.freshSym σ') (hfresh.applySubst havoid.inj))

theorem State.update_eq_none_iff_of_lookup_root {Ω₀ Ω₁ Ω₂ : State} {h : Hole} {v₀ w : Val}
    (hlook₀ : Ω₀.lookup h = some v₀)
    (hdom₁ : ∀ id : Ident, Ω₁ id = none ↔ Ω₀ id = none)
    (hupd : Ω₁.update h w = some Ω₂) (id : Ident) :
    Ω₂ id = none ↔ Ω₀ id = none := by
  have h1 : Ω₂ id = none ↔ Ω₁ id = none := by
    induction h generalizing v₀ w Ω₂ with
    | id i =>
      simp only [State.lookup] at hlook₀
      simp only [State.update, Option.some.injEq] at hupd
      subst hupd
      by_cases heq : id = i
      · subst heq
        have hnot₀ : Ω₀ id ≠ none := by simp [hlook₀]
        have hnot₁ : Ω₁ id ≠ none := mt (hdom₁ id).mp hnot₀
        simp [hnot₁]
      · have hbeq : (id == i) = Bool.false := beq_false_of_ne heq
        simp [State.set_apply, hbeq]
    | abs a idx =>
      simp only [State.update] at hupd
      cases hfind : Ω₁.findAbs? a with
      | none => simp [hfind] at hupd
      | some A =>
        simp only [hfind] at hupd
        split at hupd <;> try contradiction
        simp only [Option.some.injEq] at hupd
        subst hupd; rfl
    | step h δ ih =>
      cases δ <;> simp only [State.lookup] at hlook₀ <;> simp only [State.update] at hupd
      · split at hlook₀ <;> try contradiction
        rename_i u₀ u₁ hp₀; split at hupd <;> try contradiction
        exact ih hp₀ hupd
      · split at hlook₀ <;> try contradiction
        rename_i u₀ u₁ hp₀; split at hupd <;> try contradiction
        exact ih hp₀ hupd
      · split at hlook₀ <;> try contradiction
        rename_i u₀ τ₁ hp₀; split at hupd <;> try contradiction
        exact ih hp₀ hupd
      · split at hlook₀ <;> try contradiction
        rename_i u₀ τ₀ hp₀; split at hupd <;> try contradiction
        exact ih hp₀ hupd
      · split at hlook₀ <;> try contradiction
        rename_i ℓ u₀ hp₀; split at hupd <;> try contradiction
        exact ih hp₀ hupd
      · split at hlook₀ <;> try contradiction
        rename_i ℓ u₀ hp₀; split at hupd <;> try contradiction
        exact ih hp₀ hupd
  exact h1.trans (hdom₁ id)

theorem EvalOp.var_none_iff {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁) (x : Var) :
    Ω₁ (.var x) = none ↔ Ω₀ (.var x) = none := by
  induction heval with
  | move _ hlook _ hupd _ => exact State.update_eq_none_iff hlook hupd (.var x)
  | copy _ _ | const _ => exact Iff.rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

theorem EvalOp.disjoint_right {m : SymMode} {Ω₀ Ω₁ Ω_f : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁) (hdisj : Ω_f.Disjoint Ω₀) :
    Ω_f.Disjoint Ω₁ := by
  induction heval with
  | move _ hlook _ hupd _ => exact hdisj.update_right hlook hupd
  | copy _ _ | const _ => exact hdisj
  | sumLeft _ ih | sumRight _ ih => exact ih hdisj
  | pair _ _ _ ih₀ ih₁ => exact ih₁ (ih₀ hdisj)

/-- **Lemma D.4 (Frame Rule for `EvalOp`, left-union form)**:
    If `EvalOp m Ω₀ op v Ω₁`, `Ω_f.Disjoint Ω₀`, and all symbolic values in `v` are fresh in `Ω_f`,
    then `EvalOp m (Ω_f.union Ω₀) op v (Ω_f.union Ω₁)`. -/
theorem EvalOp.frame_left {m : SymMode} {Ω₀ Ω₁ Ω_f : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁)
    (hdisj : Ω_f.Disjoint Ω₀)
    (hfresh : ∀ σ : SymId, v.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    EvalOp m (Ω_f.union Ω₀) op v (Ω_f.union Ω₁) := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    exact EvalOp.move (hres.frame_left hdisj) (State.lookup_union_right hdisj hlook)
      hvalid (State.update_union_right hdisj hlook hupd) hsize
  | copy hread hcopy =>
    exact EvalOp.copy (hread.frame_left hdisj) (hcopy.frame_left hfresh)
  | const l =>
    exact EvalOp.const l
  | sumLeft _ ih =>
    exact EvalOp.sumLeft (ih hdisj (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | sumRight _ ih =>
    exact EvalOp.sumRight (ih hdisj (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | pair heval₀ _ hdisj_sym ih₀ ih₁ =>
    refine EvalOp.pair
      (ih₀ hdisj (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
      (ih₁ (heval₀.disjoint_right hdisj) (fun σ h => hfresh σ (by simp [Val.containsSym, h]))) ?_
    intro σ hv₀ hno
    exact hdisj_sym σ hv₀ (fun id w hid => hno id w (State.union_apply_of_right_some hid))

/-- **Lemma D.4 (Frame Rule for `EvalOp`, right-union form)**:
    If `EvalOp m Ω₀ op v Ω₁`, `Ω_f.Disjoint Ω₀`, and all symbolic values in `v` are fresh in `Ω_f`,
    then `EvalOp m (Ω₀.union Ω_f) op v (Ω₁.union Ω_f)`. -/
theorem EvalOp.frame {m : SymMode} {Ω₀ Ω₁ Ω_f : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁)
    (hdisj : Ω_f.Disjoint Ω₀)
    (hfresh : ∀ σ : SymId, v.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    EvalOp m (Ω₀.union Ω_f) op v (Ω₁.union Ω_f) := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    exact EvalOp.move (hres.frame hdisj) (State.lookup_union_left hdisj.symm hlook)
      hvalid (State.update_union_left hdisj.symm hlook hupd) hsize
  | copy hread hcopy =>
    exact EvalOp.copy (hread.frame hdisj) (hcopy.frame hfresh)
  | const l =>
    exact EvalOp.const l
  | sumLeft _ ih =>
    exact EvalOp.sumLeft (ih hdisj (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | sumRight _ ih =>
    exact EvalOp.sumRight (ih hdisj (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | pair heval₀ _ hdisj_sym ih₀ ih₁ =>
    have hdisj₁ := heval₀.disjoint_right hdisj
    refine EvalOp.pair
      (ih₀ hdisj (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
      (ih₁ hdisj₁ (fun σ h => hfresh σ (by simp [Val.containsSym, h]))) ?_
    intro σ hv₀ hno
    exact hdisj_sym σ hv₀ (fun id w hid => hno id w (State.union_apply_of_left_some (hdisj₁.1 id).symm hid))

theorem EvalOp.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none) :
    EvalOp m (Ω_f.union (Ω₀.applySubst sub)) op (v.applySubst sub) (Ω_f.union (Ω₁.applySubst sub)) := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    have hdisj := havoid.disjoint hdom
    have hres_sub := hres.applySubst_idVar havoid.inj havoid.var_eq
    have hlook_sub := State.lookup_applySubst_of_eq havoid.inj hlook
    have hupd_sub := State.update_applySubst havoid.inj hupd
    simp only [Val.applySubst] at hupd_sub
    exact EvalOp.move (hres_sub.frame_left hdisj) (State.lookup_union_right hdisj hlook_sub)
      (by simpa using hvalid) (State.update_union_right hdisj hlook_sub hupd_sub)
      (by simpa using hsize)
  | copy hread hcopy =>
    have hdisj := havoid.disjoint hdom
    have hread_sub := hread.applySubst_idVar havoid.inj havoid.var_eq
    exact EvalOp.copy (hread_sub.frame_left hdisj) (hcopy.frame_applySubst_of_avoids havoid)
  | const l =>
    exact EvalOp.const l
  | sumLeft _ ih =>
    exact EvalOp.sumLeft (ih hdom)
  | sumRight _ ih =>
    exact EvalOp.sumRight (ih hdom)
  | @pair Ω₀ Ω₁ Ω₂ op₀ op₁ v₀ v₁ heval₀ _ hdisj_sym ih₀ ih₁ =>
    refine EvalOp.pair (ih₀ hdom) (ih₁ (fun x => (heval₀.var_none_iff x).trans (hdom x))) ?_
    intro σ' hv₀' hno'
    obtain ⟨σ, rfl, hv₀⟩ := Val.containsSym_of_applySubst hv₀'
    have hno : ∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false := by
      intro id w hid
      have happ : (Ω₁.applySubst sub) (sub.applyIdent id) = some (w.applySubst sub) := by
        simp [State.applySubst_apply havoid.inj, hid]
      rw [← Val.containsSym_applySubst havoid.inj.sym]
      exact hno' (sub.applyIdent id) (w.applySubst sub) (State.union_apply_of_right_some happ)
    rw [Val.containsSym_applySubst havoid.inj.sym]
    exact hdisj_sym σ hv₀ hno

theorem SharedLoanStep.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {Ω : State} {v v' : Val} {ℓ : Loan}
    (hstep : SharedLoanStep Ω v v' ℓ) :
    SharedLoanStep (Ω_f.union (Ω.applySubst sub)) (v.applySubst sub) (v'.applySubst sub) (sub.loan ℓ) := by
  rcases hstep.applySubst havoid.inj with ⟨v'', h₁, h₂⟩ | ⟨hne, hfresh, h₂⟩
  · exact Or.inl ⟨v'', h₁, h₂⟩
  · exact Or.inr ⟨hne, State.FreshLoan.union (havoid.freshLoan ℓ) hfresh, h₂⟩

theorem EvalRval.var_none_iff {m : SymMode} {Ω₀ Ω₁ : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω₀ rv v Ω₁) (x : Var) :
    Ω₁ (.var x) = none ↔ Ω₀ (.var x) = none := by
  cases heval with
  | op h | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    exact h.var_none_iff x
  | mutBorrow _ hlook _ _ hupd _ | sharedBorrow _ hlook _ _ hupd _ | reservedBorrow _ hlook _ _ hupd =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    exact (h₁.var_none_iff x).trans (h₀.var_none_iff x)

theorem EvalRval.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω₀ rv v Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none) :
    EvalRval m (Ω_f.union (Ω₀.applySubst sub)) rv (v.applySubst sub) (Ω_f.union (Ω₁.applySubst sub)) := by
  induction heval with
  | op heval =>
    exact EvalRval.op (heval.frame_applySubst_of_avoids havoid hdom)
  | mutBorrow hres hlook hvalid hfresh hupd hsize =>
    have hdisj := havoid.disjoint hdom
    have hres_sub := hres.applySubst_idVar havoid.inj havoid.var_eq
    have hlook_sub := State.lookup_applySubst_of_eq havoid.inj hlook
    have hupd_sub := State.update_applySubst havoid.inj hupd
    simp only [Val.applySubst] at hupd_sub
    exact EvalRval.mutBorrow (hres_sub.frame_left hdisj) (State.lookup_union_right hdisj hlook_sub)
      (by simpa using hvalid)
      (State.FreshLoan.union (havoid.freshLoan _) (hfresh.applySubst havoid.inj))
      (State.update_union_right hdisj hlook_sub hupd_sub) (by simpa using hsize)
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    have hdisj := havoid.disjoint hdom
    have hres_sub := hres.applySubst_idVar havoid.inj havoid.var_eq
    have hlook_sub := State.lookup_applySubst_of_eq havoid.inj hlook
    have hupd_sub := State.update_applySubst havoid.inj hupd
    exact EvalRval.sharedBorrow (hres_sub.frame_left hdisj) (State.lookup_union_right hdisj hlook_sub)
      (by simpa using hvalid) (hloan.frame_applySubst_of_avoids havoid)
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)
  | reservedBorrow hres hlook hvalid hloan hupd =>
    have hdisj := havoid.disjoint hdom
    have hres_sub := hres.applySubst_idVar havoid.inj havoid.var_eq
    have hlook_sub := State.lookup_applySubst_of_eq havoid.inj hlook
    have hupd_sub := State.update_applySubst havoid.inj hupd
    exact EvalRval.reservedBorrow (hres_sub.frame_left hdisj) (State.lookup_union_right hdisj hlook_sub)
      (by simpa using hvalid) (hloan.frame_applySubst_of_avoids havoid)
      (State.update_union_right hdisj hlook_sub hupd_sub)
  | unOpNeg heval =>
    exact EvalRval.unOpNeg (heval.frame_applySubst_of_avoids havoid hdom)
  | unOpNot heval =>
    exact EvalRval.unOpNot (heval.frame_applySubst_of_avoids havoid hdom)
  | binOpAdd heval₀ heval₁ =>
    exact EvalRval.binOpAdd (heval₀.frame_applySubst_of_avoids havoid hdom)
      (heval₁.frame_applySubst_of_avoids havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)))
  | binOpSub heval₀ heval₁ =>
    exact EvalRval.binOpSub (heval₀.frame_applySubst_of_avoids havoid hdom)
      (heval₁.frame_applySubst_of_avoids havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)))
  | binOpMul heval₀ heval₁ =>
    exact EvalRval.binOpMul (heval₀.frame_applySubst_of_avoids havoid hdom)
      (heval₁.frame_applySubst_of_avoids havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)))
  | binOpLe heval₀ heval₁ =>
    exact EvalRval.binOpLe (heval₀.frame_applySubst_of_avoids havoid hdom)
      (heval₁.frame_applySubst_of_avoids havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)))
  | binOpEq heval₀ heval₁ =>
    exact EvalRval.binOpEq (heval₀.frame_applySubst_of_avoids havoid hdom)
      (heval₁.frame_applySubst_of_avoids havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)))
  | unOpNegSym hm heval hfresh =>
    exact EvalRval.unOpNegSym hm (heval.frame_applySubst_of_avoids havoid hdom)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst havoid.inj))
  | unOpNotSym hm heval hfresh =>
    exact EvalRval.unOpNotSym hm (heval.frame_applySubst_of_avoids havoid hdom)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst havoid.inj))
  | binOpArithSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    exact EvalRval.binOpArithSym hm hbop
      (heval₀.frame_applySubst_of_avoids havoid hdom)
      (heval₁.frame_applySubst_of_avoids havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)))
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst havoid.inj))
  | binOpCmpSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    exact EvalRval.binOpCmpSym hm hbop
      (heval₀.frame_applySubst_of_avoids havoid hdom)
      (heval₁.frame_applySubst_of_avoids havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)))
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst havoid.inj))

/-- **Lemma D.4 (Frame Rule for `EvalRval`, left-union form)**:
    If `EvalRval m Ω_l rv v Ω_r`, `LeFramable Ω_l Ω_r Ω_f`, and all loan and symbolic identifiers
    in `v` are fresh in `Ω_f`, then `EvalRval m (Ω_f.union Ω_l) rv v (Ω_f.union Ω_r)`. -/
theorem EvalRval.frame_left {m : SymMode} {Ω_l Ω_r Ω_f : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω_l rv v Ω_r)
    (hframe : LeFramable Ω_l Ω_r Ω_f)
    (hv_loan : ∀ ℓ : Loan, v.containsLoan ℓ = Bool.true → Ω_f.FreshLoan ℓ)
    (hv_sym : ∀ σ : SymId, v.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    EvalRval m (Ω_f.union Ω_l) rv v (Ω_f.union Ω_r) := by
  have havoid := SubstAvoidsFrame.of_leFramable hframe
  cases heval with
  | op heval =>
    exact EvalRval.op (heval.frame_left hframe.disj_left hv_sym)
  | mutBorrow hres hlook hvalid hfresh hupd hsize =>
    rename_i p h v₀ ℓ τ
    have hdisj := hframe.disj_left
    have hfresh_f : Ω_f.FreshLoan ℓ := hv_loan ℓ (by simp [Val.containsLoan])
    exact EvalRval.mutBorrow (hres.frame_left hdisj) (State.lookup_union_right hdisj hlook)
      hvalid (State.FreshLoan.union hfresh_f hfresh)
      (State.update_union_right hdisj hlook hupd) hsize
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    rename_i p h v₀ v' ℓ
    have hdisj := hframe.disj_left
    have hfresh_f : Ω_f.FreshLoan ℓ := hv_loan ℓ (by simp [Val.containsLoan])
    have hloan' : SharedLoanStep (Ω_f.union Ω_l) v₀ v' ℓ := by
      rcases hloan with ⟨v'', h₁, h₂⟩ | ⟨hne, hfresh, h₂⟩
      · exact Or.inl ⟨v'', h₁, h₂⟩
      · exact Or.inr ⟨hne, State.FreshLoan.union hfresh_f hfresh, h₂⟩
    exact EvalRval.sharedBorrow (hres.frame_left hdisj) (State.lookup_union_right hdisj hlook)
      hvalid hloan' (State.update_union_right hdisj hlook hupd)
      ((Hole.uniqueAbsIn_union_right hdisj hlook).mpr huniq)
  | reservedBorrow hres hlook hvalid hloan hupd =>
    rename_i p h v₀ v' ℓ
    have hdisj := hframe.disj_left
    have hfresh_f : Ω_f.FreshLoan ℓ := hv_loan ℓ (by simp [Val.containsLoan])
    have hloan' : SharedLoanStep (Ω_f.union Ω_l) v₀ v' ℓ := by
      rcases hloan with ⟨v'', h₁, h₂⟩ | ⟨hne, hfresh, h₂⟩
      · exact Or.inl ⟨v'', h₁, h₂⟩
      · exact Or.inr ⟨hne, State.FreshLoan.union hfresh_f hfresh, h₂⟩
    exact EvalRval.reservedBorrow (hres.frame_left hdisj) (State.lookup_union_right hdisj hlook)
      hvalid hloan' (State.update_union_right hdisj hlook hupd)
  | unOpNeg heval =>
    exact EvalRval.unOpNeg (heval.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
  | unOpNot heval =>
    exact EvalRval.unOpNot (heval.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
  | binOpAdd heval₀ heval₁ =>
    exact EvalRval.binOpAdd
      (heval₀.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
      (heval₁.frame_left (heval₀.disjoint_right hframe.disj_left) (by intro σ h; simp [Val.containsSym] at h))
  | binOpSub heval₀ heval₁ =>
    exact EvalRval.binOpSub
      (heval₀.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
      (heval₁.frame_left (heval₀.disjoint_right hframe.disj_left) (by intro σ h; simp [Val.containsSym] at h))
  | binOpMul heval₀ heval₁ =>
    exact EvalRval.binOpMul
      (heval₀.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
      (heval₁.frame_left (heval₀.disjoint_right hframe.disj_left) (by intro σ h; simp [Val.containsSym] at h))
  | binOpLe heval₀ heval₁ =>
    exact EvalRval.binOpLe
      (heval₀.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
      (heval₁.frame_left (heval₀.disjoint_right hframe.disj_left) (by intro σ h; simp [Val.containsSym] at h))
  | binOpEq heval₀ heval₁ =>
    exact EvalRval.binOpEq
      (heval₀.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
      (heval₁.frame_left (heval₀.disjoint_right hframe.disj_left) (by intro σ h; simp [Val.containsSym] at h))
  | unOpNegSym hm heval hfresh =>
    rename_i o σ σ'
    have heval' := heval.frame_applySubst_of_avoids havoid (fun _ => Iff.rfl)
    simp only [State.applySubst_avoiding_left, State.applySubst_avoiding_right, Val.applySubst] at heval'
    exact EvalRval.unOpNegSym hm heval'
      (State.FreshSym.union (hv_sym σ' (by simp [Val.containsSym])) hfresh)
  | unOpNotSym hm heval hfresh =>
    rename_i o σ σ'
    have heval' := heval.frame_applySubst_of_avoids havoid (fun _ => Iff.rfl)
    simp only [State.applySubst_avoiding_left, State.applySubst_avoiding_right, Val.applySubst] at heval'
    exact EvalRval.unOpNotSym hm heval'
      (State.FreshSym.union (hv_sym σ' (by simp [Val.containsSym])) hfresh)
  | binOpArithSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    rename_i Ω₁ bop o₀ o₁ v₀ v₁ σ'
    have heval₀' := heval₀.frame_applySubst_of_avoids havoid (fun _ => Iff.rfl)
    have heval₁' := heval₁.frame_applySubst_of_avoids havoid (fun x => heval₀.var_none_iff x)
    simp only [State.applySubst_avoiding_left] at heval₀'
    simp only [State.applySubst_avoiding_right] at heval₁'
    exact EvalRval.binOpArithSym hm hbop heval₀' heval₁'
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym)
      (State.FreshSym.union (hv_sym σ' (by simp [Val.containsSym])) hfresh)
  | binOpCmpSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    rename_i Ω₁ bop o₀ o₁ v₀ v₁ σ'
    have heval₀' := heval₀.frame_applySubst_of_avoids havoid (fun _ => Iff.rfl)
    have heval₁' := heval₁.frame_applySubst_of_avoids havoid (fun x => heval₀.var_none_iff x)
    simp only [State.applySubst_avoiding_left] at heval₀'
    simp only [State.applySubst_avoiding_right] at heval₁'
    exact EvalRval.binOpCmpSym hm hbop heval₀' heval₁'
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym)
      (State.FreshSym.union (hv_sym σ' (by simp [Val.containsSym])) hfresh)

/-- **Lemma D.4 (Frame Rule for `EvalRval`, right-union form when `Ω_f.abs = []`)**:
    If `EvalRval m Ω_l rv v Ω_r`, `LeFramable Ω_l Ω_r Ω_f`, `Ω_f.abs = []`, and all loan and
    symbolic identifiers in `v` are fresh in `Ω_f`, then `EvalRval m (Ω_l.union Ω_f) rv v (Ω_r.union Ω_f)`. -/
theorem EvalRval.frame {m : SymMode} {Ω_l Ω_r Ω_f : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω_l rv v Ω_r)
    (hframe : LeFramable Ω_l Ω_r Ω_f)
    (habs : Ω_f.abs = [])
    (hv_loan : ∀ ℓ : Loan, v.containsLoan ℓ = Bool.true → Ω_f.FreshLoan ℓ)
    (hv_sym : ∀ σ : SymId, v.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    EvalRval m (Ω_l.union Ω_f) rv v (Ω_r.union Ω_f) := by
  rw [State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_left.1 id).symm) (Or.inr habs),
      State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_right.1 id).symm) (Or.inr habs)]
  exact heval.frame_left hframe hv_loan hv_sym

theorem EvalArgs.var_none_iff {m : SymMode} {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₀ ops vs Ω₁) (x : Var) :
    Ω₁ (.var x) = none ↔ Ω₀ (.var x) = none := by
  induction hargs with
  | nil _ => exact Iff.rfl
  | cons hhead _ ih => exact ih.trans (hhead.var_none_iff x)

theorem EvalArgs.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₀ ops vs Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none) :
    EvalArgs m (Ω_f.union (Ω₀.applySubst sub)) ops (vs.map (Val.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub)) := by
  induction hargs with
  | nil Ω =>
    exact EvalArgs.nil (Ω_f.union (Ω.applySubst sub))
  | cons hhead _ ih =>
    exact EvalArgs.cons (hhead.frame_applySubst_of_avoids havoid hdom)
      (ih (fun x => (hhead.var_none_iff x).trans (hdom x)))

theorem EvalArgs.frame_left {m : SymMode} {Ω₀ Ω₁ Ω_f : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₀ ops vs Ω₁)
    (hdisj : Ω_f.Disjoint Ω₀)
    (hfresh : ∀ v ∈ vs, ∀ σ : SymId, v.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    EvalArgs m (Ω_f.union Ω₀) ops vs (Ω_f.union Ω₁) := by
  induction hargs with
  | nil Ω => exact EvalArgs.nil (Ω_f.union Ω)
  | cons hhead _ ih =>
    exact EvalArgs.cons
      (hhead.frame_left hdisj (fun σ h => hfresh _ List.mem_cons_self σ h))
      (ih (hhead.disjoint_right hdisj) (fun v hv σ h => hfresh v (List.mem_cons_of_mem _ hv) σ h))

theorem EvalArgs.frame {m : SymMode} {Ω₀ Ω₁ Ω_f : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₀ ops vs Ω₁)
    (hdisj : Ω_f.Disjoint Ω₀)
    (hfresh : ∀ v ∈ vs, ∀ σ : SymId, v.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    EvalArgs m (Ω₀.union Ω_f) ops vs (Ω₁.union Ω_f) := by
  induction hargs with
  | nil Ω => exact EvalArgs.nil (Ω.union Ω_f)
  | cons hhead _ ih =>
    exact EvalArgs.cons
      (hhead.frame hdisj (fun σ h => hfresh _ List.mem_cons_self σ h))
      (ih (hhead.disjoint_right hdisj) (fun v hv σ h => hfresh v (List.mem_cons_of_mem _ hv) σ h))

theorem ReleaseAbsVals.var_none_iff {Ω₀ Ω₁ : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω₀ vs Ω₁) (x : Var) :
    Ω₁ (.var x) = none ↔ Ω₀ (.var x) = none := by
  induction hrel with
  | nil _ => exact Iff.rfl
  | plain _ _ ih => exact ih
  | sharedBorrow _ _ ih =>
    simpa [State.set_apply] using ih
  | mutBorrow _ _ _ _ _ _ ih =>
    simpa [State.set_apply] using ih

theorem ReleaseAbsVals.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {Ω₀ Ω₁ : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω₀ vs Ω₁) :
    ReleaseAbsVals (Ω_f.union (Ω₀.applySubst sub)) (vs.map (Val.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub)) := by
  induction hrel with
  | nil Ω =>
    exact ReleaseAbsVals.nil (Ω_f.union (Ω.applySubst sub))
  | plain hplain _ ih =>
    exact ReleaseAbsVals.plain (by simpa using hplain) ih
  | @sharedBorrow Ω Ω' ℓ vs u hfresh _ ih =>
    have hfresh_sub : (Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfresh] using Ω.applySubst_apply havoid.inj (.unnamed u)
    have hfresh_u : (Ω_f.union (Ω.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfresh_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set havoid.inj, IdSubst.applyIdent, State.union_set_right] at ih
    exact ReleaseAbsVals.sharedBorrow hfresh_u ih
  | @mutBorrow Ω Ω' ℓ v' vs u σ τ hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hfreshAnon_sub : (Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω.applySubst_apply havoid.inj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    have hfreshSym_u := State.FreshSym.union (havoid.freshSym σ) (hfreshSym.applySubst havoid.inj)
    rw [State.applySubst_set havoid.inj, IdSubst.applyIdent, State.union_set_right] at ih
    exact ReleaseAbsVals.mutBorrow hfreshAnon_u hfreshSym_u ih
      (by simpa using hsize) (by simp [hty]) (by simpa using hv')

theorem Reorg.var_none_iff {m : SymMode} {Ω₀ Ω₁ : State}
    (hreorg : Reorg m Ω₀ Ω₁) (x : Var) :
    Ω₁ (.var x) = Option.none ↔ Ω₀ (.var x) = Option.none := by
  induction hreorg with
  | endMutBorrow hloan hbor _ _ _ hupd₁ hupd₂ _ _ _ =>
    exact State.update_eq_none_iff_of_lookup_root hloan
      (fun id => State.update_eq_none_iff hbor hupd₁ id) hupd₂ (.var x)
  | endSharedReservedBorrow hlook _ _ _ _ hupd =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | endSharedLoan hlook _ hupd _ _ =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | activateReserved hloan hbor _ _ _ _ _ _ _ hupd₁ hupd₂ _ =>
    exact State.update_eq_none_iff_of_lookup_root hloan
      (fun id => State.update_eq_none_iff hbor hupd₁ id) hupd₂ (.var x)
  | expandPair _ hlook _ _ _ hupd _ =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | endAbstraction _ _ hrel _ =>
    exact hrel.var_none_iff x
  | seq _ _ ih₁ ih₂ =>
    exact ih₂.trans ih₁
  | none _ =>
    exact Iff.rfl

theorem Reorg.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State}
    (hreorg : Reorg m Ω₀ Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = Option.none ↔ Ω_l (.var x) = Option.none) :
    Reorg m (Ω_f.union (Ω₀.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub)) := by
  have hinj := havoid.inj
  induction hreorg with
  | @endMutBorrow Ω Ω_mid Ω' h_loan h_borrow ℓ τ v hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hbor_sub := State.lookup_applySubst_of_eq hinj hbor
    have hupd₁_sub := State.update_applySubst hinj hupd₁
    have hupd₂_sub := State.update_applySubst hinj hupd₂
    have hdisj_loan := Hole.DisjointFrom.of_lookup_right hdisj hloan_sub
    exact Reorg.endMutBorrow (State.lookup_union_right hdisj hloan_sub)
      (State.lookup_union_right hdisj hbor_sub) (by simpa using hnotInBor)
      (by simpa using hnotInAbs) (by simpa using hvalid)
      (State.update_union_right hdisj hbor_sub hupd₁_sub)
      (State.update_union_right_of_disjointFrom hdisj_loan hupd₂_sub)
      (by simpa using hsize) (by simpa using hplain_abs)
      (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)
  | @endSharedReservedBorrow Ω Ω' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hupd_sub := State.update_applySubst hinj hupd
    have hv' : v.applySubst sub = .borrowShr (sub.loan ℓ) ∨
        v.applySubst sub = .borrowRes (sub.loan ℓ) := by
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact Reorg.endSharedReservedBorrow (State.lookup_union_right hdisj hlook_sub) hv'
      (by simpa using hnotInBor) (by simpa using hnotInAbs)
      (State.lookup_union_right hdisj hloan_sub)
      (State.update_union_right hdisj hlook_sub hupd_sub)
  | @endSharedLoan Ω Ω' h ℓ v hlook hnoBor hupd hfres_abs huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hnoBor_u : ¬ (Ω_f.union (Ω.applySubst sub)).containsBorrowShrRes (sub.loan ℓ) :=
      State.not_containsBorrowShrRes_union
        (State.not_containsBorrowShrRes_of_not_containsAnyBorrow havoid.noBorrow _)
        (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
    exact Reorg.endSharedLoan (State.lookup_union_right hdisj hlook_sub) hnoBor_u
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (fun hin => State.FreshLoan.union (havoid.freshLoan ℓ) ((hfres_abs (by simpa using hin)).applySubst hinj))
      (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)
  | @activateReserved Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ v hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hbor_sub := State.lookup_applySubst_of_eq hinj hbor
    have hclear₁_sub := State.update_applySubst hinj hclear₁
    have hclear₂_sub := State.update_applySubst hinj hclear₂
    have hupd₁_sub := State.update_applySubst hinj hupd₁
    have hupd₂_sub := State.update_applySubst hinj hupd₂
    have hdisj_loan := Hole.DisjointFrom.of_lookup_right hdisj hloan_sub
    exact Reorg.activateReserved (State.lookup_union_right hdisj hloan_sub)
      (State.lookup_union_right hdisj hbor_sub) (by simpa using hloanNotAbs)
      (by simpa using hborNotAbs) (by simpa using hvalid) (by simpa using hnotInShr)
      (State.update_union_right hdisj hbor_sub hclear₁_sub)
      (State.update_union_right_of_disjointFrom hdisj_loan hclear₂_sub)
      (State.FreshLoan.union (havoid.freshLoan ℓ) (hnoLoan.applySubst hinj))
      (State.update_union_right hdisj hbor_sub hupd₁_sub)
      (State.update_union_right_of_disjointFrom hdisj_loan hupd₂_sub) (by simpa using hsize)
  | @expandPair Ω Ω' h σ σ₀ σ₁ τ₀ τ₁ hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh₀_u := State.FreshSym.union (havoid.freshSym σ₀) (hfresh₀.applySubst hinj)
    have hfresh₁_u := State.FreshSym.union (havoid.freshSym σ₁) (hfresh₁.applySubst hinj)
    have hne' : sub.sym σ₀ ≠ sub.sym σ₁ := fun heq => hne (hinj.sym heq)
    exact Reorg.expandPair hm (State.lookup_union_right hdisj hlook_sub) hfresh₀_u hfresh₁_u hne'
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_avoids havoid huniq)
  | @endAbstraction Ω Ω' A hm hA hrel huniq =>
    have hA_sub : (Ω.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hrel_u := hrel.frame_applySubst_of_avoids havoid
    have huniq_u : (Ω_f.union (Ω.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId, ← State.union_removeAbs_right (havoid.freshAbsId A.absId)] at hrel_u
    exact Reorg.endAbstraction hm hA_u hrel_u huniq_u
  | seq h₁ _ ih₁ ih₂ =>
    exact Reorg.seq (ih₁ hdom) (ih₂ (fun x => (h₁.var_none_iff x).trans (hdom x)))
  | none Ω =>
    exact Reorg.none (Ω_f.union (Ω.applySubst sub))

/-- **Lemma D.4 (Frame Rule for `Reorg`, left-union form)**:
    If `Reorg m Ω_l Ω_r` and `LeFramable Ω_l Ω_r Ω_f`, then
    `Reorg m (Ω_f.union Ω_l) (Ω_f.union Ω_r)`. -/
theorem Reorg.frame_left {m : SymMode} {Ω_l Ω_r Ω_f : State}
    (hreorg : Reorg m Ω_l Ω_r) (hframe : LeFramable Ω_l Ω_r Ω_f) :
    Reorg m (Ω_f.union Ω_l) (Ω_f.union Ω_r) := by
  have havoid := SubstAvoidsFrame.of_leFramable hframe
  have h := hreorg.frame_applySubst_of_avoids havoid (fun _ => Iff.rfl)
  simpa using h

/-- **Lemma D.4 (Frame Rule for `Reorg`, right-union form when `Ω_f.abs = []`)**:
    If `Reorg m Ω_l Ω_r`, `LeFramable Ω_l Ω_r Ω_f`, and `Ω_f.abs = []`, then
    `Reorg m (Ω_l.union Ω_f) (Ω_r.union Ω_f)`. -/
theorem Reorg.frame {m : SymMode} {Ω_l Ω_r Ω_f : State}
    (hreorg : Reorg m Ω_l Ω_r) (hframe : LeFramable Ω_l Ω_r Ω_f) (habs : Ω_f.abs = []) :
    Reorg m (Ω_l.union Ω_f) (Ω_r.union Ω_f) := by
  rw [State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_left.1 id).symm) (Or.inr habs),
      State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_right.1 id).symm) (Or.inr habs)]
  exact hreorg.frame_left hframe

/-! ### Framing `WellTypedArg`, `ProjOutput`, `InstSig`, and `SymEvalStmt` -/

@[simp]
theorem State.substSym_apply_eq_none_iff (Ω : State) (σ : SymId) (w : Val) (i : Ident) :
    (Ω.substSym σ w) i = none ↔ Ω i = none := by
  simp [State.substSym_apply]

theorem WellTypedArg.frame_left {Ω Ω_f : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (htyped : WellTypedArg Ω regions v τ) (hdisj : Ω_f.Disjoint Ω) :
    WellTypedArg (Ω_f.union Ω) regions v τ := by
  induction htyped with
  | symbolic hnoBor hplain hsize hty =>
    exact WellTypedArg.symbolic hnoBor hplain hsize hty
  | pair _ _ ih₀ ih₁ =>
    exact WellTypedArg.pair ih₀ ih₁
  | shared hmem hnoBor hloan hplain hsize hty =>
    exact WellTypedArg.shared hmem hnoBor (State.lookup_union_right hdisj hloan) hplain hsize hty
  | «mut» hmem hnoBor hplain hsize hty =>
    exact WellTypedArg.mut hmem hnoBor hplain hsize hty

theorem ProjOutput.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f Ω : State}
    {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A)
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f) :
    ProjOutput (Ω_f.union (Ω.applySubst sub)) τ (v.applySubst sub)
      (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  have hinj := havoid.inj
  induction hproj with
  | @symbolic τ σ hnoBor hfresh =>
    exact ProjOutput.symbolic hnoBor
      (State.FreshSym.union (havoid.freshSym σ) (hfresh.applySubst hinj))
  | pair h₀ _ hdisj ih₀ ih₁ =>
    have hp := ProjOutput.pair ih₀ ih₁ (hdisj.applySubst hinj h₀)
    simpa [Val.applySubst, List.map_append] using hp
  | @shared ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.loanShr ℓ (Val.sym σ τ)] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.loanShr (sub.loan ℓ) (Val.sym (sub.sym σ) τ)] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact ProjOutput.shared hnoBor
      (State.FreshSym.union (havoid.freshSym σ) (hfreshSym.applySubst hinj))
      (State.FreshLoan.union (havoid.freshLoan ℓ) (hfreshLoan.applySubst hinj))
  | @«mut» ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.loanMut ℓ τ] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.loanMut (sub.loan ℓ) τ] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact ProjOutput.mut hnoBor
      (State.FreshSym.union (havoid.freshSym σ) (hfreshSym.applySubst hinj))
      (State.FreshLoan.union (havoid.freshLoan ℓ) (hfreshLoan.applySubst hinj))

theorem InstSig.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f Ω : State}
    {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out)
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hdom : ∀ x : Var, Ω (.var x) = none ↔ Ω_l (.var x) = none) :
    InstSig (Ω_f.union (Ω.applySubst sub)) regions paramTys (argVals.map (Val.applySubst sub))
      retTy (As.map (RegionAbs.applySubst sub)) (v_out.applySubst sub) := by
  have hinj := havoid.inj
  have hdisj := havoid.disjoint hdom
  cases hinst with
  | @mk A_in A_out absIds v_out hlen hnodupAbs hfreshAbs htyped hin hout hshrValid =>
    have hlen' : (absIds.map sub.absId).length = regions.length := by simp [hlen]
    have hnodup' : (absIds.map sub.absId).Nodup := nodup_map_of_injective hinj.absId hnodupAbs
    have hfreshAbs' : ∀ a ∈ absIds.map sub.absId, (Ω_f.union (Ω.applySubst sub)).FreshAbsId a := by
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact State.FreshAbsId.union (havoid.freshAbsId a₀) ((hfreshAbs a₀ ha₀).applySubst hinj)
    have htyped' : List.Forall₂ (WellTypedArg (Ω_f.union (Ω.applySubst sub)) regions)
        (argVals.map (Val.applySubst sub)) paramTys := by
      clear hin hshrValid
      induction htyped with
      | nil => exact List.Forall₂.nil
      | cons hhead _ ih =>
        exact List.Forall₂.cons ((hhead.applySubst hinj).frame_left hdisj) ih
    have hin' : ∀ ρ ∈ regions, ProjInputs ρ (argVals.map (Val.applySubst sub)) paramTys
        ((A_in ρ).map (Val.applySubst sub)) :=
      fun ρ hρ => (hin ρ hρ).applySubst sub
    have hout' := hout.frame_applySubst_of_avoids havoid
    have hshrValid' : ∀ v' ∈ argVals.map (Val.applySubst sub), ∀ ℓ',
        v'.containsBorrowShrRes ℓ' = Bool.true →
        ∃ h' v_shr', (Ω_f.union (Ω.applySubst sub)).lookup h' = some (.loanShr ℓ' v_shr') := by
      intro v' hv' ℓ' hbor'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
      obtain ⟨ℓ, rfl⟩ := containsBorrowShrRes_image_loan sub v hbor'
      have hbor : v.containsBorrowShrRes ℓ = Bool.true := by
        rwa [← Val.containsBorrowShrRes_applySubst hinj.loan v ℓ]
      obtain ⟨h, v_shr, hlook⟩ := hshrValid v hv ℓ hbor
      exact ⟨h.applySubst sub, v_shr.applySubst sub,
        State.lookup_union_right hdisj (State.lookup_applySubst_of_eq hinj hlook)⟩
    have hmk := InstSig.mk hlen' hnodup' hfreshAbs' htyped' hin' hout' hshrValid'
    have hvals : ∀ ρ, ((A_in ρ).map (Val.applySubst sub)).flatMap Val.flattenProjInput ++
        (A_out ρ).map (Val.applySubst sub) =
        ((A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ).map (Val.applySubst sub) := by
      intro ρ
      rw [flatMap_flattenProjInput_applySubst, List.map_append]
    have hmap_eq : (((absIds.map sub.absId).zip regions).map (fun (a, ρ) =>
        { absId := a
          regions := [ρ]
          vals := ((A_in ρ).map (Val.applySubst sub)).flatMap Val.flattenProjInput ++
            (A_out ρ).map (Val.applySubst sub) : RegionAbs })) =
      ((absIds.zip regions).map (fun (a, ρ) =>
        { absId := a
          regions := [ρ]
          vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ : RegionAbs })).map
        (RegionAbs.applySubst sub) := by
      simp only [hvals]
      exact zip_map_abs_applySubst sub absIds regions
        (fun ρ => (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ)
    rwa [hmap_eq] at hmk

theorem SymEvalStmt.var_none_iff {prog : Prog} {Ω : State} {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S) :
    ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S → ∀ x : Var, Ω' (.var x) = none ↔ Ω (.var x) = none := by
  refine @SymEvalStmt.rec prog
    (fun Ω s S _ =>
      ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S → ∀ x : Var, Ω' (.var x) = none ↔ Ω (.var x) = none)
    (fun S₀ s₁ S _ =>
      ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S →
        ∃ r₀ Ω₀, (r₀, Ω₀) ∈ S₀ ∧ (∀ x : Var, Ω' (.var x) = none ↔ Ω₀ (.var x) = none))
    (fun S_body s S _ =>
      ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S →
        ∃ r₀ Ω₀, (r₀, Ω₀) ∈ S_body ∧ (∀ x : Var, Ω' (.var x) = none ↔ Ω₀ (.var x) = none))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    Ω s S heval
  · -- reorg
    intro Ω₀ Ω₁ s S hreorg _ ih r Ω' hmem x
    exact (ih hmem x).trans (hreorg.var_none_iff x)
  · -- skip
    intro Ω r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact Iff.rfl
  · -- seq
    intro Ω s₀ s₁ S₀ S _ _ ih₀ ih_cont r Ω' hmem x
    obtain ⟨r₀, Ω₀, hmem₀, hdom'⟩ := ih_cont hmem
    exact (hdom' x).trans (ih₀ hmem₀ x)
  · -- ifTrue
    intro Ω Ω₁ op s₀ s₁ S hcond _ ih r Ω' hmem x
    exact (ih hmem x).trans (hcond.var_none_iff x)
  · -- ifFalse
    intro Ω Ω₁ op s₀ s₁ S hcond _ ih r Ω' hmem x
    exact (ih hmem x).trans (hcond.var_none_iff x)
  · -- ifSymbolic
    intro Ω Ω₁ op v σ s₀ s₁ S₀ S₁ hcond _ _ _ ih₀ ih₁ r Ω' hmem x
    rw [List.mem_append] at hmem
    rcases hmem with hmem₀ | hmem₁
    · exact (ih₀ hmem₀ x).trans ((State.substSym_apply_eq_none_iff Ω₁ σ .true (.var x)).trans (hcond.var_none_iff x))
    · exact (ih₁ hmem₁ x).trans ((State.substSym_apply_eq_none_iff Ω₁ σ .false (.var x)).trans (hcond.var_none_iff x))
  · -- matchSum
    intro Ω p s₀ s₁ s v S _ _ _ ih r Ω' hmem x
    exact ih hmem x
  · -- matchSymbolic
    intro Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ _ _ _ _ _ _ ih₀ ih₁ r Ω' hmem x
    rw [List.mem_append] at hmem
    rcases hmem with hmem₀ | hmem₁
    · exact (ih₀ hmem₀ x).trans (State.substSym_apply_eq_none_iff Ω σ (.left (.sym σ₀ τ₀) τ₁) (.var x))
    · exact (ih₁ hmem₁ x).trans (State.substSym_apply_eq_none_iff Ω σ (.right (.sym σ₁ τ₁) τ₀) (.var x))
  · -- output
    intro Ω p v v' _ _ r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact Iff.rfl
  · -- assign
    intro Ω Ω₁ Ω₂ p rv h v v_p u hrv _ hlook _ hupd _ _ _ r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    have hset : (Ω₂.set (.unnamed u) v_p) (.var x) = Ω₂ (.var x) := by
      simp [State.set_apply]
    rw [hset]
    exact (State.update_eq_none_iff hlook hupd (.var x)).trans (hrv.var_none_iff x)
  · -- ret
    intro Ω r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact Iff.rfl
  · -- panic
    intro Ω r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact Iff.rfl
  · -- brk
    intro Ω i r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact Iff.rfl
  · -- cont
    intro Ω i r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact Iff.rfl
  · -- loop
    intro Ω s S_body S _ _ ih_body ih_cont r Ω' hmem x
    obtain ⟨r₀, Ω₀, hmem₀, hdom'⟩ := ih_cont hmem
    exact (hdom' x).trans (ih_body hmem₀ x)
  · -- callSymbolic
    intro Ω₀ Ω_n Ω_abs Ω₁ dest fnName args fd argVals As v_out v_p h u
      _ hargs _ habs _ hlook _ hupd _ _ _ r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    have hset : (Ω₁.set (.unnamed u) v_p) (.var x) = Ω₁ (.var x) := by
      simp [State.set_apply]
    rw [hset]
    have hupd_dom := State.update_eq_none_iff hlook hupd (.var x)
    rw [habs, State.pushAbsList_apply] at hupd_dom
    exact hupd_dom.trans (hargs.var_none_iff x)
  · -- join
    intro Ω s S₀ S _ _ hback ih r Ω' hmem x
    obtain ⟨Ω₀, hmem₀, hrel⟩ := hback r Ω' hmem
    exact (hrel.var_eq_none_iff x).symm.trans (ih hmem₀ x)
  · -- loopFixpoint
    intro Ω₀ Ω_inv s S_body S_exit S hinit _ _ hexit _ ih_body ih_cont r Ω' hmem x
    obtain ⟨r₀, Ω₁, hmem_e, hdom₁⟩ := ih_cont hmem
    exact (hdom₁ x).trans ((ih_body (hexit r₀ Ω₁ hmem_e) x).trans (hinit.var_eq_none_iff x).symm)
  · -- SymEvalCont.nil
    intro s₁ r Ω' hmem; simp at hmem
  · -- SymEvalCont.consUnit
    intro Ω rest S₁ S_rest s₁ _ _ ih₁ ih_rest r Ω' hmem
    rw [List.mem_append] at hmem
    rcases hmem with hmem₁ | hmem_rest
    · exact ⟨.unit, Ω, List.mem_cons_self .., ih₁ hmem₁⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest hmem_rest
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalCont.consNonUnit
    intro r₁ Ω rest S_rest s₁ _ _ ih_rest r Ω' hmem
    rw [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨r₁, Ω, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalLoopCont.nil
    intro s r Ω' hmem; simp at hmem
  · -- SymEvalLoopCont.consBreakInner
    intro Ω rest S_rest s _ ih_rest r Ω' hmem
    rw [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.brk 0, Ω, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalLoopCont.consBreakOuter
    intro i Ω rest S_rest s _ ih_rest r Ω' hmem
    rw [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.brk (i + 1), Ω, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalLoopCont.consContinueInner
    intro Ω rest S_loop S_rest s _ _ ih_loop ih_rest r Ω' hmem
    rw [List.mem_append] at hmem
    rcases hmem with hmem_loop | hmem_rest
    · exact ⟨.cont 0, Ω, List.mem_cons_self .., ih_loop hmem_loop⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest hmem_rest
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalLoopCont.consContinueOuter
    intro i Ω rest S_rest s _ ih_rest r Ω' hmem
    rw [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.cont (i + 1), Ω, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalLoopCont.consPanic
    intro Ω rest S_rest s _ ih_rest r Ω' hmem
    rw [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.panic, Ω, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalLoopCont.consReturn
    intro Ω rest S_rest s _ ih_rest r Ω' hmem
    rw [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.ret, Ω, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩

/-- **Lemma D.4 (Frame Rule for `SymEvalStmt` under collision-avoiding substitution)**:
    If `SymEvalStmt prog Ω s S`, `SubstAvoidsFrame sub Ω_l Ω_f`, and `Ω` has the same
    variable domain as `Ω_l`, then
    `SymEvalStmt prog (Ω_f.union (Ω.applySubst sub)) s (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))))`. -/
theorem SymEvalStmt.frame_applySubst_of_avoids {sub : IdSubst} {prog : Prog} {Ω_l Ω_f Ω : State}
    {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S)
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hdom : ∀ x : Var, Ω (.var x) = none ↔ Ω_l (.var x) = none) :
    SymEvalStmt prog (Ω_f.union (Ω.applySubst sub)) s
      (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  refine @SymEvalStmt.rec prog
    (fun Ω s S _ =>
      (∀ x : Var, Ω (.var x) = none ↔ Ω_l (.var x) = none) →
      SymEvalStmt prog (Ω_f.union (Ω.applySubst sub)) s
        (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))))
    (fun S₀ s₁ S _ =>
      (∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S₀ → ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none) →
      SymEvalCont prog (S₀.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))) s₁
        (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))))
    (fun S_body s S _ =>
      (∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S_body → ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none) →
      SymEvalLoopCont prog (S_body.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))) s
        (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    Ω s S heval hdom
  · -- reorg
    intro Ω₀ Ω₁ s S hreorg _ ih hdom₀
    exact SymEvalStmt.reorg (hreorg.frame_applySubst_of_avoids havoid hdom₀)
      (ih (fun x => (hreorg.var_none_iff x).trans (hdom₀ x)))
  · -- skip
    intro Ω _
    exact SymEvalStmt.skip (Ω_f.union (Ω.applySubst sub))
  · -- seq
    intro Ω s₀ s₁ S₀ S heval₀ _ ih₀ ih_cont hdom₀
    exact SymEvalStmt.seq (ih₀ hdom₀)
      (ih_cont (fun hmem x => (heval₀.var_none_iff hmem x).trans (hdom₀ x)))
  · -- ifTrue
    intro Ω Ω' op s₀ s₁ S hcond _ ih hdom₀
    exact SymEvalStmt.ifTrue (hcond.frame_applySubst_of_avoids havoid hdom₀)
      (ih (fun x => (hcond.var_none_iff x).trans (hdom₀ x)))
  · -- ifFalse
    intro Ω Ω' op s₀ s₁ S hcond _ ih hdom₀
    exact SymEvalStmt.ifFalse (hcond.frame_applySubst_of_avoids havoid hdom₀)
      (ih (fun x => (hcond.var_none_iff x).trans (hdom₀ x)))
  · -- ifSymbolic
    intro Ω Ω' op v σ s₀ s₁ S₀ S₁ hcond hsym _ _ ih₀ ih₁ hdom₀
    have hsym' : (v.applySubst sub).stripLoans = .sym (sub.sym σ) .bool := by
      rw [Val.stripLoans_applySubst, hsym]; rfl
    have hdom' : ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hcond.var_none_iff x).trans (hdom₀ x)
    have ih₀' := ih₀ (fun x => (State.substSym_apply_eq_none_iff Ω' σ .true (.var x)).trans (hdom' x))
    have ih₁' := ih₁ (fun x => (State.substSym_apply_eq_none_iff Ω' σ .false (.var x)).trans (hdom' x))
    have heq₀ : Ω_f.union ((Ω'.substSym σ .true).applySubst sub) =
        (Ω_f.union (Ω'.applySubst sub)).substSym (sub.sym σ) .true := by
      rw [← State.substSym_applySubst hinj, ← State.union_substSym_right (havoid.freshSym σ)]
      rfl
    have heq₁ : Ω_f.union ((Ω'.substSym σ .false).applySubst sub) =
        (Ω_f.union (Ω'.applySubst sub)).substSym (sub.sym σ) .false := by
      rw [← State.substSym_applySubst hinj, ← State.union_substSym_right (havoid.freshSym σ)]
      rfl
    rw [heq₀] at ih₀'
    rw [heq₁] at ih₁'
    rw [List.map_append]
    exact SymEvalStmt.ifSymbolic (hcond.frame_applySubst_of_avoids havoid hdom₀) hsym' ih₀' ih₁'
  · -- matchSum
    intro Ω p s₀ s₁ s v S hread hbranch _ ih hdom₀
    have hdisj := havoid.disjoint hdom₀
    exact SymEvalStmt.matchSum
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      (hbranch.applySubst_idVar sub)
      (ih hdom₀)
  · -- matchSymbolic
    intro Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁ hdom₀
    have hdisj := havoid.disjoint hdom₀
    have hsym' : (v.applySubst sub).stripLoans = .sym (sub.sym σ) (.sum τ₀ τ₁) := by
      rw [Val.stripLoans_applySubst, hsym]; rfl
    have ih₀' := ih₀ (fun x => (State.substSym_apply_eq_none_iff Ω σ (.left (.sym σ₀ τ₀) τ₁) (.var x)).trans (hdom₀ x))
    have ih₁' := ih₁ (fun x => (State.substSym_apply_eq_none_iff Ω σ (.right (.sym σ₁ τ₁) τ₀) (.var x)).trans (hdom₀ x))
    have heq₀ : Ω_f.union ((Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)).applySubst sub) =
        (Ω_f.union (Ω.applySubst sub)).substSym (sub.sym σ) (.left (.sym (sub.sym σ₀) τ₀) τ₁) := by
      rw [← State.substSym_applySubst hinj, ← State.union_substSym_right (havoid.freshSym σ)]
      rfl
    have heq₁ : Ω_f.union ((Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)).applySubst sub) =
        (Ω_f.union (Ω.applySubst sub)).substSym (sub.sym σ) (.right (.sym (sub.sym σ₁) τ₁) τ₀) := by
      rw [← State.substSym_applySubst hinj, ← State.union_substSym_right (havoid.freshSym σ)]
      rfl
    rw [heq₀] at ih₀'
    rw [heq₁] at ih₁'
    rw [List.map_append]
    exact SymEvalStmt.matchSymbolic
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      hsym'
      (State.FreshSym.union (havoid.freshSym σ₀) (hfresh₀.applySubst hinj))
      (State.FreshSym.union (havoid.freshSym σ₁) (hfresh₁.applySubst hinj))
      ih₀' ih₁'
  · -- output
    intro Ω p v v' hread hcopy hdom₀
    have hdisj := havoid.disjoint hdom₀
    exact SymEvalStmt.output
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      (hcopy.frame_applySubst_of_avoids havoid)
  · -- assign
    intro Ω Ω' Ω'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v hdom₀
    have hrv_u := hrv.frame_applySubst_of_avoids havoid hdom₀
    have hdom' : ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hrv.var_none_iff x).trans (hdom₀ x)
    have hdisj' := havoid.disjoint hdom'
    have hres_u := (hres.applySubst_idVar hinj hvar).frame_left hdisj'
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh_sub : (Ω''.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω''.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω''.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [State.union_apply, havoid.freshUnnamed u, hfresh_sub]
    simp only [List.map, State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
    rw [State.union_set_right]
    exact SymEvalStmt.assign hrv_u hres_u
      (State.lookup_union_right hdisj' hlook_sub) (by simpa using hoverwrite)
      (State.update_union_right hdisj' hlook_sub hupd_sub) hfresh_u
      (by simpa using hsize_p) (by simpa using hsize_v)
  · -- ret
    intro Ω _
    exact SymEvalStmt.ret (Ω_f.union (Ω.applySubst sub))
  · -- panic
    intro Ω _
    exact SymEvalStmt.panic (Ω_f.union (Ω.applySubst sub))
  · -- brk
    intro Ω i _
    exact SymEvalStmt.brk (Ω_f.union (Ω.applySubst sub)) i
  · -- cont
    intro Ω i _
    exact SymEvalStmt.cont (Ω_f.union (Ω.applySubst sub)) i
  · -- loop
    intro Ω s S_body S hbody _ ih_body ih_cont hdom₀
    exact SymEvalStmt.loop (ih_body hdom₀)
      (ih_cont (fun hmem x => (hbody.var_none_iff hmem x).trans (hdom₀ x)))
  · -- callSymbolic
    intro Ω₀ Ω_n Ω_abs Ω' dest fnName args fd argVals As v_out v_p h u
      hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v hdom₀
    have hargs_u := hargs.frame_applySubst_of_avoids havoid hdom₀
    have hdom_n : ∀ x : Var, Ω_n (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hargs.var_none_iff x).trans (hdom₀ x)
    have hinst_u := hinst.frame_applySubst_of_avoids havoid hdom_n
    have habs_u : Ω_f.union (Ω_abs.applySubst sub) =
        (Ω_f.union (Ω_n.applySubst sub)).pushAbsList (As.map (RegionAbs.applySubst sub)) := by
      rw [habs, State.applySubst_pushAbsList, State.union_pushAbsList_right]
    have hdom_abs : ∀ x : Var, Ω_abs (.var x) = none ↔ Ω_l (.var x) = none := by
      intro x; rw [habs, State.pushAbsList_apply]; exact hdom_n x
    have hdisj_abs := havoid.disjoint hdom_abs
    have hres_u := (hres.applySubst_idVar hinj hvar).frame_left hdisj_abs
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh_sub : (Ω'.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω'.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω'.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [State.union_apply, havoid.freshUnnamed u, hfresh_sub]
    simp only [List.map, State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
    rw [State.union_set_right]
    exact SymEvalStmt.callSymbolic hfd hargs_u hinst_u habs_u hres_u
      (State.lookup_union_right hdisj_abs hlook_sub) (by simpa using hoverwrite)
      (State.update_union_right hdisj_abs hlook_sub hupd_sub) hfresh_u
      (by simpa using hsize_p) (by simpa using hsize_v)
  · -- join
    intro Ω s S₀ S heval₀ hjoin hback ih hdom₀
    refine SymEvalStmt.join (ih hdom₀) ?_ ?_
    · intro r Ω₀' hmem₀
      obtain ⟨⟨r', Ω₀⟩, hmem₀_orig, hEq⟩ := List.mem_map.mp hmem₀
      cases hEq
      obtain ⟨Ω₁, hmem₁, hrel⟩ := hjoin r Ω₀ hmem₀_orig
      have hdom_b : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none :=
        fun x => (heval₀.var_none_iff hmem₀_orig x).trans (hdom₀ x)
      exact ⟨Ω_f.union (Ω₁.applySubst sub),
        List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) hmem₁,
        hrel.frame_applySubst_of_avoids havoid hdom_b⟩
    · intro r Ω₁' hmem₁
      obtain ⟨⟨r', Ω₁⟩, hmem₁_orig, hEq⟩ := List.mem_map.mp hmem₁
      cases hEq
      obtain ⟨Ω₀, hmem₀, hrel⟩ := hback r Ω₁ hmem₁_orig
      have hdom_b : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none :=
        fun x => (heval₀.var_none_iff hmem₀ x).trans (hdom₀ x)
      exact ⟨Ω_f.union (Ω₀.applySubst sub),
        List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) hmem₀,
        hrel.frame_applySubst_of_avoids havoid hdom_b⟩
  · -- loopFixpoint
    intro Ω₀ Ω_inv s S_body S_exit S hinit hbody hinv hexit _ ih_body ih_cont hdom₀
    have hdom_inv : ∀ x : Var, Ω_inv (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hinit.var_eq_none_iff x).symm.trans (hdom₀ x)
    refine SymEvalStmt.loopFixpoint
      (hinit.frame_applySubst_of_avoids havoid hdom₀)
      (ih_body hdom_inv) ?_ ?_
      (ih_cont (fun hmem x => (hbody.var_none_iff (hexit _ _ hmem) x).trans (hdom_inv x)))
    · intro r Ω' hmem
      obtain ⟨⟨r', Ω_b⟩, hmem_b, hEq⟩ := List.mem_map.mp hmem
      cases hEq
      rcases hinv r Ω_b hmem_b with ⟨rfl, hrel⟩ | hex
      · have hdom_b : ∀ x : Var, Ω_b (.var x) = none ↔ Ω_l (.var x) = none :=
          fun x => (hbody.var_none_iff hmem_b x).trans (hdom_inv x)
        exact Or.inl ⟨rfl, hrel.frame_applySubst_of_avoids havoid hdom_b⟩
      · exact Or.inr (List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) hex)
    · intro r Ω' hmem
      obtain ⟨⟨r', Ω_e⟩, hmem_e, hEq⟩ := List.mem_map.mp hmem
      cases hEq
      exact List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) (hexit r Ω_e hmem_e)
  · -- SymEvalCont.nil
    intro s₁ _
    exact SymEvalCont.nil s₁
  · -- SymEvalCont.consUnit
    intro Ω rest S₁ S_rest s₁ _ _ ih₁ ih_rest hdom_list
    rw [List.map_append]
    exact SymEvalCont.consUnit
      (ih₁ (hdom_list (List.mem_cons_self ..)))
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalCont.consNonUnit
    intro r Ω rest S_rest s₁ hr _ ih_rest hdom_list
    exact SymEvalCont.consNonUnit hr
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.nil
    intro s _
    exact SymEvalLoopCont.nil s
  · -- SymEvalLoopCont.consBreakInner
    intro Ω rest S_rest s _ ih_rest hdom_list
    exact SymEvalLoopCont.consBreakInner
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consBreakOuter
    intro i Ω rest S_rest s _ ih_rest hdom_list
    exact SymEvalLoopCont.consBreakOuter
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consContinueInner
    intro Ω rest S_loop S_rest s _ _ ih_loop ih_rest hdom_list
    rw [List.map_append]
    exact SymEvalLoopCont.consContinueInner
      (ih_loop (hdom_list (List.mem_cons_self ..)))
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consContinueOuter
    intro i Ω rest S_rest s _ ih_rest hdom_list
    exact SymEvalLoopCont.consContinueOuter
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consPanic
    intro Ω rest S_rest s _ ih_rest hdom_list
    exact SymEvalLoopCont.consPanic
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consReturn
    intro Ω rest S_rest s _ ih_rest hdom_list
    exact SymEvalLoopCont.consReturn
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)))

theorem Val.containsLoan_applySubst_image {sub : IdSubst} {v : Val} {ℓ' : Loan}
    (h : (v.applySubst sub).containsLoan ℓ' = Bool.true) :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => simp [Val.applySubst, Val.containsLoan] at h
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.applySubst, Val.containsLoan, Bool.or_eq_true] at h
    exact h.elim ih₀ ih₁
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ =>
    simp only [Val.applySubst, Val.containsLoan, beq_iff_eq] at h
    exact ⟨ℓ, h.symm⟩
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.applySubst, Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hv
    · exact ⟨ℓ, rfl⟩
    · exact ih hv

theorem Val.containsSym_applySubst_image {sub : IdSubst} {v : Val} {σ' : SymId}
    (h : (v.applySubst sub).containsSym σ' = Bool.true) :
    ∃ σ, sub.sym σ = σ' := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.applySubst, Val.containsSym] at h
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.applySubst, Val.containsSym, Bool.or_eq_true] at h
    exact h.elim ih₀ ih₁
  | sym σ _ =>
    simp only [Val.applySubst, Val.containsSym, beq_iff_eq] at h
    exact ⟨σ, h.symm⟩

theorem SubstAvoidsFrame.freshLoan_of_containsLoan {sub : IdSubst} {Ω_l Ω_f Ω : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f) {ℓ' : Loan}
    (hcon : (Ω.applySubst sub).containsLoan ℓ') :
    Ω_f.FreshLoan ℓ' := by
  rcases hcon with ⟨id', w, hget, hw⟩ | ⟨A', hA', hconA⟩
  · obtain ⟨_, _, _, _, rfl⟩ := State.applySubst_apply_of_some havoid.inj hget
    obtain ⟨ℓ, rfl⟩ := Val.containsLoan_applySubst_image hw
    exact havoid.freshLoan ℓ
  · simp only [State.applySubst_abs, List.mem_map] at hA'
    obtain ⟨A, _, rfl⟩ := hA'
    simp only [RegionAbs.applySubst, RegionAbs.containsLoan, List.any_map, List.any_eq_true,
      Function.comp_apply] at hconA
    obtain ⟨v, _, hv⟩ := hconA
    obtain ⟨ℓ, rfl⟩ := Val.containsLoan_applySubst_image hv
    exact havoid.freshLoan ℓ

theorem SubstAvoidsFrame.freshSym_of_containsSym {sub : IdSubst} {Ω_l Ω_f Ω : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f) {σ' : SymId}
    (hcon : (Ω.applySubst sub).containsSym σ') :
    Ω_f.FreshSym σ' := by
  rcases hcon with ⟨id', w, hget, hw⟩ | ⟨A', hA', hconA⟩
  · obtain ⟨_, _, _, _, rfl⟩ := State.applySubst_apply_of_some havoid.inj hget
    obtain ⟨σ, rfl⟩ := Val.containsSym_applySubst_image hw
    exact havoid.freshSym σ
  · simp only [State.applySubst_abs, List.mem_map] at hA'
    obtain ⟨A, _, rfl⟩ := hA'
    simp only [RegionAbs.applySubst, RegionAbs.containsSym, List.any_map, List.any_eq_true,
      Function.comp_apply] at hconA
    obtain ⟨v, _, hv⟩ := hconA
    obtain ⟨σ, rfl⟩ := Val.containsSym_applySubst_image hv
    exact havoid.freshSym σ

/-- Any two states renamed by `sub` satisfying `SubstAvoidsFrame sub Ω_l Ω_f` and sharing
    the variable domain of `Ω_l` are automatically `LeFramable` with `Ω_f`. -/
theorem SubstAvoidsFrame.leFramable {sub : IdSubst} {Ω_l Ω_f Ω₁ Ω₂ : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hdom₁ : ∀ x : Var, Ω₁ (.var x) = none ↔ Ω_l (.var x) = none)
    (hdom₂ : ∀ x : Var, Ω₂ (.var x) = none ↔ Ω_l (.var x) = none) :
    LeFramable (Ω₁.applySubst sub) (Ω₂.applySubst sub) Ω_f where
  disj_left := havoid.disjoint hdom₁
  disj_right := havoid.disjoint hdom₂
  framable_left := ⟨havoid.noBorrow, fun _ hf h₁ => havoid.freshLoan_of_containsLoan h₁ hf⟩
  framable_right := ⟨havoid.noBorrow, fun _ hf h₂ => havoid.freshLoan_of_containsLoan h₂ hf⟩
  freshSym_left := fun _ h₁ => havoid.freshSym_of_containsSym h₁
  freshSym_right := fun _ h₂ => havoid.freshSym_of_containsSym h₂

/-- **Lemma D.4 (Frame Rule for `SymEvalStmt`, multi-branch form)**:
    If `SymEvalStmt prog Ω_l s S` and `LeFramable Ω_l Ω_r Ω_f`, then for
    `sub := IdSubst.avoiding Ω_l Ω_r Ω_f`, `SymEvalStmt prog (Ω_f.union Ω_l) s` evaluates to
    `S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))`. -/
theorem SymEvalStmt.frame_left {prog : Prog} {Ω_l Ω_r Ω_f : State}
    {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω_l s S)
    (hframe : LeFramable Ω_l Ω_r Ω_f) :
    SymEvalStmt prog (Ω_f.union Ω_l) s
      (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst (IdSubst.avoiding Ω_l Ω_r Ω_f))))) := by
  have havoid := SubstAvoidsFrame.of_leFramable hframe
  have h := heval.frame_applySubst_of_avoids havoid (fun _ => Iff.rfl)
  simpa using h

/-- **Lemma D.4 (Frame Rule for single-branch `SymEvalStmt`, left-union form)**:
    If `SymEvalStmt prog Ω_l s [(r, Ω_r)]` and `LeFramable Ω_l Ω_r Ω_f`, then
    `SymEvalStmt prog (Ω_f.union Ω_l) s [(r, Ω_f.union Ω_r)]`. -/
theorem SymEvalStmt.frame_left_single {prog : Prog} {Ω_l Ω_r Ω_f : State}
    {s : Stmt} {r : Outcome}
    (heval : SymEvalStmt prog Ω_l s [(r, Ω_r)])
    (hframe : LeFramable Ω_l Ω_r Ω_f) :
    SymEvalStmt prog (Ω_f.union Ω_l) s [(r, Ω_f.union Ω_r)] := by
  have h := heval.frame_left hframe
  simpa using h

/-- **Lemma D.4 (Frame Rule for single-branch `SymEvalStmt`, right-union form when `Ω_f.abs = []`)**:
    If `SymEvalStmt prog Ω_l s [(r, Ω_r)]`, `LeFramable Ω_l Ω_r Ω_f`, and `Ω_f.abs = []`, then
    `SymEvalStmt prog (Ω_l.union Ω_f) s [(r, Ω_r.union Ω_f)]`. -/
theorem SymEvalStmt.frame_single {prog : Prog} {Ω_l Ω_r Ω_f : State}
    {s : Stmt} {r : Outcome}
    (heval : SymEvalStmt prog Ω_l s [(r, Ω_r)])
    (hframe : LeFramable Ω_l Ω_r Ω_f) (habs : Ω_f.abs = []) :
    SymEvalStmt prog (Ω_l.union Ω_f) s [(r, Ω_r.union Ω_f)] := by
  rw [State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_left.1 id).symm) (Or.inr habs),
      State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_right.1 id).symm) (Or.inr habs)]
  exact heval.frame_left_single hframe

/-! ### Framing `StepEvalStmt` (`LLBC` and `LLBC+`) -/

/-- Union a frame state `Ω_f` on the left of a `StepResult`. -/
def StepResult.unionLeft (Ω_f : State) : StepResult → StepResult
  | .done r Ω => .done r (Ω_f.union Ω)
  | .div => .div

/-- Union a frame state `Ω_f` on the right of a `StepResult`. -/
def StepResult.unionRight (Ω_f : State) : StepResult → StepResult
  | .done r Ω => .done r (Ω.union Ω_f)
  | .div => .div

@[simp]
theorem StepResult.unionLeft_done (Ω_f : State) (r : Outcome) (Ω : State) :
    (StepResult.done r Ω).unionLeft Ω_f = .done r (Ω_f.union Ω) := rfl

@[simp]
theorem StepResult.unionLeft_div (Ω_f : State) :
    StepResult.div.unionLeft Ω_f = .div := rfl

@[simp]
theorem StepResult.unionRight_done (Ω_f : State) (r : Outcome) (Ω : State) :
    (StepResult.done r Ω).unionRight Ω_f = .done r (Ω.union Ω_f) := rfl

@[simp]
theorem StepResult.unionRight_div (Ω_f : State) :
    StepResult.div.unionRight Ω_f = .div := rfl

theorem SubstAvoidsFrame.of_noVar {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) (Ω : State) :
    SubstAvoidsFrame sub Ω Ω_f :=
  { havoid with disj_var := fun x => Or.inl (hnoVar x) }

theorem State.freshVarShift_union_right_of_noVar {Ω_f Ω : State}
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    (Ω_f.union Ω).freshVarShift = Ω.freshVarShift := by
  apply State.freshVarShift_eq_of_var_dom_iff
  intro x
  simp [State.union_apply, hnoVar x]

theorem InitVars.frame_applySubst_of_noVar {sub : IdSubst} {Ω_l Ω_f Ω Ω' : State}
    {xs : List (Var × Ty)}
    (hinit : InitVars Ω xs Ω')
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    InitVars (Ω_f.union (Ω.applySubst sub)) xs (Ω_f.union (Ω'.applySubst sub)) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  induction hinit with
  | nil Ω =>
    exact InitVars.nil (Ω_f.union (Ω.applySubst sub))
  | @cons Ω Ω' x τ xs hfresh _ ih =>
    have hfresh_sub : (Ω.applySubst sub) (.var x) = none := by
      have happ := Ω.applySubst_apply hinj (.var x)
      simpa [IdSubst.applyIdent, hvar, hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω.applySubst sub)) (.var x) = none := by
      simp [State.union_apply, hnoVar x, hfresh_sub]
    have hset : (Ω_f.union (Ω.applySubst sub)).set (.var x) (.bot τ) =
        Ω_f.union ((Ω.set (.var x) (.bot τ)).applySubst sub) := by
      rw [State.applySubst_set hinj, IdSubst.applyIdent_var, hvar, id_eq, State.union_set_right]
      rfl
    rw [← hset] at ih
    exact InitVars.cons hfresh_u ih

theorem PassArgs.frame_applySubst_of_noVar {sub : IdSubst} {m : SymMode} {Ω_l Ω_f Ω Ω' : State}
    {xs : List (Var × Ty)} {ops : List Operand}
    (hpass : PassArgs m Ω xs ops Ω')
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    PassArgs m (Ω_f.union (Ω.applySubst sub)) xs ops (Ω_f.union (Ω'.applySubst sub)) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  induction hpass with
  | nil Ω =>
    exact PassArgs.nil (Ω_f.union (Ω.applySubst sub))
  | @cons Ω₀ Ω₁ Ω₂ x τ xs op ops v hop hfresh _ hsize ih =>
    have hop_u := hop.frame_applySubst_of_avoids (havoid.of_noVar hnoVar Ω₀) (fun _ => Iff.rfl)
    have hfresh_sub : (Ω₁.applySubst sub) (.var x) = none := by
      have happ := Ω₁.applySubst_apply hinj (.var x)
      simpa [IdSubst.applyIdent, hvar, hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω₁.applySubst sub)) (.var x) = none := by
      simp [State.union_apply, hnoVar x, hfresh_sub]
    have hset : (Ω_f.union (Ω₁.applySubst sub)).set (.var x) (v.applySubst sub) =
        Ω_f.union ((Ω₁.set (.var x) v).applySubst sub) := by
      rw [State.applySubst_set hinj, IdSubst.applyIdent_var, hvar, id_eq, State.union_set_right]
    rw [← hset] at ih
    exact PassArgs.cons hop_u hfresh_u ih (by simpa using hsize)

theorem DropVars.frame_applySubst_of_noVar {sub : IdSubst} {m : SymMode} {Ω_l Ω_f Ω Ω' : State}
    {xs : List (Var × Ty)}
    (hdrop : DropVars m Ω xs Ω')
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    DropVars m (Ω_f.union (Ω.applySubst sub)) xs (Ω_f.union (Ω'.applySubst sub)) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  induction hdrop with
  | nil Ω =>
    exact DropVars.nil (Ω_f.union (Ω.applySubst sub))
  | @cons Ω₀ Ω₁ Ω₂ x τ xs h v_p u hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    have hdisj₀ := (havoid.of_noVar hnoVar Ω₀).disjoint (fun _ => Iff.rfl)
    have hres_u := (hres.applySubst_idVar hinj hvar).frame_left hdisj₀
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh_sub : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω₁.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [State.union_apply, havoid.freshUnnamed u, hfresh_sub]
    have heq : ((Ω_f.union (Ω₁.applySubst sub)).set (.unnamed (sub.unnamed u)) (v_p.applySubst sub)).erase (.var x) =
        Ω_f.union (((Ω₁.set (.unnamed u) v_p).erase (.var x)).applySubst sub) := by
      rw [State.applySubst_erase hinj, State.applySubst_set hinj, IdSubst.applyIdent_var,
        IdSubst.applyIdent_unnamed, hvar, id_eq, State.union_erase_right (hnoVar x), State.union_set_right]
    rw [← heq] at ih
    exact DropVars.cons hres_u (State.lookup_union_right hdisj₀ hlook_sub)
      (by simpa using hoverwrite) (State.update_union_right hdisj₀ hlook_sub hupd_sub)
      hfresh_u ih (by simpa using hsize_p)

theorem PopReturn.frame_applySubst_of_noVar {sub : IdSubst} {m : SymMode} {Ω_l Ω_f Ω Ω' : State}
    {retVar : Var} {retTy : Ty} {dest : Place}
    (hpop : PopReturn m Ω retVar retTy dest Ω')
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    PopReturn m (Ω_f.union (Ω.applySubst sub)) retVar retTy dest (Ω_f.union (Ω'.applySubst sub)) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    rename_i Ω₁ Ω₂ h v_ret v_p u
    have hmove_u := hmove.frame_applySubst_of_avoids (havoid.of_noVar hnoVar Ω) (fun _ => Iff.rfl)
    have herase : (Ω_f.union (Ω₁.applySubst sub)).erase (.var retVar) =
        Ω_f.union ((Ω₁.erase (.var retVar)).applySubst sub) := by
      rw [State.applySubst_erase hinj, IdSubst.applyIdent_var, hvar, id_eq, State.union_erase_right (hnoVar retVar)]
    have hdisj₁ := (havoid.of_noVar hnoVar (Ω₁.erase (.var retVar))).disjoint (fun _ => Iff.rfl)
    have hres_u : ResolvePlace ((Ω_f.union (Ω₁.applySubst sub)).erase (.var retVar)) .mut dest (h.applySubst sub) := by
      rw [herase]
      exact (hres.applySubst_idVar hinj hvar).frame_left hdisj₁
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hlook_u : ((Ω_f.union (Ω₁.applySubst sub)).erase (.var retVar)).lookup (h.applySubst sub) =
        some (v_p.applySubst sub) := by
      rw [herase]
      exact State.lookup_union_right hdisj₁ hlook_sub
    have hupd_u : ((Ω_f.union (Ω₁.applySubst sub)).erase (.var retVar)).update (h.applySubst sub) (v_ret.applySubst sub) =
        some (Ω_f.union (Ω₂.applySubst sub)) := by
      rw [herase]
      exact State.update_union_right hdisj₁ hlook_sub hupd_sub
    have hfresh_sub : (Ω₂.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₂.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω₂.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [State.union_apply, havoid.freshUnnamed u, hfresh_sub]
    rw [State.applySubst_set hinj, IdSubst.applyIdent_unnamed, State.union_set_right]
    exact PopReturn.mk hmove_u hres_u hlook_u (by simpa using hoverwrite) hupd_u hfresh_u
      (by simpa using hsize_p) (by simpa using hsize_v)

/-- **Lemma D.4 (Frame Rule for `StepEvalStmt` under collision-avoiding substitution)**:
    If `StepEvalStmt m prog n Ω s res`, `SubstAvoidsFrame sub Ω_l Ω_f`, and `Ω_f` contains
    no named variables (`∀ x : Var, Ω_f (.var x) = none`), then
    `StepEvalStmt m prog n (Ω_f.union (Ω.applySubst sub)) s ((res.applySubst sub).unionLeft Ω_f)`. -/
theorem StepEvalStmt.frame_applySubst_of_noVar {sub : IdSubst} {m : SymMode} {prog : Prog} {n : Nat}
    {Ω_l Ω_f Ω : State} {s : Stmt} {res : StepResult}
    (heval : StepEvalStmt m prog n Ω s res)
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    StepEvalStmt m prog n (Ω_f.union (Ω.applySubst sub)) s ((res.applySubst sub).unionLeft Ω_f) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  induction heval with
  | zero Ω s =>
    exact StepEvalStmt.zero (Ω_f.union (Ω.applySubst sub)) s
  | @reorg _ Ω₀ _ _ _ hreorg _ ih =>
    exact StepEvalStmt.reorg
      (hreorg.frame_applySubst_of_avoids (havoid.of_noVar hnoVar Ω₀) (fun _ => Iff.rfl)) ih
  | skip n Ω =>
    exact StepEvalStmt.skip n (Ω_f.union (Ω.applySubst sub))
  | seqUnit _ _ ih₀ ih₁ =>
    exact StepEvalStmt.seqUnit ih₀ ih₁
  | seqPropagate hr _ ih₀ =>
    exact StepEvalStmt.seqPropagate hr ih₀
  | seqDiv _ ih₀ =>
    exact StepEvalStmt.seqDiv ih₀
  | @ifTrue _ Ω _ _ _ _ _ hcond _ ih =>
    exact StepEvalStmt.ifTrue
      (hcond.frame_applySubst_of_avoids (havoid.of_noVar hnoVar Ω) (fun _ => Iff.rfl)) ih
  | @ifFalse _ Ω _ _ _ _ _ hcond _ ih =>
    exact StepEvalStmt.ifFalse
      (hcond.frame_applySubst_of_avoids (havoid.of_noVar hnoVar Ω) (fun _ => Iff.rfl)) ih
  | @matchSum _ Ω _ _ _ _ _ _ hread hbranch _ ih =>
    have hdisj := (havoid.of_noVar hnoVar Ω).disjoint (fun _ => Iff.rfl)
    exact StepEvalStmt.matchSum
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      (hbranch.applySubst_idVar sub) ih
  | @output _ Ω _ _ _ hread hcopy =>
    have hdisj := (havoid.of_noVar hnoVar Ω).disjoint (fun _ => Iff.rfl)
    exact StepEvalStmt.output
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      (hcopy.frame_applySubst_of_avoids havoid)
  | @assign n Ω Ω' Ω'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    have hrv_u := hrv.frame_applySubst_of_avoids (havoid.of_noVar hnoVar Ω) (fun _ => Iff.rfl)
    have hdisj' := (havoid.of_noVar hnoVar Ω').disjoint (fun _ => Iff.rfl)
    have hres_u := (hres.applySubst_idVar hinj hvar).frame_left hdisj'
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh_sub : (Ω''.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω''.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω''.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [State.union_apply, havoid.freshUnnamed u, hfresh_sub]
    simp only [StepResult.applySubst_done, StepResult.unionLeft_done,
      State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
    rw [State.union_set_right]
    exact StepEvalStmt.assign hrv_u hres_u
      (State.lookup_union_right hdisj' hlook_sub) (by simpa using hoverwrite)
      (State.update_union_right hdisj' hlook_sub hupd_sub) hfresh_u
      (by simpa using hsize_p) (by simpa using hsize_v)
  | ret n Ω =>
    exact StepEvalStmt.ret n (Ω_f.union (Ω.applySubst sub))
  | panic n Ω =>
    exact StepEvalStmt.panic n (Ω_f.union (Ω.applySubst sub))
  | brk n Ω i =>
    exact StepEvalStmt.brk n (Ω_f.union (Ω.applySubst sub)) i
  | cont n Ω i =>
    exact StepEvalStmt.cont n (Ω_f.union (Ω.applySubst sub)) i
  | loopBreakInner _ ih =>
    exact StepEvalStmt.loopBreakInner ih
  | loopBreakOuter _ ih =>
    exact StepEvalStmt.loopBreakOuter ih
  | loopContinueInner _ _ ih₁ ih₂ =>
    exact StepEvalStmt.loopContinueInner ih₁ ih₂
  | loopContinueOuter _ ih =>
    exact StepEvalStmt.loopContinueOuter ih
  | loopPanic _ ih =>
    exact StepEvalStmt.loopPanic ih
  | loopReturn _ ih =>
    exact StepEvalStmt.loopReturn ih
  | loopDiv _ ih =>
    exact StepEvalStmt.loopDiv ih
  | @callRet n Ω₀ Ω₁ Ω₂ Ω₃ Ω₄ Ω₅ dest fnName args fd hfd hargs hinit hbody hdrop hpop ih =>
    have hshift : (Ω_f.union (Ω₀.applySubst sub)).freshVarShift = Ω₀.freshVarShift := by
      rw [State.freshVarShift_union_right_of_noVar hnoVar,
          State.freshVarShift_applySubst_of_var_id hinj hvar]
    have hargs' := hargs.frame_applySubst_of_noVar havoid hnoVar
    have hinit' := hinit.frame_applySubst_of_noVar havoid hnoVar
    have hdrop' := hdrop.frame_applySubst_of_noVar havoid hnoVar
    have hpop' := hpop.frame_applySubst_of_noVar havoid hnoVar
    rw [← hshift] at hargs' hinit' ih hdrop' hpop'
    exact StepEvalStmt.callRet hfd hargs' hinit' ih hdrop' hpop'
  | @callPanic n Ω₀ Ω₁ Ω₂ Ω₃ dest fnName args fd hfd hargs hinit hbody ih =>
    have hshift : (Ω_f.union (Ω₀.applySubst sub)).freshVarShift = Ω₀.freshVarShift := by
      rw [State.freshVarShift_union_right_of_noVar hnoVar,
          State.freshVarShift_applySubst_of_var_id hinj hvar]
    have hargs' := hargs.frame_applySubst_of_noVar havoid hnoVar
    have hinit' := hinit.frame_applySubst_of_noVar havoid hnoVar
    rw [← hshift] at hargs' hinit' ih
    exact StepEvalStmt.callPanic hfd hargs' hinit' ih
  | @callDiv n Ω₀ Ω₁ Ω₂ dest fnName args fd hfd hargs hinit hbody ih =>
    have hshift : (Ω_f.union (Ω₀.applySubst sub)).freshVarShift = Ω₀.freshVarShift := by
      rw [State.freshVarShift_union_right_of_noVar hnoVar,
          State.freshVarShift_applySubst_of_var_id hinj hvar]
    have hargs' := hargs.frame_applySubst_of_noVar havoid hnoVar
    have hinit' := hinit.frame_applySubst_of_noVar havoid hnoVar
    rw [← hshift] at hargs' hinit' ih
    exact StepEvalStmt.callDiv hfd hargs' hinit' ih

/-- **Lemma D.4 (Frame Rule for terminating `StepEvalStmt`, left-union form)**:
    If `StepEvalStmt m prog n Ω_l s (.done r Ω_r)`, `LeFramable Ω_l Ω_r Ω_f`, and
    `∀ x : Var, Ω_f (.var x) = none`, then
    `StepEvalStmt m prog n (Ω_f.union Ω_l) s (.done r (Ω_f.union Ω_r))`. -/
theorem StepEvalStmt.frame_left_done {m : SymMode} {prog : Prog} {n : Nat}
    {Ω_l Ω_r Ω_f : State} {s : Stmt} {r : Outcome}
    (heval : StepEvalStmt m prog n Ω_l s (.done r Ω_r))
    (hframe : LeFramable Ω_l Ω_r Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    StepEvalStmt m prog n (Ω_f.union Ω_l) s (.done r (Ω_f.union Ω_r)) := by
  have havoid := SubstAvoidsFrame.of_leFramable hframe
  have h := heval.frame_applySubst_of_noVar havoid hnoVar
  simpa using h

/-- **Lemma D.4 (Frame Rule for terminating `StepEvalStmt`, right-union form when `Ω_f.abs = []`)**:
    If `StepEvalStmt m prog n Ω_l s (.done r Ω_r)`, `LeFramable Ω_l Ω_r Ω_f`,
    `∀ x : Var, Ω_f (.var x) = none`, and `Ω_f.abs = []`, then
    `StepEvalStmt m prog n (Ω_l.union Ω_f) s (.done r (Ω_r.union Ω_f))`. -/
theorem StepEvalStmt.frame_done {m : SymMode} {prog : Prog} {n : Nat}
    {Ω_l Ω_r Ω_f : State} {s : Stmt} {r : Outcome}
    (heval : StepEvalStmt m prog n Ω_l s (.done r Ω_r))
    (hframe : LeFramable Ω_l Ω_r Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none)
    (habs : Ω_f.abs = []) :
    StepEvalStmt m prog n (Ω_l.union Ω_f) s (.done r (Ω_r.union Ω_f)) := by
  rw [State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_left.1 id).symm) (Or.inr habs),
      State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_right.1 id).symm) (Or.inr habs)]
  exact heval.frame_left_done hframe hnoVar

/-- **Lemma D.4 (Frame Rule for diverging `StepEvalStmt`, left-union form)**:
    If `StepEvalStmt m prog n Ω_l s .div`, `LeFramable Ω_l Ω_l Ω_f`, and
    `∀ x : Var, Ω_f (.var x) = none`, then
    `StepEvalStmt m prog n (Ω_f.union Ω_l) s .div`. -/
theorem StepEvalStmt.frame_left_div {m : SymMode} {prog : Prog} {n : Nat}
    {Ω_l Ω_f : State} {s : Stmt}
    (heval : StepEvalStmt m prog n Ω_l s .div)
    (hframe : LeFramable Ω_l Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    StepEvalStmt m prog n (Ω_f.union Ω_l) s .div := by
  have havoid := SubstAvoidsFrame.of_leFramable hframe
  have h := heval.frame_applySubst_of_noVar havoid hnoVar
  simpa using h

/-- **Lemma D.4 (Frame Rule for `Diverges`)**:
    If `Diverges m prog Ω_l s`, `LeFramable Ω_l Ω_l Ω_f`, and
    `∀ x : Var, Ω_f (.var x) = none`, then `Diverges m prog (Ω_f.union Ω_l) s`. -/
theorem Diverges.frame_left {m : SymMode} {prog : Prog} {Ω_l Ω_f : State} {s : Stmt}
    (hdiv : Diverges m prog Ω_l s)
    (hframe : LeFramable Ω_l Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    Diverges m prog (Ω_f.union Ω_l) s :=
  fun n => (hdiv n).frame_left_div hframe hnoVar

end LeanDev.LLBCSharp
