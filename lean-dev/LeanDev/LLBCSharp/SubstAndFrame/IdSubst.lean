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
import LeanDev.LLBCSharp.LLBCPlus.RenameAnon
import LeanDev.LLBCSharp.Basic.Simulation
import LeanDev.LLBCSharp.StateWF.Semantics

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
  | .borrowShr ℓ τ => .borrowShr (sub.loan ℓ) τ
  | .borrowRes ℓ τ => .borrowRes (sub.loan ℓ) τ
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
  | bot _ | loanMut _ _ | sym _ _ | ignored _ | borrowShr _ _ | borrowRes _ _ => rfl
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
theorem Val.isEnvVal_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).isEnvVal = v.isEnvVal := by
  induction v <;> simp [Val.applySubst, Val.isEnvVal, *]

@[simp]
theorem Val.isPlainOrIgnored_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).isPlainOrIgnored = v.isPlainOrIgnored := by
  cases v <;> simp [Val.applySubst, Val.isPlainOrIgnored, Val.isPlainVal]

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

theorem beq_apply_of_injective {α : Type} [DecidableEq α] {f : α → α}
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
  | loanMut ℓ _ | borrowShr ℓ _ | borrowRes ℓ _ =>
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

theorem Val.containsLoanShr_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (v : Val) (ℓ : Loan) :
    (v.applySubst sub).containsLoanShr (sub.loan ℓ) = v.containsLoanShr ℓ := by
  induction v <;> simp [Val.applySubst, Val.containsLoanShr, beq_apply_of_injective hloan, *]

theorem Val.containsLoanMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (v : Val) (ℓ : Loan) :
    (v.applySubst sub).containsLoanMut (sub.loan ℓ) = v.containsLoanMut ℓ := by
  induction v <;> simp [Val.applySubst, Val.containsLoanMut, beq_apply_of_injective hloan, *]

theorem Val.containsLoanMut_of_applySubst {sub : IdSubst} {v : Val} {ℓ' : Loan}
    (h : (v.applySubst sub).containsLoanMut ℓ' = Bool.true) :
    ∃ ℓ, sub.loan ℓ = ℓ' ∧ v.containsLoanMut ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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

theorem Val.containsBorrowMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (v : Val) (ℓ : Loan) :
    (v.applySubst sub).containsBorrowMut (sub.loan ℓ) = v.containsBorrowMut ℓ := by
  induction v <;> simp [Val.applySubst, Val.containsBorrowMut, beq_apply_of_injective hloan, *]

theorem Val.countBorrowMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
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
  | borrowShr ℓ _ | borrowRes ℓ _ =>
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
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
  | loanMut ℓ _ | borrowShr ℓ _ | borrowRes ℓ _ =>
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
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

theorem RegionAbs.containsLoanShr_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (A : RegionAbs) (ℓ : Loan) :
    (A.applySubst sub).containsLoanShr (sub.loan ℓ) = A.containsLoanShr ℓ := by
  simp [RegionAbs.containsLoanShr, RegionAbs.applySubst, List.any_map, Function.comp_def,
    Val.containsLoanShr_applySubst hloan]

theorem RegionAbs.containsLoanMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (A : RegionAbs) (ℓ : Loan) :
    (A.applySubst sub).containsLoanMut (sub.loan ℓ) = A.containsLoanMut ℓ := by
  simp [RegionAbs.containsLoanMut, RegionAbs.applySubst, List.any_map, Function.comp_def,
    Val.containsLoanMut_applySubst hloan]

theorem RegionAbs.containsLoanMut_of_applySubst {sub : IdSubst} {A : RegionAbs} {ℓ' : Loan}
    (h : (A.applySubst sub).containsLoanMut ℓ' = Bool.true) :
    ∃ ℓ, sub.loan ℓ = ℓ' ∧ A.containsLoanMut ℓ = Bool.true := by
  simp only [RegionAbs.containsLoanMut, RegionAbs.applySubst, List.any_map, List.any_eq_true,
    Function.comp_apply] at h
  obtain ⟨v, hv, hcon⟩ := h
  obtain ⟨ℓ, rfl, hℓ⟩ := Val.containsLoanMut_of_applySubst hcon
  exact ⟨ℓ, rfl, by simp [RegionAbs.containsLoanMut, List.any_eq_true]; exact ⟨v, hv, hℓ⟩⟩

theorem RegionAbs.containsBorrowMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (A : RegionAbs) (ℓ : Loan) :
    (A.applySubst sub).containsBorrowMut (sub.loan ℓ) = A.containsBorrowMut ℓ := by
  simp [RegionAbs.containsBorrowMut, RegionAbs.applySubst, List.any_map, Function.comp_def,
    Val.containsBorrowMut_applySubst hloan]

theorem RegionAbs.countBorrowMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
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

theorem State.containsLoanShr_applySubst_iff {sub : IdSubst} (hinj : sub.Injective)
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

theorem State.not_containsLoanShr_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ℓ : Loan} (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ (Ω.applySubst sub).containsLoanShr (sub.loan ℓ) := by
  intro hcon
  exact hno ((Ω.containsLoanShr_applySubst_iff hinj ℓ).mp hcon)

theorem State.uniqueAbsAt_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (absId : AbsId) :
    (Ω.applySubst sub).UniqueAbsAt (sub.absId absId) ↔ Ω.UniqueAbsAt absId := by
  simp only [State.UniqueAbsAt, State.applySubst_abs, List.countP_map]
  have hfn : ((fun B : RegionAbs => B.absId == sub.absId absId) ∘ RegionAbs.applySubst sub) =
      (fun B : RegionAbs => B.absId == absId) := by
    funext B
    simp [RegionAbs.applySubst_absId, beq_apply_of_injective hinj.absId]
  rw [hfn]

theorem Hole.uniqueAbsIn_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (h : Hole) (Ω : State) :
    (h.applySubst sub).UniqueAbsIn (Ω.applySubst sub) ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  rw [Hole.absId?_applySubst]
  cases h.absId? with
  | none => exact Iff.rfl
  | some a => exact State.uniqueAbsAt_applySubst hinj Ω a

theorem State.containsLoanMut_applySubst_iff {sub : IdSubst} (hinj : sub.Injective)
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

theorem State.not_containsLoanMut_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ℓ : Loan} (hno : ¬ Ω.containsLoanMut ℓ) :
    ¬ (Ω.applySubst sub).containsLoanMut (sub.loan ℓ) := by
  intro hcon
  exact hno ((Ω.containsLoanMut_applySubst_iff hinj ℓ).mp hcon)

theorem State.containsBorrowMut_applySubst_iff {sub : IdSubst} (hinj : sub.Injective)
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

theorem State.not_containsBorrowMut_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ℓ : Loan} (hno : ¬ Ω.containsBorrowMut ℓ) :
    ¬ (Ω.applySubst sub).containsBorrowMut (sub.loan ℓ) := by
  intro hcon
  exact hno ((Ω.containsBorrowMut_applySubst_iff hinj ℓ).mp hcon)

theorem State.absCountBorrowMut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (Ω : State) (ℓ : Loan) :
    (Ω.applySubst sub).absCountBorrowMut (sub.loan ℓ) = Ω.absCountBorrowMut ℓ := by
  simp [State.absCountBorrowMut, State.applySubst_abs, List.map_map, Function.comp_def,
    RegionAbs.countBorrowMut_applySubst hloan]

theorem State.AtMostOneBorrowMut.applySubst {sub : IdSubst} (hinj : sub.Injective)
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

theorem State.ValidSubstLoan.applySubst {sub : IdSubst} (hinj : sub.Injective)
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

theorem nodup_map_of_injective {α β : Type _} {f : α → β}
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

theorem SharedReborrowVal.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    SharedReborrowVal (Ω.applySubst sub) (v.applySubst sub) (v_k.applySubst sub) (v_f.applySubst sub)
      (splits.map (fun p => (sub.loan p.1, sub.loan p.2))) := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ τ => exact .borrowShr (sub.loan ℓ) τ
  | sym hplain hfresh hsize hty =>
    exact .sym (by simpa using hplain) (hfresh.applySubst hinj) (by simpa using hsize) (by simp [hty])
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | @pair a a_k a_f b b_k b_f _ _ _ _ hdisj ih₁ ih₂ =>
    rw [List.map_append]
    refine .pair ih₁ ih₂ (fun σ' => ?_)
    by_cases hcon : (a_f.applySubst sub).containsSym σ' = Bool.true
    · obtain ⟨σ, rfl, hσ⟩ := Val.containsSym_of_applySubst hcon
      rcases hdisj σ with h₁ | h₂
      · rw [h₁] at hσ; cases hσ
      · right; rwa [Val.containsSym_applySubst hinj.sym]
    · left; exact Bool.not_eq_true _ |>.mp hcon
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_fresh _ ih => exact .loanShr_fresh ih
  | loanShr_split_keep _ ih => exact .loanShr_split_keep ih
  | loanShr_split_fresh _ ih => exact .loanShr_split_fresh ih

theorem RewriteBorrowShr.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) :
    RewriteBorrowShr (sub.loan ℓ₀) (sub.loan ℓ₁) (Ω₀.applySubst sub) (Ω₁.applySubst sub) := by
  induction hrew with
  | refl => exact .refl _
  | @step Ω_b Ω_c h τ _ hlook hupd huniq ih =>
    have hlook' : (Ω_b.applySubst sub).lookup (h.applySubst sub) = some (.borrowShr (sub.loan ℓ₀) τ) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    exact .step ih hlook' (State.update_applySubst hinj hupd)
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_b).mpr huniq)

theorem RewriteBorrowShrRes.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) :
    RewriteBorrowShrRes (sub.loan ℓ₀) (sub.loan ℓ₁) (Ω₀.applySubst sub) (Ω₁.applySubst sub) := by
  induction hrew with
  | refl => exact .refl _
  | @stepShr Ω_b Ω_c h τ _ hlook hupd huniq ih =>
    have hlook' : (Ω_b.applySubst sub).lookup (h.applySubst sub) = some (.borrowShr (sub.loan ℓ₀) τ) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    exact .stepShr ih hlook' (State.update_applySubst hinj hupd)
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_b).mpr huniq)
  | @stepRes Ω_b Ω_c h τ _ hlook hupd huniq ih =>
    have hlook' : (Ω_b.applySubst sub).lookup (h.applySubst sub) = some (.borrowRes (sub.loan ℓ₀) τ) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    exact .stepRes ih hlook' (State.update_applySubst hinj hupd)
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_b).mpr huniq)

theorem RewriteBorrowShrList.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) :
    RewriteBorrowShrList (splits.map (fun p => (sub.loan p.1, sub.loan p.2)))
      (Ω₀.applySubst sub) (Ω₁.applySubst sub) := by
  induction hrew with
  | nil _ => exact .nil _
  | cons hrew _ ih => exact .cons (hrew.applySubst hinj) ih

/-! ## Part 2: Order-Preserving `IdSubst`, Shared Loans, and HLLC Environment Renaming -/

theorem compare_shiftVar (k : Nat) (x y : Var) :
    compare (shiftVar k x) (shiftVar k y) = compare x y := by
  have hlt : ∀ a b : Var, shiftVar k a < shiftVar k b ↔ a < b := by
    intro a b
    rw [String.lt_iff, String.lt_iff, shiftVar_toList, shiftVar_toList]
    induction k with
    | zero => simp
    | succ k ih => simpa [List.replicate_succ] using ih
  simp only [compare, Ord.compare, String.compare, compareOfLessAndEq]
  by_cases h₁ : x < y
  · simp [h₁, (hlt x y).mpr h₁]
  · by_cases h₂ : x = y
    · subst h₂; simp
    · simp [h₁, h₂, mt (hlt x y).mp h₁, mt (shiftVar_inj k).mp h₂]

/-- An `IdSubst` preserves the `Ord` ordering on `Ident` keys in `StateF`. -/
def IdSubst.OrderPreserving (sub : IdSubst) : Prop :=
  ∀ i₁ i₂ : Ident, compare (sub.applyIdent i₁) (sub.applyIdent i₂) = compare i₁ i₂

namespace IdSubst

theorem OrderPreserving.idSubst : idSubst.OrderPreserving := by
  intro i₁ i₂; simp

theorem OrderPreserving.comp {sub₂ sub₁ : IdSubst}
    (h₂ : sub₂.OrderPreserving) (h₁ : sub₁.OrderPreserving) :
    (sub₂.comp sub₁).OrderPreserving := by
  intro i₁ i₂
  rw [applyIdent_comp, applyIdent_comp, h₂, h₁]

theorem OrderPreserving.ofShiftVar (k : Nat) : (IdSubst.ofShiftVar k).OrderPreserving := by
  unfold IdSubst.ofShiftVar IdSubst.ofVar
  intro i₁ i₂
  cases i₁ <;> cases i₂ <;> simp [applyIdent, Ord.compare, compare]
  exact compare_shiftVar k _ _

theorem OrderPreserving.ofMonotoneUnnamed {sub : IdSubst}
    (hvar : ∀ x y : Var, compare (sub.var x) (sub.var y) = compare x y)
    (hunn : ∀ u₁ u₂ : Unnamed, compare (sub.unnamed u₁) (sub.unnamed u₂) = compare u₁ u₂) :
    sub.OrderPreserving := by
  intro i₁ i₂
  cases i₁ <;> cases i₂ <;> simp [applyIdent, Ord.compare, compare]
  · exact hvar _ _
  · exact hunn _ _

end IdSubst

private theorem eq_of_pairwise_ident_lt {l₁ l₂ : List (Ident × Val)}
    (hp₁ : List.Pairwise (fun a b => compare a.1 b.1 = .lt) l₁)
    (hp₂ : List.Pairwise (fun a b => compare a.1 b.1 = .lt) l₂)
    (hmem : ∀ p, p ∈ l₁ ↔ p ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact False.elim ((hmem b).mpr (.head _) |> List.not_mem_nil)
  | cons a as ih =>
    cases l₂ with
    | nil => exact False.elim ((hmem a).mp (.head _) |> List.not_mem_nil)
    | cons b bs =>
      have ha_in : a ∈ b :: bs := (hmem a).mp (.head _)
      have hb_in : b ∈ a :: as := (hmem b).mpr (.head _)
      rcases List.mem_cons.mp ha_in with rfl | ha_bs
      · congr 1
        refine ih (List.Pairwise.of_cons hp₁) (List.Pairwise.of_cons hp₂) (fun p => ?_)
        constructor
        · intro hp
          rcases List.mem_cons.mp ((hmem p).mp (.tail _ hp)) with rfl | hpb
          · have hlt := List.rel_of_pairwise_cons hp₁ hp
            simp [Std.ReflOrd.compare_self] at hlt
          · exact hpb
        · intro hp
          rcases List.mem_cons.mp ((hmem p).mpr (.tail _ hp)) with rfl | hpa
          · have hlt := List.rel_of_pairwise_cons hp₂ hp
            simp [Std.ReflOrd.compare_self] at hlt
          · exact hpa
      · rcases List.mem_cons.mp hb_in with rfl | hb_as
        · congr 1
          exact ih (List.Pairwise.of_cons hp₁) (List.Pairwise.of_cons hp₂) (fun p => by
            revert p; intro p; exact ⟨fun hp => by
              rcases List.mem_cons.mp ((hmem p).mp (.tail _ hp)) with rfl | hpb
              · have hlt := List.rel_of_pairwise_cons hp₁ hp; simp [Std.ReflOrd.compare_self] at hlt
              · exact hpb,
              fun hp => by
              rcases List.mem_cons.mp ((hmem p).mpr (.tail _ hp)) with rfl | hpa
              · have hlt := List.rel_of_pairwise_cons hp₂ hp; simp [Std.ReflOrd.compare_self] at hlt
              · exact hpa⟩)
        · exact False.elim (by
            have h₁ := List.rel_of_pairwise_cons hp₁ hb_as
            have h₂ := List.rel_of_pairwise_cons hp₂ ha_bs
            have hswap := Std.OrientedOrd.eq_swap (a := a.1) (b := b.1)
            rw [h₁, h₂] at hswap
            cases hswap)

theorem State.toList_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (Ω : State) :
    Iris.Std.FiniteMap.toList (M := StateF) (Ω.applySubst sub).env =
      (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).map
        (fun (id, v) => (sub.applyIdent id, v.applySubst sub)) := by
  have hpair_map : ∀ (m : StateF Val),
      List.Pairwise (fun a b => compare a.1 b.1 = .lt)
        (Iris.Std.FiniteMap.toList (M := StateF) m) := by
    intro m
    have hk := m.ordered_keys
    rw [← Std.ExtTreeMap.map_fst_toList_eq_keys] at hk
    exact List.pairwise_map.mp hk
  refine eq_of_pairwise_ident_lt (hpair_map _) ?_ ?_
  · rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ (hpair_map Ω.env)
    intro ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ hlt
    simpa [hord i₁ i₂] using hlt
  · intro ⟨id', v'⟩
    rw [List.mem_map]
    constructor
    · intro hmem'
      have hget : (Ω.applySubst sub) id' = some v' :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := (Ω.applySubst sub).env) (k := id') (v := v')).mp hmem'
      obtain ⟨id, v, rfl, hid, rfl⟩ := State.applySubst_apply_of_some hinj hget
      exact ⟨(id, v),
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hid, rfl⟩
    · rintro ⟨⟨id, v⟩, hmem, heq⟩
      cases heq
      have hid : Ω id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
      have hget' : (Ω.applySubst sub) (sub.applyIdent id) = some (v.applySubst sub) := by
        rw [State.applySubst_apply hinj, hid]; rfl
      exact (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)
        (m := (Ω.applySubst sub).env) (k := sub.applyIdent id) (v := v.applySubst sub)).mpr hget'

theorem Val.findSharedLoan?_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (ℓ : Loan) (v : Val) :
    (v.applySubst sub).findSharedLoan? (sub.loan ℓ) =
      (v.findSharedLoan? ℓ).map (Val.applySubst sub) := by
  induction v with
  | loanShr ℓ' w ih =>
    simp only [Val.applySubst, Val.findSharedLoan?]
    by_cases h : ℓ' = ℓ
    · subst h; simp
    · have h' : sub.loan ℓ' ≠ sub.loan ℓ := fun hc => h (hloan hc)
      simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h', ih]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.applySubst, Val.findSharedLoan?, ih₀, ih₁]
    cases v₀.findSharedLoan? ℓ <;> rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih =>
    simpa [Val.applySubst, Val.findSharedLoan?] using ih
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rfl

private theorem List.findSome?_map_option_map {α β γ : Type} (xs : List α)
    (f : α → Option β) (g : β → γ) :
    xs.findSome? (fun x => (f x).map g) = (xs.findSome? f).map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?]
    cases f x <;> simp [ih]

theorem Val.expandShrLoans_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (As : List RegionAbs) (v : Val) :
    (v.applySubst sub).expandShrLoans (As.map (RegionAbs.applySubst sub)) =
      (v.expandShrLoans As).applySubst sub := by
  induction v with
  | borrowShr ℓ τ =>
    simp only [Val.applySubst, Val.expandShrLoans]
    have hfind : (As.map (RegionAbs.applySubst sub)).findSome?
        (fun A => A.vals.findSome? (Val.findSharedLoan? (sub.loan ℓ))) =
        (As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ))).map (Val.applySubst sub) := by
      rw [List.findSome?_map]
      have hcongr : ((fun A : RegionAbs => A.vals.findSome? (Val.findSharedLoan? (sub.loan ℓ))) ∘
          RegionAbs.applySubst sub) =
          (fun x : RegionAbs => (x.vals.findSome? (Val.findSharedLoan? ℓ)).map (Val.applySubst sub)) := by
        funext A
        simp only [Function.comp_apply, RegionAbs.applySubst, List.findSome?_map]
        have hv : (Val.findSharedLoan? (sub.loan ℓ) ∘ Val.applySubst sub) =
            (fun v => (v.findSharedLoan? ℓ).map (Val.applySubst sub)) := by
          funext u; exact Val.findSharedLoan?_applySubst hloan ℓ u
        rw [hv, List.findSome?_map_option_map]
      rw [hcongr, List.findSome?_map_option_map]
    rw [hfind]
    cases As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) <;> rfl
  | pair v₀ v₁ ih₀ ih₁ => simp [Val.applySubst, Val.expandShrLoans, ih₀, ih₁]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [Val.applySubst, Val.expandShrLoans, ih]
  | lit _ | bot _ | loanMut _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl

/-- Shared loan lookup commutes with `sub` on `Ω`. Holds whenever `sub.OrderPreserving` OR `Ω` has unique shared loans (`S.WF`). -/
def State.SharedLoansPreserved (Ω : State) (sub : IdSubst) : Prop :=
  ∀ ℓ, (Ω.applySubst sub).findSharedLoanVal? (sub.loan ℓ) =
    (Ω.findSharedLoanVal? ℓ).map (Val.applySubst sub)

theorem State.SharedLoansPreserved.of_orderPreserving {Ω : State} {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) :
    Ω.SharedLoansPreserved sub := by
  intro ℓ
  unfold State.findSharedLoanVal?
  rw [State.toList_applySubst_of_orderPreserving hinj hord, List.findSome?_map]
  have henv : ((fun x : Ident × Val => x.2.findSharedLoan? (sub.loan ℓ)) ∘
      fun x : Ident × Val => (sub.applyIdent x.1, x.2.applySubst sub)) =
      (fun x : Ident × Val => (x.2.findSharedLoan? ℓ).map (Val.applySubst sub)) := by
    funext ⟨id, v⟩; exact Val.findSharedLoan?_applySubst hinj.loan ℓ v
  rw [henv, List.findSome?_map_option_map, State.applySubst_abs, List.findSome?_map]
  have habs : ((fun A : RegionAbs => A.vals.findSome? (fun v => v.findSharedLoan? (sub.loan ℓ))) ∘
      RegionAbs.applySubst sub) =
      (fun A : RegionAbs => (A.vals.findSome? (fun v => v.findSharedLoan? ℓ)).map (Val.applySubst sub)) := by
    funext A
    simp only [Function.comp_apply, RegionAbs.applySubst, List.findSome?_map]
    have hv : ((fun v : Val => v.findSharedLoan? (sub.loan ℓ)) ∘ Val.applySubst sub) =
        (fun v : Val => (v.findSharedLoan? ℓ).map (Val.applySubst sub)) := by
      funext v; exact Val.findSharedLoan?_applySubst hinj.loan ℓ v
    rw [hv, List.findSome?_map_option_map]
  rw [habs, List.findSome?_map_option_map]
  cases (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) <;> rfl

theorem Val.countLoanShr_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (ℓ : Loan) (v : Val) :
    (v.applySubst sub).countLoanShr (sub.loan ℓ) = v.countLoanShr ℓ := by
  induction v with
  | loanShr ℓ' w ih =>
    simp only [Val.applySubst, Val.countLoanShr]
    by_cases h : ℓ = ℓ'
    · subst h; simp [ih]
    · have h' : sub.loan ℓ ≠ sub.loan ℓ' := fun hc => h (hloan hc)
      simp [h, h', ih]
  | pair v₀ v₁ ih₀ ih₁ => simp [Val.applySubst, Val.countLoanShr, ih₀, ih₁]
  | left v _ ih | right v _ ih | borrowMut _ v ih => simp [Val.applySubst, Val.countLoanShr, ih]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl

theorem AtMostOneOf.applySubst_countLoanShr {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ℓ : Loan} (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω) :
    AtMostOneOf (Val.countLoanShr (sub.loan ℓ)) (Ω.applySubst sub) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have habs_eq : absSumCnt (Val.countLoanShr (sub.loan ℓ)) (Ω.applySubst sub).abs =
      absSumCnt (Val.countLoanShr ℓ) Ω.abs := by
    simp only [absSumCnt, listSumCnt, State.applySubst_abs, List.map_map]
    congr 2
    funext A
    simp only [Function.comp_apply, RegionAbs.applySubst, List.map_map]
    congr 2
    funext v
    exact Val.countLoanShr_applySubst hinj.loan ℓ v
  refine ⟨?_, ?_, by omega, ?_⟩
  · intro id' v' hg'
    obtain ⟨id, v, rfl, hg, rfl⟩ := State.applySubst_apply_of_some hinj hg'
    rw [Val.countLoanShr_applySubst hinj.loan]
    exact hcnt id v hg
  · intro id₁' id₂' v₁' v₂' hne hg₁' hg₂' hpos₁
    obtain ⟨id₁, v₁, rfl, hg₁, rfl⟩ := State.applySubst_apply_of_some hinj hg₁'
    obtain ⟨id₂, v₂, rfl, hg₂, rfl⟩ := State.applySubst_apply_of_some hinj hg₂'
    rw [Val.countLoanShr_applySubst hinj.loan] at hpos₁ ⊢
    exact hpair id₁ id₂ v₁ v₂ (fun h => hne (congrArg _ h)) hg₁ hg₂ hpos₁
  · rintro ⟨⟨id', v', hg', hpos'⟩, habs_pos⟩
    obtain ⟨id, v, rfl, hg, rfl⟩ := State.applySubst_apply_of_some hinj hg'
    rw [Val.countLoanShr_applySubst hinj.loan] at hpos'
    rw [habs_eq] at habs_pos
    exact hcross ⟨⟨id, v, hg, hpos'⟩, habs_pos⟩

theorem State.SharedLoansPreserved.of_uniqueLoanShr {Ω : State} {sub : IdSubst}
    (hinj : sub.Injective) (huniq : Ω.UniqueLoanShr) :
    Ω.SharedLoansPreserved sub := by
  intro ℓ
  have hamo := huniq ℓ
  have hamo' := hamo.applySubst_countLoanShr hinj
  cases h : Ω.findSharedLoanVal? ℓ with
  | some w =>
    simp only [Option.map_some]
    rw [State.findSharedLoanVal?_eq_some_iff hamo']
    rcases (State.findSharedLoanVal?_eq_some_iff hamo).mp h with ⟨id, z, hid, hz⟩ | ⟨A, hA, z, hz_mem, hz⟩
    · left
      refine ⟨sub.applyIdent id, z.applySubst sub, ?_, ?_⟩
      · rw [State.applySubst_apply hinj, hid]; rfl
      · rw [Val.findSharedLoan?_applySubst hinj.loan, hz]; rfl
    · right
      refine ⟨A.applySubst sub, List.mem_map_of_mem hA, z.applySubst sub, List.mem_map_of_mem hz_mem, ?_⟩
      rw [Val.findSharedLoan?_applySubst hinj.loan, hz]; rfl
  | none =>
    simp only [Option.map_none]
    cases h' : (Ω.applySubst sub).findSharedLoanVal? (sub.loan ℓ) with
    | none => rfl
    | some w' =>
      exfalso
      rcases (State.findSharedLoanVal?_eq_some_iff hamo').mp h' with
        ⟨id', z', hid', hz'⟩ | ⟨A', hA', z', hz_mem', hz'⟩
      · obtain ⟨id, z, rfl, hid, rfl⟩ := State.applySubst_apply_of_some hinj hid'
        rw [Val.findSharedLoan?_applySubst hinj.loan, Option.map_eq_some_iff] at hz'
        obtain ⟨w, hz, rfl⟩ := hz'
        have hsome := (State.findSharedLoanVal?_eq_some_iff hamo).mpr (.inl ⟨id, z, hid, hz⟩)
        rw [h] at hsome; cases hsome
      · rw [State.applySubst_abs, List.mem_map] at hA'
        obtain ⟨A, hA, rfl⟩ := hA'
        simp only [RegionAbs.applySubst, List.mem_map] at hz_mem'
        obtain ⟨z, hz_mem, rfl⟩ := hz_mem'
        rw [Val.findSharedLoan?_applySubst hinj.loan, Option.map_eq_some_iff] at hz'
        obtain ⟨w, hz, rfl⟩ := hz'
        have hsome := (State.findSharedLoanVal?_eq_some_iff hamo).mpr (.inr ⟨A, hA, z, hz_mem, hz⟩)
        rw [h] at hsome; cases hsome

theorem State.SharedLoansPreserved.of_wf {S : EnvState} {sub : IdSubst}
    (hinj : sub.Injective) (hwf : S.WF) :
    S.Ω.SharedLoansPreserved sub :=
  State.SharedLoansPreserved.of_uniqueLoanShr hinj hwf.uniqueLoanShr

theorem State.envTypesPreserved_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω Ω' : State) :
    (Ω.applySubst sub).envTypesPreserved (Ω'.applySubst sub) = Ω.envTypesPreserved Ω' := by
  apply Bool.eq_iff_iff.mpr
  simp only [State.envTypesPreserved, List.all_eq_true]
  constructor
  · intro hall ⟨id, w⟩ hmem
    have hw : Ω id = some w :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := w)).mp hmem
    have hw_sub : (Ω.applySubst sub) (sub.applyIdent id) = some (w.applySubst sub) := by
      rw [State.applySubst_apply hinj, hw]; rfl
    have hmem_sub := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)
      (m := (Ω.applySubst sub).env) (k := sub.applyIdent id) (v := w.applySubst sub)).mpr hw_sub
    have hspec := hall (sub.applyIdent id, w.applySubst sub) hmem_sub
    rw [State.applySubst_apply hinj] at hspec
    cases hw' : Ω' id <;> simp [hw'] at hspec ⊢ <;> exact hspec
  · intro hall ⟨id', w_sub⟩ hmem_sub
    have hw_sub : (Ω.applySubst sub) id' = some w_sub :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)
        (m := (Ω.applySubst sub).env) (k := id') (v := w_sub)).mp hmem_sub
    obtain ⟨id, w, rfl, hw, rfl⟩ := State.applySubst_apply_of_some hinj hw_sub
    have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)
      (m := Ω.env) (k := id) (v := w)).mpr hw
    have hspec := hall (id, w) hmem
    rw [State.applySubst_apply hinj]
    cases hw' : Ω' id <;> simp [hw'] at hspec ⊢ <;> exact hspec

theorem Val.allSyms_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).allSyms = v.allSyms.map sub.sym := by
  induction v <;> simp [Val.applySubst, Val.allSyms, List.map_append, *]

theorem RegionAbs.allSyms_applySubst (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).allSyms = A.allSyms.map sub.sym := by
  simp only [RegionAbs.allSyms, RegionAbs.applySubst, List.flatMap_map, List.map_flatMap]
  congr 1
  funext v
  exact Val.allSyms_applySubst sub v

theorem State.allSyms_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (Ω : State) :
    (Ω.applySubst sub).allSyms = Ω.allSyms.map sub.sym := by
  simp only [State.allSyms, State.toList_applySubst_of_orderPreserving hinj hord,
    State.applySubst_abs, List.flatMap_map, List.map_append, List.map_flatMap]
  congr 1
  · congr 1; funext ⟨id, v⟩; exact Val.allSyms_applySubst sub v
  · congr 1; funext A; exact RegionAbs.allSyms_applySubst sub A

private def allUnderscores (cs : List Char) : Bool :=
  cs.all (· == '_')

private theorem allUnderscores_replicate (n : Nat) :
    allUnderscores (List.replicate n '_') = Bool.true := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [allUnderscores, List.replicate_succ, List.all_cons, beq_self_eq_true, Bool.true_and]; exact ih

private theorem eq_replicate_of_allUnderscores {cs : List Char}
    (h : allUnderscores cs = Bool.true) : cs = List.replicate cs.length '_' := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [allUnderscores, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hcs⟩
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons '_') (ih hcs)

private theorem list_take_drop_of_isPrefixOf {pfx cs : List Char}
    (h : pfx.isPrefixOf cs = Bool.true) : pfx ++ cs.drop pfx.length = cs := by
  induction pfx generalizing cs with
  | nil => simp
  | cons a pfx ih =>
    cases cs with
    | nil => cases h
    | cons b cs =>
      simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hpfx⟩
      simpa using congrArg (List.cons a) (ih hpfx)

/-- Rename disambiguated HLLC variable names (`progVar`, `anonVar`, `symVar`, `backVar`),
    leaving `tmpVar` and other local binder names unchanged. -/
def IdSubst.applyHLLCVar (sub : IdSubst) (s : Var) : Var :=
  let cs := s.toList
  if ("v_".toList).isPrefixOf cs then
    progVar (sub.var (String.ofList (cs.drop 2)))
  else if ("_unnamed_".toList).isPrefixOf cs && allUnderscores (cs.drop 9) then
    anonVar (sub.unnamed (cs.length - 9))
  else if ("_sym_".toList).isPrefixOf cs && allUnderscores (cs.drop 5) then
    symVar (sub.sym (cs.length - 5))
  else if ("_back_".toList).isPrefixOf cs && allUnderscores (cs.drop 6) then
    backVar (sub.absId (cs.length - 6))
  else
    s

@[simp]
theorem IdSubst.applyHLLCVar_progVar (sub : IdSubst) (x : Var) :
    sub.applyHLLCVar (progVar x) = progVar (sub.var x) := by
  simp [IdSubst.applyHLLCVar, progVar, List.isPrefixOf]

@[simp]
theorem IdSubst.applyHLLCVar_anonVar (sub : IdSubst) (u : Unnamed) :
    sub.applyHLLCVar (anonVar u) = anonVar (sub.unnamed u) := by
  simp [IdSubst.applyHLLCVar, anonVar, List.isPrefixOf, allUnderscores_replicate]

@[simp]
theorem IdSubst.applyHLLCVar_symVar (sub : IdSubst) (σ : SymId) :
    sub.applyHLLCVar (symVar σ) = symVar (sub.sym σ) := by
  simp [IdSubst.applyHLLCVar, symVar, List.isPrefixOf, allUnderscores_replicate]

@[simp]
theorem IdSubst.applyHLLCVar_backVar (sub : IdSubst) (a : AbsId) :
    sub.applyHLLCVar (backVar a) = backVar (sub.absId a) := by
  simp [IdSubst.applyHLLCVar, backVar, List.isPrefixOf, allUnderscores_replicate]

@[simp]
theorem IdSubst.applyHLLCVar_tmpVar (sub : IdSubst) (idx : Nat) :
    sub.applyHLLCVar (tmpVar idx) = tmpVar idx := by
  simp [IdSubst.applyHLLCVar, tmpVar, List.isPrefixOf]

@[simp]
theorem IdSubst.applyHLLCVar_identToHLLC (sub : IdSubst) (id : Ident) :
    sub.applyHLLCVar (identToHLLC id) = identToHLLC (sub.applyIdent id) := by
  cases id <;> simp [identToHLLC]

private theorem hllcVar_dichotomy (s : Var) :
    (∃ x, s = progVar x) ∨
    (∃ u, s = anonVar u) ∨
    (∃ σ, s = symVar σ) ∨
    (∃ a, s = backVar a) ∨
    ((∀ sub : IdSubst, sub.applyHLLCVar s = s) ∧
      (∀ x, s ≠ progVar x) ∧ (∀ u, s ≠ anonVar u) ∧
      (∀ σ, s ≠ symVar σ) ∧ (∀ a, s ≠ backVar a)) := by
  by_cases h₁ : ("v_".toList).isPrefixOf s.toList = Bool.true
  · left
    refine ⟨String.ofList (s.toList.drop 2), ?_⟩
    apply String.ext_iff.mpr
    have hp := list_take_drop_of_isPrefixOf h₁
    simpa [progVar] using hp.symm
  · by_cases h₂ : (("_unnamed_".toList).isPrefixOf s.toList && allUnderscores (s.toList.drop 9)) = Bool.true
    · right; left
      simp only [Bool.and_eq_true] at h₂
      refine ⟨s.toList.length - 9, ?_⟩
      apply String.ext_iff.mpr
      have hp := list_take_drop_of_isPrefixOf h₂.1
      have hr := eq_replicate_of_allUnderscores h₂.2
      simp only [List.length_drop] at hr
      simpa [anonVar, ← hr] using hp.symm
    · by_cases h₃ : (("_sym_".toList).isPrefixOf s.toList && allUnderscores (s.toList.drop 5)) = Bool.true
      · right; right; left
        simp only [Bool.and_eq_true] at h₃
        refine ⟨s.toList.length - 5, ?_⟩
        apply String.ext_iff.mpr
        have hp := list_take_drop_of_isPrefixOf h₃.1
        have hr := eq_replicate_of_allUnderscores h₃.2
        simp only [List.length_drop] at hr
        simpa [symVar, ← hr] using hp.symm
      · by_cases h₄ : (("_back_".toList).isPrefixOf s.toList && allUnderscores (s.toList.drop 6)) = Bool.true
        · right; right; right; left
          simp only [Bool.and_eq_true] at h₄
          refine ⟨s.toList.length - 6, ?_⟩
          apply String.ext_iff.mpr
          have hp := list_take_drop_of_isPrefixOf h₄.1
          have hr := eq_replicate_of_allUnderscores h₄.2
          simp only [List.length_drop] at hr
          simpa [backVar, ← hr] using hp.symm
        · right; right; right; right
          refine ⟨fun sub => ?_, fun x hx => ?_, fun u hu => ?_, fun σ hσ => ?_, fun a ha => ?_⟩
          · unfold IdSubst.applyHLLCVar
            simp only [h₁, h₂, h₃, h₄, Bool.false_eq_true, ↓reduceIte]
          · subst hx; exact h₁ (by simp [progVar, List.isPrefixOf])
          · subst hu; exact h₂ (by simp [anonVar, List.isPrefixOf, allUnderscores_replicate])
          · subst hσ; exact h₃ (by simp [symVar, List.isPrefixOf, allUnderscores_replicate])
          · subst ha; exact h₄ (by simp [backVar, List.isPrefixOf, allUnderscores_replicate])

@[simp]
theorem IdSubst.applyHLLCVar_idSubst (s : Var) :
    IdSubst.idSubst.applyHLLCVar s = s := by
  rcases hllcVar_dichotomy s with ⟨x, rfl⟩ | ⟨u, rfl⟩ | ⟨σ, rfl⟩ | ⟨a, rfl⟩ | ⟨hother, _⟩
  · simp [IdSubst.idSubst]
  · simp [IdSubst.idSubst]
  · simp [IdSubst.idSubst]
  · simp [IdSubst.idSubst]
  · exact hother IdSubst.idSubst

@[simp]
theorem IdSubst.applyHLLCVar_comp (sub₂ sub₁ : IdSubst) (s : Var) :
    (sub₂.comp sub₁).applyHLLCVar s = sub₂.applyHLLCVar (sub₁.applyHLLCVar s) := by
  rcases hllcVar_dichotomy s with ⟨x, rfl⟩ | ⟨u, rfl⟩ | ⟨σ, rfl⟩ | ⟨a, rfl⟩ | ⟨hother, _⟩
  · simp [IdSubst.comp]
  · simp [IdSubst.comp]
  · simp [IdSubst.comp]
  · simp [IdSubst.comp]
  · rw [hother (sub₂.comp sub₁), hother sub₁, hother sub₂]

theorem IdSubst.Injective.applyHLLCVar {sub : IdSubst} (hinj : sub.Injective) :
    Function.Injective sub.applyHLLCVar := by
  intro s₁ s₂ heq
  rcases hllcVar_dichotomy s₁ with ⟨x₁, rfl⟩ | ⟨u₁, rfl⟩ | ⟨σ₁, rfl⟩ | ⟨a₁, rfl⟩ | ⟨ho₁, hp₁, hu₁, hσ₁, hb₁⟩ <;>
  rcases hllcVar_dichotomy s₂ with ⟨x₂, rfl⟩ | ⟨u₂, rfl⟩ | ⟨σ₂, rfl⟩ | ⟨a₂, rfl⟩ | ⟨ho₂, hp₂, hu₂, hσ₂, hb₂⟩ <;>
  (try simp only [IdSubst.applyHLLCVar_progVar, IdSubst.applyHLLCVar_anonVar,
    IdSubst.applyHLLCVar_symVar, IdSubst.applyHLLCVar_backVar] at heq)
  · exact congrArg progVar (hinj.var (progVar_inj.mp heq))
  · exact False.elim (progVar_ne_anonVar _ _ heq)
  · exact False.elim (progVar_ne_symVar _ _ heq)
  · exact False.elim (progVar_ne_backVar _ _ heq)
  · rw [ho₂ sub] at heq; exact False.elim (hp₂ _ heq.symm)
  · exact False.elim (progVar_ne_anonVar _ _ heq.symm)
  · exact congrArg anonVar (hinj.unnamed (anonVar_inj.mp heq))
  · exact False.elim (anonVar_ne_symVar _ _ heq)
  · exact False.elim (anonVar_ne_backVar _ _ heq)
  · rw [ho₂ sub] at heq; exact False.elim (hu₂ _ heq.symm)
  · exact False.elim (progVar_ne_symVar _ _ heq.symm)
  · exact False.elim (anonVar_ne_symVar _ _ heq.symm)
  · exact congrArg symVar (hinj.sym (symVar_inj.mp heq))
  · exact False.elim (symVar_ne_backVar _ _ heq)
  · rw [ho₂ sub] at heq; exact False.elim (hσ₂ _ heq.symm)
  · exact False.elim (progVar_ne_backVar _ _ heq.symm)
  · exact False.elim (anonVar_ne_backVar _ _ heq.symm)
  · exact False.elim (symVar_ne_backVar _ _ heq.symm)
  · exact congrArg backVar (hinj.absId (backVar_inj.mp heq))
  · rw [ho₂ sub] at heq; exact False.elim (hb₂ _ heq.symm)
  · rw [ho₁ sub] at heq; exact False.elim (hp₁ _ heq)
  · rw [ho₁ sub] at heq; exact False.elim (hu₁ _ heq)
  · rw [ho₁ sub] at heq; exact False.elim (hσ₁ _ heq)
  · rw [ho₁ sub] at heq; exact False.elim (hb₁ _ heq)
  · rw [ho₁ sub, ho₂ sub] at heq; exact heq

@[simp]
theorem Val.isBot_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).isBot = v.isBot := by
  cases v <;> rfl

theorem State.loopAccVars_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (Ω : State) :
    (Ω.applySubst sub).loopAccVars = Ω.loopAccVars.map sub.applyHLLCVar := by
  simp only [State.loopAccVars, State.toList_applySubst_of_orderPreserving hinj hord,
    State.allSyms_applySubst_of_orderPreserving hinj hord, State.applySubst_abs,
    List.filterMap_map, List.map_append, List.map_filterMap, List.map_map]
  congr 1
  · congr 1
    · congr 1
      funext ⟨id, v⟩
      simp only [Function.comp_apply, Val.isBot_applySubst]
      cases v.isBot <;> simp
    · congr 1; funext σ; simp
  · congr 1; funext A; simp [RegionAbs.applySubst]

end LeanDev.LLBCSharp

/-! ## Part 3: Structural Variable Renaming on HLLC Expressions, Values, and `EnvState` -/

namespace LeanDev.HLLC
open LeanDev.LLBC (Var FunName Lit UnOp BinOp)

mutual
  /-- Rename all variables (free and bound, including inside `.val`) in an `HLLC.Expr`. -/
  def Expr.renameVars (f : Var → Var) : Expr → Expr
    | .val v => .val (v.renameVars f)
    | .var x => .var (f x)
    | .unop op e => .unop op (e.renameVars f)
    | .binop op e₀ e₁ => .binop op (e₀.renameVars f) (e₁.renameVars f)
    | .pair e₀ e₁ => .pair (e₀.renameVars f) (e₁.renameVars f)
    | .fst e => .fst (e.renameVars f)
    | .snd e => .snd (e.renameVars f)
    | .inl e => .inl (e.renameVars f)
    | .inr e => .inr (e.renameVars f)
    | .matchSum e x₀ e₀ x₁ e₁ =>
        .matchSum (e.renameVars f) (f x₀) (e₀.renameVars f) (f x₁) (e₁.renameVars f)
    | .ite ec et ee => .ite (ec.renameVars f) (et.renameVars f) (ee.renameVars f)
    | .letIn x e₁ e₂ => .letIn (f x) (e₁.renameVars f) (e₂.renameVars f)
    | .lam x body => .lam (f x) (body.renameVars f)
    | .app ef ea => .app (ef.renameVars f) (ea.renameVars f)
    | .call fn args => .call fn (Expr.renameVarsList f args)
    | .loop ei x eb => .loop (ei.renameVars f) (f x) (eb.renameVars f)
    | .panic => .panic

  def Expr.renameVarsList (f : Var → Var) : List Expr → List Expr
    | [] => []
    | e :: es => e.renameVars f :: Expr.renameVarsList f es

  /-- Rename all variables inside an `HLLC.Val` (including `.lam` binders and bodies). -/
  def Val.renameVars (f : Var → Var) : Val → Val
    | .lit l => .lit l
    | .pair v₀ v₁ => .pair (v₀.renameVars f) (v₁.renameVars f)
    | .inl v => .inl (v.renameVars f)
    | .inr v => .inr (v.renameVars f)
    | .lam x body => .lam (f x) (body.renameVars f)
end

@[simp]
theorem Expr.renameVarsList_eq_map (f : Var → Var) (es : List Expr) :
    Expr.renameVarsList f es = es.map (Expr.renameVars f) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [Expr.renameVarsList, ih]

mutual
  /-- All variables (free and bound, including inside `.val`) occurring in an `HLLC.Expr`. -/
  def Expr.allVars : Expr → List Var
    | .val v => v.allVars
    | .var x => [x]
    | .unop _ e | .fst e | .snd e | .inl e | .inr e => e.allVars
    | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ => e₀.allVars ++ e₁.allVars
    | .matchSum e x₀ e₀ x₁ e₁ => e.allVars ++ [x₀] ++ e₀.allVars ++ [x₁] ++ e₁.allVars
    | .ite ec et ee => ec.allVars ++ et.allVars ++ ee.allVars
    | .letIn x e₁ e₂ | .loop e₁ x e₂ => [x] ++ e₁.allVars ++ e₂.allVars
    | .lam x body => [x] ++ body.allVars
    | .call _ args => Expr.allVarsList args
    | .panic => []

  def Expr.allVarsList : List Expr → List Var
    | [] => []
    | e :: es => e.allVars ++ Expr.allVarsList es

  /-- All variables occurring inside an `HLLC.Val`. -/
  def Val.allVars : Val → List Var
    | .lit _ => []
    | .pair v₀ v₁ => v₀.allVars ++ v₁.allVars
    | .inl v | .inr v => v.allVars
    | .lam x body => [x] ++ body.allVars
end

mutual
  theorem Expr.renameVars_congr {f g : Var → Var} :
      ∀ (e : Expr), (∀ x ∈ e.allVars, f x = g x) → e.renameVars f = e.renameVars g
    | .val v, h => congrArg Expr.val (Val.renameVars_congr v h)
    | .var x, h => congrArg Expr.var (h x (by simp [Expr.allVars]))
    | .unop op e, h => congrArg (Expr.unop op) (Expr.renameVars_congr e h)
    | .binop op e₀ e₁, h => by
      simp only [Expr.renameVars, Expr.allVars, List.mem_append] at h ⊢
      rw [Expr.renameVars_congr e₀ (fun x hx => h x (.inl hx)),
        Expr.renameVars_congr e₁ (fun x hx => h x (.inr hx))]
    | .pair e₀ e₁, h => by
      simp only [Expr.renameVars, Expr.allVars, List.mem_append] at h ⊢
      rw [Expr.renameVars_congr e₀ (fun x hx => h x (.inl hx)),
        Expr.renameVars_congr e₁ (fun x hx => h x (.inr hx))]
    | .fst e, h => congrArg Expr.fst (Expr.renameVars_congr e h)
    | .snd e, h => congrArg Expr.snd (Expr.renameVars_congr e h)
    | .inl e, h => congrArg Expr.inl (Expr.renameVars_congr e h)
    | .inr e, h => congrArg Expr.inr (Expr.renameVars_congr e h)
    | .matchSum e x₀ e₀ x₁ e₁, h => by
      simp only [Expr.renameVars]
      rw [Expr.renameVars_congr e (fun x hx => h x (by simp [Expr.allVars, hx])),
        h x₀ (by simp [Expr.allVars]),
        Expr.renameVars_congr e₀ (fun x hx => h x (by simp [Expr.allVars, hx])),
        h x₁ (by simp [Expr.allVars]),
        Expr.renameVars_congr e₁ (fun x hx => h x (by simp [Expr.allVars, hx]))]
    | .ite ec et ee, h => by
      simp only [Expr.renameVars]
      rw [Expr.renameVars_congr ec (fun x hx => h x (by simp [Expr.allVars, hx])),
        Expr.renameVars_congr et (fun x hx => h x (by simp [Expr.allVars, hx])),
        Expr.renameVars_congr ee (fun x hx => h x (by simp [Expr.allVars, hx]))]
    | .letIn x e₁ e₂, h => by
      simp only [Expr.renameVars]
      rw [h x (by simp [Expr.allVars]),
        Expr.renameVars_congr e₁ (fun x' hx => h x' (by simp [Expr.allVars, hx])),
        Expr.renameVars_congr e₂ (fun x' hx => h x' (by simp [Expr.allVars, hx]))]
    | .lam x body, h => by
      simp only [Expr.renameVars]
      rw [h x (by simp [Expr.allVars]),
        Expr.renameVars_congr body (fun x' hx => h x' (by simp [Expr.allVars, hx]))]
    | .app e₀ e₁, h => by
      simp only [Expr.renameVars, Expr.allVars, List.mem_append] at h ⊢
      rw [Expr.renameVars_congr e₀ (fun x hx => h x (.inl hx)),
        Expr.renameVars_congr e₁ (fun x hx => h x (.inr hx))]
    | .call fn args, h =>
      congrArg (Expr.call fn) (Expr.renameVarsList_congr args h)
    | .loop ei x eb, h => by
      simp only [Expr.renameVars]
      rw [Expr.renameVars_congr ei (fun x' hx => h x' (by simp [Expr.allVars, hx])),
        h x (by simp [Expr.allVars]),
        Expr.renameVars_congr eb (fun x' hx => h x' (by simp [Expr.allVars, hx]))]
    | .panic, _ => rfl

  theorem Expr.renameVarsList_congr {f g : Var → Var} :
      ∀ (es : List Expr), (∀ x ∈ Expr.allVarsList es, f x = g x) →
        Expr.renameVarsList f es = Expr.renameVarsList g es
    | [], _ => rfl
    | e :: es, h => by
      simp only [Expr.renameVarsList, Expr.allVarsList, List.mem_append] at h ⊢
      rw [Expr.renameVars_congr e (fun x hx => h x (.inl hx)),
        Expr.renameVarsList_congr es (fun x hx => h x (.inr hx))]

  theorem Val.renameVars_congr {f g : Var → Var} :
      ∀ (v : Val), (∀ x ∈ v.allVars, f x = g x) → v.renameVars f = v.renameVars g
    | .lit _, _ => rfl
    | .pair v₀ v₁, h => by
      simp only [Val.renameVars, Val.allVars, List.mem_append] at h ⊢
      rw [Val.renameVars_congr v₀ (fun x hx => h x (.inl hx)),
        Val.renameVars_congr v₁ (fun x hx => h x (.inr hx))]
    | .inl v, h => congrArg Val.inl (Val.renameVars_congr v h)
    | .inr v, h => congrArg Val.inr (Val.renameVars_congr v h)
    | .lam x body, h => by
      simp only [Val.renameVars]
      rw [h x (by simp [Val.allVars]),
        Expr.renameVars_congr body (fun x' hx => h x' (by simp [Val.allVars, hx]))]
end

mutual
  @[simp]
  theorem Expr.renameVars_id : ∀ (e : Expr), e.renameVars id = e
    | .val v => congrArg Expr.val (Val.renameVars_id v)
    | .var _ | .panic => rfl
    | .unop op e => congrArg (Expr.unop op) (Expr.renameVars_id e)
    | .binop op e₀ e₁ => by simp [Expr.renameVars, Expr.renameVars_id e₀, Expr.renameVars_id e₁]
    | .pair e₀ e₁ => by simp [Expr.renameVars, Expr.renameVars_id e₀, Expr.renameVars_id e₁]
    | .fst e => congrArg Expr.fst (Expr.renameVars_id e)
    | .snd e => congrArg Expr.snd (Expr.renameVars_id e)
    | .inl e => congrArg Expr.inl (Expr.renameVars_id e)
    | .inr e => congrArg Expr.inr (Expr.renameVars_id e)
    | .matchSum e x₀ e₀ x₁ e₁ => by
      simp [Expr.renameVars, Expr.renameVars_id e, Expr.renameVars_id e₀, Expr.renameVars_id e₁]
    | .ite ec et ee => by
      simp [Expr.renameVars, Expr.renameVars_id ec, Expr.renameVars_id et, Expr.renameVars_id ee]
    | .letIn x e₁ e₂ => by simp [Expr.renameVars, Expr.renameVars_id e₁, Expr.renameVars_id e₂]
    | .lam x body => congrArg (Expr.lam x) (Expr.renameVars_id body)
    | .app e₀ e₁ => by simp [Expr.renameVars, Expr.renameVars_id e₀, Expr.renameVars_id e₁]
    | .call fn args => congrArg (Expr.call fn) (Expr.renameVarsList_id args)
    | .loop ei x eb => by simp [Expr.renameVars, Expr.renameVars_id ei, Expr.renameVars_id eb]

  theorem Expr.renameVarsList_id : ∀ (es : List Expr), Expr.renameVarsList id es = es
    | [] => rfl
    | e :: es => by simp only [Expr.renameVarsList, Expr.renameVars_id e, Expr.renameVarsList_id es]

  @[simp]
  theorem Val.renameVars_id : ∀ (v : Val), v.renameVars id = v
    | .lit _ => rfl
    | .pair v₀ v₁ => by simp [Val.renameVars, Val.renameVars_id v₀, Val.renameVars_id v₁]
    | .inl v => congrArg Val.inl (Val.renameVars_id v)
    | .inr v => congrArg Val.inr (Val.renameVars_id v)
    | .lam x body => congrArg (Val.lam x) (Expr.renameVars_id body)
end

mutual
  theorem Expr.renameVars_comp (g f : Var → Var) :
      ∀ (e : Expr), (e.renameVars f).renameVars g = e.renameVars (g ∘ f)
    | .val v => congrArg Expr.val (Val.renameVars_comp g f v)
    | .var _ | .panic => rfl
    | .unop op e => congrArg (Expr.unop op) (Expr.renameVars_comp g f e)
    | .binop op e₀ e₁ => by simp [Expr.renameVars, Expr.renameVars_comp g f e₀, Expr.renameVars_comp g f e₁]
    | .pair e₀ e₁ => by simp [Expr.renameVars, Expr.renameVars_comp g f e₀, Expr.renameVars_comp g f e₁]
    | .fst e => congrArg Expr.fst (Expr.renameVars_comp g f e)
    | .snd e => congrArg Expr.snd (Expr.renameVars_comp g f e)
    | .inl e => congrArg Expr.inl (Expr.renameVars_comp g f e)
    | .inr e => congrArg Expr.inr (Expr.renameVars_comp g f e)
    | .matchSum e _ e₀ _ e₁ => by
      simp [Expr.renameVars, Expr.renameVars_comp g f e, Expr.renameVars_comp g f e₀, Expr.renameVars_comp g f e₁]
    | .ite ec et ee => by
      simp [Expr.renameVars, Expr.renameVars_comp g f ec, Expr.renameVars_comp g f et, Expr.renameVars_comp g f ee]
    | .letIn _ e₁ e₂ => by simp [Expr.renameVars, Expr.renameVars_comp g f e₁, Expr.renameVars_comp g f e₂]
    | .lam _ body => by simp [Expr.renameVars, Expr.renameVars_comp g f body]
    | .app e₀ e₁ => by simp [Expr.renameVars, Expr.renameVars_comp g f e₀, Expr.renameVars_comp g f e₁]
    | .call fn args => congrArg (Expr.call fn) (Expr.renameVarsList_comp g f args)
    | .loop ei _ eb => by simp [Expr.renameVars, Expr.renameVars_comp g f ei, Expr.renameVars_comp g f eb]

  theorem Expr.renameVarsList_comp (g f : Var → Var) :
      ∀ (es : List Expr), Expr.renameVarsList g (Expr.renameVarsList f es) = Expr.renameVarsList (g ∘ f) es
    | [] => rfl
    | e :: es => by simp only [Expr.renameVarsList, Expr.renameVars_comp g f e, Expr.renameVarsList_comp g f es]

  theorem Val.renameVars_comp (g f : Var → Var) :
      ∀ (v : Val), (v.renameVars f).renameVars g = v.renameVars (g ∘ f)
    | .lit _ => rfl
    | .pair v₀ v₁ => by simp [Val.renameVars, Val.renameVars_comp g f v₀, Val.renameVars_comp g f v₁]
    | .inl v => congrArg Val.inl (Val.renameVars_comp g f v)
    | .inr v => congrArg Val.inr (Val.renameVars_comp g f v)
    | .lam _ body => by simp [Val.renameVars, Expr.renameVars_comp g f body]
end

mutual
  theorem Expr.renameVars_subst {f : Var → Var} (hf : Function.Injective f) (x : Var) (v : Val) :
      ∀ (e : Expr), (e.subst x v).renameVars f = (e.renameVars f).subst (f x) (v.renameVars f)
    | .val _ => rfl
    | .var y => by
      simp only [Expr.subst, Expr.renameVars]
      by_cases h : y = x
      · subst h; simp [Expr.renameVars]
      · have h' : f y ≠ f x := fun hc => h (hf hc)
        simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h', Expr.renameVars]
    | .unop op e => congrArg (Expr.unop op) (Expr.renameVars_subst hf x v e)
    | .binop op e₀ e₁ => by
      simp [Expr.subst, Expr.renameVars, Expr.renameVars_subst hf x v e₀, Expr.renameVars_subst hf x v e₁]
    | .pair e₀ e₁ => by
      simp [Expr.subst, Expr.renameVars, Expr.renameVars_subst hf x v e₀, Expr.renameVars_subst hf x v e₁]
    | .fst e => congrArg Expr.fst (Expr.renameVars_subst hf x v e)
    | .snd e => congrArg Expr.snd (Expr.renameVars_subst hf x v e)
    | .inl e => congrArg Expr.inl (Expr.renameVars_subst hf x v e)
    | .inr e => congrArg Expr.inr (Expr.renameVars_subst hf x v e)
    | .matchSum e x₀ e₀ x₁ e₁ => by
      simp only [Expr.subst, Expr.renameVars, Expr.renameVars_subst hf x v e]
      have h₀ : (f x₀ == f x) = (x₀ == x) := by
        by_cases h : x₀ = x
        · subst h; simp
        · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (fun hc => h (hf hc))]
      have h₁ : (f x₁ == f x) = (x₁ == x) := by
        by_cases h : x₁ = x
        · subst h; simp
        · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (fun hc => h (hf hc))]
      rw [h₀, h₁]
      cases x₀ == x <;> cases x₁ == x <;>
        simp [Expr.renameVars_subst hf x v e₀, Expr.renameVars_subst hf x v e₁]
    | .ite ec et ee => by
      simp [Expr.subst, Expr.renameVars, Expr.renameVars_subst hf x v ec,
        Expr.renameVars_subst hf x v et, Expr.renameVars_subst hf x v ee]
    | .letIn y e₁ e₂ => by
      simp only [Expr.subst, Expr.renameVars, Expr.renameVars_subst hf x v e₁]
      by_cases h : y = x
      · subst h; simp
      · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (fun hc => h (hf hc)),
          Expr.renameVars_subst hf x v e₂]
    | .lam y body => by
      simp only [Expr.subst, Expr.renameVars]
      by_cases h : y = x
      · subst h; simp
      · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (fun hc => h (hf hc)),
          Expr.renameVars_subst hf x v body]
    | .app e₀ e₁ => by
      simp [Expr.subst, Expr.renameVars, Expr.renameVars_subst hf x v e₀, Expr.renameVars_subst hf x v e₁]
    | .call fn args => congrArg (Expr.call fn) (Expr.renameVarsList_subst hf x v args)
    | .loop ei y eb => by
      simp only [Expr.subst, Expr.renameVars, Expr.renameVars_subst hf x v ei]
      by_cases h : y = x
      · subst h; simp
      · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (fun hc => h (hf hc)),
          Expr.renameVars_subst hf x v eb]
    | .panic => rfl

  theorem Expr.renameVarsList_subst {f : Var → Var} (hf : Function.Injective f) (x : Var) (v : Val) :
      ∀ (es : List Expr), Expr.renameVarsList f (Expr.substList x v es) =
        Expr.substList (f x) (v.renameVars f) (Expr.renameVarsList f es)
    | [] => rfl
    | e :: es => by
      simp only [Expr.substList, Expr.renameVarsList,
        Expr.renameVars_subst hf x v e, Expr.renameVarsList_subst hf x v es]
end

theorem Expr.renameVars_substMany {f : Var → Var} (hf : Function.Injective f)
    (e : Expr) (bs : List (Var × Val)) :
    (e.substMany bs).renameVars f =
      (e.renameVars f).substMany (bs.map (fun (x, v) => (f x, v.renameVars f))) := by
  induction bs generalizing e with
  | nil => rfl
  | cons p bs ih =>
    rcases p with ⟨x, v⟩
    simp only [Expr.substMany, List.map_cons, List.foldl_cons] at ih ⊢
    rw [ih, Expr.renameVars_subst hf]

/-- Rename variables inside an `HLLC.Result`. -/
def Result.renameVars (f : Var → Var) : Result → Result
  | .val v => .val (v.renameVars f)
  | .panic => .panic
  | .div => .div

@[simp]
theorem Result.isAbort_renameVars (f : Var → Var) (res : Result) :
    (res.renameVars f).isAbort ↔ res.isAbort := by
  cases res <;> simp [Result.renameVars, Result.isAbort]

@[simp]
theorem Result.renameVars_id (res : Result) : res.renameVars id = res := by
  cases res <;> simp [Result.renameVars]

theorem Result.renameVars_comp (g f : Var → Var) (res : Result) :
    (res.renameVars f).renameVars g = res.renameVars (g ∘ f) := by
  cases res <;> simp [Result.renameVars, Val.renameVars_comp]

theorem evalUnOp_renameVars (f : Var → Var) (op : UnOp) (v : Val) :
    evalUnOp op (v.renameVars f) = (evalUnOp op v).map (Val.renameVars f) := by
  cases op <;> cases v <;> try rfl
  all_goals rename_i l; cases l <;> rfl

theorem evalBinOp_renameVars (f : Var → Var) (op : BinOp) (v₀ v₁ : Val) :
    evalBinOp op (v₀.renameVars f) (v₁.renameVars f) =
      (evalBinOp op v₀ v₁).map (Val.renameVars f) := by
  cases op <;> cases v₀ <;> try rfl
  all_goals
    rename_i l₀
    cases l₀ <;> try rfl
    cases v₁ <;> try rfl
    rename_i l₁
    cases l₁ <;> rfl

mutual
  theorem StepEval.renameVars_nil {f : Var → Var} (hf : Function.Injective f) :
      ∀ {n : Nat} {e : Expr} {res : Result},
        StepEval [] n e res → StepEval [] n (e.renameVars f) (res.renameVars f)
    | _, _, _, .zero e => .zero (e.renameVars f)
    | _, _, _, .val n v => .val n (v.renameVars f)
    | _, _, _, .lam n x body => .lam n (f x) (body.renameVars f)
    | _, _, _, .panic n => .panic n
    | _, _, _, .unopVal he hop => by
      refine .unopVal (StepEval.renameVars_nil hf he) ?_
      rw [evalUnOp_renameVars, hop]; rfl
    | _, _, _, .unopAbort he hab =>
      .unopAbort (StepEval.renameVars_nil hf he) ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .binopVal he₀ he₁ hop => by
      refine .binopVal (StepEval.renameVars_nil hf he₀) (StepEval.renameVars_nil hf he₁) ?_
      rw [evalBinOp_renameVars, hop]; rfl
    | _, _, _, .binopAbortLeft he₀ hab =>
      .binopAbortLeft (StepEval.renameVars_nil hf he₀) ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .binopAbortRight he₀ he₁ hab =>
      .binopAbortRight (StepEval.renameVars_nil hf he₀) (StepEval.renameVars_nil hf he₁)
        ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .pairVal he₀ he₁ =>
      .pairVal (StepEval.renameVars_nil hf he₀) (StepEval.renameVars_nil hf he₁)
    | _, _, _, .pairAbortLeft he₀ hab =>
      .pairAbortLeft (StepEval.renameVars_nil hf he₀) ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .pairAbortRight he₀ he₁ hab =>
      .pairAbortRight (StepEval.renameVars_nil hf he₀) (StepEval.renameVars_nil hf he₁)
        ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .fstVal he => .fstVal (StepEval.renameVars_nil hf he)
    | _, _, _, .fstAbort he hab =>
      .fstAbort (StepEval.renameVars_nil hf he) ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .sndVal he => .sndVal (StepEval.renameVars_nil hf he)
    | _, _, _, .sndAbort he hab =>
      .sndAbort (StepEval.renameVars_nil hf he) ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .inlVal he => .inlVal (StepEval.renameVars_nil hf he)
    | _, _, _, .inlAbort he hab =>
      .inlAbort (StepEval.renameVars_nil hf he) ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .inrVal he => .inrVal (StepEval.renameVars_nil hf he)
    | _, _, _, .inrAbort he hab =>
      .inrAbort (StepEval.renameVars_nil hf he) ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .matchInl he hbr => by
      refine .matchInl (StepEval.renameVars_nil hf he) ?_
      rw [← Expr.renameVars_subst hf]; exact StepEval.renameVars_nil hf hbr
    | _, _, _, .matchInr he hbr => by
      refine .matchInr (StepEval.renameVars_nil hf he) ?_
      rw [← Expr.renameVars_subst hf]; exact StepEval.renameVars_nil hf hbr
    | _, _, _, .matchAbort he hab =>
      .matchAbort (StepEval.renameVars_nil hf he) ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .iteTrue hc ht =>
      .iteTrue (StepEval.renameVars_nil hf hc) (StepEval.renameVars_nil hf ht)
    | _, _, _, .iteFalse hc he =>
      .iteFalse (StepEval.renameVars_nil hf hc) (StepEval.renameVars_nil hf he)
    | _, _, _, .iteAbort hc hab =>
      .iteAbort (StepEval.renameVars_nil hf hc) ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .letVal he₁ he₂ => by
      refine .letVal (StepEval.renameVars_nil hf he₁) ?_
      rw [← Expr.renameVars_subst hf]; exact StepEval.renameVars_nil hf he₂
    | _, _, _, .letAbort he₁ hab =>
      .letAbort (StepEval.renameVars_nil hf he₁) ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .appVal hef hea hbody => by
      refine .appVal (StepEval.renameVars_nil hf hef) (StepEval.renameVars_nil hf hea) ?_
      rw [← Expr.renameVars_subst hf]; exact StepEval.renameVars_nil hf hbody
    | _, _, _, .appAbortFn hef hab =>
      .appAbortFn (StepEval.renameVars_nil hf hef) ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .appAbortArg hef hea hab =>
      .appAbortArg (StepEval.renameVars_nil hf hef) (StepEval.renameVars_nil hf hea)
        ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .callVal _ hfind _ _ => by cases hfind
    | _, _, _, .callAbortArgs hargs =>
      .callAbortArgs (StepEvalArgs.renameVars_nil hf hargs)
    | _, _, _, .loopBreak hi hb => by
      refine .loopBreak (StepEval.renameVars_nil hf hi) ?_
      rw [← Expr.renameVars_subst hf]; exact StepEval.renameVars_nil hf hb
    | _, _, _, .loopContinue hi hb hr => by
      refine .loopContinue (StepEval.renameVars_nil hf hi) ?_ (StepEval.renameVars_nil hf hr)
      rw [← Expr.renameVars_subst hf]; exact StepEval.renameVars_nil hf hb
    | _, _, _, .loopInitAbort hi hab =>
      .loopInitAbort (StepEval.renameVars_nil hf hi) ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .loopBodyAbort hi hb hab => by
      refine .loopBodyAbort (StepEval.renameVars_nil hf hi) ?_ ((Result.isAbort_renameVars f _).mpr hab)
      rw [← Expr.renameVars_subst hf]; exact StepEval.renameVars_nil hf hb

  theorem StepEvalArgs.renameVars_nil {f : Var → Var} (hf : Function.Injective f) :
      ∀ {n : Nat} {es : List Expr} {r : Result ⊕ List Val},
        StepEvalArgs [] n es r →
          StepEvalArgs [] n (Expr.renameVarsList f es)
            (match r with
             | .inl res => .inl (res.renameVars f)
             | .inr vs => .inr (vs.map (Val.renameVars f)))
    | _, _, _, .nil n => .nil n
    | _, _, _, .consVal he hes =>
      .consVal (StepEval.renameVars_nil hf he) (StepEvalArgs.renameVars_nil hf hes)
    | _, _, _, .consAbortHead he hab =>
      .consAbortHead (StepEval.renameVars_nil hf he) ((Result.isAbort_renameVars f _).mpr hab)
    | _, _, _, .consAbortTail he hes =>
      .consAbortTail (StepEval.renameVars_nil hf he) (StepEvalArgs.renameVars_nil hf hes)
end

private def swapVar (u v z : Var) : Var :=
  if z == u then v else if z == v then u else z

private theorem swapVar_invol (u v z : Var) : swapVar u v (swapVar u v z) = z := by
  unfold swapVar
  by_cases hzu : z = u
  · subst hzu; simp
  · by_cases hzv : z = v
    · subst hzv; simp [beq_eq_false_iff_ne.mpr hzu]
    · simp [beq_eq_false_iff_ne.mpr hzu, beq_eq_false_iff_ne.mpr hzv]

theorem exists_bijection_extending_inj {f : Var → Var} (hf : Function.Injective f) (xs : List Var) :
    ∃ (π π_inv : Var → Var),
      (∀ z, π_inv (π z) = z) ∧ (∀ z, π (π_inv z) = z) ∧ (∀ x ∈ xs, π x = f x) := by
  induction xs with
  | nil => exact ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ h => nomatch h⟩
  | cons a xs ih =>
    obtain ⟨π, π_inv, hleft, hright, hxs⟩ := ih
    by_cases ha : a ∈ xs
    · refine ⟨π, π_inv, hleft, hright, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hxs x ha
      · exact hxs x hmem
    · refine ⟨swapVar (π a) (f a) ∘ π, π_inv ∘ swapVar (π a) (f a),
        fun z => by simp [Function.comp_apply, swapVar_invol, hleft],
        fun z => by simp [Function.comp_apply, hright, swapVar_invol],
        fun x hx => ?_⟩
      simp only [Function.comp_apply]
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp [swapVar]
      · have hne_xa : x ≠ a := fun hc => ha (hc ▸ hmem)
        have hne_π : π x ≠ π a := fun hc => hne_xa (by rw [← hleft x, hc, hleft a])
        have hπx : π x = f x := hxs x hmem
        have hne_f : π x ≠ f a := by rw [hπx]; exact fun hc => hne_xa (hf hc)
        unfold swapVar
        rw [beq_eq_false_iff_ne.mpr hne_π, beq_eq_false_iff_ne.mpr hne_f]
        exact hπx

theorem StepEval.of_renameVars_nil {f : Var → Var} (hf : Function.Injective f)
    {n : Nat} {e : Expr} {res' : Result}
    (heval : StepEval [] n (e.renameVars f) res') :
    ∃ res, res.renameVars f = res' ∧ StepEval [] n e res := by
  obtain ⟨π, π_inv, hleft, hright, hagree⟩ := exists_bijection_extending_inj hf e.allVars
  have heq : e.renameVars f = e.renameVars π := Expr.renameVars_congr e (fun x hx => (hagree x hx).symm)
  rw [heq] at heval
  have hinv_inj : Function.Injective π_inv := fun a b h => by rw [← hright a, h, hright b]
  have hback := StepEval.renameVars_nil hinv_inj heval
  have hid : π_inv ∘ π = id := funext hleft
  rw [Expr.renameVars_comp, hid, Expr.renameVars_id] at hback
  have hfwd := StepEval.renameVars_nil hf hback
  rw [← heq] at heval
  exact ⟨res'.renameVars π_inv, (StepEval.deterministic hfwd heval), hback⟩

theorem Expr.renameVars_inj {f : Var → Var} (hf : Function.Injective f) :
    Function.Injective (Expr.renameVars f) := by
  intro e₁ e₂ heq
  obtain ⟨π, π_inv, hleft, _, hagree⟩ := exists_bijection_extending_inj hf (e₁.allVars ++ e₂.allVars)
  have h₁ : e₁.renameVars f = e₁.renameVars π :=
    Expr.renameVars_congr e₁ (fun x hx => (hagree x (List.mem_append_left _ hx)).symm)
  have h₂ : e₂.renameVars f = e₂.renameVars π :=
    Expr.renameVars_congr e₂ (fun x hx => (hagree x (List.mem_append_right _ hx)).symm)
  rw [h₁, h₂] at heq
  have hid : π_inv ∘ π = id := funext hleft
  have h₃ := congrArg (Expr.renameVars π_inv) heq
  simpa [Expr.renameVars_comp, hid] using h₃

theorem Val.renameVars_inj {f : Var → Var} (hf : Function.Injective f) :
    Function.Injective (Val.renameVars f) := by
  intro v₁ v₂ heq
  obtain ⟨π, π_inv, hleft, _, hagree⟩ := exists_bijection_extending_inj hf (v₁.allVars ++ v₂.allVars)
  have h₁ : v₁.renameVars f = v₁.renameVars π :=
    Val.renameVars_congr v₁ (fun x hx => (hagree x (List.mem_append_left _ hx)).symm)
  have h₂ : v₂.renameVars f = v₂.renameVars π :=
    Val.renameVars_congr v₂ (fun x hx => (hagree x (List.mem_append_right _ hx)).symm)
  rw [h₁, h₂] at heq
  have hid : π_inv ∘ π = id := funext hleft
  have h₃ := congrArg (Val.renameVars π_inv) heq
  simpa [Val.renameVars_comp, hid] using h₃

end LeanDev.HLLC

namespace LeanDev.LLBCSharp

theorem EvalPureHLLC.renameVars_iff {f : Var → Var} (hf : Function.Injective f)
    (e : HLLC.Expr) (hv? : Option HLLC.Val) :
    EvalPureHLLC (e.renameVars f) (hv?.map (HLLC.Val.renameVars f)) ↔ EvalPureHLLC e hv? := by
  constructor
  · intro h
    cases hv? with
    | some v =>
      cases h with
      | val heval =>
        obtain ⟨res, hres, hback⟩ := HLLC.StepEval.of_renameVars_nil hf heval
        cases res with
        | val v₀ =>
          simp only [HLLC.Result.renameVars, HLLC.Result.val.injEq] at hres
          rw [HLLC.Val.renameVars_inj hf hres] at hback
          exact .val hback
        | panic | div => cases hres
    | none =>
      cases h with
      | fail hnone =>
        exact .fail (fun n v hv => hnone n (v.renameVars f) (HLLC.StepEval.renameVars_nil hf hv))
  · intro h
    cases h with
    | val heval => exact .val (HLLC.StepEval.renameVars_nil hf heval)
    | fail hnone =>
      refine .fail (fun n v' hv' => ?_)
      obtain ⟨res, hres, hback⟩ := HLLC.StepEval.of_renameVars_nil hf hv'
      cases res with
      | val v₀ => exact hnone n v₀ hback
      | panic | div => cases hres

theorem ClosureEquiv.renameVars_iff {f : Var → Var} (hf : Function.Injective f)
    (f₁ f₂ : HLLC.Val) :
    ClosureEquiv (f₁.renameVars f) (f₂.renameVars f) ↔ ClosureEquiv f₁ f₂ := by
  obtain ⟨π, π_inv, hleft, hright, hagree⟩ := HLLC.exists_bijection_extending_inj hf (f₁.allVars ++ f₂.allVars)
  have hf₁ : f₁.renameVars f = f₁.renameVars π :=
    HLLC.Val.renameVars_congr f₁ (fun x hx => (hagree x (List.mem_append_left _ hx)).symm)
  have hf₂ : f₂.renameVars f = f₂.renameVars π :=
    HLLC.Val.renameVars_congr f₂ (fun x hx => (hagree x (List.mem_append_right _ hx)).symm)
  have hπ_inj : Function.Injective π := fun a b h => by rw [← hleft a, h, hleft b]
  have hid_r : π ∘ π_inv = id := funext hright
  rw [hf₁, hf₂]
  constructor
  · intro hcl arg out
    have hspec := hcl (arg.renameVars π) (out.map (HLLC.Val.renameVars π))
    exact (EvalPureHLLC.renameVars_iff hπ_inj (.app (.val f₁) (.val arg)) out).symm.trans
      (hspec.trans (EvalPureHLLC.renameVars_iff hπ_inj (.app (.val f₂) (.val arg)) out))
  · intro hcl arg' out'
    have harg : arg' = (arg'.renameVars π_inv).renameVars π := by
      simp [HLLC.Val.renameVars_comp, hid_r]
    have hout : out' = (out'.map (HLLC.Val.renameVars π_inv)).map (HLLC.Val.renameVars π) := by
      cases out' <;> simp [HLLC.Val.renameVars_comp, hid_r]
    rw [harg, hout]
    exact (EvalPureHLLC.renameVars_iff hπ_inj
      (.app (.val f₁) (.val (arg'.renameVars π_inv))) (out'.map (HLLC.Val.renameVars π_inv))).trans
      ((hcl _ _).trans (EvalPureHLLC.renameVars_iff hπ_inj
        (.app (.val f₂) (.val (arg'.renameVars π_inv))) (out'.map (HLLC.Val.renameVars π_inv))).symm)

private theorem HLLCValEquiv.of_renameVars {f : Var → Var} (hf : Function.Injective f) :
    ∀ {v₁ v₂ : HLLC.Val}, HLLCValEquiv (v₁.renameVars f) (v₂.renameVars f) → HLLCValEquiv v₁ v₂
  | .lit l, .lit _, h => by simp only [HLLC.Val.renameVars] at h; cases h; exact .lit l
  | .pair a₀ a₁, .pair _ _, h => by
    simp only [HLLC.Val.renameVars] at h
    cases h with | pair h₀ h₁ => exact .pair (HLLCValEquiv.of_renameVars hf h₀) (HLLCValEquiv.of_renameVars hf h₁)
  | .inl a, .inl _, h => by
    simp only [HLLC.Val.renameVars] at h
    cases h with | inl h₀ => exact .inl (HLLCValEquiv.of_renameVars hf h₀)
  | .inr a, .inr _, h => by
    simp only [HLLC.Val.renameVars] at h
    cases h with | inr h₀ => exact .inr (HLLCValEquiv.of_renameVars hf h₀)
  | .lam x₁ b₁, .lam _ _, h => by
    simp only [HLLC.Val.renameVars] at h
    cases h with | lam hcl => exact .lam ((ClosureEquiv.renameVars_iff hf (.lam x₁ b₁) _).mp hcl)
  | .lit _, .pair _ _, h | .lit _, .inl _, h | .lit _, .inr _, h | .lit _, .lam _ _, h
  | .pair _ _, .lit _, h | .pair _ _, .inl _, h | .pair _ _, .inr _, h | .pair _ _, .lam _ _, h
  | .inl _, .lit _, h | .inl _, .pair _ _, h | .inl _, .inr _, h | .inl _, .lam _ _, h
  | .inr _, .lit _, h | .inr _, .pair _ _, h | .inr _, .inl _, h | .inr _, .lam _ _, h
  | .lam _ _, .lit _, h | .lam _ _, .pair _ _, h | .lam _ _, .inl _, h | .lam _ _, .inr _, h => by
    simp only [HLLC.Val.renameVars] at h; cases h

theorem HLLCValEquiv.renameVars_iff {f : Var → Var} (hf : Function.Injective f)
    {v₁ v₂ : HLLC.Val} :
    HLLCValEquiv (v₁.renameVars f) (v₂.renameVars f) ↔ HLLCValEquiv v₁ v₂ := by
  refine ⟨HLLCValEquiv.of_renameVars hf, fun h => ?_⟩
  induction h with
  | lit l => exact .lit l
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | lam hcl => exact .lam ((ClosureEquiv.renameVars_iff hf _ _).mpr hcl)

theorem ValLiveAgree.renameVars_applySubst (f : Var → Var) (sub : IdSubst)
    {v : Val} {hv₀ hv₁ : HLLC.Val} (h : ValLiveAgree v hv₀ hv₁) :
    ValLiveAgree (v.applySubst sub) (hv₀.renameVars f) (hv₁.renameVars f) := by
  induction h with
  | lit l hv => exact .lit l (hv.renameVars f)
  | sym σ τ hv => exact .sym (sub.sym σ) τ (hv.renameVars f)
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut (sub.loan ℓ) ih
  | loanShr ℓ _ ih => exact .loanShr (sub.loan ℓ) ih
  | borrowShr ℓ τ hv => exact .borrowShr (sub.loan ℓ) τ (hv.renameVars f)
  | borrowRes ℓ τ hv => exact .borrowRes (sub.loan ℓ) τ (hv.renameVars f)
  | bot τ hv₀ hv₁ => exact .bot τ (hv₀.renameVars f) (hv₁.renameVars f)
  | loanMut ℓ τ hv₀ hv₁ => exact .loanMut (sub.loan ℓ) τ (hv₀.renameVars f) (hv₁.renameVars f)
  | ignored τ hv₀ hv₁ => exact .ignored τ (hv₀.renameVars f) (hv₁.renameVars f)

/-- Apply an `IdSubst` to an `HLLC.Expr` via `sub.applyHLLCVar`. -/
def _root_.LeanDev.HLLC.Expr.applySubst (sub : IdSubst) (e : HLLC.Expr) : HLLC.Expr :=
  e.renameVars sub.applyHLLCVar

/-- Apply an `IdSubst` to an `HLLC.Val` via `sub.applyHLLCVar`. -/
def _root_.LeanDev.HLLC.Val.applySubst (sub : IdSubst) (v : HLLC.Val) : HLLC.Val :=
  v.renameVars sub.applyHLLCVar

@[simp]
theorem HLLC.Expr.applySubst_idSubst (e : HLLC.Expr) :
    e.applySubst IdSubst.idSubst = e := by
  have hid : IdSubst.idSubst.applyHLLCVar = id := funext IdSubst.applyHLLCVar_idSubst
  simp [HLLC.Expr.applySubst, hid]

@[simp]
theorem HLLC.Val.applySubst_idSubst (v : HLLC.Val) :
    v.applySubst IdSubst.idSubst = v := by
  have hid : IdSubst.idSubst.applyHLLCVar = id := funext IdSubst.applyHLLCVar_idSubst
  simp [HLLC.Val.applySubst, hid]

@[simp]
theorem HLLC.Expr.applySubst_comp (sub₂ sub₁ : IdSubst) (e : HLLC.Expr) :
    e.applySubst (sub₂.comp sub₁) = (e.applySubst sub₁).applySubst sub₂ := by
  have hcomp : (sub₂.comp sub₁).applyHLLCVar = sub₂.applyHLLCVar ∘ sub₁.applyHLLCVar :=
    funext (IdSubst.applyHLLCVar_comp sub₂ sub₁)
  simp [HLLC.Expr.applySubst, HLLC.Expr.renameVars_comp, hcomp]

@[simp]
theorem HLLC.Val.applySubst_comp (sub₂ sub₁ : IdSubst) (v : HLLC.Val) :
    v.applySubst (sub₂.comp sub₁) = (v.applySubst sub₁).applySubst sub₂ := by
  have hcomp : (sub₂.comp sub₁).applyHLLCVar = sub₂.applyHLLCVar ∘ sub₁.applyHLLCVar :=
    funext (IdSubst.applyHLLCVar_comp sub₂ sub₁)
  simp [HLLC.Val.applySubst, HLLC.Val.renameVars_comp, hcomp]

@[simp]
theorem defaultHLLCVal_renameVars (f : Var → Var) (τ : Ty) :
    (defaultHLLCVal τ).renameVars f = defaultHLLCVal τ := by
  induction τ <;> simp [defaultHLLCVal, HLLC.Val.renameVars, *]

@[simp]
theorem defaultHLLCVal_applySubst (sub : IdSubst) (τ : Ty) :
    (defaultHLLCVal τ).applySubst sub = defaultHLLCVal τ :=
  defaultHLLCVal_renameVars sub.applyHLLCVar τ

@[simp]
theorem defaultValOfHLLCTy_applySubst (sub : IdSubst) (τ : HLLC.Ty) :
    (defaultValOfHLLCTy τ).applySubst sub = defaultValOfHLLCTy τ := by
  unfold HLLC.Val.applySubst
  induction τ <;> simp [defaultValOfHLLCTy, HLLC.Val.renameVars, HLLC.Expr.renameVars, *]

/-- Rename all keys and value closures in an `HLLCEnv`. -/
def HLLCEnv.renameVars (f : Var → Var) (ρ : HLLCEnv) : HLLCEnv :=
  ρ.map (fun (k, v) => (f k, v.renameVars f))

/-- Apply an `IdSubst` to an `HLLCEnv` via `sub.applyHLLCVar`. -/
def HLLCEnv.applySubst (sub : IdSubst) (ρ : HLLCEnv) : HLLCEnv :=
  ρ.renameVars sub.applyHLLCVar

@[simp]
theorem HLLCEnv.renameVars_nil (f : Var → Var) : HLLCEnv.renameVars f [] = [] := rfl

@[simp]
theorem HLLCEnv.applySubst_nil (sub : IdSubst) : HLLCEnv.applySubst sub [] = [] := rfl

@[simp]
theorem HLLCEnv.renameVars_id (ρ : HLLCEnv) : ρ.renameVars id = ρ := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih =>
    rcases p with ⟨k, v⟩
    simp only [HLLCEnv.renameVars, List.map_cons, id_eq, HLLC.Val.renameVars_id] at ih ⊢
    rw [ih]

theorem HLLCEnv.renameVars_comp (g f : Var → Var) (ρ : HLLCEnv) :
    (ρ.renameVars f).renameVars g = ρ.renameVars (g ∘ f) := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih =>
    rcases p with ⟨k, v⟩
    simp only [HLLCEnv.renameVars, List.map_cons, Function.comp_apply, HLLC.Val.renameVars_comp] at ih ⊢
    rw [ih]

@[simp]
theorem HLLCEnv.applySubst_idSubst (ρ : HLLCEnv) : ρ.applySubst IdSubst.idSubst = ρ := by
  have hid : IdSubst.idSubst.applyHLLCVar = id := funext IdSubst.applyHLLCVar_idSubst
  simp [HLLCEnv.applySubst, hid]

@[simp]
theorem HLLCEnv.applySubst_comp (sub₂ sub₁ : IdSubst) (ρ : HLLCEnv) :
    ρ.applySubst (sub₂.comp sub₁) = (ρ.applySubst sub₁).applySubst sub₂ := by
  have hcomp : (sub₂.comp sub₁).applyHLLCVar = sub₂.applyHLLCVar ∘ sub₁.applyHLLCVar :=
    funext (IdSubst.applyHLLCVar_comp sub₂ sub₁)
  simp [HLLCEnv.applySubst, HLLCEnv.renameVars_comp, hcomp]

theorem HLLCEnv.lookup?_renameVars {f : Var → Var} (hf : Function.Injective f)
    (ρ : HLLCEnv) (x : Var) :
    (ρ.renameVars f).lookup? (f x) = (ρ.lookup? x).map (HLLC.Val.renameVars f) := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih =>
    rcases p with ⟨k, v⟩
    simp only [HLLCEnv.renameVars, List.map_cons, HLLCEnv.lookup?] at ih ⊢
    by_cases h : k = x
    · subst h; simp
    · have hfk : f k ≠ f x := fun hc => h (hf hc)
      simp [h, hfk, ih]

theorem HLLCEnv.lookup?_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (ρ : HLLCEnv) (x : Var) :
    (ρ.applySubst sub).lookup? (sub.applyHLLCVar x) =
      (ρ.lookup? x).map (HLLC.Val.applySubst sub) :=
  HLLCEnv.lookup?_renameVars hinj.applyHLLCVar ρ x

theorem HLLCEnv.erase_renameVars {f : Var → Var} (hf : Function.Injective f)
    (ρ : HLLCEnv) (x : Var) :
    (ρ.renameVars f).erase (f x) = (ρ.erase x).renameVars f := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih =>
    rcases p with ⟨k, v⟩
    simp only [HLLCEnv.renameVars, List.map_cons, HLLCEnv.erase] at ih ⊢
    by_cases h : k = x
    · subst h; simp [ih]
    · have hfk : f k ≠ f x := fun hc => h (hf hc)
      simp [h, hfk, ih]

theorem HLLCEnv.erase_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (ρ : HLLCEnv) (x : Var) :
    (ρ.applySubst sub).erase (sub.applyHLLCVar x) = (ρ.erase x).applySubst sub :=
  HLLCEnv.erase_renameVars hinj.applyHLLCVar ρ x

theorem HLLCEnv.set_renameVars {f : Var → Var} (hf : Function.Injective f)
    (ρ : HLLCEnv) (x : Var) (v : HLLC.Val) :
    (ρ.renameVars f).set (f x) (v.renameVars f) = (ρ.set x v).renameVars f := by
  unfold HLLCEnv.set
  rw [HLLCEnv.erase_renameVars hf]
  rfl

theorem HLLCEnv.set_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (ρ : HLLCEnv) (x : Var) (v : HLLC.Val) :
    (ρ.applySubst sub).set (sub.applyHLLCVar x) (v.applySubst sub) =
      (ρ.set x v).applySubst sub :=
  HLLCEnv.set_renameVars hinj.applyHLLCVar ρ x v

theorem HLLCEnv.noTmpVars_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {ρ : HLLCEnv} (hno : ρ.NoTmpVars) : (ρ.applySubst sub).NoTmpVars := by
  intro idx
  have htmp := IdSubst.applyHLLCVar_tmpVar sub idx
  rw [← htmp, HLLCEnv.lookup?_applySubst hinj, hno idx]; rfl

/-- Apply an identifier substitution `sub` to a bundled `EnvState`. -/
def EnvState.applySubst (S : EnvState) (sub : IdSubst) : EnvState where
  Ω := S.Ω.applySubst sub
  ρ := S.ρ.applySubst sub

@[simp] theorem EnvState.applySubst_Ω (S : EnvState) (sub : IdSubst) :
    (S.applySubst sub).Ω = S.Ω.applySubst sub := rfl

@[simp] theorem EnvState.applySubst_ρ (S : EnvState) (sub : IdSubst) :
    (S.applySubst sub).ρ = S.ρ.applySubst sub := rfl

@[simp] theorem EnvState.applySubst_idSubst (S : EnvState) :
    S.applySubst IdSubst.idSubst = S := by
  cases S; simp [EnvState.applySubst]

theorem State.applySubst_comp {sub₂ sub₁ : IdSubst}
    (h₂ : sub₂.Injective) (h₁ : sub₁.Injective) (Ω : State) :
    (Ω.applySubst sub₁).applySubst sub₂ = Ω.applySubst (sub₂.comp sub₁) := by
  apply State.ext
  · intro id'
    by_cases hex : ∃ i, (sub₂.comp sub₁).applyIdent i = id'
    · obtain ⟨i, rfl⟩ := hex
      rw [State.applySubst_apply (h₂.comp h₁), IdSubst.applyIdent_comp,
        State.applySubst_apply h₂, State.applySubst_apply h₁, Option.map_map]
      cases Ω i <;> simp
    · have hn₁ : (Ω.applySubst (sub₂.comp sub₁)) id' = none := by
        cases hg : (Ω.applySubst (sub₂.comp sub₁)) id' with
        | none => rfl
        | some w =>
          obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some (h₂.comp h₁) hg
          exact False.elim (hex ⟨i, hi⟩)
      have hn₂ : ((Ω.applySubst sub₁).applySubst sub₂) id' = none := by
        cases hg : ((Ω.applySubst sub₁).applySubst sub₂) id' with
        | none => rfl
        | some w =>
          obtain ⟨i₁, _, rfl, hg₁, _⟩ := State.applySubst_apply_of_some h₂ hg
          obtain ⟨i, _, rfl, _, _⟩ := State.applySubst_apply_of_some h₁ hg₁
          exact False.elim (hex ⟨i, IdSubst.applyIdent_comp sub₂ sub₁ i⟩)
      rw [hn₁, hn₂]
  · simp [State.applySubst, List.map_map]

theorem EnvState.applySubst_comp {sub₂ sub₁ : IdSubst}
    (h₂ : sub₂.Injective) (h₁ : sub₁.Injective) (S : EnvState) :
    (S.applySubst sub₁).applySubst sub₂ = S.applySubst (sub₂.comp sub₁) := by
  cases S; simp [EnvState.applySubst, State.applySubst_comp h₂ h₁]

@[simp] theorem EnvState.stepTo_applySubst (S : EnvState) (Ω' : State) (ρ' : HLLCEnv) (sub : IdSubst) :
    (S.stepTo Ω' ρ').applySubst sub = (S.applySubst sub).stepTo (Ω'.applySubst sub) (ρ'.applySubst sub) := rfl

theorem EnvState.applySubst_set {sub : IdSubst} (hinj : sub.Injective)
    (S : EnvState) (id : Ident) (w : Val) :
    (S.set id w).applySubst sub = (S.applySubst sub).set (sub.applyIdent id) (w.applySubst sub) := by
  cases S; simp [EnvState.set, EnvState.applySubst, State.applySubst_set hinj]

theorem EnvState.applySubst_setWithHLLC {sub : IdSubst} (hinj : sub.Injective)
    (S : EnvState) (id : Ident) (w : Val) (hv : HLLC.Val) :
    (S.setWithHLLC id w hv).applySubst sub =
      (S.applySubst sub).setWithHLLC (sub.applyIdent id) (w.applySubst sub) (hv.applySubst sub) := by
  cases S
  simp [EnvState.setWithHLLC, EnvState.applySubst, State.applySubst_set hinj,
    ← HLLCEnv.set_applySubst hinj]

theorem EnvState.applySubst_erase {sub : IdSubst} (hinj : sub.Injective)
    (S : EnvState) (id : Ident) :
    (S.erase id).applySubst sub = (S.applySubst sub).erase (sub.applyIdent id) := by
  cases S; simp [EnvState.erase, EnvState.applySubst, State.applySubst_erase hinj]

theorem EnvState.applySubst_eraseWithHLLC {sub : IdSubst} (hinj : sub.Injective)
    (S : EnvState) (id : Ident) :
    (S.eraseWithHLLC id).applySubst sub = (S.applySubst sub).eraseWithHLLC (sub.applyIdent id) := by
  cases S
  simp [EnvState.eraseWithHLLC, EnvState.applySubst, State.applySubst_erase hinj,
    ← HLLCEnv.erase_applySubst hinj]

theorem EnvState.applySubst_pushAbs (S : EnvState) (sub : IdSubst) (A : RegionAbs) :
    (S.pushAbs A).applySubst sub = (S.applySubst sub).pushAbs (A.applySubst sub) := by
  cases S; simp [EnvState.pushAbs, EnvState.applySubst, State.applySubst_pushAbs]

theorem EnvState.applySubst_pushAbsList (S : EnvState) (sub : IdSubst) (As : List RegionAbs) :
    (S.pushAbsList As).applySubst sub =
      (S.applySubst sub).pushAbsList (As.map (RegionAbs.applySubst sub)) := by
  cases S; simp [EnvState.pushAbsList, EnvState.applySubst, State.applySubst_pushAbsList]

theorem EnvState.applySubst_removeAbs {sub : IdSubst} (hinj : sub.Injective)
    (S : EnvState) (absId : AbsId) :
    (S.removeAbs absId).applySubst sub = (S.applySubst sub).removeAbs (sub.absId absId) := by
  cases S; simp [EnvState.removeAbs, EnvState.applySubst, State.applySubst_removeAbs hinj.absId]

theorem EnvState.applySubst_removeAbsWithHLLC {sub : IdSubst} (hinj : sub.Injective)
    (S : EnvState) (absId : AbsId) :
    (S.removeAbsWithHLLC absId).applySubst sub =
      (S.applySubst sub).removeAbsWithHLLC (sub.absId absId) := by
  cases S
  simp [EnvState.removeAbsWithHLLC, EnvState.applySubst,
    State.applySubst_removeAbs hinj.absId, ← HLLCEnv.erase_applySubst hinj]

theorem EnvState.RhoWF.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {S : EnvState} (hrho : S.RhoWF) : (S.applySubst sub).RhoWF where
  sym_bound σ' hnot := by
    simp only [EnvState.applySubst_Ω, State.FreshSym, Classical.not_not] at hnot
    rcases hnot with ⟨id', v', hg', hc'⟩ | ⟨A', hA', hc'⟩
    · obtain ⟨id, v, rfl, hg, rfl⟩ := State.applySubst_apply_of_some hinj hg'
      obtain ⟨σ, rfl, hc⟩ := Val.containsSym_of_applySubst hc'
      have hn : ¬ S.Ω.FreshSym σ := fun hf => hf (.inl ⟨id, v, hg, hc⟩)
      obtain ⟨hv, hlook⟩ := hrho.sym_bound σ hn
      exact ⟨hv.applySubst sub, by
        simpa [hlook] using HLLCEnv.lookup?_applySubst hinj S.ρ (symVar σ)⟩
    · rw [State.applySubst_abs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      simp only [RegionAbs.containsSym, RegionAbs.applySubst, List.any_eq_true, List.mem_map] at hc'
      obtain ⟨_, ⟨v, hv, rfl⟩, hc'⟩ := hc'
      obtain ⟨σ, rfl, hc⟩ := Val.containsSym_of_applySubst hc'
      have hn : ¬ S.Ω.FreshSym σ := fun hf => hf (.inr ⟨A, hA, by
        simp only [RegionAbs.containsSym, List.any_eq_true]; exact ⟨v, hv, hc⟩⟩)
      obtain ⟨hv_val, hlook⟩ := hrho.sym_bound σ hn
      exact ⟨hv_val.applySubst sub, by
        simpa [hlook] using HLLCEnv.lookup?_applySubst hinj S.ρ (symVar σ)⟩
  abs_bound A' hA' := by
    rw [EnvState.applySubst_Ω, State.applySubst_abs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    obtain ⟨x, body, hlook⟩ := hrho.abs_bound A hA
    refine ⟨sub.applyHLLCVar x, body.applySubst sub, ?_⟩
    simpa [RegionAbs.applySubst, HLLC.Val.applySubst, HLLC.Val.renameVars, HLLC.Expr.applySubst, hlook]
      using HLLCEnv.lookup?_applySubst hinj S.ρ (backVar A.absId)
  no_tmp := HLLCEnv.noTmpVars_applySubst hinj hrho.no_tmp

/-! ## Part 4: Commutation of Value Evaluation, Hole Updates, and Syntax Translation -/

@[simp]
theorem pairHLLCOpt_map_applySubst (sub : IdSubst) (a b : Option HLLC.Val) :
    pairHLLCOpt (a.map (HLLC.Val.applySubst sub)) (b.map (HLLC.Val.applySubst sub)) =
      (pairHLLCOpt a b).map (HLLC.Val.applySubst sub) := by
  cases a <;> cases b <;> rfl

@[simp]
theorem fstHLLCOpt_map_applySubst (sub : IdSubst) (p : Option HLLC.Val) :
    fstHLLCOpt (p.map (HLLC.Val.applySubst sub)) = (fstHLLCOpt p).map (HLLC.Val.applySubst sub) := by
  cases p with
  | none => rfl
  | some v => cases v <;> rfl

@[simp]
theorem sndHLLCOpt_map_applySubst (sub : IdSubst) (p : Option HLLC.Val) :
    sndHLLCOpt (p.map (HLLC.Val.applySubst sub)) = (sndHLLCOpt p).map (HLLC.Val.applySubst sub) := by
  cases p with
  | none => rfl
  | some v => cases v <;> rfl

@[simp]
theorem inlPrevHLLCOpt_map_applySubst (sub : IdSubst) (p : Option HLLC.Val) :
    inlPrevHLLCOpt (p.map (HLLC.Val.applySubst sub)) = (inlPrevHLLCOpt p).map (HLLC.Val.applySubst sub) := by
  cases p with
  | none => rfl
  | some v => cases v <;> rfl

@[simp]
theorem inrPrevHLLCOpt_map_applySubst (sub : IdSubst) (p : Option HLLC.Val) :
    inrPrevHLLCOpt (p.map (HLLC.Val.applySubst sub)) = (inrPrevHLLCOpt p).map (HLLC.Val.applySubst sub) := by
  cases p with
  | none => rfl
  | some v => cases v <;> rfl

theorem EvalVal.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} (hshr : Ω.SharedLoansPreserved sub) {ρ : HLLCEnv} {v : Val} {hv? : Option HLLC.Val}
    (heval : EvalVal Ω ρ v hv?) :
    EvalVal (Ω.applySubst sub) (ρ.applySubst sub) (v.applySubst sub)
      (hv?.map (HLLC.Val.applySubst sub)) := by
  induction heval with
  | lit l => exact .lit l
  | sym σ τ =>
    have hlook := HLLCEnv.lookup?_applySubst hinj ρ (symVar σ)
    simp only [IdSubst.applyHLLCVar_symVar] at hlook
    exact hlook ▸ .sym (sub.sym σ) τ
  | pair _ _ ih₀ ih₁ =>
    rw [← pairHLLCOpt_map_applySubst]; exact .pair ih₀ ih₁
  | @left _ τ hv₀? _ ih =>
    have hmap : (hv₀?.map HLLC.Val.inl).map (HLLC.Val.applySubst sub) =
        (hv₀?.map (HLLC.Val.applySubst sub)).map HLLC.Val.inl := by cases hv₀? <;> rfl
    rw [hmap]; exact .left τ ih
  | @right _ τ hv₀? _ ih =>
    have hmap : (hv₀?.map HLLC.Val.inr).map (HLLC.Val.applySubst sub) =
        (hv₀?.map (HLLC.Val.applySubst sub)).map HLLC.Val.inr := by cases hv₀? <;> rfl
    rw [hmap]; exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut (sub.loan ℓ) ih
  | loanShr ℓ _ ih => exact .loanShr (sub.loan ℓ) ih
  | @borrowShr ℓ τ w _ hfind _ ih =>
    have hfind' : (Ω.applySubst sub).findSharedLoanVal? (sub.loan ℓ) = some (w.applySubst sub) := by
      rw [hshr, hfind]; rfl
    exact .borrowShr τ hfind' ih
  | @borrowRes ℓ τ w _ hfind _ ih =>
    have hfind' : (Ω.applySubst sub).findSharedLoanVal? (sub.loan ℓ) = some (w.applySubst sub) := by
      rw [hshr, hfind]; rfl
    exact .borrowRes τ hfind' ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut (sub.loan ℓ) τ
  | ignored τ => exact .ignored τ

theorem EvalValWithPrev.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} (hshr : Ω.SharedLoansPreserved sub) {ρ : HLLCEnv} {v : Val}
    {prev? hv? : Option HLLC.Val} (heval : EvalValWithPrev Ω ρ v prev? hv?) :
    EvalValWithPrev (Ω.applySubst sub) (ρ.applySubst sub) (v.applySubst sub)
      (prev?.map (HLLC.Val.applySubst sub)) (hv?.map (HLLC.Val.applySubst sub)) := by
  induction heval with
  | lit l p => exact .lit l _
  | sym σ τ p =>
    have hlook := HLLCEnv.lookup?_applySubst hinj ρ (symVar σ)
    simp only [IdSubst.applyHLLCVar_symVar] at hlook
    exact hlook ▸ .sym (sub.sym σ) τ _
  | @pair _ _ p₀ _ _ _ _ ih₀ ih₁ =>
    rw [← pairHLLCOpt_map_applySubst]
    exact .pair (fstHLLCOpt_map_applySubst sub p₀ ▸ ih₀) (sndHLLCOpt_map_applySubst sub p₀ ▸ ih₁)
  | @left _ τ p₀ hv₀? _ ih =>
    have hmap : (hv₀?.map HLLC.Val.inl).map (HLLC.Val.applySubst sub) =
        (hv₀?.map (HLLC.Val.applySubst sub)).map HLLC.Val.inl := by cases hv₀? <;> rfl
    rw [hmap]; exact .left τ (inlPrevHLLCOpt_map_applySubst sub p₀ ▸ ih)
  | @right _ τ p₀ hv₀? _ ih =>
    have hmap : (hv₀?.map HLLC.Val.inr).map (HLLC.Val.applySubst sub) =
        (hv₀?.map (HLLC.Val.applySubst sub)).map HLLC.Val.inr := by cases hv₀? <;> rfl
    rw [hmap]; exact .right τ (inrPrevHLLCOpt_map_applySubst sub p₀ ▸ ih)
  | borrowMut ℓ _ ih => exact .borrowMut (sub.loan ℓ) ih
  | loanShr ℓ _ ih => exact .loanShr (sub.loan ℓ) ih
  | @borrowShr ℓ τ p w _ hfind hev =>
    have hfind' : (Ω.applySubst sub).findSharedLoanVal? (sub.loan ℓ) = some (w.applySubst sub) := by
      rw [hshr, hfind]; rfl
    exact .borrowShr τ _ hfind' (hev.applySubst hinj hshr)
  | @borrowRes ℓ τ p w _ hfind hev =>
    have hfind' : (Ω.applySubst sub).findSharedLoanVal? (sub.loan ℓ) = some (w.applySubst sub) := by
      rw [hshr, hfind]; rfl
    exact .borrowRes τ _ hfind' (hev.applySubst hinj hshr)
  | bot τ p => exact .bot τ _
  | loanMut ℓ τ p => exact .loanMut (sub.loan ℓ) τ _
  | ignored τ p => exact .ignored τ _

theorem EvalValDefault.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} (hshr : Ω.SharedLoansPreserved sub) {ρ : HLLCEnv} {v : Val} {hv? : Option HLLC.Val}
    (heval : EvalValDefault Ω ρ v hv?) :
    EvalValDefault (Ω.applySubst sub) (ρ.applySubst sub) (v.applySubst sub)
      (hv?.map (HLLC.Val.applySubst sub)) := by
  induction heval with
  | lit l => exact .lit l
  | sym σ τ =>
    have hlook := HLLCEnv.lookup?_applySubst hinj ρ (symVar σ)
    simp only [IdSubst.applyHLLCVar_symVar] at hlook
    exact hlook ▸ .sym (sub.sym σ) τ
  | pair _ _ ih₀ ih₁ =>
    rw [← pairHLLCOpt_map_applySubst]; exact .pair ih₀ ih₁
  | @left _ τ hv₀? _ ih =>
    have hmap : (hv₀?.map HLLC.Val.inl).map (HLLC.Val.applySubst sub) =
        (hv₀?.map (HLLC.Val.applySubst sub)).map HLLC.Val.inl := by cases hv₀? <;> rfl
    rw [hmap]; exact .left τ ih
  | @right _ τ hv₀? _ ih =>
    have hmap : (hv₀?.map HLLC.Val.inr).map (HLLC.Val.applySubst sub) =
        (hv₀?.map (HLLC.Val.applySubst sub)).map HLLC.Val.inr := by cases hv₀? <;> rfl
    rw [hmap]; exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut (sub.loan ℓ) ih
  | loanShr ℓ _ ih => exact .loanShr (sub.loan ℓ) ih
  | @borrowShr ℓ τ w _ hfind _ ih =>
    have hfind' : (Ω.applySubst sub).findSharedLoanVal? (sub.loan ℓ) = some (w.applySubst sub) := by
      rw [hshr, hfind]; rfl
    exact .borrowShr τ hfind' ih
  | @borrowRes ℓ τ w _ hfind _ ih =>
    have hfind' : (Ω.applySubst sub).findSharedLoanVal? (sub.loan ℓ) = some (w.applySubst sub) := by
      rw [hshr, hfind]; rfl
    exact .borrowRes τ hfind' ih
  | bot τ => simp only [Option.map_some, defaultHLLCVal_applySubst]; exact .bot τ
  | loanMut ℓ τ => simp only [Option.map_some, defaultHLLCVal_applySubst]; exact .loanMut (sub.loan ℓ) τ
  | ignored τ => simp only [Option.map_some, defaultHLLCVal_applySubst]; exact .ignored τ

theorem evalHolePrev?_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (ρ : HLLCEnv) (h : Hole) :
    evalHolePrev? (ρ.applySubst sub) (h.applySubst sub) =
      (evalHolePrev? ρ h).map (HLLC.Val.applySubst sub) := by
  induction h with
  | id x =>
    simpa [Hole.applySubst, evalHolePrev?] using HLLCEnv.lookup?_applySubst hinj ρ (identToHLLC x)
  | abs _ _ => rfl
  | step h δ ih =>
    cases δ <;> simp [Hole.applySubst, evalHolePrev?, ih]

theorem holeToExprHLLC_applySubst (sub : IdSubst) (h : Hole) :
    holeToExprHLLC (h.applySubst sub) = (holeToExprHLLC h).map (HLLC.Expr.applySubst sub) := by
  induction h with
  | id x => simp [Hole.applySubst, holeToExprHLLC, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
  | abs _ _ => rfl
  | step h δ ih =>
    cases δ <;> simp only [Hole.applySubst, holeToExprHLLC, ih] <;>
      cases holeToExprHLLC h <;> simp [HLLC.Expr.applySubst, HLLC.Expr.renameVars]

theorem holeToExprStateHLLC_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (h : Hole) :
    holeToExprStateHLLC (Ω.applySubst sub) (h.applySubst sub) =
      (holeToExprStateHLLC Ω h).map (HLLC.Expr.applySubst sub) := by
  unfold holeToExprStateHLLC
  rw [State.lookup_applySubst hinj]
  cases Ω.lookup h with
  | none => rfl
  | some u =>
    simp only [Option.map_some, Val.stripLoans_applySubst]
    cases u.stripLoans with
    | sym σ τ => simp [Val.applySubst, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
    | borrowMut ℓ w =>
      cases w <;>
        simp [Val.applySubst, HLLC.Expr.applySubst, HLLC.Expr.renameVars, holeToExprHLLC_applySubst]
    | bot _ | loanMut _ _ => rfl
    | lit _ | left _ _ | right _ _ | pair _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
      simp [Val.applySubst, holeToExprHLLC_applySubst]

theorem holeUpdateExprHLLC_applySubst (sub : IdSubst) (h : Hole) (rhs : HLLC.Expr) :
    holeUpdateExprHLLC (h.applySubst sub) (rhs.applySubst sub) =
      (holeUpdateExprHLLC h rhs).map (fun (x, e) => (sub.applyHLLCVar x, e.applySubst sub)) := by
  induction h generalizing rhs with
  | id x => simp [Hole.applySubst, holeUpdateExprHLLC]
  | abs _ _ => rfl
  | step h δ ih =>
    cases δ with
    | borrowMut | loanShr => exact ih rhs
    | left => exact ih (.inl rhs)
    | right => exact ih (.inr rhs)
    | fst =>
      simp only [Hole.applySubst, holeUpdateExprHLLC, holeToExprHLLC_applySubst]
      cases holeToExprHLLC h with
      | none => rfl
      | some e => exact ih (.pair rhs (.snd e))
    | snd =>
      simp only [Hole.applySubst, holeUpdateExprHLLC, holeToExprHLLC_applySubst]
      cases holeToExprHLLC h with
      | none => rfl
      | some e => exact ih (.pair (.fst e) rhs)

theorem TranslateValHLLC.applySubst {Ω : State} {sub : IdSubst}
    (hshr : Ω.SharedLoansPreserved sub) {v : Val} {e : HLLC.Expr}
    (htr : TranslateValHLLC Ω v e) :
    TranslateValHLLC (Ω.applySubst sub) (v.applySubst sub) (e.applySubst sub) := by
  induction htr with
  | lit l => exact .lit l
  | sym σ τ =>
    simpa [Val.applySubst, HLLC.Expr.applySubst, HLLC.Expr.renameVars] using TranslateValHLLC.sym (sub.sym σ) τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut (sub.loan ℓ) ih
  | loanShr ℓ _ ih => exact .loanShr (sub.loan ℓ) ih
  | @borrowShr ℓ τ w _ hfind _ ih =>
    have hfind' : (Ω.applySubst sub).findSharedLoanVal? (sub.loan ℓ) = some (w.applySubst sub) := by
      rw [hshr, hfind]; rfl
    exact .borrowShr τ hfind' ih
  | @borrowRes ℓ τ w _ hfind _ ih =>
    have hfind' : (Ω.applySubst sub).findSharedLoanVal? (sub.loan ℓ) = some (w.applySubst sub) := by
      rw [hshr, hfind]; rfl
    exact .borrowRes τ hfind' ih
  | bot τ => simpa [Val.applySubst, HLLC.Expr.applySubst, HLLC.Expr.renameVars] using TranslateValHLLC.bot τ
  | loanMut ℓ τ =>
    simpa [Val.applySubst, HLLC.Expr.applySubst, HLLC.Expr.renameVars] using TranslateValHLLC.loanMut (sub.loan ℓ) τ
  | ignored τ =>
    simpa [Val.applySubst, HLLC.Expr.applySubst, HLLC.Expr.renameVars] using TranslateValHLLC.ignored τ

theorem HoleOrValToExprHLLC.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} (hshr : Ω.SharedLoansPreserved sub) {h : Hole} {v : Val} {e : HLLC.Expr}
    (htr : HoleOrValToExprHLLC Ω h v e) :
    HoleOrValToExprHLLC (Ω.applySubst sub) (h.applySubst sub) (v.applySubst sub) (e.applySubst sub) := by
  cases htr with
  | someHole hsome =>
    refine .someHole ?_
    rw [holeToExprStateHLLC_applySubst hinj, hsome]; rfl
  | noneHole hnone htr =>
    refine .noneHole ?_ (htr.applySubst hshr)
    rw [holeToExprStateHLLC_applySubst hinj, hnone]; rfl

theorem EvalHoleOrVal.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} (hshr : Ω.SharedLoansPreserved sub) {ρ : HLLCEnv} {h : Hole} {v : Val}
    {hv? : Option HLLC.Val} (hev : EvalHoleOrVal Ω ρ h v hv?) :
    EvalHoleOrVal (Ω.applySubst sub) (ρ.applySubst sub) (h.applySubst sub) (v.applySubst sub)
      (hv?.map (HLLC.Val.applySubst sub)) := by
  cases hev with
  | @someHole e _ hsome heval =>
    have hs' : holeToExprStateHLLC (Ω.applySubst sub) (h.applySubst sub) = some (e.applySubst sub) := by
      rw [holeToExprStateHLLC_applySubst hinj, hsome]; rfl
    exact .someHole hs' (evalHolePrev?_applySubst hinj ρ h ▸ heval.applySubst hinj hshr)
  | noneHole hnone heval =>
    have hn' : holeToExprStateHLLC (Ω.applySubst sub) (h.applySubst sub) = none := by
      rw [holeToExprStateHLLC_applySubst hinj, hnone]; rfl
    exact .noneHole hn' (heval.applySubst hinj hshr)

theorem bindValSyms_applySubst (sub : IdSubst) (v : Val) (e k : HLLC.Expr) :
    (bindValSyms v e k).applySubst sub =
      bindValSyms (v.applySubst sub) (e.applySubst sub) (k.applySubst sub) := by
  induction v generalizing e k with
  | sym σ _ => simp [bindValSyms, Val.applySubst, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [bindValSyms, Val.applySubst]
    rw [ih₀, ih₁]; rfl
  | left v _ ih =>
    simp only [bindValSyms, Val.applySubst]
    rw [ih]; simp [HLLC.Expr.applySubst, HLLC.Expr.renameVars]
  | right v _ ih =>
    simp only [bindValSyms, Val.applySubst]
    rw [ih]; simp [HLLC.Expr.applySubst, HLLC.Expr.renameVars]
  | borrowMut _ v ih | loanShr _ v ih =>
    simp only [bindValSyms, Val.applySubst]; exact ih e k
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

theorem bindValSymsEnv_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (v : Val) (hv : HLLC.Val) (ρ : HLLCEnv) :
    (bindValSymsEnv v hv ρ).applySubst sub =
      bindValSymsEnv (v.applySubst sub) (hv.applySubst sub) (ρ.applySubst sub) := by
  induction v generalizing hv ρ with
  | sym σ _ =>
    simpa [bindValSymsEnv, Val.applySubst] using (HLLCEnv.set_applySubst hinj ρ (symVar σ) hv).symm
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hv with
    | pair hv₀ hv₁ =>
      simp only [bindValSymsEnv, Val.applySubst, HLLC.Val.applySubst, HLLC.Val.renameVars] at ih₀ ih₁ ⊢
      rw [ih₁, ih₀]
    | lit _ | inl _ | inr _ | lam _ _ =>
      simp only [bindValSymsEnv, Val.applySubst, HLLC.Val.applySubst, HLLC.Val.renameVars,
        Val.applySubst_ty] at ih₀ ih₁ ⊢
      rw [ih₁, ih₀, defaultHLLCVal_renameVars, defaultHLLCVal_renameVars]
  | left v _ ih =>
    cases hv with
    | inl hv' => simpa [bindValSymsEnv, Val.applySubst, HLLC.Val.applySubst, HLLC.Val.renameVars] using ih hv' ρ
    | lit _ | pair _ _ | inr _ | lam _ _ =>
      simpa [bindValSymsEnv, Val.applySubst, HLLC.Val.applySubst, HLLC.Val.renameVars] using ih (defaultHLLCVal v.ty) ρ
  | right v _ ih =>
    cases hv with
    | inr hv' => simpa [bindValSymsEnv, Val.applySubst, HLLC.Val.applySubst, HLLC.Val.renameVars] using ih hv' ρ
    | lit _ | pair _ _ | inl _ | lam _ _ =>
      simpa [bindValSymsEnv, Val.applySubst, HLLC.Val.applySubst, HLLC.Val.renameVars] using ih (defaultHLLCVal v.ty) ρ
  | borrowMut _ v ih | loanShr _ v ih => simpa [bindValSymsEnv, Val.applySubst] using ih hv ρ
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

theorem bindValSymsOptEnv_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (v : Val) (hv? : Option HLLC.Val) (ρ : HLLCEnv) :
    (bindValSymsOptEnv v hv? ρ).applySubst sub =
      bindValSymsOptEnv (v.applySubst sub) (hv?.map (HLLC.Val.applySubst sub)) (ρ.applySubst sub) := by
  unfold bindValSymsOptEnv
  cases hv? <;> simp [bindValSymsEnv_applySubst hinj]

theorem HLLCEnv.setOpt_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (ρ : HLLCEnv) (x : Var) (hv? : Option HLLC.Val) :
    (ρ.applySubst sub).setOpt (sub.applyHLLCVar x) (hv?.map (HLLC.Val.applySubst sub)) =
      (ρ.setOpt x hv?).applySubst sub := by
  cases hv? <;> simp [HLLCEnv.setOpt, HLLCEnv.set_applySubst hinj]

@[simp]
theorem Hole.rootIdent?_applySubst (sub : IdSubst) (h : Hole) :
    (h.applySubst sub).rootIdent? = (h.rootIdent?).map sub.applyIdent := by
  induction h <;> simp [Hole.applySubst, Hole.rootIdent?, *]

theorem RefreshIdentEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω_upd : State} (hshr : Ω_upd.SharedLoansPreserved sub)
    {id : Ident} {ρ ρ' : HLLCEnv}
    (href : RefreshIdentEnv Ω_upd id ρ ρ') :
    RefreshIdentEnv (Ω_upd.applySubst sub) (sub.applyIdent id)
      (ρ.applySubst sub) (ρ'.applySubst sub) := by
  cases href with
  | @active w hv? hlook hnotBot heval =>
    have hlook' : (Ω_upd.applySubst sub) (sub.applyIdent id) = some (w.applySubst sub) := by
      rw [State.applySubst_apply hinj, hlook]; rfl
    have hev' := heval.applySubst hinj hshr
    have hp := HLLCEnv.lookup?_applySubst hinj ρ (identToHLLC id)
    simp only [IdSubst.applyHLLCVar_identToHLLC] at hp
    rw [← hp] at hev'
    have hset := HLLCEnv.setOpt_applySubst hinj ρ (identToHLLC id) hv?
    simp only [IdSubst.applyHLLCVar_identToHLLC] at hset
    rw [← hset]
    exact .active hlook' (by simpa using hnotBot) hev'
  | inactive hinact =>
    refine .inactive ?_
    rcases hinact with hnone | ⟨w, hlook, hbot⟩
    · left; rw [State.applySubst_apply hinj, hnone]; rfl
    · right; exact ⟨w.applySubst sub, by rw [State.applySubst_apply hinj, hlook]; rfl, by simpa using hbot⟩

theorem RefreshHoleRootEnv.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω_upd : State} (hshr : Ω_upd.SharedLoansPreserved sub)
    {h : Hole} {ρ ρ' : HLLCEnv}
    (href : RefreshHoleRootEnv Ω_upd h ρ ρ') :
    RefreshHoleRootEnv (Ω_upd.applySubst sub) (h.applySubst sub)
      (ρ.applySubst sub) (ρ'.applySubst sub) := by
  cases href with
  | someRoot hroot hr =>
    exact .someRoot (by simp [hroot]) (hr.applySubst hinj hshr)
  | noneRoot hroot =>
    exact .noneRoot (by simp [hroot])

theorem holeUpdateVal?_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (ρ : HLLCEnv) (h : Hole) (rhs : HLLC.Val) :
    holeUpdateVal? (ρ.applySubst sub) (h.applySubst sub) (rhs.applySubst sub) =
      (holeUpdateVal? ρ h rhs).map (fun (id, hv) => (sub.applyIdent id, hv.applySubst sub)) := by
  induction h generalizing rhs with
  | id x => simp [Hole.applySubst, holeUpdateVal?]
  | abs _ _ => rfl
  | step h δ ih =>
    cases δ with
    | borrowMut | loanShr => exact ih rhs
    | left => exact ih (.inl rhs)
    | right => exact ih (.inr rhs)
    | fst =>
      simp only [Hole.applySubst, holeUpdateVal?, evalHolePrev?_applySubst hinj]
      cases evalHolePrev? ρ h with
      | none => rfl
      | some v =>
        cases v with
        | pair p₀ p₁ => exact ih (.pair rhs p₁)
        | lit _ | inl _ | inr _ | lam _ _ => rfl
    | snd =>
      simp only [Hole.applySubst, holeUpdateVal?, evalHolePrev?_applySubst hinj]
      cases evalHolePrev? ρ h with
      | none => rfl
      | some v =>
        cases v with
        | pair p₀ p₁ => exact ih (.pair p₀ rhs)
        | lit _ | inl _ | inr _ | lam _ _ => rfl

theorem applyHoleUpdateEnv_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (ρ : HLLCEnv) (h : Hole) (hv? : Option HLLC.Val) :
    applyHoleUpdateEnv (ρ.applySubst sub) (h.applySubst sub) (hv?.map (HLLC.Val.applySubst sub)) =
      (applyHoleUpdateEnv ρ h hv?).applySubst sub := by
  unfold applyHoleUpdateEnv
  cases hv? with
  | none => rfl
  | some rhs =>
    simp only [Option.map_some, Option.bind_some, holeUpdateVal?_applySubst hinj]
    cases holeUpdateVal? ρ h rhs with
    | none => rfl
    | some p =>
      rcases p with ⟨id, hv⟩
      simpa using HLLCEnv.set_applySubst hinj ρ (identToHLLC id) hv

theorem Val.allSubHoles_applySubst (sub : IdSubst) (base : Hole) (v : Val) :
    (v.applySubst sub).allSubHoles (base.applySubst sub) =
      (v.allSubHoles base).map (Hole.applySubst sub) := by
  induction v generalizing base with
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.applySubst, Val.allSubHoles, List.cons_append, List.map_cons, List.map_append]
    congr 1; congr 1
    · exact ih₀ (.step base .fst)
    · exact ih₁ (.step base .snd)
  | left v _ ih =>
    simp only [Val.applySubst, Val.allSubHoles, List.map_cons]
    exact congrArg _ (ih (.step base .left))
  | right v _ ih =>
    simp only [Val.applySubst, Val.allSubHoles, List.map_cons]
    exact congrArg _ (ih (.step base .right))
  | borrowMut _ v ih =>
    simp only [Val.applySubst, Val.allSubHoles, List.map_cons]
    exact congrArg _ (ih (.step base .borrowMut))
  | loanShr _ v ih =>
    simp only [Val.applySubst, Val.allSubHoles, List.map_cons]
    exact congrArg _ (ih (.step base .loanShr))
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl

theorem State.allHoles_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (Ω : State) :
    (Ω.applySubst sub).allHoles = Ω.allHoles.map (Hole.applySubst sub) := by
  unfold State.allHoles
  simp only [State.toList_applySubst_of_orderPreserving hinj hord, State.applySubst_abs,
    List.flatMap_map, List.map_append, List.map_flatMap]
  congr 1
  · congr 1; funext ⟨id, v⟩
    exact Val.allSubHoles_applySubst sub (.id id) v
  · congr 1; funext A
    simp only [RegionAbs.applySubst, List.zipIdx_map, List.flatMap_map]
    congr 1; funext ⟨v, idx⟩
    exact Val.allSubHoles_applySubst sub (.abs A.absId idx) v

theorem State.findSharedLoanHole?_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (Ω : State) (ℓ : Loan) :
    (Ω.applySubst sub).findSharedLoanHole? (sub.loan ℓ) =
      (Ω.findSharedLoanHole? ℓ).map (Hole.applySubst sub) := by
  unfold State.findSharedLoanHole?
  rw [State.allHoles_applySubst_of_orderPreserving hinj hord, List.find?_map]
  congr 2; funext h
  simp only [Function.comp_apply, State.lookup_applySubst hinj]
  cases Ω.lookup h with
  | none => rfl
  | some v =>
    cases v <;> simp [Val.applySubst, beq_apply_of_injective hinj.loan]

theorem stripSharedLoans_applySubst (sub : IdSubst) (Ω Ω' : State) (k : Cap) (h : Hole) (v : Val) :
    stripSharedLoans Ω' k (h.applySubst sub) (v.applySubst sub) =
      (stripSharedLoans Ω k h v).applySubst sub := by
  induction v generalizing h with
  | loanShr ℓ w ih =>
    simp only [Val.applySubst, stripSharedLoans]
    cases k == .imm
    · rfl
    · simpa [Hole.applySubst] using ih (.step h .loanShr)
  | lit _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl

theorem resolvePlace?_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (Ω : State) (k : Cap) (p : Place) :
    resolvePlace? (Ω.applySubst sub) k (p.renameVars sub.var) =
      (resolvePlace? Ω k p).map (Hole.applySubst sub) := by
  induction p with
  | var x τ =>
    simp only [Place.renameVars, resolvePlace?]
    have hg := State.applySubst_apply hinj Ω (.var x)
    simp only [IdSubst.applyIdent_var] at hg
    rw [hg]
    cases Ω (.var x) <;> rfl
  | proj p f ih =>
    simp only [Place.renameVars, resolvePlace?, ih, Place.ty_renameVars]
    cases resolvePlace? Ω k p with
    | none => rfl
    | some h₀ =>
      simp only [Option.map_some, State.lookup_applySubst hinj]
      have check_h₁ : ∀ h₁ : Hole,
          (match f, (Ω.applySubst sub).lookup (h₁.applySubst sub) with
           | .fst, some (.pair _ _) => some (.step (h₁.applySubst sub) .fst)
           | .snd, some (.pair v₀ _) => if v₀.sizeof == p.ty.fstSize then some (.step (h₁.applySubst sub) .snd) else none
           | .left, some (.left _ _) => some (.step (h₁.applySubst sub) .left)
           | .right, some (.right _ _) => some (.step (h₁.applySubst sub) .right)
           | _, _ => none) =
          Option.map (Hole.applySubst sub)
            (match f, Ω.lookup h₁ with
             | .fst, some (.pair _ _) => some (.step h₁ .fst)
             | .snd, some (.pair v₀ _) => if v₀.sizeof == p.ty.fstSize then some (.step h₁ .snd) else none
             | .left, some (.left _ _) => some (.step h₁ .left)
             | .right, some (.right _ _) => some (.step h₁ .right)
             | _, _ => none) := by
        intro h₁; rw [State.lookup_applySubst hinj]
        cases f <;> cases Ω.lookup h₁ with
        | none => rfl
        | some w =>
          cases w <;> simp [Val.applySubst, Hole.applySubst, Val.sizeof_applySubst]
          try (cases (_ == _) <;> rfl)
      cases Ω.lookup h₀ with
      | none => exact check_h₁ h₀
      | some v₀ =>
        simp only [Option.map_some, stripSharedLoans_applySubst sub Ω (Ω.applySubst sub)]
        exact check_h₁ (stripSharedLoans Ω k h₀ v₀)
  | deref p ih =>
    simp only [Place.renameVars, resolvePlace?, ih]
    cases resolvePlace? Ω k p with
    | none => rfl
    | some h₀ =>
      simp only [Option.map_some, State.lookup_applySubst hinj]
      have check_h₁ : ∀ h₁ : Hole,
          (match (Ω.applySubst sub).lookup (h₁.applySubst sub) with
           | some (.borrowMut _ _) => if k == .imm || k == .mut then some (.step (h₁.applySubst sub) .borrowMut) else none
           | some (.borrowShr ℓ _) =>
             if k == .imm then
               match (Ω.applySubst sub).findSharedLoanHole? ℓ with
               | some h_loan =>
                 match (Ω.applySubst sub).lookup h_loan with
                 | some (.loanShr ℓ' _) => if ℓ' == ℓ then some h_loan else none
                 | _ => none
               | none => none
             else none
           | _ => none) =
          Option.map (Hole.applySubst sub)
            (match Ω.lookup h₁ with
             | some (.borrowMut _ _) => if k == .imm || k == .mut then some (.step h₁ .borrowMut) else none
             | some (.borrowShr ℓ _) =>
               if k == .imm then
                 match Ω.findSharedLoanHole? ℓ with
                 | some h_loan =>
                   match Ω.lookup h_loan with
                   | some (.loanShr ℓ' _) => if ℓ' == ℓ then some h_loan else none
                   | _ => none
                 | none => none
               else none
             | _ => none) := by
        intro h₁; rw [State.lookup_applySubst hinj]
        cases Ω.lookup h₁ with
        | none => rfl
        | some w =>
          cases w with
          | borrowMut ℓ v₀ =>
            simp only [Option.map_some, Val.applySubst]
            cases (k == .imm || k == .mut) <;> rfl
          | borrowShr ℓ τ =>
            simp only [Option.map_some, Val.applySubst]
            cases k == .imm with
            | false => rfl
            | true =>
              simp only [↓reduceIte, State.findSharedLoanHole?_applySubst_of_orderPreserving hinj hord]
              cases Ω.findSharedLoanHole? ℓ with
              | none => rfl
              | some h_loan =>
                simp only [Option.map_some, State.lookup_applySubst hinj]
                cases Ω.lookup h_loan with
                | none => rfl
                | some v_loan =>
                  cases v_loan <;> simp [Val.applySubst, beq_apply_of_injective hinj.loan]
                  try (cases (_ == ℓ) <;> rfl)
          | lit _ | bot _ | left _ _ | right _ _ | pair _ _ | loanMut _ _
          | loanShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl
      cases Ω.lookup h₀ with
      | none => exact check_h₁ h₀
      | some v₀ =>
        simp only [Option.map_some, stripSharedLoans_applySubst sub Ω (Ω.applySubst sub)]
        exact check_h₁ (stripSharedLoans Ω k h₀ v₀)

theorem readPlace?_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (Ω : State) (k : Cap) (p : Place) :
    readPlace? (Ω.applySubst sub) k (p.renameVars sub.var) =
      (readPlace? Ω k p).map (Val.applySubst sub) := by
  unfold readPlace?
  rw [resolvePlace?_applySubst_of_orderPreserving hinj hord, Place.ty_renameVars]
  cases resolvePlace? Ω k p with
  | none => rfl
  | some h =>
    simp only [Option.map_some, State.lookup_applySubst hinj]
    cases Ω.lookup h with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Val.sizeof_applySubst]
      by_cases hsz : v.sizeof = p.ty.sizeof <;> simp [hsz]

theorem translatePlace_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (Ω : State) (p : Place) :
    translatePlace (Ω.applySubst sub) (p.renameVars sub.var) =
      (translatePlace Ω p).applySubst sub := by
  induction p with
  | var x _ => simp [Place.renameVars, translatePlace, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
  | deref p ih => simpa [Place.renameVars, translatePlace] using ih
  | proj p f ih =>
    cases f with
    | fst => simp [Place.renameVars, translatePlace, ih, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
    | snd => simp [Place.renameVars, translatePlace, ih, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
    | left =>
      simp only [Place.renameVars, translatePlace]
      have hrd := readPlace?_applySubst_of_orderPreserving hinj hord Ω .imm (.proj p .left)
      simp only [Place.renameVars] at hrd
      rw [hrd]
      cases readPlace? Ω .imm (.proj p .left) with
      | none => simp [ih, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
      | some v =>
        simp only [Option.map_some, Val.stripLoans_applySubst]
        cases v.stripLoans <;> simp [Val.applySubst, ih, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
    | right =>
      simp only [Place.renameVars, translatePlace]
      have hrd := readPlace?_applySubst_of_orderPreserving hinj hord Ω .imm (.proj p .right)
      simp only [Place.renameVars] at hrd
      rw [hrd]
      cases readPlace? Ω .imm (.proj p .right) with
      | none => simp [ih, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
      | some v =>
        simp only [Option.map_some, Val.stripLoans_applySubst]
        cases v.stripLoans <;> simp [Val.applySubst, ih, HLLC.Expr.applySubst, HLLC.Expr.renameVars]

theorem translatePlaceUpdate_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (Ω : State) (p : Place) (e : HLLC.Expr) :
    translatePlaceUpdate (Ω.applySubst sub) (p.renameVars sub.var) (e.applySubst sub) =
      (translatePlaceUpdate Ω p e).applySubst sub := by
  induction p generalizing e with
  | var _ _ => rfl
  | deref p ih => exact ih e
  | proj p f ih =>
    cases f with
    | fst =>
      simpa [Place.renameVars, translatePlaceUpdate, HLLC.Expr.applySubst, HLLC.Expr.renameVars,
        translatePlace_applySubst_of_orderPreserving hinj hord] using ih (.pair e (.snd (translatePlace Ω p)))
    | snd =>
      simpa [Place.renameVars, translatePlaceUpdate, HLLC.Expr.applySubst, HLLC.Expr.renameVars,
        translatePlace_applySubst_of_orderPreserving hinj hord] using ih (.pair (.fst (translatePlace Ω p)) e)
    | left => exact ih (.inl e)
    | right => exact ih (.inr e)

theorem translateOperand_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (Ω : State) (op : Operand) :
    translateOperand (Ω.applySubst sub) (op.renameVars sub.var) =
      (translateOperand Ω op).applySubst sub := by
  induction op with
  | move p | copy p => exact translatePlace_applySubst_of_orderPreserving hinj hord Ω p
  | lit l => cases l <;> rfl
  | left op _ ih => simp [Operand.renameVars, translateOperand, ih, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
  | right op _ ih => simp [Operand.renameVars, translateOperand, ih, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
  | pair op₀ op₁ ih₀ ih₁ =>
    simp [Operand.renameVars, translateOperand, ih₀, ih₁, HLLC.Expr.applySubst, HLLC.Expr.renameVars]

theorem translateRval_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving) (Ω : State) (rv : Rval) :
    translateRval (Ω.applySubst sub) (rv.renameVars sub.var) =
      (translateRval Ω rv).applySubst sub := by
  cases rv <;>
    simp [Rval.renameVars, translateRval,
      translateOperand_applySubst_of_orderPreserving hinj hord,
      translatePlace_applySubst_of_orderPreserving hinj hord,
      HLLC.Expr.applySubst, HLLC.Expr.renameVars]

theorem mkTupleExpr_applySubst (sub : IdSubst) (es : List HLLC.Expr) :
    (mkTupleExpr es).applySubst sub = mkTupleExpr (es.map (HLLC.Expr.applySubst sub)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => rfl
    | cons e₁ es' => simp [mkTupleExpr, HLLC.Expr.applySubst, HLLC.Expr.renameVars] at ih ⊢; exact ih

theorem mkTupleVal_applySubst (sub : IdSubst) (vs : List HLLC.Val) :
    (mkTupleVal vs).applySubst sub = mkTupleVal (vs.map (HLLC.Val.applySubst sub)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil => rfl
    | cons v₁ vs' => simp [mkTupleVal, HLLC.Val.applySubst, HLLC.Val.renameVars] at ih ⊢; exact ih

theorem letTuple_applySubst (sub : IdSubst) (xs : List Var) (e_tup body : HLLC.Expr) (tmpBase : Nat) :
    (letTuple xs e_tup body tmpBase).applySubst sub =
      letTuple (xs.map sub.applyHLLCVar) (e_tup.applySubst sub) (body.applySubst sub) tmpBase := by
  induction xs generalizing e_tup body tmpBase with
  | nil => simp [letTuple, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
  | cons x rest ih =>
    cases rest with
    | nil => simp [letTuple, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
    | cons y ys =>
      simp only [letTuple, List.map_cons]
      change HLLC.Expr.letIn (sub.applyHLLCVar (tmpVar tmpBase)) (e_tup.applySubst sub)
        (HLLC.Expr.letIn (sub.applyHLLCVar x) (.fst (.var (sub.applyHLLCVar (tmpVar tmpBase))))
          ((letTuple (y :: ys) (.snd (.var (tmpVar tmpBase))) body (tmpBase + 1)).applySubst sub)) = _
      rw [ih]
      simp [HLLC.Expr.applySubst, HLLC.Expr.renameVars]

theorem lookupLoanExpr_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (table : List ((Loan × HLLC.Ty) × HLLC.Expr)) (p : Loan × HLLC.Ty) :
    (lookupLoanExpr table p).applySubst sub =
      lookupLoanExpr (table.map (fun (q, e) => ((sub.loan q.1, q.2), e.applySubst sub)))
        (sub.loan p.1, p.2) := by
  unfold lookupLoanExpr
  rw [List.findSome?_map]
  have hcongr : ((fun x : (Loan × HLLC.Ty) × HLLC.Expr => if x.1 == (sub.loan p.1, p.2) then some x.2 else none) ∘
      fun x : (Loan × HLLC.Ty) × HLLC.Expr => ((sub.loan x.1.1, x.1.2), x.2.applySubst sub)) =
      (fun x : (Loan × HLLC.Ty) × HLLC.Expr =>
        (if x.1 == p then some x.2 else none).map (HLLC.Expr.applySubst sub)) := by
    funext ⟨⟨ℓ', τ'⟩, e⟩
    simp only [Function.comp_apply]
    have hbeq : (((sub.loan ℓ', τ') == (sub.loan p.1, p.2)) = ((ℓ', τ') == p)) := by
      rcases p with ⟨ℓ, τ⟩
      show ((sub.loan ℓ' == sub.loan ℓ) && (τ' == τ)) = ((ℓ' == ℓ) && (τ' == τ))
      exact congrArg (· && (τ' == τ)) (beq_apply_of_injective hloan ℓ' ℓ)
    rw [hbeq]
    cases (ℓ', τ') == p <;> rfl
  rw [hcongr, List.findSome?_map_option_map]
  cases table.findSome? (fun (q, e) => if q == p then some e else none) with
  | some _ => rfl
  | none =>
    simp only [Option.map_none, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
    exact congrArg HLLC.Expr.val (defaultValOfHLLCTy_applySubst sub p.2)

@[simp]
theorem Val.activeLoansMut_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).activeLoansMut = v.activeLoansMut.map sub.loan := by
  induction v <;> simp [Val.applySubst, Val.activeLoansMut, List.map_append, *]

@[simp]
theorem Val.activeLoansMutTyped_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).activeLoansMutTyped =
      v.activeLoansMutTyped.map (fun (ℓ, τ) => (sub.loan ℓ, τ)) := by
  induction v <;> simp [Val.applySubst, Val.activeLoansMutTyped, List.map_append, *]

@[simp]
theorem Val.activeBorrowsMut_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).activeBorrowsMut =
      v.activeBorrowsMut.map (fun (ℓ, w) => (sub.loan ℓ, w.applySubst sub)) := by
  induction v <;> simp [Val.applySubst, Val.activeBorrowsMut, List.map_append, *]

@[simp]
theorem Val.activeBorrowsMutTyped_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).activeBorrowsMutTyped =
      v.activeBorrowsMutTyped.map (fun (ℓ, τ) => (sub.loan ℓ, τ)) := by
  induction v <;> simp [Val.applySubst, Val.activeBorrowsMutTyped, List.map_append, *]

@[simp]
theorem RegionAbs.loansMut_applySubst (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).loansMut = A.loansMut.map sub.loan := by
  simp only [RegionAbs.loansMut, RegionAbs.applySubst, List.flatMap_map, List.map_flatMap]
  congr 1; funext v; exact Val.activeLoansMut_applySubst sub v

@[simp]
theorem RegionAbs.loansMutTyped_applySubst (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).loansMutTyped =
      A.loansMutTyped.map (fun (ℓ, τ) => (sub.loan ℓ, τ)) := by
  simp only [RegionAbs.loansMutTyped, RegionAbs.applySubst, List.flatMap_map, List.map_flatMap]
  congr 1; funext v; exact Val.activeLoansMutTyped_applySubst sub v

@[simp]
theorem RegionAbs.borrowsMut_applySubst (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).borrowsMut =
      A.borrowsMut.map (fun (ℓ, w) => (sub.loan ℓ, w.applySubst sub)) := by
  simp only [RegionAbs.borrowsMut, RegionAbs.applySubst, List.flatMap_map, List.map_flatMap]
  congr 1; funext v; exact Val.activeBorrowsMut_applySubst sub v

@[simp]
theorem RegionAbs.borrowsMutTyped_applySubst (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).borrowsMutTyped =
      A.borrowsMutTyped.map (fun (ℓ, τ) => (sub.loan ℓ, τ)) := by
  simp only [RegionAbs.borrowsMutTyped, RegionAbs.applySubst, List.flatMap_map, List.map_flatMap]
  congr 1; funext v; exact Val.activeBorrowsMutTyped_applySubst sub v

@[simp]
theorem RegionAbs.loanMutTys_applySubst (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).loanMutTys = A.loanMutTys := by
  simp [RegionAbs.loanMutTys]

@[simp]
theorem RegionAbs.borrowMutTys_applySubst (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).borrowMutTys = A.borrowMutTys := by
  simp [RegionAbs.borrowMutTys]

@[simp]
theorem RegionAbs.numLoansMut_applySubst (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).numLoansMut = A.numLoansMut := by
  simp [RegionAbs.numLoansMut]

@[simp]
theorem RegionAbs.numBorrowsMut_applySubst (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).numBorrowsMut = A.numBorrowsMut := by
  simp [RegionAbs.numBorrowsMut]

theorem accTupleExpr_applySubst (sub : IdSubst) (accVars : List Var) :
    (accTupleExpr accVars).applySubst sub = accTupleExpr (accVars.map sub.applyHLLCVar) := by
  simp only [accTupleExpr, mkTupleExpr_applySubst, List.map_map]
  congr 2

theorem sumInj_applySubst (sub : IdSubst) (j m : Nat) (e : HLLC.Expr) :
    (sumInj j m e).applySubst sub = sumInj j m (e.applySubst sub) := by
  induction j generalizing m with
  | zero =>
    unfold sumInj
    by_cases hm : m ≤ 1 <;> simp [hm, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
  | succ j ih =>
    unfold sumInj
    by_cases hm : m ≤ 1
    · simp [hm]
    · simp only [hm, ↓reduceIte, HLLC.Expr.applySubst, HLLC.Expr.renameVars]
      exact congrArg HLLC.Expr.inr (ih (m - 1))

theorem matchExit_applySubst (sub : IdSubst) (e_exit : HLLC.Expr) (K : List HLLC.Expr) (depth : Nat) :
    (matchExit e_exit K depth).applySubst sub =
      matchExit (e_exit.applySubst sub) (K.map (HLLC.Expr.applySubst sub)) depth := by
  induction K generalizing e_exit depth with
  | nil => rfl
  | cons k ks ih =>
    cases ks with
    | nil => rfl
    | cons k₁ ks' =>
      simp only [matchExit, List.map_cons]
      change HLLC.Expr.matchSum (e_exit.applySubst sub) (sub.applyHLLCVar (tmpVar (100 + 2 * depth)))
        (k.applySubst sub) (sub.applyHLLCVar (tmpVar (100 + 2 * depth + 1)))
        ((matchExit (.var (tmpVar (100 + 2 * depth + 1))) (k₁ :: ks') (depth + 1)).applySubst sub) = _
      rw [ih]
      simp [HLLC.Expr.applySubst, HLLC.Expr.renameVars]

@[simp]
theorem exitScrutVar_applyHLLCVar (sub : IdSubst) (d : Nat) :
    sub.applyHLLCVar (exitScrutVar d) = exitScrutVar d := by
  cases d <;> simp [exitScrutVar]

private theorem expr_var_applySubst (sub : IdSubst) (x : Var) :
    (HLLC.Expr.var x).applySubst sub = .var (sub.applyHLLCVar x) := rfl

theorem bindExitVars_applySubst (sub : IdSubst) (exitVarsList : List (List Var))
    (K : List HLLC.Expr) (d : Nat) :
    (bindExitVars exitVarsList K d).map (HLLC.Expr.applySubst sub) =
      bindExitVars (exitVarsList.map (List.map sub.applyHLLCVar)) (K.map (HLLC.Expr.applySubst sub)) d := by
  induction K generalizing exitVarsList d with
  | nil => rfl
  | cons k ks ih =>
    cases ks with
    | nil =>
      cases exitVarsList <;>
        simp [bindExitVars, letTuple_applySubst, expr_var_applySubst]
    | cons k₁ ks' =>
      cases exitVarsList <;>
        simp [bindExitVars, letTuple_applySubst, expr_var_applySubst, ih]

theorem buildLoopExpr_applySubst (sub : IdSubst) (accVars : List Var)
    (exitVarsList : List (List Var)) (e_body : HLLC.Expr) (K_exit : List HLLC.Expr) :
    (buildLoopExpr accVars exitVarsList e_body K_exit).applySubst sub =
      buildLoopExpr (accVars.map sub.applyHLLCVar)
        (exitVarsList.map (List.map sub.applyHLLCVar))
        (e_body.applySubst sub) (K_exit.map (HLLC.Expr.applySubst sub)) := by
  unfold buildLoopExpr
  have hlt := letTuple_applySubst sub accVars (.var (tmpVar 0)) e_body 1
  have hm := matchExit_applySubst sub (.var (tmpVar 99)) (bindExitVars exitVarsList K_exit 0) 0
  rw [bindExitVars_applySubst] at hm
  have ha := accTupleExpr_applySubst sub accVars
  simp only [HLLC.Expr.applySubst, HLLC.Expr.renameVars, IdSubst.applyHLLCVar_tmpVar] at hlt hm ha ⊢
  rw [ha, hlt, hm]

theorem buildCallExpr_applySubst_of_orderPreserving {sub : IdSubst}
    (hinj : sub.Injective) (hord : sub.OrderPreserving)
    (Ω : State) (dest : Var) (fnName : FunName) (args : List Operand)
    (backVars : List Var) (k : HLLC.Expr) :
    (buildCallExpr Ω dest fnName args backVars k).applySubst sub =
      buildCallExpr (Ω.applySubst sub) (sub.applyHLLCVar dest) fnName
        (args.map (Operand.renameVars sub.var)) (backVars.map sub.applyHLLCVar) (k.applySubst sub) := by
  unfold buildCallExpr
  rw [letTuple_applySubst]
  simp only [List.map_cons, HLLC.Expr.applySubst, HLLC.Expr.renameVars,
    HLLC.Expr.renameVarsList_eq_map, List.map_map]
  congr 2
  · congr 1
    funext op
    exact (translateOperand_applySubst_of_orderPreserving hinj hord Ω op).symm

end LeanDev.LLBCSharp
