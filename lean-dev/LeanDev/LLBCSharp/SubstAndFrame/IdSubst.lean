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

end LeanDev.LLBCSharp
