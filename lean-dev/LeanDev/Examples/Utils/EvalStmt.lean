import LeanDev.Examples.Utils.JoinCollapse

namespace LeanDev.LLBCSharp

/-! ## Computable Statement & Modular Call (`InstSig`) Helpers -/

/-- Whether a hole is a top-level environment identifier hole `.id id`. -/
def Hole.isIdHole : Hole → Bool
  | .id _ => Bool.true
  | _ => Bool.false

/-- Boolean check for the `hty_p` side condition of assignment / modular calls:
    unless the overwritten value `v_p` is a `⊥` at a top-level variable hole, its type (modulo
    references) must agree with the destination place type `τ`. -/
def checkAssignTyP (Ω' : State) (v_p : Val) (h : Hole) (τ : Ty) : Bool :=
  (v_p.isBot && h.isIdHole) || decide ((stateValTy Ω' v_p).stripRefs = τ.stripRefs)

theorem stripRefs_eq_of_checkAssignTyP {Ω' : State} {v_p : Val} {h : Hole} {τ : Ty}
    (hc : checkAssignTyP Ω' v_p h τ = Bool.true) :
    (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → (stateValTy Ω' v_p).stripRefs = τ.stripRefs := by
  intro hprem
  simp only [checkAssignTyP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨hbot, hid⟩ | heq
  · exfalso
    rcases hprem with hnb | hne
    · rw [hbot] at hnb; cases hnb
    · cases h with
      | id i => exact hne i rfl
      | abs _ _ => simp [Hole.isIdHole] at hid
      | step _ _ => simp [Hole.isIdHole] at hid
  · exact heq

/-- Boolean check for the `hty_bor` side condition of assignment / modular calls:
    when writing inside a borrowed value, the new value must have the same type (up to regions)
    as the overwritten one. -/
def checkAssignTyBor (h : Hole) (v v_p : Val) : Bool :=
  !h.insideBorrowedValue || decide (EqUpToRegions v.ty v_p.ty)

theorem eqUpToRegions_of_checkAssignTyBor {h : Hole} {v v_p : Val}
    (hc : checkAssignTyBor h v v_p = Bool.true) :
    h.insideBorrowedValue = Bool.true → EqUpToRegions v.ty v_p.ty := by
  intro hin
  simp only [checkAssignTyBor, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  rcases hc with hfalse | heq
  · rw [hin] at hfalse; cases hfalse
  · exact heq

/-- Computable single-step output check for `output p`. -/
def stepOutput? (Ω : State) (p : Place) : Option State :=
  match readPlace? Ω .imm p with
  | some v =>
    match copyVal? Ω Ω.nextSym v with
    | some _ => some Ω
    | none => none
  | none => none

/-- Computable argument list evaluation `EvalArgs .llbcSharp`. -/
def evalArgs? (Ω : State) : List Operand → Option (List Val × State)
  | [] => some ([], Ω)
  | op :: ops =>
    match evalOp? Ω Ω.nextSym op with
    | some (v, Ω₁) =>
      match evalArgs? Ω₁ ops with
      | some (vs, Ω₂) => some (v :: vs, Ω₂)
      | none => none
    | none => none

theorem evalArgs_of_evalArgs? {Ω Ω' : State} {ops : List Operand} {vs : List Val}
    (h : evalArgs? Ω ops = some (vs, Ω') := by decide) : EvalArgs .llbcSharp Ω ops vs Ω' := by
  induction ops generalizing Ω vs Ω' with
  | nil =>
    simp only [evalArgs?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact .nil Ω
  | cons op ops ih =>
    simp only [evalArgs?] at h
    split at h <;> try contradiction
    rename_i v Ω₁ hop
    split at h <;> try contradiction
    rename_i vs₁ Ω₂ hops
    injection h with hEq; injection hEq with hvs hΩ; subst hvs hΩ
    exact .cons (evalOp_of_evalOp? hop) (ih hops)

/-- Computable `ProjInput ρ v τ`. -/
def projInput? (ρ : RegionVar) : Val → Ty → Option Val
  | v, .pair τ₀ τ₁ =>
    if !(.pair τ₀ τ₁ : Ty).containsRegion ρ then some (.ignored (.pair τ₀ τ₁))
    else match v with
    | .pair v₀ v₁ =>
      match projInput? ρ v₀ τ₀, projInput? ρ v₁ τ₁ with
      | some v'₀, some v'₁ => some (.pair v'₀ v'₁)
      | _, _ => none
    | _ => none
  | v, .ref ρ' τ' =>
    if !(.ref ρ' τ' : Ty).containsRegion ρ then some (.ignored (.ref ρ' τ'))
    else match v with
    | .borrowShr ℓ τ_b => if ρ' == ρ && !τ'.hasBorrows && τ_b == τ' then some (.borrowShr ℓ τ') else none
    | _ => none
  | v, .refMut ρ' τ' =>
    if !(.refMut ρ' τ' : Ty).containsRegion ρ then some (.ignored (.refMut ρ' τ'))
    else match v with
    | .borrowMut ℓ v₀ => if ρ' == ρ && v₀.hasNoBorrows then some (.borrowMut ℓ (.ignored τ')) else none
    | _ => none
  | _, τ =>
    if !τ.containsRegion ρ then some (.ignored τ) else none

theorem projInput_of_projInput? {ρ : RegionVar} {v v' : Val} {τ : Ty}
    (h : projInput? ρ v τ = some v') : ProjInput ρ v τ v' := by
  induction τ generalizing v v' with
  | bool | int | unit | sum _ _ =>
    simp only [projInput?] at h
    split at h <;> try contradiction
    rename_i hnoReg
    simp only [Bool.not_eq_true'] at hnoReg
    injection h with hEq; subst hEq
    exact .ignore hnoReg
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold projInput? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; subst hEq
      exact .ignore hnoReg
    · cases v <;> try contradiction
      rename_i v₀ v₁
      simp only at h
      split at h <;> try contradiction
      rename_i v'₀ v'₁ h₀ h₁
      injection h with hEq; subst hEq
      exact .pair (ih₀ h₀) (ih₁ h₁)
  | ref ρ' τ' _ =>
    unfold projInput? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; subst hEq
      exact .ignore hnoReg
    · cases v <;> try contradiction
      rename_i ℓ τ_b
      simp only at h
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
      rcases hcond with ⟨⟨rfl, hnoBor⟩, rfl⟩
      injection h with hEq; subst hEq
      exact .shared hnoBor
  | refMut ρ' τ' _ =>
    unfold projInput? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; subst hEq
      exact .ignore hnoReg
    · cases v <;> try contradiction
      rename_i ℓ v₀
      simp only at h
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, hnoBor⟩
      injection h with hEq; subst hEq
      exact .mut hnoBor

/-- Computable `ProjInputs ρ vs τs`. -/
def projInputs? (ρ : RegionVar) : List Val → List Ty → Option (List Val)
  | [], [] => some []
  | v :: vs, τ :: τs =>
    match projInput? ρ v τ, projInputs? ρ vs τs with
    | some v', some vs' => some (v' :: vs')
    | _, _ => none
  | _, _ => none

theorem projInputs_of_projInputs? {ρ : RegionVar} {vs vs' : List Val} {τs : List Ty}
    (h : projInputs? ρ vs τs = some vs') : ProjInputs ρ vs τs vs' := by
  induction vs generalizing τs vs' with
  | nil =>
    cases τs <;> simp [projInputs?] at h
    subst h; exact .nil
  | cons v vs ih =>
    cases τs with
    | nil => simp [projInputs?] at h
    | cons τ τs =>
      simp only [projInputs?] at h
      split at h <;> try contradiction
      rename_i v' vs₁ hv hvs
      injection h with hEq; subst hEq
      exact .cons (projInput_of_projInput? hv) (ih hvs)

/-- Total wrapper around `projInputs?` for use in `InstSig`. -/
def projInputsMap (vs : List Val) (τs : List Ty) (ρ : RegionVar) : List Val :=
  (projInputs? ρ vs τs).getD []

/-- Computable `WellTypedArg Ω regions v τ`. -/
def wellTypedArg? (Ω : State) (regions : List RegionVar) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    wellTypedArg? Ω regions v₀ τ₀ && wellTypedArg? Ω regions v₁ τ₁
  | .borrowMut _ v₀, .refMut ρ τ =>
    decide (ρ ∈ regions) && !τ.hasBorrows && v₀.isPlainVal && decide (v₀.sizeof = τ.sizeof) &&
    decide (v₀.ty = τ)
  | .borrowShr ℓ τ_b, .ref ρ τ =>
    match Ω.findSharedLoanHole? ℓ with
    | some h_loan =>
      match Ω.lookup h_loan with
      | some (.loanShr ℓ' v_shr) =>
        ℓ' == ℓ && τ_b == τ && decide (ρ ∈ regions) && !τ.hasBorrows && v_shr.isPlainVal &&
        decide (v_shr.sizeof = τ.sizeof) && decide (v_shr.ty = τ)
      | _ => Bool.false
    | none => Bool.false
  | v, τ =>
    !τ.hasBorrows && v.isPlainVal && decide (v.sizeof = τ.sizeof) && decide (v.ty = τ)

theorem wellTypedArg_of_wellTypedArg? {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (h : wellTypedArg? Ω regions v τ = Bool.true) : WellTypedArg Ω regions v τ := by
  induction τ generalizing v with
  | bool | int | unit | sum _ _ =>
    cases v <;> simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h <;>
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | pair τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ =>
      simp only [wellTypedArg?, Bool.and_eq_true] at h
      exact .pair (ih₀ h.1) (ih₁ h.2)
    | _ =>
      simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | ref ρ τ₀ _ =>
    cases v with
    | borrowShr ℓ τ_b =>
      simp only [wellTypedArg?] at h
      split at h <;> try contradiction
      rename_i h_loan hfind
      split at h <;> try contradiction
      rename_i ℓ' v_shr hlook
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hmem⟩, hnoBor⟩, hplain⟩, hsz⟩, hty⟩
      exact .shared hmem hnoBor hlook hplain hsz hty
    | _ =>
      simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | refMut ρ τ₀ _ =>
    cases v with
    | borrowMut ℓ v₀ =>
      simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .mut h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
    | _ =>
      simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2

/-- Computable `List.Forall₂ (WellTypedArg Ω regions) vs τs`. -/
def wellTypedArgs? (Ω : State) (regions : List RegionVar) : List Val → List Ty → Bool
  | [], [] => Bool.true
  | v :: vs, τ :: τs => wellTypedArg? Ω regions v τ && wellTypedArgs? Ω regions vs τs
  | _, _ => Bool.false

theorem wellTypedArgs_of_wellTypedArgs? {Ω : State} {regions : List RegionVar} {vs : List Val} {τs : List Ty}
    (h : wellTypedArgs? Ω regions vs τs = Bool.true) :
    List.Forall₂ (WellTypedArg Ω regions) vs τs := by
  induction vs generalizing τs with
  | nil =>
    cases τs <;> simp [wellTypedArgs?] at h
    exact .nil
  | cons v vs ih =>
    cases τs with
    | nil => simp [wellTypedArgs?] at h
    | cons τ τs =>
      simp only [wellTypedArgs?, Bool.and_eq_true] at h
      exact .cons (wellTypedArg_of_wellTypedArg? h.1) (ih h.2)

/-- Whether `v` contains any `borrow^s` or `borrow^r`. -/
def Val.hasAnyBorrowShrRes : Val → Bool
  | .borrowShr _ _ | .borrowRes _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.hasAnyBorrowShrRes
  | .pair v₀ v₁ => v₀.hasAnyBorrowShrRes || v₁.hasAnyBorrowShrRes
  | .lit _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => Bool.false

theorem Val.not_containsBorrowShrRes_of_hasAnyBorrowShrRes_false {v : Val}
    (h : v.hasAnyBorrowShrRes = Bool.false) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | borrowShr _ _ | borrowRes _ _ => simp [Val.hasAnyBorrowShrRes] at h
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasAnyBorrowShrRes, Bool.or_eq_false_iff] at h
    simp [Val.containsBorrowShrRes, ih₀ h.1, ih₁ h.2]

/-- Computable check that every `borrow^s ℓ` or `borrow^r ℓ` in `v` has a corresponding `loan^s ℓ` in `Ω`. -/
def Val.allBorrowShrResHaveLoan (Ω : State) : Val → Bool
  | .borrowShr ℓ _ | .borrowRes ℓ _ =>
    match Ω.findSharedLoanHole? ℓ with
    | some h_loan =>
      match Ω.lookup h_loan with
      | some (.loanShr ℓ' _) => ℓ' == ℓ
      | _ => Bool.false
    | none => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.allBorrowShrResHaveLoan Ω
  | .pair v₀ v₁ => v₀.allBorrowShrResHaveLoan Ω && v₁.allBorrowShrResHaveLoan Ω
  | .lit _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => Bool.true

theorem Val.lookup_loanShr_of_allBorrowShrResHaveLoan {Ω : State} {v : Val}
    (h : v.allBorrowShrResHaveLoan Ω = Bool.true) {ℓ : Loan}
    (hbor : v.containsBorrowShrRes ℓ = Bool.true) :
    ∃ h_loan v_shr, Ω.lookup h_loan = some (.loanShr ℓ v_shr) := by
  induction v with
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hbor
    subst hbor
    simp only [Val.allBorrowShrResHaveLoan] at h
    split at h <;> try contradiction
    rename_i h_loan _
    split at h <;> try contradiction
    rename_i ℓ' v_shr hlook
    simp only [beq_iff_eq] at h
    subst h
    exact ⟨h_loan, v_shr, hlook⟩
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes] at hbor
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih h hbor
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.allBorrowShrResHaveLoan, Bool.and_eq_true] at h
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hbor
    rcases hbor with hb₀ | hb₁
    · exact ih₀ h.1 hb₀
    · exact ih₁ h.2 hb₁

/-- Number of fresh symbolic values consumed by `projOutputVal?` on type `τ`. -/
def Ty.projSymCount : Ty → Nat
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then τ₀.projSymCount + τ₁.projSymCount else 1
  | _ => 1

/-- Number of fresh loans consumed by `projOutputVal?` and `initExternAbs` on type `τ`. -/
def Ty.projLoanCount : Ty → Nat
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then τ₀.projLoanCount + τ₁.projLoanCount else 0
  | .ref _ _ | .refMut _ _ => 1
  | _ => 0

/-- Region abstraction loan map produced by `projOutputVal?`. -/
def projOutputAbs (σ₀ : SymId) (ℓ₀ : Loan) : Ty → RegionVar → List Val
  | .pair τ₀ τ₁, ρ' =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      projOutputAbs σ₀ ℓ₀ τ₀ ρ' ++
      projOutputAbs (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ'
    else []
  | .ref ρ τ₀, ρ' => if ρ' == ρ then [.loanShr ℓ₀ (.sym σ₀ τ₀)] else []
  | .refMut ρ τ₀, ρ' => if ρ' == ρ then [.loanMut ℓ₀ τ₀] else []
  | _, _ => []

/-- Computable `ProjOutput` value generator for arbitrary `Ty`. -/
def projOutputVal? (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : Ty → Option Val
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      match projOutputVal? Ω σ₀ ℓ₀ τ₀,
            projOutputVal? Ω (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ with
      | some v₀, some v₁ => some (.pair v₀ v₁)
      | _, _ => none
    else if !Ω.hasSym σ₀ then
      some (.sym σ₀ (.pair τ₀ τ₁))
    else none
  | .ref _ τ₀ =>
    if !τ₀.hasBorrows && !Ω.hasSym σ₀ && !Ω.hasLoan ℓ₀ then
      some (.borrowShr ℓ₀ τ₀)
    else none
  | .refMut _ τ₀ =>
    if !τ₀.hasBorrows && !Ω.hasSym σ₀ && !Ω.hasLoan ℓ₀ then
      some (.borrowMut ℓ₀ (.sym σ₀ τ₀))
    else none
  | τ =>
    if !τ.hasBorrows && !Ω.hasSym σ₀ then
      some (.sym σ₀ τ)
    else none

private theorem not_bool_of_imp_bounds {b : Bool} {P : Prop} {x lo hi : Nat}
    (h_imp : b = Bool.true ∨ P → lo ≤ x ∧ x < hi) (h_lt : x < lo) :
    b = Bool.false ∧ ¬ P := by
  refine ⟨Bool.eq_false_iff.mpr fun hb => ?_, fun hp => ?_⟩
  · exact False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inl hb)).1))
  · exact False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inr hp)).1))

private theorem bounds_left {x a n₀ n₁ : Nat} (h : a ≤ x ∧ x < a + n₀) :
    a ≤ x ∧ x < a + (n₀ + n₁) :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_assoc a n₀ n₁ ▸ Nat.le_add_right (a + n₀) n₁)⟩

private theorem bounds_right {x a n₀ n₁ : Nat} (h : a + n₀ ≤ x ∧ x < a + n₀ + n₁) :
    a ≤ x ∧ x < a + (n₀ + n₁) :=
  ⟨Nat.le_trans (Nat.le_add_right a n₀) h.1, Nat.add_assoc a n₀ n₁ ▸ h.2⟩

theorem projOutputVal?_spec {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty} {v_out : Val}
    (h : projOutputVal? Ω σ₀ ℓ₀ τ = some v_out) :
    ProjOutput Ω τ v_out (projOutputAbs σ₀ ℓ₀ τ) ∧
    (∀ σ, (v_out.containsSym σ = Bool.true ∨ AbsMap.containsSym (projOutputAbs σ₀ ℓ₀ τ) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + τ.projSymCount) ∧
    (∀ ℓ, (v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan (projOutputAbs σ₀ ℓ₀ τ) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + τ.projLoanCount) := by
  induction τ generalizing σ₀ ℓ₀ v_out with
  | bool | int | unit | sum _ _ =>
    simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
    split at h <;> try contradiction
    rename_i hcond
    injection h with hEq; subst hEq
    refine ⟨.symbolic hcond.1 (State.freshSym_of_hasSym_false hcond.2), ?_, ?_⟩
    · rintro σ (h₁ | ⟨ρ, w, hw, _⟩)
      · simp only [Val.containsSym, beq_iff_eq] at h₁
        subst h₁; simp [Ty.projSymCount]
      · simp [projOutputAbs] at hw
    · rintro ℓ (h₁ | ⟨ρ, w, hw, _⟩)
      · simp [Val.containsLoan] at h₁
      · simp [projOutputAbs] at hw
  | ref ρ τ₀ _ =>
    simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
    split at h <;> try contradiction
    rename_i hcond
    injection h with hEq; subst hEq
    refine ⟨.shared hcond.1.1 (State.freshSym_of_hasSym_false hcond.1.2)
      (State.freshLoan_of_hasLoan_false hcond.2), ?_, ?_⟩
    · rintro σ (h₁ | ⟨ρ', w, hw, h₂⟩)
      · simp [Val.containsSym] at h₁
      · simp only [projOutputAbs] at hw
        by_cases hρ : ρ' == ρ
        · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
          subst hw
          simp only [Val.containsSym, beq_iff_eq] at h₂
          subst h₂; simp [Ty.projSymCount]
        · simp [hρ] at hw
    · rintro ℓ (h₁ | ⟨ρ', w, hw, h₂⟩)
      · simp only [Val.containsLoan, beq_iff_eq] at h₁
        subst h₁; simp [Ty.projLoanCount]
      · simp only [projOutputAbs] at hw
        by_cases hρ : ρ' == ρ
        · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
          subst hw
          simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at h₂
          subst h₂; simp [Ty.projLoanCount]
        · simp [hρ] at hw
  | refMut ρ τ₀ _ =>
    simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
    split at h <;> try contradiction
    rename_i hcond
    injection h with hEq; subst hEq
    refine ⟨.mut hcond.1.1 (State.freshSym_of_hasSym_false hcond.1.2)
      (State.freshLoan_of_hasLoan_false hcond.2), ?_, ?_⟩
    · rintro σ (h₁ | ⟨ρ', w, hw, h₂⟩)
      · simp only [Val.containsSym, beq_iff_eq] at h₁
        subst h₁; simp [Ty.projSymCount]
      · simp only [projOutputAbs] at hw
        by_cases hρ : ρ' == ρ
        · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
          subst hw; simp [Val.containsSym] at h₂
        · simp [hρ] at hw
    · rintro ℓ (h₁ | ⟨ρ', w, hw, h₂⟩)
      · simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at h₁
        subst h₁; simp [Ty.projLoanCount]
      · simp only [projOutputAbs] at hw
        by_cases hρ : ρ' == ρ
        · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
          subst hw
          simp only [Val.containsLoan, beq_iff_eq] at h₂
          subst h₂; simp [Ty.projLoanCount]
        · simp [hρ] at hw
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold projOutputVal? at h
    split at h
    · rename_i hbor
      split at h <;> try contradiction
      rename_i v₀ v₁ h₀ h₁
      injection h with hEq; subst hEq
      obtain ⟨hp₀, hsym₀, hloan₀⟩ := ih₀ h₀
      obtain ⟨hp₁, hsym₁, hloan₁⟩ := ih₁ h₁
      have h_abs : projOutputAbs σ₀ ℓ₀ (.pair τ₀ τ₁) =
          fun ρ => projOutputAbs σ₀ ℓ₀ τ₀ ρ ++
            projOutputAbs (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ := by
        funext ρ; simp [projOutputAbs, hbor]
      rw [h_abs]
      refine ⟨.pair hp₀ hp₁ ⟨?_, ?_⟩, ?_, ?_⟩
      · intro σ hσ
        exact not_bool_of_imp_bounds (hsym₁ σ) (hsym₀ σ hσ).2
      · intro ℓ hℓ
        exact not_bool_of_imp_bounds (hloan₁ ℓ) (hloan₀ ℓ hℓ).2
      · intro σ hσ
        simp only [Ty.projSymCount, hbor, ↓reduceIte]
        rcases hσ with h_v | ⟨ρ, w, hw, hw_s⟩
        · simp only [Val.containsSym, Bool.or_eq_true] at h_v
          rcases h_v with hv₀ | hv₁
          · exact bounds_left (hsym₀ σ (Or.inl hv₀))
          · exact bounds_right (hsym₁ σ (Or.inl hv₁))
        · rcases List.mem_append.mp hw with hw₀ | hw₁
          · exact bounds_left (hsym₀ σ (Or.inr ⟨ρ, w, hw₀, hw_s⟩))
          · exact bounds_right (hsym₁ σ (Or.inr ⟨ρ, w, hw₁, hw_s⟩))
      · intro ℓ hℓ
        simp only [Ty.projLoanCount, hbor, ↓reduceIte]
        rcases hℓ with h_v | ⟨ρ, w, hw, hw_l⟩
        · simp only [Val.containsLoan, Bool.or_eq_true] at h_v
          rcases h_v with hv₀ | hv₁
          · exact bounds_left (hloan₀ ℓ (Or.inl hv₀))
          · exact bounds_right (hloan₁ ℓ (Or.inl hv₁))
        · rcases List.mem_append.mp hw with hw₀ | hw₁
          · exact bounds_left (hloan₀ ℓ (Or.inr ⟨ρ, w, hw₀, hw_l⟩))
          · exact bounds_right (hloan₁ ℓ (Or.inr ⟨ρ, w, hw₁, hw_l⟩))
    · rename_i hnoBor
      have hnoBor' : (Ty.pair τ₀ τ₁).hasBorrows = Bool.false :=
        Bool.eq_false_iff.mpr hnoBor
      split at h <;> try contradiction
      rename_i hsym
      simp only [Bool.not_eq_true'] at hsym
      injection h with hEq; subst hEq
      have h_abs : projOutputAbs σ₀ ℓ₀ (.pair τ₀ τ₁) = fun _ => [] := by
        funext ρ; simp [projOutputAbs, hnoBor']
      rw [h_abs]
      refine ⟨.symbolic hnoBor' (State.freshSym_of_hasSym_false hsym), ?_, ?_⟩
      · rintro σ (h₁ | ⟨ρ, w, hw, _⟩)
        · simp only [Val.containsSym, beq_iff_eq] at h₁
          subst h₁; simp [Ty.projSymCount, hnoBor']
        · simp at hw
      · rintro ℓ (h₁ | ⟨ρ, w, hw, _⟩)
        · simp [Val.containsLoan] at h₁
        · simp at hw

theorem projOutput_of_projOutputVal? {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty} {v_out : Val}
    (h : projOutputVal? Ω σ₀ ℓ₀ τ = some v_out) :
    ProjOutput Ω τ v_out (projOutputAbs σ₀ ℓ₀ τ) :=
  (projOutputVal?_spec h).1

/-- Total number of symbolic values consumed by `projOutputListVal?` across `τs`. -/
def projSymCountList : List Ty → Nat
  | [] => 0
  | τ :: τs => τ.projSymCount + projSymCountList τs

/-- Total number of loans consumed by `projOutputListVal?` and `initExternListAbs` across `τs`. -/
def projLoanCountList : List Ty → Nat
  | [] => 0
  | τ :: τs => τ.projLoanCount + projLoanCountList τs

/-- Region abstraction loan map produced by `projOutputListVal?`. -/
def projOutputListAbs (σ₀ : SymId) (ℓ₀ : Loan) : List Ty → RegionVar → List Val
  | [], _ => []
  | τ :: τs, ρ =>
    projOutputAbs σ₀ ℓ₀ τ ρ ++
    projOutputListAbs (σ₀ + τ.projSymCount) (ℓ₀ + τ.projLoanCount) τs ρ

/-- Computable `ProjOutputList` value generator across a list of parameter types. -/
def projOutputListVal? (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : List Ty → Option (List Val)
  | [] => some []
  | τ :: τs =>
    match projOutputVal? Ω σ₀ ℓ₀ τ,
          projOutputListVal? Ω (σ₀ + τ.projSymCount) (ℓ₀ + τ.projLoanCount) τs with
    | some v, some vs => some (v :: vs)
    | _, _ => none

theorem projOutputListVal?_spec {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τs : List Ty} {vs : List Val}
    (h : projOutputListVal? Ω σ₀ ℓ₀ τs = some vs) :
    ProjOutputList Ω τs vs (projOutputListAbs σ₀ ℓ₀ τs) ∧
    (∀ σ, ((vs.any (fun v => v.containsSym σ)) = Bool.true ∨ AbsMap.containsSym (projOutputListAbs σ₀ ℓ₀ τs) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + projSymCountList τs) ∧
    (∀ ℓ, ((vs.any (fun v => v.containsLoan ℓ)) = Bool.true ∨ AbsMap.containsLoan (projOutputListAbs σ₀ ℓ₀ τs) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + projLoanCountList τs) := by
  induction τs generalizing σ₀ ℓ₀ vs with
  | nil =>
    simp only [projOutputListVal?, Option.some.injEq] at h
    subst h
    refine ⟨.nil, ?_, ?_⟩
    · rintro σ (h₁ | ⟨ρ, w, hw, _⟩)
      · simp at h₁
      · simp [projOutputListAbs] at hw
    · rintro ℓ (h₁ | ⟨ρ, w, hw, _⟩)
      · simp at h₁
      · simp [projOutputListAbs] at hw
  | cons τ τs ih =>
    simp only [projOutputListVal?] at h
    split at h <;> try contradiction
    rename_i v vs_tl hv hvs
    injection h with hEq; subst hEq
    obtain ⟨hp_hd, hsym_hd, hloan_hd⟩ := projOutputVal?_spec hv
    obtain ⟨hp_tl, hsym_tl, hloan_tl⟩ := ih hvs
    refine ⟨.cons hp_hd hp_tl ⟨?_, ?_⟩, ?_, ?_⟩
    · intro σ hσ
      exact not_bool_of_imp_bounds (hsym_tl σ) (hsym_hd σ hσ).2
    · intro ℓ hℓ
      exact not_bool_of_imp_bounds (hloan_tl ℓ) (hloan_hd ℓ hℓ).2
    · intro σ hσ
      simp only [projSymCountList]
      rcases hσ with h_v | ⟨ρ, w, hw, hw_s⟩
      · simp only [List.any_cons, Bool.or_eq_true] at h_v
        rcases h_v with hv₀ | hv₁
        · exact bounds_left (hsym_hd σ (Or.inl hv₀))
        · exact bounds_right (hsym_tl σ (Or.inl hv₁))
      · rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact bounds_left (hsym_hd σ (Or.inr ⟨ρ, w, hw₀, hw_s⟩))
        · exact bounds_right (hsym_tl σ (Or.inr ⟨ρ, w, hw₁, hw_s⟩))
    · intro ℓ hℓ
      simp only [projLoanCountList]
      rcases hℓ with h_v | ⟨ρ, w, hw, hw_l⟩
      · simp only [List.any_cons, Bool.or_eq_true] at h_v
        rcases h_v with hv₀ | hv₁
        · exact bounds_left (hloan_hd ℓ (Or.inl hv₀))
        · exact bounds_right (hloan_tl ℓ (Or.inl hv₁))
      · rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact bounds_left (hloan_hd ℓ (Or.inr ⟨ρ, w, hw₀, hw_l⟩))
        · exact bounds_right (hloan_tl ℓ (Or.inr ⟨ρ, w, hw₁, hw_l⟩))

theorem projOutputList_of_projOutputListVal? {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τs : List Ty} {vs : List Val}
    (h : projOutputListVal? Ω σ₀ ℓ₀ τs = some vs) :
    ProjOutputList Ω τs vs (projOutputListAbs σ₀ ℓ₀ τs) :=
  (projOutputListVal?_spec h).1

/-- Region abstraction external-borrow map for `InitExtern` starting at loan ID `ℓ₀`. -/
def initExternAbs (ℓ₀ : Loan) : Ty → RegionVar → List Val
  | .pair τ₀ τ₁, ρ' =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      initExternAbs ℓ₀ τ₀ ρ' ++ initExternAbs (ℓ₀ + τ₀.projLoanCount) τ₁ ρ'
    else []
  | .ref ρ τ₀, ρ' => if ρ' == ρ then [.borrowShr ℓ₀ τ₀] else []
  | .refMut ρ τ₀, ρ' => if ρ' == ρ then [.borrowMut ℓ₀ (.ignored τ₀)] else []
  | _, _ => []

/-- Computable check for `InitExtern Ω τ (initExternAbs ℓ₀ τ)`. -/
def initExternCheck (Ω : State) (ℓ₀ : Loan) : Ty → Bool
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      initExternCheck Ω ℓ₀ τ₀ && initExternCheck Ω (ℓ₀ + τ₀.projLoanCount) τ₁
    else Bool.true
  | .ref _ τ₀ | .refMut _ τ₀ => !τ₀.hasBorrows && !Ω.hasLoan ℓ₀
  | τ => !τ.hasBorrows

theorem initExternCheck_spec {Ω : State} {ℓ₀ : Loan} {τ : Ty}
    (h : initExternCheck Ω ℓ₀ τ = Bool.true) :
    InitExtern Ω τ (initExternAbs ℓ₀ τ) ∧
    (∀ ℓ, AbsMap.containsLoan (initExternAbs ℓ₀ τ) ℓ → ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + τ.projLoanCount) := by
  induction τ generalizing ℓ₀ with
  | bool | int | unit | sum _ _ =>
    simp only [initExternCheck, Bool.not_eq_true'] at h
    refine ⟨.symbolic h, ?_⟩
    rintro ℓ ⟨ρ, w, hw, _⟩; simp [initExternAbs] at hw
  | ref ρ τ₀ _ =>
    simp only [initExternCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨.shared h.1 (State.freshLoan_of_hasLoan_false h.2), ?_⟩
    rintro ℓ ⟨ρ', w, hw, hℓ⟩
    simp only [initExternAbs] at hw
    by_cases hρ : ρ' == ρ
    · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
      subst hw
      simp only [Val.containsLoan, beq_iff_eq] at hℓ
      subst hℓ; simp [Ty.projLoanCount]
    · simp [hρ] at hw
  | refMut ρ τ₀ _ =>
    simp only [initExternCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨.mut h.1 (State.freshLoan_of_hasLoan_false h.2), ?_⟩
    rintro ℓ ⟨ρ', w, hw, hℓ⟩
    simp only [initExternAbs] at hw
    by_cases hρ : ρ' == ρ
    · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
      subst hw
      simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at hℓ
      subst hℓ; simp [Ty.projLoanCount]
    · simp [hρ] at hw
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold initExternCheck at h
    split at h
    · rename_i hbor
      simp only [Bool.and_eq_true] at h
      obtain ⟨he₀, hloan₀⟩ := ih₀ h.1
      obtain ⟨he₁, hloan₁⟩ := ih₁ h.2
      have h_abs : initExternAbs ℓ₀ (.pair τ₀ τ₁) =
          fun ρ => initExternAbs ℓ₀ τ₀ ρ ++ initExternAbs (ℓ₀ + τ₀.projLoanCount) τ₁ ρ := by
        funext ρ; simp [initExternAbs, hbor]
      rw [h_abs]
      refine ⟨.pair he₀ he₁ ?_, ?_⟩
      · intro ℓ hℓ₀ hℓ₁
        exact Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le (hloan₀ ℓ hℓ₀).2 (hloan₁ ℓ hℓ₁).1)
      · rintro ℓ ⟨ρ, w, hw, hw_l⟩
        simp only [Ty.projLoanCount, hbor, ↓reduceIte]
        rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact bounds_left (hloan₀ ℓ ⟨ρ, w, hw₀, hw_l⟩)
        · exact bounds_right (hloan₁ ℓ ⟨ρ, w, hw₁, hw_l⟩)
    · rename_i hnoBor
      have hnoBor' : (Ty.pair τ₀ τ₁).hasBorrows = Bool.false :=
        Bool.eq_false_iff.mpr hnoBor
      have h_abs : initExternAbs ℓ₀ (.pair τ₀ τ₁) = fun _ => [] := by
        funext ρ; simp [initExternAbs, hnoBor']
      rw [h_abs]
      refine ⟨.symbolic hnoBor', ?_⟩
      rintro ℓ ⟨ρ, w, hw, _⟩; simp at hw

theorem initExtern_of_initExternCheck {Ω : State} {ℓ₀ : Loan} {τ : Ty}
    (h : initExternCheck Ω ℓ₀ τ = Bool.true) :
    InitExtern Ω τ (initExternAbs ℓ₀ τ) :=
  (initExternCheck_spec h).1

/-- Region abstraction external-borrow map across parameter types `τs` starting at loan ID `ℓ₀`. -/
def initExternListAbs (ℓ₀ : Loan) : List Ty → RegionVar → List Val
  | [], _ => []
  | τ :: τs, ρ =>
    initExternAbs ℓ₀ τ ρ ++ initExternListAbs (ℓ₀ + τ.projLoanCount) τs ρ

/-- Computable check for `InitExternList Ω τs (initExternListAbs ℓ₀ τs)`. -/
def initExternListCheck (Ω : State) (ℓ₀ : Loan) : List Ty → Bool
  | [] => Bool.true
  | τ :: τs =>
    initExternCheck Ω ℓ₀ τ && initExternListCheck Ω (ℓ₀ + τ.projLoanCount) τs

theorem initExternListCheck_spec {Ω : State} {ℓ₀ : Loan} {τs : List Ty}
    (h : initExternListCheck Ω ℓ₀ τs = Bool.true) :
    InitExternList Ω τs (initExternListAbs ℓ₀ τs) ∧
    (∀ ℓ, AbsMap.containsLoan (initExternListAbs ℓ₀ τs) ℓ → ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + projLoanCountList τs) := by
  induction τs generalizing ℓ₀ with
  | nil =>
    refine ⟨.nil, ?_⟩
    rintro ℓ ⟨ρ, w, hw, _⟩; simp [initExternListAbs] at hw
  | cons τ τs ih =>
    simp only [initExternListCheck, Bool.and_eq_true] at h
    obtain ⟨he_hd, hloan_hd⟩ := initExternCheck_spec h.1
    obtain ⟨he_tl, hloan_tl⟩ := ih h.2
    refine ⟨.cons he_hd he_tl ?_, ?_⟩
    · intro ℓ hℓ₀ hℓ₁
      exact Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le (hloan_hd ℓ hℓ₀).2 (hloan_tl ℓ hℓ₁).1)
    · rintro ℓ ⟨ρ, w, hw, hw_l⟩
      simp only [projLoanCountList]
      rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact bounds_left (hloan_hd ℓ ⟨ρ, w, hw₀, hw_l⟩)
      · exact bounds_right (hloan_tl ℓ ⟨ρ, w, hw₁, hw_l⟩)

theorem initExternList_of_initExternListCheck {Ω : State} {ℓ₀ : Loan} {τs : List Ty}
    (h : initExternListCheck Ω ℓ₀ τs = Bool.true) :
    InitExternList Ω τs (initExternListAbs ℓ₀ τs) :=
  (initExternListCheck_spec h).1

/-- Enumerate all loan IDs (`loan^m`, `loan^s`, `borrow^m`, `borrow^s`, `borrow^r`) in `v`. -/
def Val.allLoans : Val → List Loan
  | .loanMut ℓ _ | .borrowShr ℓ _ | .borrowRes ℓ _ => [ℓ]
  | .borrowMut ℓ v | .loanShr ℓ v => ℓ :: v.allLoans
  | .left v _ | .right v _ => v.allLoans
  | .pair v₀ v₁ => v₀.allLoans ++ v₁.allLoans
  | .lit _ | .bot _ | .sym _ _ | .ignored _ => []

theorem Val.mem_allLoans_iff {v : Val} {ℓ : Loan} :
    ℓ ∈ v.allLoans ↔ v.containsLoan ℓ = Bool.true := by
  induction v with
  | loanMut ℓ' _ | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [Val.allLoans, Val.containsLoan, List.mem_singleton, beq_iff_eq]
  | borrowMut ℓ' v ih | loanShr ℓ' v ih =>
    simp only [Val.allLoans, Val.containsLoan, List.mem_cons, Bool.or_eq_true, beq_iff_eq, ih]
  | left v _ ih | right v _ ih =>
    exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.allLoans, Val.containsLoan, List.mem_append, Bool.or_eq_true, ih₀, ih₁]
  | lit _ | bot _ | sym _ _ | ignored _ =>
    simp [Val.allLoans, Val.containsLoan]

/-- Computable check that no loan ID in `v₁` appears in `v₂`. -/
def Val.disjointLoans (v₁ v₂ : Val) : Bool :=
  v₁.allLoans.all (fun ℓ => !v₂.containsLoan ℓ)

theorem Val.containsLoan_false_of_disjointLoans {v₁ v₂ : Val}
    (h : v₁.disjointLoans v₂ = Bool.true) {ℓ : Loan}
    (h₁ : v₁.containsLoan ℓ = Bool.true) :
    v₂.containsLoan ℓ = Bool.false := by
  simp only [Val.disjointLoans, List.all_eq_true, Bool.not_eq_true'] at h
  exact h ℓ (Val.mem_allLoans_iff.mpr h₁)

/-! ## Automatic Reorganization Heuristics -/

/-- Find the first loan (`loan^m` or `loan^s`) occurring in a value `v`. -/
def Val.firstLoan? : Val → Option Loan
  | .loanMut ℓ _ | .loanShr ℓ _ => some ℓ
  | .left v _ | .right v _ | .borrowMut _ v => v.firstLoan?
  | .pair v₀ v₁ => v₀.firstLoan?.orElse (fun _ => v₁.firstLoan?)
  | .lit _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => none

/-- Find the first loan (`loan^m` or `loan^s`) occurring in `v` that is not in `skip`. -/
def Val.firstLoanExcept? (skip : List Loan) : Val → Option Loan
  | .loanMut ℓ _ => if skip.contains ℓ then none else some ℓ
  | .loanShr ℓ v => if skip.contains ℓ then v.firstLoanExcept? skip else some ℓ
  | .left v _ | .right v _ | .borrowMut _ v => v.firstLoanExcept? skip
  | .pair v₀ v₁ => (v₀.firstLoanExcept? skip).orElse (fun _ => v₁.firstLoanExcept? skip)
  | .lit _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => none

/-- If `h` is nested inside a mutable borrow (`h.insideBorrowedValue == true`),
    return the loan ID of the outermost enclosing `borrow^m` along `h`. -/
def enclosingMutBorrowLoan? (Ω : State) : Hole → Option Loan
  | .id _ | .abs _ _ => none
  | .step h' s =>
    match enclosingMutBorrowLoan? Ω h' with
    | some ℓ => some ℓ
    | none =>
      if s == .borrowMut then
        match Ω.lookup h' with
        | some (.borrowMut ℓ _) => some ℓ
        | _ => none
      else none

/-- Find any non-abstraction `borrow^m ℓ` hole in `Ω` (even if nested inside another `borrow^m`). -/
def State.findAnyMutBorrowHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.borrowMut ℓ' _) => ℓ' == ℓ && !h.insideAbs
    | _ => Bool.false

/-- Find any non-abstraction `borrow^s ℓ` or `borrow^r ℓ` hole in `Ω` (even if nested inside a `borrow^m`). -/
def State.findAnyShrBorrowHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.borrowShr ℓ' _) | some (.borrowRes ℓ' _) => ℓ' == ℓ && !h.insideAbs
    | _ => Bool.false

/-- Find any non-abstraction `borrow^s ℓ` (strictly shared) hole in `Ω`. -/
def State.findStrictShrBorrowHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.borrowShr ℓ' _) => ℓ' == ℓ && !h.insideAbs
    | _ => Bool.false

/-- Heuristic to find the next `ReorgStep` needed to end loan `ℓ` in `Ω`. -/
def stepToEndLoan? (fixedAbs : List AbsId) (Ω : State) : Nat → Loan → Option ReorgStep
  | 0, _ => none
  | fuel + 1, ℓ =>
    match Ω.findMutLoanHole? ℓ with
    | some _ =>
      match Ω.findAnyMutBorrowHole? ℓ with
      | some h_bor =>
        match enclosingMutBorrowLoan? Ω h_bor with
        | some ℓ_outer => stepToEndLoan? fixedAbs Ω fuel ℓ_outer
        | none =>
          match Ω.lookup h_bor with
          | some (.borrowMut _ v) =>
            if v.canEndMutBor then some (.endMut ℓ)
            else
              match v.firstLoan? with
              | some ℓ' => stepToEndLoan? fixedAbs Ω fuel ℓ'
              | none => none
          | _ => none
      | none =>
        match Ω.abs.find? (fun A => !fixedAbs.contains A.absId && A.vals.any (fun w => match w with | .borrowMut ℓ' _ => ℓ' == ℓ | _ => Bool.false)) with
        | some A =>
          match A.vals.findSome? Val.firstLoan? with
          | some ℓ' => stepToEndLoan? fixedAbs Ω fuel ℓ'
          | none => some (.endAbs A.absId)
        | none => none
    | none =>
      match Ω.findSharedLoanHole? ℓ with
      | some _ =>
        match Ω.findAnyShrBorrowHole? ℓ with
        | some h_bor =>
          match enclosingMutBorrowLoan? Ω h_bor with
          | some ℓ_outer => stepToEndLoan? fixedAbs Ω fuel ℓ_outer
          | none => some (.endShrBor ℓ)
        | none =>
          match Ω.abs.find? (fun A => !fixedAbs.contains A.absId && A.containsBorrowShrRes ℓ) with
          | some A =>
            match A.vals.findSome? Val.firstLoan? with
            | some ℓ' => stepToEndLoan? fixedAbs Ω fuel ℓ'
            | none => some (.endAbs A.absId)
          | none =>
            if !Ω.hasBorrowShrRes ℓ then some (.endShrLoan ℓ) else none
      | none => none

/-- Heuristic to find the next `ReorgStep` needed to activate reserved borrow `borrow^r ℓ` in `Ω`. -/
def stepToActivateReserved? (fixedAbs : List AbsId) (Ω : State) (fuel : Nat) (ℓ : Loan) : Option ReorgStep :=
  match Ω.findResBorrowHole? ℓ with
  | some h_res =>
    match enclosingMutBorrowLoan? Ω h_res with
    | some ℓ_outer => stepToEndLoan? fixedAbs Ω fuel ℓ_outer
    | none =>
      match Ω.findSharedLoanHole? ℓ with
      | some h_loan =>
        match Ω.lookup h_loan with
        | some (.loanShr _ v) =>
          match v.firstLoan? with
          | some ℓ_inner => stepToEndLoan? fixedAbs Ω fuel ℓ_inner
          | none =>
            match Ω.findStrictShrBorrowHole? ℓ with
            | some h_shr =>
              match enclosingMutBorrowLoan? Ω h_shr with
              | some ℓ_outer => stepToEndLoan? fixedAbs Ω fuel ℓ_outer
              | none => some (.endShrBor ℓ)
            | none =>
              match Ω.abs.find? (fun A => !fixedAbs.contains A.absId && A.containsBorrowShrRes ℓ) with
              | some A =>
                match A.vals.findSome? Val.firstLoan? with
                | some ℓ' => stepToEndLoan? fixedAbs Ω fuel ℓ'
                | none => some (.endAbs A.absId)
              | none => some (.activateReserved ℓ)
        | _ => none
      | none => none
  | none => none

/-- Find a reserved borrow `borrow^r ℓ` along place `p` (e.g. when dereferencing `p` or passing `p` as `&mut`). -/
def findResBorrowForPlace? (Ω : State) (k : Cap) : Place → Option Loan
  | .var x _ =>
    match Ω (.var x) with
    | some (.borrowRes ℓ _) => some ℓ
    | _ => none
  | .proj q _ => findResBorrowForPlace? Ω k q
  | .deref q =>
    match findResBorrowForPlace? Ω k q with
    | some ℓ => some ℓ
    | none =>
      match resolvePlace? Ω k q with
      | some h₀ =>
        let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀
        match Ω.lookup h with
        | some (.borrowRes ℓ _) => some ℓ
        | _ => none
      | none => none

def findResBorrowForOp? (Ω : State) : Operand → Option Loan
  | .move p => findResBorrowForPlace? Ω .mov p
  | .copy p => findResBorrowForPlace? Ω .imm p
  | .lit _ => none
  | .left op _ | .right op _ => findResBorrowForOp? Ω op
  | .pair op₀ op₁ => (findResBorrowForOp? Ω op₀).orElse (fun _ => findResBorrowForOp? Ω op₁)

def findResBorrowForRval? (Ω : State) : Rval → Option Loan
  | .op o | .unop _ o => findResBorrowForOp? Ω o
  | .binop _ o₀ o₁ => (findResBorrowForOp? Ω o₀).orElse (fun _ => findResBorrowForOp? Ω o₁)
  | .mutBorrow p | .reservedBorrow p => findResBorrowForPlace? Ω .mut p
  | .sharedBorrow p | .rawPtr p => findResBorrowForPlace? Ω .imm p

/-- Find the first reserved borrow `borrow^r ℓ` inside a value `v`. -/
def Val.firstResBorrow? : Val → Option Loan
  | .borrowRes ℓ _ => some ℓ
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.firstResBorrow?
  | .pair v₀ v₁ => v₀.firstResBorrow?.orElse (fun _ => v₁.firstResBorrow?)
  | _ => none

/-- Trace a place `p` under capability `k` to find either its target hole or a blocking loan `ℓ`. -/
def tracePlaceBlocking? (Ω : State) (k : Cap) : Place → Option (Hole ⊕ Loan)
  | .var x _ =>
    if (Ω (.var x)).isSome then some (.inl (.id (.var x))) else none
  | .proj q f =>
    match tracePlaceBlocking? Ω k q with
    | some (.inr ℓ) => some (.inr ℓ)
    | some (.inl h₀) =>
      match Ω.lookup h₀ with
      | some (.loanMut ℓ _) => some (.inr ℓ)
      | some (.loanShr ℓ _) =>
        if k != .imm then some (.inr ℓ)
        else
          let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀
          match f, Ω.lookup h with
          | .fst, some (.pair _ _) => some (.inl (.step h .fst))
          | .snd, some (.pair _ _) => some (.inl (.step h .snd))
          | .left, some (.left _ _) => some (.inl (.step h .left))
          | .right, some (.right _ _) => some (.inl (.step h .right))
          | _, some (.loanMut ℓ' _) => some (.inr ℓ')
          | _, _ => none
      | some (.pair _ _) =>
        match f with
        | .fst => some (.inl (.step h₀ .fst))
        | .snd => some (.inl (.step h₀ .snd))
        | _ => none
      | some (.left _ _) => if f == .left then some (.inl (.step h₀ .left)) else none
      | some (.right _ _) => if f == .right then some (.inl (.step h₀ .right)) else none
      | _ => none
    | none => none
  | .deref q =>
    match tracePlaceBlocking? Ω k q with
    | some (.inr ℓ) => some (.inr ℓ)
    | some (.inl h₀) =>
      let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀
      match Ω.lookup h with
      | some (.loanMut ℓ _) => some (.inr ℓ)
      | some (.loanShr ℓ _) => some (.inr ℓ)
      | some (.borrowMut _ _) => some (.inl (.step h .borrowMut))
      | some (.borrowShr ℓ _) =>
        match Ω.findSharedLoanHole? ℓ with
        | some h_loan => some (.inl h_loan)
        | none => none
      | _ => none
    | _ => none

/-- Find a loan blocking access `(k, p)` in `Ω`. -/
def findBlockingLoanForPlace? (Ω : State) (k : Cap) (p : Place) : Option Loan :=
  match tracePlaceBlocking? Ω k p with
  | some (.inr ℓ) => some ℓ
  | some (.inl h) =>
    match Ω.lookup h with
    | some v => v.firstLoan?
    | none => none
  | none => none

/-- Find a loan blocking operand evaluation in `Ω`. -/
def findBlockingLoanForOp? (Ω : State) : Operand → Option Loan
  | .move p => findBlockingLoanForPlace? Ω .mov p
  | .copy p => findBlockingLoanForPlace? Ω .imm p
  | .lit _ => none
  | .left op _ | .right op _ => findBlockingLoanForOp? Ω op
  | .pair op₀ op₁ => (findBlockingLoanForOp? Ω op₀).orElse (fun _ => findBlockingLoanForOp? Ω op₁)

/-- Find a loan blocking rvalue evaluation in `Ω`. -/
def findBlockingLoanForRval? (Ω : State) : Rval → Option Loan
  | .op o | .unop _ o => findBlockingLoanForOp? Ω o
  | .binop _ o₀ o₁ => (findBlockingLoanForOp? Ω o₀).orElse (fun _ => findBlockingLoanForOp? Ω o₁)
  | .mutBorrow p | .reservedBorrow p => findBlockingLoanForPlace? Ω .mut p
  | .sharedBorrow p | .rawPtr p => findBlockingLoanForPlace? Ω .imm p

/-- Find a symbolic pair hole blocking field projection along `p` in `Ω`. -/
def findExpandPairHoleForPlace? (Ω : State) (k : Cap) : Place → Option Hole
  | .var _ _ => none
  | .proj q f =>
    match findExpandPairHoleForPlace? Ω k q with
    | some h => some h
    | none =>
      if f == .fst || f == .snd then
        match resolvePlace? Ω k q with
        | some h₀ =>
          let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀
          match Ω.lookup h with
          | some (.sym _ (.pair _ _)) => some h
          | _ => none
        | none => none
      else none
  | .deref q => findExpandPairHoleForPlace? Ω k q

/-- Find a symbolic pair hole blocking operand evaluation in `Ω`. -/
def findExpandPairHoleForOp? (Ω : State) : Operand → Option Hole
  | .move p => findExpandPairHoleForPlace? Ω .mov p
  | .copy p => findExpandPairHoleForPlace? Ω .imm p
  | .lit _ => none
  | .left op _ | .right op _ => findExpandPairHoleForOp? Ω op
  | .pair op₀ op₁ => (findExpandPairHoleForOp? Ω op₀).orElse (fun _ => findExpandPairHoleForOp? Ω op₁)

/-- Find a symbolic pair hole blocking rvalue evaluation in `Ω`. -/
def findExpandPairHoleForRval? (Ω : State) : Rval → Option Hole
  | .op o | .unop _ o => findExpandPairHoleForOp? Ω o
  | .binop _ o₀ o₁ => (findExpandPairHoleForOp? Ω o₀).orElse (fun _ => findExpandPairHoleForOp? Ω o₁)
  | .mutBorrow p | .reservedBorrow p => findExpandPairHoleForPlace? Ω .mut p
  | .sharedBorrow p | .rawPtr p => findExpandPairHoleForPlace? Ω .imm p

/-- Heuristic selecting the next `ReorgStep` when statement `s` is blocked by a loan, reserved borrow, or symbolic pair in `Ω`. -/
def pickReorgForStmt? (fixedAbs : List AbsId) (Ω : State) (s : Stmt) (retVar : Var := "ret") : Option ReorgStep :=
  match s with
  | .assign p rv =>
    match (findBlockingLoanForRval? Ω rv).orElse (fun _ => findBlockingLoanForPlace? Ω .mut p) with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none =>
      match ((findExpandPairHoleForRval? Ω rv).orElse (fun _ => findExpandPairHoleForPlace? Ω .mut p)).map .expandPair with
      | some step => some step
      | none =>
        match (findResBorrowForRval? Ω rv).orElse (fun _ => findResBorrowForPlace? Ω .mut p) with
        | some ℓ => stepToActivateReserved? fixedAbs Ω 10 ℓ
        | none => none
  | .output p | .matchSum p _ _ =>
    match findBlockingLoanForPlace? Ω .imm p with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none =>
      match (findExpandPairHoleForPlace? Ω .imm p).map .expandPair with
      | some step => some step
      | none =>
        match findResBorrowForPlace? Ω .imm p with
        | some ℓ => stepToActivateReserved? fixedAbs Ω 10 ℓ
        | none => none
  | .ite cond _ _ =>
    match findBlockingLoanForOp? Ω cond with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none =>
      match (findExpandPairHoleForOp? Ω cond).map .expandPair with
      | some step => some step
      | none =>
        match findResBorrowForOp? Ω cond with
        | some ℓ => stepToActivateReserved? fixedAbs Ω 10 ℓ
        | none => none
  | .call dest _ args =>
    match (args.findSome? (findBlockingLoanForOp? Ω)).orElse (fun _ => findBlockingLoanForPlace? Ω .mut dest) with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none =>
      match ((args.findSome? (findExpandPairHoleForOp? Ω)).orElse (fun _ => findExpandPairHoleForPlace? Ω .mut dest)).map .expandPair with
      | some step => some step
      | none =>
        match (args.findSome? (findResBorrowForOp? Ω)).orElse (fun _ => findResBorrowForPlace? Ω .mut dest) with
        | some ℓ => stepToActivateReserved? fixedAbs Ω 10 ℓ
        | none => none
  | .ret =>
    let v_ret? := Ω (.var retVar)
    match v_ret?.bind Val.firstResBorrow? with
    | some ℓ_res => stepToActivateReserved? fixedAbs Ω 10 ℓ_res
    | none =>
      let retLoans := match v_ret? with | some v_ret => v_ret.allLoans | none => []
      match (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.firstLoanExcept? retLoans) with
      | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
      | none =>
        match Ω.abs.find? (fun A => !fixedAbs.contains A.absId) with
        | some A =>
          match A.vals.findSome? (Val.firstLoanExcept? retLoans) with
          | some ℓ' => stepToEndLoan? fixedAbs Ω 10 ℓ'
          | none => some (.endAbs A.absId)
        | none => none
  | _ => none

/-- Continuation evaluator for `loop s` over exit outcome branches (`r ≠ .cont 0`). -/
def evalLoopContAuto? : List (Outcome × State) → Option (List (Outcome × State))
  | [] => some []
  | (.brk 0, Ω) :: rest =>
    match evalLoopContAuto? rest with
    | some S_rest => some ((.unit, Ω) :: S_rest)
    | none => none
  | (.brk (i + 1), Ω) :: rest =>
    match evalLoopContAuto? rest with
    | some S_rest => some ((.brk i, Ω) :: S_rest)
    | none => none
  | (.cont (i + 1), Ω) :: rest =>
    match evalLoopContAuto? rest with
    | some S_rest => some ((.cont i, Ω) :: S_rest)
    | none => none
  | (.panic, Ω) :: rest =>
    match evalLoopContAuto? rest with
    | some S_rest => some ((.panic, Ω) :: S_rest)
    | none => none
  | (.ret, Ω) :: rest =>
    match evalLoopContAuto? rest with
    | some S_rest => some ((.ret, Ω) :: S_rest)
    | none => none
  | _ :: _ => none

/-- Select loop invariant abstraction and steps for a mutable borrow variable `p`. -/
def pickLoopInvariant (fixedAbs : List AbsId) (Ω : State) (p : Var) (ℓ_cur : Loan) (v₀ : Val) :
    AbsId × Loan × List StateRelStep :=
  let τ := v₀.ty
  match Ω.abs.find? (fun A => !fixedAbs.contains A.absId) with
  | some A =>
    if v₀ == .sym 0 τ then
      (A.absId, ℓ_cur, [])
    else
      let ℓ := Ω.nextLoan
      let a := Ω.nextAbsId
      (a, ℓ, [.eraseAllAnons,
              .reborrowMutBorAbs (.id (.var p)) ℓ a,
              .toSym (.step (.id (.var p)) .borrowMut) 0 τ])
  | none =>
    let ℓ := Ω.nextLoan
    let a := Ω.nextAbsId
    (a, ℓ, [.eraseAllAnons,
            .reborrowMutBorAbs (.id (.var p)) ℓ a,
            .toSym (.step (.id (.var p)) .borrowMut) 0 τ])

/-- Fold `joinAndCollapse?` across a non-empty list of states `Ω₀ :: rest`,
    returning `some Ω_joined` if every pairwise join succeeds. -/
def joinStateList? (Ω₀ : State) : List State → Option State
  | [] => some Ω₀
  | Ω₁ :: rest =>
    match joinAndCollapse? Ω₀ Ω₁ with
    | some Ω₀₁ => joinStateList? Ω₀₁ rest
    | none => none

/-- Find the loan ID `ℓ` of the first borrow (`borrow^m ℓ _`, `borrow^s ℓ`, `borrow^r ℓ`) in `v`. -/
def Val.firstBorrowLoan? : Val → Option Loan
  | .borrowMut ℓ _ | .borrowShr ℓ _ | .borrowRes ℓ _ => some ℓ
  | .left v _ | .right v _ | .loanShr _ v => v.firstBorrowLoan?
  | .pair v₀ v₁ => v₀.firstBorrowLoan?.orElse (fun _ => v₁.firstBorrowLoan?)
  | .lit _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => none

/-- Find the first orphaned shared loan (`loan^s ℓ _`) in `v` that has no remaining `borrow^s`/`borrow^r` in `Ω`
    and is not in `keepLoans`. -/
def Val.firstOrphanShrLoan? (Ω : State) (keepLoans : List Loan) : Val → Option Loan
  | .loanShr ℓ w =>
    if !keepLoans.contains ℓ && !Ω.hasBorrowShrRes ℓ then some ℓ
    else w.firstOrphanShrLoan? Ω keepLoans
  | .left v _ | .right v _ | .borrowMut _ v => v.firstOrphanShrLoan? Ω keepLoans
  | .pair v₀ v₁ => (v₀.firstOrphanShrLoan? Ω keepLoans).orElse (fun _ => v₁.firstOrphanShrLoan? Ω keepLoans)
  | _ => none

/-- All named variables `.var x` bound to `.bot _` in `Ω`. -/
def State.botVars (Ω : State) : List Var :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filterMap fun (id, v) =>
    match id, v with
    | .var x, .bot _ => some x
    | _, _ => none

/-- All loans (`loan^m` or `loan^s`) occurring in named variables `.var x` of `Ω`. -/
def State.allLoansInNamedVars (Ω : State) : List Loan :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).flatMap fun (id, v) =>
    match id with
    | .var _ => v.allLoans
    | .unnamed _ => []

/-- All holes `(h, w)` in `v` (starting from `base`) that are not inside a borrowed value (`!h.insideBorrowedValue`). -/
def Val.nonBorrowedHoles (base : Hole) : Val → List (Hole × Val)
  | .pair v₀ v₁ =>
    (base, .pair v₀ v₁) ::
      (v₀.nonBorrowedHoles (.step base .fst) ++ v₁.nonBorrowedHoles (.step base .snd))
  | .left v τ => (base, .left v τ) :: v.nonBorrowedHoles (.step base .left)
  | .right v τ => (base, .right v τ) :: v.nonBorrowedHoles (.step base .right)
  | v => [(base, v)]

/-- Find a shared or reserved borrow `.borrowShr ℓ` or `.borrowRes ℓ` at a non-borrowed hole in
    an anonymous `.unnamed u` variable of `Ω`, together with the hole of `.loanShr ℓ`. -/
def findAnonShrResBorrow? (Ω : State) : Option (Hole × Hole) :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? fun (id, v) =>
    match id with
    | .unnamed u =>
      (v.nonBorrowedHoles (.id (.unnamed u))).findSome? fun (h_bor, w) =>
        match w with
        | .borrowShr ℓ _ | .borrowRes ℓ _ =>
          match Ω.findSharedLoanHole? ℓ with
          | some h_loan => some (h_bor, h_loan)
          | none => none
        | _ => none
    | .var _ => none

/-- Select a post-statement `ReorgStep` to clean up dead borrows (`botVars`),
    anonymous shared/reserved borrows, or orphaned shared loans in `Ω`. -/
def pickPostReorgStep? (fixedAbs : List AbsId) (botVars : List Var) (keepLoans : List Loan) (Ω : State) :
    Option ReorgStep :=
  let envList := Iris.Std.FiniteMap.toList (M := StateF) Ω.env
  let botBorrowLoan? := botVars.findSome? fun x =>
    match Ω (.var x) with
    | some v => v.firstBorrowLoan?.orElse (fun _ => v.firstLoan?)
    | none => none
  match botBorrowLoan?.bind (stepToEndLoan? fixedAbs Ω 10) with
  | some step => some step
  | none =>
    match (findAnonShrResBorrow? Ω).map (fun (h_bor, h_loan) => .endShrBorHole h_bor h_loan) with
    | some step => some step
    | none =>
      let orphanShr? := envList.findSome? fun (id, v) =>
        match id with
        | .var _ => v.firstOrphanShrLoan? Ω keepLoans
        | .unnamed _ => none
      orphanShr?.bind (stepToEndLoan? fixedAbs Ω 10)

/-- Synthesize `StateRelStep`s that clear or move-to-abs any variable in `Ω₀` that is `.bot τ` in `Ω_target`,
    erase plain `.unnamed` bindings, and simplify any resulting region abstractions. -/
def clearVarsToTargetBotSteps (Ω_target Ω₀ : State) : List StateRelStep :=
  let (Ω₁, acc₁) :=
    (Iris.Std.FiniteMap.toList (M := StateF) Ω_target.env).foldl (fun (Ω, acc) (id, v_t) =>
      match id with
      | .var x =>
        match v_t, Ω (.var x) with
        | .bot τ, some v =>
          if v == .bot τ then (Ω, acc)
          else if v.hasNoLoansOrBorrows then
            emitStep Ω acc (.clearVar x τ)
          else
            withNat Ω.nextUnnamed fun u =>
            let (Ω', acc') := emitStep Ω acc (.moveVarToAnon x τ u)
            emitStep Ω' acc' (.anonToAbs u [])
        | _, _ => (Ω, acc)
      | .unnamed _ => (Ω, acc)) (Ω₀, [])
  let (Ω₂, acc₂) := emitStep Ω₁ acc₁ .eraseAllAnons
  let (_, acc₃) := simplifyAbsSteps Ω_target 6 Ω₂ acc₂
  acc₃

/-- Clear or move-to-abs any variable in `Ω₀` that is `.bot τ` in `Ω_target`, and erase plain anons. -/
def clearVarsToTargetBot (Ω_target Ω₀ : State) : State :=
  (runStateRelSteps? Ω₀ (clearVarsToTargetBotSteps Ω_target Ω₀)).getD Ω₀

private def stateRelStepsReachTarget (Ω : State) (steps : List StateRelStep) (Ω_target : State) : Bool :=
  match runStateRelSteps? Ω steps with
  | some Ω' => Ω'.stateBeq Ω_target
  | none => Bool.false

/-- Check whether `StateRel Ω Ω_target` holds either directly via `steps` or via `clearVarsToTargetBotSteps`
    followed by `joinAndCollapse? Ω_cleared Ω_target` and `solveStateRelSteps Ω_joined Ω_target`. -/
def checkStateRelWithJoin (Ω : State) (steps : List StateRelStep) (Ω_target : State) : Bool :=
  if stateRelStepsReachTarget Ω steps Ω_target then Bool.true
  else
    match runStateRelSteps? Ω (clearVarsToTargetBotSteps Ω_target Ω) with
    | some Ω_cleared =>
      match joinAndCollapse? Ω_cleared Ω_target with
      | some Ω_joined =>
        stateRelStepsReachTarget Ω_joined (solveStateRelSteps Ω_joined Ω_target) Ω_target
      | none => Bool.false
    | none => Bool.false

/-- Synthesize the fast-path loop continuation steps when `Ω` has a single primary
    mutable-borrow loop variable. -/
def fastLoopContSteps (fixedAbs : List AbsId) (Ω Ω_inv Ω_body : State) : List StateRelStep :=
  match (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (id, v) =>
    match id, v with
    | .var p, .borrowMut ℓ_cur v₀ => some (p, ℓ_cur, v₀)
    | _, _ => none),
    (Iris.Std.FiniteMap.toList (M := StateF) Ω_body.env).findSome? (fun (id, v) =>
      match id, v with
      | Ident.unnamed u, .borrowMut _ (.loanMut _ _) => some u
      | _, _ => none) with
  | some (p, ℓ_cur, v₀), some u_mut =>
    let τ := v₀.ty
    let invInfo := pickLoopInvariant fixedAbs Ω p ℓ_cur v₀
    let abs_inv := invInfo.1
    let ℓ_inv := invInfo.2.1
    let abs_tmp := Ω_inv.nextAbsId
    let ℓ_step := match Ω_body (.var p) with
      | some (.borrowMut ℓ' _) => ℓ'
      | _ => ℓ_inv + 1
    let clearSteps : List StateRelStep :=
      (Iris.Std.FiniteMap.toList (M := StateF) Ω_inv.env).filterMap (fun (id, v) =>
        match id, v with
        | .var x, .bot τ_x =>
          if x != p && Ω_body (.var x) != some (.bot τ_x) then
            some (StateRelStep.clearVar x τ_x)
          else none
        | _, _ => none)
    [.anonMutBorMutLoanToAbs u_mut abs_tmp] ++
    clearSteps ++
    [.eraseAllAnons,
     .mergeMutCancel abs_inv abs_tmp abs_inv ℓ_inv τ,
     .reborrowMutBorAbs (.id (.var p)) ℓ_inv abs_tmp,
     .mergeMutCancel abs_inv abs_tmp abs_inv ℓ_step τ,
     .toSym (.step (.id (.var p)) .borrowMut) 0 τ]
  | _, _ => []

/-- Synthesize `StateRelStep`s showing that a loop `continue 0` branch `Ω_body` refines `Ω_inv`. -/
def solveLoopContSteps (Ω_inv Ω_body : State) (fastSteps : List StateRelStep := []) :
    List StateRelStep :=
  if !fastSteps.isEmpty && stateRelStepsReachTarget Ω_body fastSteps Ω_inv then
    fastSteps
  else
    solveStateRelSteps Ω_body Ω_inv

/-- Widen two values `v₀` (from `Ω_cand`) and `v₁` (from a loop `continue` state) by generalizing
    differing plain sub-values into fresh symbolic values `.sym σ τ` while preserving identical
    loans and borrows (such as outer `.loanMut ℓ τ` or `.borrowMut ℓ _`). -/
def widenValPlain : Val → Val → Nat → Val × Nat
  | v₀, v₁, nextSym =>
    if v₀ == v₁ then (v₀, nextSym)
    else if v₀.isPlainVal && v₁.isPlainVal && v₀.ty == v₁.ty then
      match v₀ with
      | .sym _ _ => (v₀, nextSym)
      | _ =>
        withNat nextSym fun σ =>
        (.sym σ v₀.ty, σ + 1)
    else
      match v₀, v₁ with
      | .borrowMut ℓ₀ w₀, .borrowMut ℓ₁ w₁ =>
        if ℓ₀ == ℓ₁ then
          let (w', nextSym') := widenValPlain w₀ w₁ nextSym
          (.borrowMut ℓ₀ w', nextSym')
        else (v₀, nextSym)
      | .loanShr ℓ₀ w₀, .loanShr ℓ₁ w₁ =>
        if ℓ₀ == ℓ₁ then
          let (w', nextSym') := widenValPlain w₀ w₁ nextSym
          (.loanShr ℓ₀ w', nextSym')
        else (v₀, nextSym)
      | .pair a₀ b₀, .pair a₁ b₁ =>
        let (a', ns₁) := widenValPlain a₀ a₁ nextSym
        let (b', ns₂) := widenValPlain b₀ b₁ ns₁
        (.pair a' b', ns₂)
      | .left w₀ τ₀, .left w₁ τ₁ =>
        if τ₀ == τ₁ then
          let (w', ns') := widenValPlain w₀ w₁ nextSym
          (.left w' τ₀, ns')
        else (v₀, nextSym)
      | .right w₀ τ₀, .right w₁ τ₁ =>
        if τ₀ == τ₁ then
          let (w', ns') := widenValPlain w₀ w₁ nextSym
          (.right w' τ₀, ns')
        else (v₀, nextSym)
      | _, _ => (v₀, nextSym)

/-- Widen `Ω_cand` against a list of `continue` states by generalizing differing plain sub-values
    into fresh symbolic values while keeping existing loans and region abstractions intact. -/
def widenStatePlainList (Ω_cand : State) (conts : List State) : State × Bool :=
  conts.foldl (fun (Ω_acc, changed) Ω_b =>
    withNat (max Ω_acc.nextSym Ω_b.nextSym) fun ns₀ =>
    let (Ω_acc', _, ch) :=
      (Iris.Std.FiniteMap.toList (M := StateF) Ω_acc.env).foldl (fun (Ω, ns, ch) (id, v₀) =>
        match id, Ω_b id with
        | .var x, some v₁ =>
          let (v', ns') := widenValPlain v₀ v₁ ns
          if v' == v₀ then (Ω, ns, ch) else (Ω.set (.var x) v', ns', Bool.true)
        | _, _ => (Ω, ns, ch)) (Ω_acc, ns₀, changed)
    (Ω_acc', ch)) (Ω_cand, Bool.false)

/-- Synthesize a loop invariant `(Ω_inv, steps_init)` for `.loop body` starting from `Ω₀`. -/
def synthesizeLoopInvariant?
    (fixedAbs : List AbsId)
    (evalBody : State → Option (List (Outcome × State)))
    (Ω₀ : State)
    (iterFuel : Nat := 1) : Option (State × List StateRelStep) :=
  let fastTry? : Option (State × List StateRelStep) :=
    match (Iris.Std.FiniteMap.toList (M := StateF) Ω₀.env).findSome? (fun (id, v) =>
      match id, v with
      | .var p, .borrowMut ℓ_cur v₀ => some (p, ℓ_cur, v₀)
      | _, _ => none) with
    | some (p, ℓ_cur, v₀) =>
      let invInfo := pickLoopInvariant fixedAbs Ω₀ p ℓ_cur v₀
      let steps_init := invInfo.2.2
      match runStateRelSteps? Ω₀ steps_init with
      | some Ω_inv =>
        match evalBody Ω_inv with
        | some S_body =>
          let cont_branches := S_body.filter (fun (r, _) => r == Outcome.cont 0)
          let checkCont : Outcome × State → Bool := fun (_, Ω_body) =>
            let fastSteps := fastLoopContSteps fixedAbs Ω₀ Ω_inv Ω_body
            !fastSteps.isEmpty && stateRelStepsReachTarget Ω_body fastSteps Ω_inv
          if cont_branches.all checkCont then some (Ω_inv, steps_init) else none
        | none => none
      | none => none
    | none => none
  fastTry?.orElse fun _ =>
  let Ω_start := (runStateRelStep? Ω₀ .eraseAllAnons).getD Ω₀
  let rec widen (k : Nat) (Ω_cand : State) : Option (State × List StateRelStep) :=
    match k with
    | 0 => some (Ω_cand, solveStateRelSteps Ω₀ Ω_cand)
    | k' + 1 =>
      match evalBody Ω_cand with
      | none => none
      | some S_body =>
        let contStates := (S_body.filter (fun (r, _) => r == Outcome.cont 0)).map Prod.snd
        let okNow :=
          if k == iterFuel then
            contStates.all (fun Ω_b => stateRelStepsReachTarget Ω_b (solveStateRelSteps Ω_b Ω_cand) Ω_cand)
          else
            contStates.all (fun Ω_b => checkStateRelWithJoin Ω_b (solveStateRelSteps Ω_b Ω_cand) Ω_cand)
        if okNow then
          some (Ω_cand, solveStateRelSteps Ω₀ Ω_cand)
        else
          let clearedCont := contStates.map (clearVarsToTargetBot Ω_cand)
          let (Ω_plain, changed) := widenStatePlainList Ω_cand clearedCont
          let tryPlain? :=
            if changed && contStates.all (fun Ω_b => stateRelStepsReachTarget Ω_b (solveStateRelSteps Ω_b Ω_plain) Ω_plain) then
              match evalBody Ω_plain with
              | some S_plain =>
                let contPlain := (S_plain.filter (fun (r, _) => r == Outcome.cont 0)).map Prod.snd
                if contPlain.all (fun Ω_b => stateRelStepsReachTarget Ω_b (solveStateRelSteps Ω_b Ω_plain) Ω_plain) then
                  some (Ω_plain, solveStateRelSteps Ω₀ Ω_plain)
                else none
              | none => none
            else none
          tryPlain?.orElse fun _ =>
            match joinStateList? Ω_plain clearedCont with
            | some Ω_next => widen k' Ω_next
            | none => none
  widen iterFuel Ω_start

end LeanDev.LLBCSharp
