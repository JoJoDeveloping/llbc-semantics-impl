import LeanDev.Examples.Utils.JoinCollapse

namespace LeanDev.LLBCSharp

/-! ## Computable `SymEvalStmt` & Modular Call (`InstSig`) Helpers -/

theorem SymEvalStmt.seq_singleton {prog : Prog} {Ω₀ Ω₁ : State} {s₀ s₁ : Stmt} {S : List (Outcome × State)}
    (h₀ : SymEvalStmt prog Ω₀ s₀ [(.unit, Ω₁)])
    (h₁ : SymEvalStmt prog Ω₁ s₁ S) :
    SymEvalStmt prog Ω₀ (.seq s₀ s₁) S := by
  simpa using SymEvalStmt.seq h₀ (.consUnit h₁ (.nil s₁))

/-- Computable single-step assignment `Ω ⊢_{llbc#} p := rv ⇝ [(.unit, Ω')]`. -/
def stepAssign? (Ω : State) (p : Place) (rv : Rval) : Option State :=
  match evalRval? Ω Ω.nextLoan Ω.nextSym rv with
  | some (v, Ω') =>
    match resolvePlace? Ω' .mut p with
    | some h =>
      match Ω'.lookup h, Ω'.update h v with
      | some v_p, some Ω'' =>
        let u := Ω''.nextUnnamed
        if v_p.canOverwriteInAssign && (Ω'' (.unnamed u)).isNone &&
           decide (v_p.sizeof = p.ty.sizeof) && decide (v.sizeof = p.ty.sizeof) then
          some (Ω''.set (.unnamed u) v_p)
        else none
      | _, _ => none
    | none => none
  | none => none

theorem symEvalStmt_assign_of_stepAssign? {prog : Prog} {Ω Ω' : State} {p : Place} {rv : Rval}
    (h : stepAssign? Ω p rv = some Ω' := by decide) :
    SymEvalStmt prog Ω (.assign p rv) [(.unit, Ω')] := by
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

/-- Computable single-step output `Ω ⊢_{llbc#} output p ⇝ [(.unit, Ω)]`. -/
def stepOutput? (Ω : State) (p : Place) : Option State :=
  match readPlace? Ω .imm p with
  | some v =>
    match copyVal? Ω Ω.nextSym v with
    | some _ => some Ω
    | none => none
  | none => none

theorem symEvalStmt_output_of_stepOutput? {prog : Prog} {Ω Ω' : State} {p : Place}
    (h : stepOutput? Ω p = some Ω' := by decide) :
    SymEvalStmt prog Ω (.output p) [(.unit, Ω')] := by
  simp only [stepOutput?] at h
  split at h <;> try contradiction
  rename_i v hrd
  split at h <;> try contradiction
  rename_i v' hcopy
  injection h with hEq; subst hEq
  exact .output (readPlace_of_readPlace? hrd) (copyVal_of_copyVal? hcopy)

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
    | .borrowShr ℓ => if ρ' == ρ && !τ'.hasBorrows then some (.borrowShr ℓ) else none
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
      rename_i ℓ
      simp only at h
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, hnoBor⟩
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
  | .borrowShr ℓ, .ref ρ τ =>
    match Ω.findSharedLoanHole? ℓ with
    | some h_loan =>
      match Ω.lookup h_loan with
      | some (.loanShr ℓ' v_shr) =>
        ℓ' == ℓ && decide (ρ ∈ regions) && !τ.hasBorrows && v_shr.isPlainVal &&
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
    | borrowShr ℓ =>
      simp only [wellTypedArg?] at h
      split at h <;> try contradiction
      rename_i h_loan hfind
      split at h <;> try contradiction
      rename_i ℓ' v_shr hlook
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨rfl, hmem⟩, hnoBor⟩, hplain⟩, hsz⟩, hty⟩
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
  | .borrowShr _ | .borrowRes _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.hasAnyBorrowShrRes
  | .pair v₀ v₁ => v₀.hasAnyBorrowShrRes || v₁.hasAnyBorrowShrRes
  | .lit _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => Bool.false

theorem Val.not_containsBorrowShrRes_of_hasAnyBorrowShrRes_false {v : Val}
    (h : v.hasAnyBorrowShrRes = Bool.false) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | borrowShr _ | borrowRes _ => simp [Val.hasAnyBorrowShrRes] at h
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasAnyBorrowShrRes, Bool.or_eq_false_iff] at h
    simp [Val.containsBorrowShrRes, ih₀ h.1, ih₁ h.2]

/-- Computable check that every `borrow^s ℓ` or `borrow^r ℓ` in `v` has a corresponding `loan^s ℓ` in `Ω`. -/
def Val.allBorrowShrResHaveLoan (Ω : State) : Val → Bool
  | .borrowShr ℓ | .borrowRes ℓ =>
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
  | borrowShr ℓ₀ | borrowRes ℓ₀ =>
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

/-- Region abstraction loan map produced by `projOutputVal?`. -/
def projOutputAbs (σ₀ : SymId) (ℓ₀ : Loan) : Ty → RegionVar → List Val
  | .ref ρ τ₀, ρ' => if ρ' == ρ then [.loanShr ℓ₀ (.sym σ₀ τ₀)] else []
  | .refMut ρ τ₀, ρ' => if ρ' == ρ then [.loanMut ℓ₀ τ₀] else []
  | .pair (.refMut ρ₀ τ₀) (.refMut ρ₁ τ₁), ρ' =>
    (if ρ' == ρ₀ then [.loanMut ℓ₀ τ₀] else []) ++
    (if ρ' == ρ₁ then [.loanMut (ℓ₀ + 1) τ₁] else [])
  | _, _ => []

/-- Computable `ProjOutput` value generator. -/
def projOutputVal? (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : Ty → Option Val
  | .ref _ τ₀ =>
    if !τ₀.hasBorrows && !Ω.hasSym σ₀ && !Ω.hasLoan ℓ₀ then
      some (.borrowShr ℓ₀)
    else none
  | .refMut _ τ₀ =>
    if !τ₀.hasBorrows && !Ω.hasSym σ₀ && !Ω.hasLoan ℓ₀ then
      some (.borrowMut ℓ₀ (.sym σ₀ τ₀))
    else none
  | .pair (.refMut _ τ₀) (.refMut _ τ₁) =>
    if !τ₀.hasBorrows && !τ₁.hasBorrows &&
       !Ω.hasSym σ₀ && !Ω.hasSym (σ₀ + 1) &&
       !Ω.hasLoan ℓ₀ && !Ω.hasLoan (ℓ₀ + 1) then
      some (.pair (.borrowMut ℓ₀ (.sym σ₀ τ₀)) (.borrowMut (ℓ₀ + 1) (.sym (σ₀ + 1) τ₁)))
    else none
  | τ =>
    if !τ.hasBorrows && !Ω.hasSym σ₀ then
      some (.sym σ₀ τ)
    else none

theorem projOutput_of_projOutputVal? {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty} {v_out : Val}
    (h : projOutputVal? Ω σ₀ ℓ₀ τ = some v_out) :
    ProjOutput Ω τ v_out (projOutputAbs σ₀ ℓ₀ τ) := by
  cases τ with
  | bool | int | unit | sum _ _ =>
    simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
    split at h <;> try contradiction
    rename_i hcond
    injection h with hEq; subst hEq
    exact .symbolic hcond.1 (State.freshSym_of_hasSym_false hcond.2)
  | ref ρ τ₀ =>
    simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
    split at h <;> try contradiction
    rename_i hcond
    injection h with hEq; subst hEq
    exact .shared hcond.1.1 (State.freshSym_of_hasSym_false hcond.1.2)
      (State.freshLoan_of_hasLoan_false hcond.2)
  | refMut ρ τ₀ =>
    simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
    split at h <;> try contradiction
    rename_i hcond
    injection h with hEq; subst hEq
    exact .mut hcond.1.1 (State.freshSym_of_hasSym_false hcond.1.2)
      (State.freshLoan_of_hasLoan_false hcond.2)
  | pair τ₀ τ₁ =>
    cases τ₀ with
    | refMut ρ₀ τ₀' =>
      cases τ₁ with
      | refMut ρ₁ τ₁' =>
        simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
        split at h <;> try contradiction
        rename_i hcond
        rcases hcond with ⟨⟨⟨⟨⟨hno₀, hno₁⟩, hsym₀⟩, hsym₁⟩, hloan₀⟩, hloan₁⟩
        injection h with hEq; subst hEq
        refine .pair
          (.mut hno₀ (State.freshSym_of_hasSym_false hsym₀) (State.freshLoan_of_hasLoan_false hloan₀))
          (.mut hno₁ (State.freshSym_of_hasSym_false hsym₁) (State.freshLoan_of_hasLoan_false hloan₁))
          ⟨?_, ?_⟩
        · intro σ hσ
          have hEqσ : σ = σ₀ := by
            rcases hσ with h₁ | ⟨ρ, w, hw, h₂⟩
            · simp only [Val.containsSym, beq_iff_eq] at h₁
              exact h₁
            · by_cases hρ : ρ == ρ₀
              · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
                subst hw; simp [Val.containsSym] at h₂
              · simp [hρ] at hw
          rw [hEqσ]
          refine ⟨by simp [Val.containsSym, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_self σ₀))], ?_⟩
          rintro ⟨ρ, w, hw, h₂⟩
          by_cases hρ : ρ == ρ₁
          · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
            subst hw; simp [Val.containsSym] at h₂
          · simp [hρ] at hw
        · intro ℓ hℓ
          have hEqℓ : ℓ = ℓ₀ := by
            rcases hℓ with h₁ | ⟨ρ, w, hw, h₂⟩
            · simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at h₁
              exact h₁
            · by_cases hρ : ρ == ρ₀
              · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
                subst hw; simp [Val.containsLoan] at h₂; exact h₂
              · simp [hρ] at hw
          rw [hEqℓ]
          refine ⟨by simp [Val.containsLoan, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_self ℓ₀))], ?_⟩
          rintro ⟨ρ, w, hw, h₂⟩
          by_cases hρ : ρ == ρ₁
          · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
            subst hw
            simp only [Val.containsLoan, beq_iff_eq] at h₂
            exact Nat.ne_of_lt (Nat.lt_succ_self ℓ₀) h₂
          · simp [hρ] at hw
      | _ =>
        simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
        split at h <;> try contradiction
        rename_i hcond
        injection h with hEq; subst hEq
        exact .symbolic hcond.1 (State.freshSym_of_hasSym_false hcond.2)
    | _ =>
      simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
      split at h <;> try contradiction
      rename_i hcond
      injection h with hEq; subst hEq
      exact .symbolic hcond.1 (State.freshSym_of_hasSym_false hcond.2)

/-- Enumerate all loan IDs (`loan^m`, `loan^s`, `borrow^m`, `borrow^s`, `borrow^r`) in `v`. -/
def Val.allLoans : Val → List Loan
  | .loanMut ℓ _ | .borrowShr ℓ | .borrowRes ℓ => [ℓ]
  | .borrowMut ℓ v | .loanShr ℓ v => ℓ :: v.allLoans
  | .left v _ | .right v _ => v.allLoans
  | .pair v₀ v₁ => v₀.allLoans ++ v₁.allLoans
  | .lit _ | .bot _ | .sym _ _ | .ignored _ => []

theorem Val.mem_allLoans_iff {v : Val} {ℓ : Loan} :
    ℓ ∈ v.allLoans ↔ v.containsLoan ℓ = Bool.true := by
  induction v with
  | loanMut ℓ' _ | borrowShr ℓ' | borrowRes ℓ' =>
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

/-- Computable modular call step `SymEvalStmt.callSymbolic`. -/
def stepCall? (prog : Prog) (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand) : Option State :=
  match prog.findFun? fnName with
  | some fd =>
    match evalArgs? Ω₀ args with
    | some (argVals, Ω_n) =>
      let paramTys := fd.params.map Prod.snd
      let absIds := List.range' Ω_n.nextAbsId fd.regions.length
      let σ₀ := Ω_n.nextSym
      let ℓ₀ := argVals.foldr (fun v acc => max v.nextLoanBound acc) Ω_n.nextLoan
      match projOutputVal? Ω_n σ₀ ℓ₀ fd.retTy with
      | some v_out =>
        if absIds.all (fun id => !Ω_n.hasAbsId id) &&
           wellTypedArgs? Ω_n fd.regions argVals paramTys &&
           fd.regions.all (fun ρ => (projInputs? ρ argVals paramTys).isSome) &&
           argVals.all (fun v => v.allBorrowShrResHaveLoan Ω_n) &&
           argVals.all (fun v => v_out.disjointLoans v) then
          let A_in := projInputsMap argVals paramTys
          let A_out := projOutputAbs σ₀ ℓ₀ fd.retTy
          let As := (absIds.zip fd.regions).map (fun (id, ρ) =>
            { absId := id
              regions := [ρ]
              vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })
          let Ω_abs := Ω_n.pushAbsList As
          match resolvePlace? Ω_abs .mut dest with
          | some h =>
            match Ω_abs.lookup h, Ω_abs.update h v_out with
            | some v_p, some Ω' =>
              let u := Ω'.nextUnnamed
              if v_p.canOverwriteInAssign && (Ω' (.unnamed u)).isNone &&
                 decide (v_p.sizeof = dest.ty.sizeof) && decide (v_out.sizeof = dest.ty.sizeof) then
                some (Ω'.set (.unnamed u) v_p)
              else none
            | _, _ => none
          | none => none
        else none
      | none => none
    | none => none
  | none => none

theorem symEvalStmt_call_of_stepCall? {prog : Prog} {Ω₀ Ω_post : State}
    {dest : Place} {fnName : FunName} {args : List Operand}
    (h : stepCall? prog Ω₀ dest fnName args = some Ω_post := by decide) :
    SymEvalStmt prog Ω₀ (.call dest fnName args) [(.unit, Ω_post)] := by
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
  exact .callSymbolic hfd (evalArgs_of_evalArgs? hargs) hinst rfl
    (resolvePlace_of_resolvePlace? hres) hlook hover hupd
    (Option.isNone_iff_eq_none.mp hfreshAnon) hsz_p hsz_v

/-! ## Automatic Reorganization Heuristic and Multi-Statement Evaluator (`evalStmtAuto?`) -/

/-- Find the first loan (`loan^m` or `loan^s`) occurring in a value `v`. -/
def Val.firstLoan? : Val → Option Loan
  | .loanMut ℓ _ | .loanShr ℓ _ => some ℓ
  | .left v _ | .right v _ | .borrowMut _ v => v.firstLoan?
  | .pair v₀ v₁ => v₀.firstLoan?.orElse (fun _ => v₁.firstLoan?)
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => none

/-- Find the first loan (`loan^m` or `loan^s`) occurring in `v` that is not in `skip`. -/
def Val.firstLoanExcept? (skip : List Loan) : Val → Option Loan
  | .loanMut ℓ _ => if skip.contains ℓ then none else some ℓ
  | .loanShr ℓ v => if skip.contains ℓ then v.firstLoanExcept? skip else some ℓ
  | .left v _ | .right v _ | .borrowMut _ v => v.firstLoanExcept? skip
  | .pair v₀ v₁ => (v₀.firstLoanExcept? skip).orElse (fun _ => v₁.firstLoanExcept? skip)
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => none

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

/-- Find any non-abstraction `borrow^s ℓ` hole in `Ω` (even if nested inside a `borrow^m`). -/
def State.findAnyShrBorrowHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.borrowShr ℓ') => ℓ' == ℓ && !h.insideAbs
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
      | some (.borrowShr ℓ) =>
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

/-- Heuristic selecting the next `ReorgStep` when statement `s` is blocked by a loan or symbolic pair in `Ω`. -/
def pickReorgForStmt? (fixedAbs : List AbsId) (Ω : State) : Stmt → Option ReorgStep
  | .assign p rv =>
    match (findBlockingLoanForRval? Ω rv).orElse (fun _ => findBlockingLoanForPlace? Ω .mut p) with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none =>
      ((findExpandPairHoleForRval? Ω rv).orElse (fun _ => findExpandPairHoleForPlace? Ω .mut p)).map .expandPair
  | .output p | .matchSum p _ _ =>
    match findBlockingLoanForPlace? Ω .imm p with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none => (findExpandPairHoleForPlace? Ω .imm p).map .expandPair
  | .ite cond _ _ =>
    match findBlockingLoanForOp? Ω cond with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none => (findExpandPairHoleForOp? Ω cond).map .expandPair
  | .call dest _ args =>
    match (args.findSome? (findBlockingLoanForOp? Ω)).orElse (fun _ => findBlockingLoanForPlace? Ω .mut dest) with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none =>
      ((args.findSome? (findExpandPairHoleForOp? Ω)).orElse (fun _ => findExpandPairHoleForPlace? Ω .mut dest)).map .expandPair
  | .ret =>
    let retLoans := match Ω (.var "ret") with | some v_ret => v_ret.allLoans | none => []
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

/-- Continuation evaluator for `SymEvalCont`. -/
def evalContAuto? (eval : State → Stmt → Option (List (Outcome × State))) :
    List (Outcome × State) → Stmt → Option (List (Outcome × State))
  | [], _ => some []
  | (r, Ω) :: rest, s₁ =>
    if r == .unit then
      match eval Ω s₁, evalContAuto? eval rest s₁ with
      | some S₁, some S_rest => some (S₁ ++ S_rest)
      | _, _ => none
    else
      match evalContAuto? eval rest s₁ with
      | some S_rest => some ((r, Ω) :: S_rest)
      | none => none

theorem symEvalCont_of_evalContAuto? {prog : Prog} {eval : State → Stmt → Option (List (Outcome × State))}
    (heval : ∀ Ω s S, eval Ω s = some S → SymEvalStmt prog Ω s S)
    {S₀ S : List (Outcome × State)} {s₁ : Stmt}
    (h : evalContAuto? eval S₀ s₁ = some S) :
    SymEvalCont prog S₀ s₁ S := by
  induction S₀ generalizing S with
  | nil =>
    simp only [evalContAuto?, Option.some.injEq] at h
    subst h; exact .nil s₁
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    simp only [evalContAuto?] at h
    split at h
    · rename_i hr
      have hr_eq : r = .unit := eq_of_beq hr
      subst hr_eq
      split at h <;> try contradiction
      rename_i S₁ S_rest h₁ hrest
      injection h with hEq; subst hEq
      exact .consUnit (heval Ω s₁ S₁ h₁) (ih hrest)
    · rename_i hr
      have hr_ne : r ≠ .unit := fun hEq => by subst hEq; simp at hr
      split at h <;> try contradiction
      rename_i S_rest hrest
      injection h with hEq; subst hEq
      exact .consNonUnit hr_ne (ih hrest)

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

theorem symEvalLoopCont_of_evalLoopContAuto? {prog : Prog} {S_exit S : List (Outcome × State)} {s : Stmt}
    (h : evalLoopContAuto? S_exit = some S) :
    SymEvalLoopCont prog S_exit s S := by
  induction S_exit generalizing S with
  | nil =>
    simp only [evalLoopContAuto?, Option.some.injEq] at h
    subst h; exact .nil s
  | cons hd rest ih =>
    rcases hd with ⟨r, Ω⟩
    cases r with
    | brk i =>
      cases i with
      | zero =>
        simp only [evalLoopContAuto?] at h
        split at h <;> try contradiction
        rename_i S_rest hrest
        injection h with hEq; subst hEq
        exact .consBreakInner (ih hrest)
      | succ i =>
        simp only [evalLoopContAuto?] at h
        split at h <;> try contradiction
        rename_i S_rest hrest
        injection h with hEq; subst hEq
        exact .consBreakOuter (ih hrest)
    | cont i =>
      cases i with
      | zero =>
        simp [evalLoopContAuto?] at h
      | succ i =>
        simp only [evalLoopContAuto?] at h
        split at h <;> try contradiction
        rename_i S_rest hrest
        injection h with hEq; subst hEq
        exact .consContinueOuter (ih hrest)
    | panic =>
      simp only [evalLoopContAuto?] at h
      split at h <;> try contradiction
      rename_i S_rest hrest
      injection h with hEq; subst hEq
      exact .consPanic (ih hrest)
    | ret =>
      simp only [evalLoopContAuto?] at h
      split at h <;> try contradiction
      rename_i S_rest hrest
      injection h with hEq; subst hEq
      exact .consReturn (ih hrest)
    | unit =>
      simp [evalLoopContAuto?] at h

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

/-- Multi-path symbolic statement evaluator with automatic loan/abstraction reorganization. -/
def evalStmtAuto? (fixedAbs : List AbsId) : Nat → Prog → State → Stmt → Option (List (Outcome × State))
  | 0, _, _, _ => none
  | fuel + 1, prog, Ω, s =>
    match s with
    | .skip => some [(.unit, Ω)]
    | .panic => some [(.panic, Ω)]
    | .brk i => some [(.brk i, Ω)]
    | .cont i => some [(.cont i, Ω)]
    | .ret =>
      match pickReorgForStmt? fixedAbs Ω .ret with
      | some step =>
        match runReorgStep? Ω step with
        | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ .ret
        | none => some [(.ret, Ω)]
      | none => some [(.ret, Ω)]
    | .seq s₀ s₁ =>
      match evalStmtAuto? fixedAbs fuel prog Ω s₀ with
      | some S₀ => evalContAuto? (evalStmtAuto? fixedAbs fuel prog) S₀ s₁
      | none => none
    | .assign p rv =>
      match stepAssign? Ω p rv with
      | some Ω' => some [(.unit, Ω')]
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.assign p rv) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ (.assign p rv)
          | none => none
        | none => none
    | .output p =>
      match stepOutput? Ω p with
      | some Ω' => some [(.unit, Ω')]
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.output p) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ (.output p)
          | none => none
        | none => none
    | .call dest fnName args =>
      match stepCall? prog Ω dest fnName args with
      | some Ω' => some [(.unit, Ω')]
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.call dest fnName args) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ (.call dest fnName args)
          | none => none
        | none => none
    | .ite cond s₀ s₁ =>
      match evalOp? Ω Ω.nextSym cond with
      | some (v, Ω') =>
        match v with
        | .lit (.bool Bool.true) => evalStmtAuto? fixedAbs fuel prog Ω' s₀
        | .lit (.bool Bool.false) => evalStmtAuto? fixedAbs fuel prog Ω' s₁
        | _ =>
          match v.stripLoans with
          | .sym σ .bool =>
            match evalStmtAuto? fixedAbs fuel prog (Ω'.substSymFast σ .true) s₀,
                  evalStmtAuto? fixedAbs fuel prog (Ω'.substSymFast σ .false) s₁ with
            | some S₀, some S₁ => some (S₀ ++ S₁)
            | _, _ => none
          | _ => none
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.ite cond s₀ s₁) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ (.ite cond s₀ s₁)
          | none => none
        | none => none
    | .matchSum p s₀ s₁ =>
      match readPlace? Ω .imm p with
      | some v =>
        match v.stripLoans with
        | .left _ _ => evalStmtAuto? fixedAbs fuel prog Ω s₀
        | .right _ _ => evalStmtAuto? fixedAbs fuel prog Ω s₁
        | .sym σ (.sum τ₀ τ₁) =>
          let σ₀ := Ω.nextSym
          let σ₁ := Ω.nextSym + 1
          if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ then
            match evalStmtAuto? fixedAbs fuel prog (Ω.substSymFast σ (.left (.sym σ₀ τ₀) τ₁)) s₀,
                  evalStmtAuto? fixedAbs fuel prog (Ω.substSymFast σ (.right (.sym σ₁ τ₁) τ₀)) s₁ with
            | some S₀, some S₁ => some (S₀ ++ S₁)
            | _, _ => none
          else none
        | _ =>
          match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) with
          | some step =>
            match runReorgStep? Ω step with
            | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ (.matchSum p s₀ s₁)
            | none => none
          | none => none
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAuto? fixedAbs fuel prog Ω₁ (.matchSum p s₀ s₁)
          | none => none
        | none => none
    | .loop body =>
      match (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (id, v) =>
        match id, v with
        | .var p, .borrowMut ℓ_cur v₀ => some (p, ℓ_cur, v₀)
        | _, _ => none) with
      | some (p, ℓ_cur, v₀) =>
        let τ := v₀.ty
        let invInfo := pickLoopInvariant fixedAbs Ω p ℓ_cur v₀
        let abs_inv := invInfo.1
        let ℓ_inv := invInfo.2.1
        let steps_init := invInfo.2.2
        match runStateRelSteps? Ω steps_init with
        | some Ω_inv =>
          match evalStmtAuto? fixedAbs fuel prog Ω_inv body with
          | some S_body =>
            let abs_tmp := Ω_inv.nextAbsId
            let cont_branches := S_body.filter (fun (r, _) => r == Outcome.cont 0)
            let exit_branches := S_body.filter (fun (r, _) => r != Outcome.cont 0)
            let checkContBranch : Outcome × State → Bool := fun (_, Ω_body) =>
              let u_mut := ((Iris.Std.FiniteMap.toList (M := StateF) Ω_body.env).findSome? (fun (id, v) =>
                match id, v with
                | Ident.unnamed u, .borrowMut _ (.loanMut _ _) => some u
                | _, _ => none)).getD 0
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
              let steps_inv : List StateRelStep :=
                [.anonMutBorMutLoanToAbs u_mut abs_tmp] ++
                clearSteps ++
                [.eraseAllAnons,
                 .mergeMutCancel abs_inv abs_tmp abs_inv ℓ_inv τ,
                 .reborrowMutBorAbs (.id (.var p)) ℓ_inv abs_tmp,
                 .mergeMutCancel abs_inv abs_tmp abs_inv ℓ_step τ,
                 .toSym (.step (.id (.var p)) .borrowMut) 0 τ]
              checkStateRelToTarget Ω_body steps_inv Ω_inv
            if cont_branches.all checkContBranch then
              evalLoopContAuto? exit_branches
            else none
          | none => none
        | none => none
      | none => none

theorem symEvalStmt_of_evalStmtAuto? {fixedAbs : List AbsId} {fuel : Nat} {prog : Prog} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)}
    (h : evalStmtAuto? fixedAbs fuel prog Ω s = some S := by decide) :
    SymEvalStmt prog Ω s S := by
  induction fuel generalizing Ω s S with
  | zero => simp [evalStmtAuto?] at h
  | succ fuel ih =>
    cases s with
    | skip =>
      simp only [evalStmtAuto?, Option.some.injEq] at h
      subst h; exact .skip Ω
    | panic =>
      simp only [evalStmtAuto?, Option.some.injEq] at h
      subst h; exact .panic Ω
    | brk i =>
      simp only [evalStmtAuto?, Option.some.injEq] at h
      subst h; exact .brk Ω i
    | cont i =>
      simp only [evalStmtAuto?, Option.some.injEq] at h
      subst h; exact .cont Ω i
    | ret =>
      simp only [evalStmtAuto?] at h
      split at h
      · rename_i step _
        split at h
        · rename_i Ω₁ hstep
          exact .reorg (reorg_of_runReorgStep? hstep) (ih h)
        · injection h with hEq; subst hEq; exact .ret Ω
      · injection h with hEq; subst hEq; exact .ret Ω
    | seq s₀ s₁ =>
      simp only [evalStmtAuto?] at h
      split at h <;> try contradiction
      rename_i S₀ hs₀
      exact .seq (ih hs₀) (symEvalCont_of_evalContAuto? (fun _ _ _ h' => ih h') h)
    | assign p rv =>
      simp only [evalStmtAuto?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; subst hEq
        exact symEvalStmt_assign_of_stepAssign? hstep
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | output p =>
      simp only [evalStmtAuto?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; subst hEq
        exact symEvalStmt_output_of_stepOutput? hstep
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | call dest fnName args =>
      simp only [evalStmtAuto?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; subst hEq
        exact symEvalStmt_call_of_stepCall? hstep
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | ite cond s₀ s₁ =>
      simp only [evalStmtAuto?] at h
      split at h
      · rename_i v Ω' hcond
        split at h
        · exact .ifTrue (evalOp_of_evalOp? hcond) (ih h)
        · exact .ifFalse (evalOp_of_evalOp? hcond) (ih h)
        · split at h <;> try contradiction
          rename_i σ hstrip
          split at h <;> try contradiction
          rename_i S₀ S₁ hs₀ hs₁
          injection h with hEq; subst hEq
          have hs₀' := ih hs₀
          have hs₁' := ih hs₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact .ifSymbolic (evalOp_of_evalOp? hcond) hstrip hs₀' hs₁'
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | matchSum p s₀ s₁ =>
      simp only [evalStmtAuto?] at h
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
          rename_i S₀ S₁ hs₀ hs₁
          injection h with hEq; subst hEq
          have hs₀' := ih hs₀
          have hs₁' := ih hs₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact .matchSymbolic (readPlace_of_readPlace? hrd) hstrip
            (State.freshSym_of_hasSym_false hfresh.1)
            (State.freshSym_of_hasSym_false hfresh.2)
            hs₀' hs₁'
        · split at h <;> try contradiction
          split at h <;> try contradiction
          rename_i Ω₁ hreorg
          exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | loop body =>
      simp only [evalStmtAuto?] at h
      split at h <;> try contradiction
      rename_i p ℓ_cur v₀ _
      split at h <;> try contradiction
      rename_i Ω_inv hinit
      split at h <;> try contradiction
      rename_i S_body hbody
      split at h <;> try contradiction
      rename_i hcont_ok
      refine .loopFixpoint (S_exit := S_body.filter (fun (r, _) => r != Outcome.cont 0))
        (stateRel_of_runStateRelSteps? hinit)
        (ih hbody)
        (by
          intro r Ω' hmem
          by_cases hr : (r == Outcome.cont 0)
          · have hr_eq : r = Outcome.cont 0 := eq_of_beq hr
            subst hr_eq
            have hmem_cont : (Outcome.cont 0, Ω') ∈ S_body.filter (fun (r, _) => r == Outcome.cont 0) :=
              List.mem_filter.mpr ⟨hmem, by simp⟩
            have hrel := List.all_eq_true.mp hcont_ok (Outcome.cont 0, Ω') hmem_cont
            exact Or.inl ⟨rfl, stateRel_of_checkStateRelToTarget hrel⟩
          · have hr_bne : (r != Outcome.cont 0) = Bool.true := by
              simp only [bne, hr, Bool.not_false]
            exact Or.inr (List.mem_filter.mpr ⟨hmem, hr_bne⟩))
        (by
          intro r Ω' hmem
          exact (List.mem_filter.mp hmem).1)
        (symEvalLoopCont_of_evalLoopContAuto? h)

/-! ## Join-Enabled Multi-Statement Evaluator (`evalStmtJoinAuto?`) -/

/-- Join two singleton `.unit` branch outcomes `[(.unit, Ω₀)]` and `[(.unit, Ω₁)]`
    via `joinAndCollapse?` (Theorem 5.1), failing (`none`) if join or collapse fails. -/
def joinSingletonUnitBranches? (S₀ S₁ : List (Outcome × State)) : Option (List (Outcome × State)) :=
  match S₀, S₁ with
  | [(.unit, Ω₀)], [(.unit, Ω₁)] =>
    match joinAndCollapse? Ω₀ Ω₁ with
    | some Ω_joined => some [(.unit, Ω_joined)]
    | none => none
  | _, _ => some (S₀ ++ S₁)

theorem symEvalStmt_of_joinSingletonUnitBranches? {prog : Prog} {Ω : State} {s : Stmt}
    {S₀ S₁ S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s (S₀ ++ S₁))
    (hj : joinSingletonUnitBranches? S₀ S₁ = some S) :
    SymEvalStmt prog Ω s S := by
  unfold joinSingletonUnitBranches? at hj
  split at hj
  · rename_i Ω₀ Ω₁
    cases hjc : joinAndCollapse? Ω₀ Ω₁ with
    | none => rw [hjc] at hj; contradiction
    | some Ω_joined =>
      rw [hjc] at hj
      injection hj with hEq; subst hEq
      have ⟨hrel₀, hrel₁⟩ := stateRel_of_joinAndCollapse? hjc
      refine .join heval ?_ ?_
      · intro r Ω_b hmem
        simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Ω_joined, by simp, hrel₀⟩
        · exact ⟨Ω_joined, by simp, hrel₁⟩
      · intro r Ω_t hmem
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨Ω₀, by simp, hrel₀⟩
  · injection hj with hEq; subst hEq; exact heval

/-- Multi-path symbolic statement evaluator that joins & collapses singleton `.unit` branches
    at symbolic `if` statements via `joinAndCollapse?` (`JoinState` + `CollapseStar` + `SymEvalStmt.join`). -/
def evalStmtJoinAuto? (fixedAbs : List AbsId) : Nat → Prog → State → Stmt → Option (List (Outcome × State))
  | 0, _, _, _ => none
  | fuel + 1, prog, Ω, s =>
    match s with
    | .skip => some [(.unit, Ω)]
    | .panic => some [(.panic, Ω)]
    | .brk i => some [(.brk i, Ω)]
    | .cont i => some [(.cont i, Ω)]
    | .ret =>
      match pickReorgForStmt? fixedAbs Ω .ret with
      | some step =>
        match runReorgStep? Ω step with
        | some Ω₁ => evalStmtJoinAuto? fixedAbs fuel prog Ω₁ .ret
        | none => some [(.ret, Ω)]
      | none => some [(.ret, Ω)]
    | .seq s₀ s₁ =>
      match evalStmtJoinAuto? fixedAbs fuel prog Ω s₀ with
      | some S₀ => evalContAuto? (evalStmtJoinAuto? fixedAbs fuel prog) S₀ s₁
      | none => none
    | .assign p rv =>
      match stepAssign? Ω p rv with
      | some Ω' => some [(.unit, Ω')]
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.assign p rv) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtJoinAuto? fixedAbs fuel prog Ω₁ (.assign p rv)
          | none => none
        | none => none
    | .output p =>
      match stepOutput? Ω p with
      | some Ω' => some [(.unit, Ω')]
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.output p) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtJoinAuto? fixedAbs fuel prog Ω₁ (.output p)
          | none => none
        | none => none
    | .call dest fnName args =>
      match stepCall? prog Ω dest fnName args with
      | some Ω' => some [(.unit, Ω')]
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.call dest fnName args) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtJoinAuto? fixedAbs fuel prog Ω₁ (.call dest fnName args)
          | none => none
        | none => none
    | .ite cond s₀ s₁ =>
      match evalOp? Ω Ω.nextSym cond with
      | some (v, Ω') =>
        match v with
        | .lit (.bool Bool.true) => evalStmtJoinAuto? fixedAbs fuel prog Ω' s₀
        | .lit (.bool Bool.false) => evalStmtJoinAuto? fixedAbs fuel prog Ω' s₁
        | _ =>
          match v.stripLoans with
          | .sym σ .bool =>
            match evalStmtJoinAuto? fixedAbs fuel prog (Ω'.substSymFast σ .true) s₀,
                  evalStmtJoinAuto? fixedAbs fuel prog (Ω'.substSymFast σ .false) s₁ with
            | some S₀, some S₁ => joinSingletonUnitBranches? S₀ S₁
            | _, _ => none
          | _ => none
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.ite cond s₀ s₁) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtJoinAuto? fixedAbs fuel prog Ω₁ (.ite cond s₀ s₁)
          | none => none
        | none => none
    | .matchSum p s₀ s₁ =>
      match readPlace? Ω .imm p with
      | some v =>
        match v.stripLoans with
        | .left _ _ => evalStmtJoinAuto? fixedAbs fuel prog Ω s₀
        | .right _ _ => evalStmtJoinAuto? fixedAbs fuel prog Ω s₁
        | .sym σ (.sum τ₀ τ₁) =>
          let σ₀ := Ω.nextSym
          let σ₁ := Ω.nextSym + 1
          if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ then
            match evalStmtJoinAuto? fixedAbs fuel prog (Ω.substSymFast σ (.left (.sym σ₀ τ₀) τ₁)) s₀,
                  evalStmtJoinAuto? fixedAbs fuel prog (Ω.substSymFast σ (.right (.sym σ₁ τ₁) τ₀)) s₁ with
            | some S₀, some S₁ => joinSingletonUnitBranches? S₀ S₁
            | _, _ => none
          else none
        | _ =>
          match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) with
          | some step =>
            match runReorgStep? Ω step with
            | some Ω₁ => evalStmtJoinAuto? fixedAbs fuel prog Ω₁ (.matchSum p s₀ s₁)
            | none => none
          | none => none
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtJoinAuto? fixedAbs fuel prog Ω₁ (.matchSum p s₀ s₁)
          | none => none
        | none => none
    | .loop body => evalStmtAuto? fixedAbs (fuel + 1) prog Ω (.loop body)

theorem symEvalStmt_of_evalStmtJoinAuto? {fixedAbs : List AbsId} {fuel : Nat} {prog : Prog} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)}
    (h : evalStmtJoinAuto? fixedAbs fuel prog Ω s = some S := by decide) :
    SymEvalStmt prog Ω s S := by
  induction fuel generalizing Ω s S with
  | zero => simp [evalStmtJoinAuto?] at h
  | succ fuel ih =>
    cases s with
    | skip =>
      simp only [evalStmtJoinAuto?, Option.some.injEq] at h
      subst h; exact .skip Ω
    | panic =>
      simp only [evalStmtJoinAuto?, Option.some.injEq] at h
      subst h; exact .panic Ω
    | brk i =>
      simp only [evalStmtJoinAuto?, Option.some.injEq] at h
      subst h; exact .brk Ω i
    | cont i =>
      simp only [evalStmtJoinAuto?, Option.some.injEq] at h
      subst h; exact .cont Ω i
    | ret =>
      simp only [evalStmtJoinAuto?] at h
      split at h
      · rename_i step _
        split at h
        · rename_i Ω₁ hstep
          exact .reorg (reorg_of_runReorgStep? hstep) (ih h)
        · injection h with hEq; subst hEq; exact .ret Ω
      · injection h with hEq; subst hEq; exact .ret Ω
    | seq s₀ s₁ =>
      simp only [evalStmtJoinAuto?] at h
      split at h <;> try contradiction
      rename_i S₀ hs₀
      exact .seq (ih hs₀) (symEvalCont_of_evalContAuto? (fun _ _ _ h' => ih h') h)
    | assign p rv =>
      simp only [evalStmtJoinAuto?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; subst hEq
        exact symEvalStmt_assign_of_stepAssign? hstep
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | output p =>
      simp only [evalStmtJoinAuto?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; subst hEq
        exact symEvalStmt_output_of_stepOutput? hstep
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | call dest fnName args =>
      simp only [evalStmtJoinAuto?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; subst hEq
        exact symEvalStmt_call_of_stepCall? hstep
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | ite cond s₀ s₁ =>
      simp only [evalStmtJoinAuto?] at h
      split at h
      · rename_i v Ω' hcond
        split at h
        · exact .ifTrue (evalOp_of_evalOp? hcond) (ih h)
        · exact .ifFalse (evalOp_of_evalOp? hcond) (ih h)
        · split at h <;> try contradiction
          rename_i σ hstrip
          split at h <;> try contradiction
          rename_i S₀ S₁ hs₀ hs₁
          have hs₀' := ih hs₀
          have hs₁' := ih hs₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact symEvalStmt_of_joinSingletonUnitBranches? (.ifSymbolic (evalOp_of_evalOp? hcond) hstrip hs₀' hs₁') h
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | matchSum p s₀ s₁ =>
      simp only [evalStmtJoinAuto?] at h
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
          rename_i S₀ S₁ hs₀ hs₁
          have hs₀' := ih hs₀
          have hs₁' := ih hs₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact symEvalStmt_of_joinSingletonUnitBranches?
            (.matchSymbolic (readPlace_of_readPlace? hrd) hstrip
              (State.freshSym_of_hasSym_false hfresh.1)
              (State.freshSym_of_hasSym_false hfresh.2)
              hs₀' hs₁') h
        · split at h <;> try contradiction
          split at h <;> try contradiction
          rename_i Ω₁ hreorg
          exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | loop body =>
      simp only [evalStmtJoinAuto?] at h
      exact symEvalStmt_of_evalStmtAuto? h

end LeanDev.LLBCSharp
