import LeanDev.Examples.Utils.JoinCollapse

namespace LeanDev.LLBCSharp

/-! ## Computable `SymEvalStmt` & Modular Call (`InstSig`) Helpers -/

theorem SymEvalStmt.seq_singleton {prog : Prog} {Ω₀ Ω₁ : State} {s₀ s₁ : Stmt} {S : List (Outcome × State)}
    (h₀ : SymEvalStmt prog Ω₀ s₀ [(.unit, Ω₁)])
    (h₁ : SymEvalStmt prog Ω₁ s₁ S) :
    SymEvalStmt prog Ω₀ (.seq s₀ s₁) S := by
  simpa using SymEvalStmt.seq h₀ (.consUnit h₁ (.nil s₁))

/-- Whether a hole is a top-level environment identifier hole `.id id`. -/
def Hole.isIdHole : Hole → Bool
  | .id _ => Bool.true
  | _ => Bool.false

theorem Hole.ne_id_of_isIdHole_false {h : Hole} (hh : h.isIdHole = Bool.false) :
    ∀ id, h ≠ .id id := by
  cases h <;> simp [Hole.isIdHole] at hh ⊢

/-- Boolean check for the `hty_p` side condition of `SymEvalStmt.assign` / `SymEvalStmt.callSymbolic`:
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

/-- Boolean check for the `hty_bor` side condition of `SymEvalStmt.assign` / `SymEvalStmt.callSymbolic`:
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

/-- Computable single-step assignment `Ω ⊢_{llbc#} p := rv ⇝ [(.unit, Ω')]`. -/
def stepAssign? (Ω : State) (p : Place) (rv : Rval) : Option State :=
  withNat Ω.nextLoan fun ℓ =>
  withNat Ω.nextSym fun σ =>
  match evalRval? Ω ℓ σ rv with
  | some (v, Ω') =>
    match resolvePlace? Ω' .mut p with
    | some h =>
      match Ω'.lookup h, Ω'.update h v with
      | some v_p, some Ω'' =>
        withNat Ω''.nextUnnamed fun u =>
        if v_p.canOverwriteInAssign && (Ω'' (.unnamed u)).isNone &&
           decide (v_p.sizeof = p.ty.sizeof) && decide (v.sizeof = p.ty.sizeof) &&
           Ω.envTypesPreserved Ω' &&
           decide (EqUpToRegions (stateValTy Ω' v) p.ty) &&
           checkAssignTyP Ω' v_p h p.ty &&
           checkAssignTyBor h v v_p then
          some (Ω''.set (.unnamed u) v_p)
        else none
      | _, _ => none
    | none => none
  | none => none

theorem symEvalStmt_assign_of_stepAssign? {prog : Prog} {Ω Ω' : State} {p : Place} {rv : Rval}
    (h : stepAssign? Ω p rv = some Ω' := by decide) :
    SymEvalStmt prog Ω (.assign p rv) [(.unit, Ω')] := by
  simp only [stepAssign?, withNat_eq] at h
  split at h <;> try contradiction
  rename_i v Ω₁ hrv
  split at h <;> try contradiction
  rename_i h_hole hres
  split at h <;> try contradiction
  rename_i v_p Ω₂ hlook hupd
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hover, hfresh⟩, hsz_p⟩, hsz_v⟩, htys⟩, hty_v⟩, hty_p⟩, hty_bor⟩
  injection h with hEq; subst hEq
  exact .assign (evalRval_of_evalRval? hrv) (resolvePlace_of_resolvePlace? hres) hlook hover hupd
    (Option.isNone_iff_eq_none.mp hfresh) hsz_p hsz_v htys hty_v
    (stripRefs_eq_of_checkAssignTyP hty_p) (eqUpToRegions_of_checkAssignTyBor hty_bor)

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

private theorem imp_false_of_or_not {a b : Bool} (hc : (a || !b) = Bool.true) :
    a = Bool.false → b = Bool.false := by
  intro ha
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
  rcases hc with h | h
  · rw [ha] at h; cases h
  · exact h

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
           argVals.all (fun v => v_out.disjointLoans v) &&
           Ω₀.envTypesPreserved Ω_n &&
           decide (∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions) &&
           (fd.params.any (fun (_, τ) => τ.hasMutBorrows) || !fd.retTy.hasMutBorrows) then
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
                 decide (v_p.sizeof = dest.ty.sizeof) && decide (v_out.sizeof = dest.ty.sizeof) &&
                 decide (EqUpToRegions (stateValTy Ω_abs v_out) dest.ty) &&
                 checkAssignTyP Ω_abs v_p h dest.ty &&
                 checkAssignTyBor h v_out v_p then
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
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond₁
  rcases hcond₁ with ⟨⟨⟨⟨⟨⟨⟨hfreshAbs, htyped⟩, hinSome⟩, hshrOk⟩, hdisjOut⟩, htys_args⟩, hret_regs⟩, hret_noMut⟩
  split at h <;> try contradiction
  rename_i h_hole hres
  split at h <;> try contradiction
  rename_i v_p Ω' hlook hupd
  split at h <;> try contradiction
  rename_i hcond₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond₂
  rcases hcond₂ with ⟨⟨⟨⟨⟨⟨hover, hfreshAnon⟩, hsz_p⟩, hsz_v⟩, hty_out⟩, hty_p⟩, hty_bor⟩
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
    (Option.isNone_iff_eq_none.mp hfreshAnon) hsz_p hsz_v htys_args hret_regs
    (imp_false_of_or_not hret_noMut) hty_out
    (stripRefs_eq_of_checkAssignTyP hty_p) (eqUpToRegions_of_checkAssignTyBor hty_bor)

/-! ## Automatic Reorganization Heuristic and Multi-Statement Evaluator (`evalStmtAuto?`) -/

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

/-- Fold `joinAndCollapse?` across a non-empty list of states `Ω₀ :: rest`,
    returning `some Ω_joined` if every pairwise join succeeds. -/
def joinStateList? (Ω₀ : State) : List State → Option State
  | [] => some Ω₀
  | Ω₁ :: rest =>
    match joinAndCollapse? Ω₀ Ω₁ with
    | some Ω₀₁ => joinStateList? Ω₀₁ rest
    | none => none

theorem stateRel_of_joinStateList? {Ω₀ : State} {rest : List State} {Ω_joined : State}
    (h : joinStateList? Ω₀ rest = some Ω_joined) :
    StateRel Ω₀ Ω_joined ∧ ∀ Ω' ∈ rest, StateRel Ω' Ω_joined := by
  induction rest generalizing Ω₀ with
  | nil =>
    simp only [joinStateList?, Option.some.injEq] at h
    subst h
    exact ⟨StateRel.refl Ω₀, by intro _ hmem; cases hmem⟩
  | cons Ω₁ tl ih =>
    simp only [joinStateList?] at h
    split at h <;> try contradiction
    rename_i Ω₀₁ hjc
    have ⟨hrel₀, hrel₁⟩ := stateRel_of_joinAndCollapse? hjc
    have ⟨hrel₀₁, hrel_tl⟩ := ih h
    refine ⟨StateRel.trans hrel₀ hrel₀₁, ?_⟩
    intro Ω' hmem
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact StateRel.trans hrel₁ hrel₀₁
    · exact hrel_tl Ω' htl

/-- Extract all `.unit`-outcome states from `S`. -/
def unitStates (S : List (Outcome × State)) : List State :=
  (S.filter (fun p => p.1 == Outcome.unit)).map Prod.snd

/-- Extract all non-`.unit`-outcome branches from `S`. -/
def nonUnitBranches (S : List (Outcome × State)) : List (Outcome × State) :=
  S.filter (fun p => p.1 != Outcome.unit)

/-- Find the loan ID `ℓ` of the first borrow (`borrow^m ℓ _`, `borrow^s ℓ`, `borrow^r ℓ`) in `v`. -/
def Val.firstBorrowLoan? : Val → Option Loan
  | .borrowMut ℓ _ | .borrowShr ℓ _ | .borrowRes ℓ _ => some ℓ
  | .left v _ | .right v _ | .loanShr _ v => v.firstBorrowLoan?
  | .pair v₀ v₁ => v₀.firstBorrowLoan?.orElse (fun _ => v₁.firstBorrowLoan?)
  | .lit _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => none

/-- Find the first loan (`loan^m` or `loan^s`) occurring strictly inside a `.borrowMut _ w` subvalue of `v`. -/
def Val.firstLoanInsideBorrowMut? : Val → Option Loan
  | .borrowMut _ w => w.firstLoan?
  | .left v _ | .right v _ | .loanShr _ v => v.firstLoanInsideBorrowMut?
  | .pair v₀ v₁ => v₀.firstLoanInsideBorrowMut?.orElse (fun _ => v₁.firstLoanInsideBorrowMut?)
  | _ => none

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

/-- Iteratively apply `pickStep?` via `runReorgStep?` up to `fuel` steps, returning the final state. -/
def runPostReorgLoop (pickStep? : State → Option ReorgStep) : Nat → State → State
  | 0, Ω => Ω
  | fuel + 1, Ω =>
    match pickStep? Ω with
    | some step =>
      match runReorgStep? Ω step with
      | some Ω₁ => runPostReorgLoop pickStep? fuel Ω₁
      | none => Ω
    | none => Ω

theorem reorg_runPostReorgLoop (pickStep? : State → Option ReorgStep) (fuel : Nat) (Ω : State) :
    Reorg .llbcSharp Ω (runPostReorgLoop pickStep? fuel Ω) := by
  induction fuel generalizing Ω with
  | zero => exact .none Ω
  | succ fuel ih =>
    simp only [runPostReorgLoop]
    split
    · split
      · rename_i step _ Ω₁ hstep
        exact .seq (reorg_of_runReorgStep? hstep) (ih Ω₁)
      · exact .none Ω
    · exact .none Ω

/-- Apply a total reorganization function `f : Outcome → State → State` to every branch in `S₀`. -/
def postReorgOutcomes (f : Outcome → State → State) (S₀ : List (Outcome × State)) :
    List (Outcome × State) :=
  S₀.map (fun (r, Ω₀) => (r, f r Ω₀))

theorem symEvalStmt_of_postReorgOutcomes {prog : Prog} {Ω : State} {s : Stmt}
    {S₀ : List (Outcome × State)} {f : Outcome → State → State}
    (heval : SymEvalStmt prog Ω s S₀)
    (hf : ∀ r Ω₀, Reorg .llbcSharp Ω₀ (f r Ω₀)) :
    SymEvalStmt prog Ω s (postReorgOutcomes f S₀) := by
  refine .postReorg heval ?_ ?_
  · intro r Ω₀ hmem
    exact ⟨f r Ω₀, List.mem_map_of_mem hmem, hf r Ω₀⟩
  · intro r Ω₁ hmem
    obtain ⟨⟨r', Ω₀⟩, hmem₀, hEq⟩ := List.mem_map.mp hmem
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨Ω₀, hmem₀, hf _ Ω₀⟩

/-- Post-reorganize `.unit` branch outcomes prior to joining by ending borrows in variables that are `.bot`
    on another branch, dead shared/reserved borrows in `.unnamed`, and orphaned shared loans. -/
def postReorgForJoin (fixedAbs : List AbsId) (S₀ : List (Outcome × State)) : List (Outcome × State) :=
  let uStates := unitStates S₀
  let botVars := uStates.flatMap State.botVars
  let firstLoans := match uStates with | Ω₀ :: _ => Ω₀.allLoansInNamedVars | [] => []
  let commonLoans := firstLoans.filter (fun ℓ => uStates.all (fun Ω_u => Ω_u.hasLoan ℓ && !Ω_u.hasBorrowShrRes ℓ))
  postReorgOutcomes
    (fun r Ω =>
      if r == Outcome.unit then
        runPostReorgLoop (pickPostReorgStep? fixedAbs botVars commonLoans) 10 Ω
      else Ω)
    S₀

theorem symEvalStmt_of_postReorgForJoin {prog : Prog} {fixedAbs : List AbsId}
    {Ω : State} {s : Stmt} {S₀ : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S₀) :
    SymEvalStmt prog Ω s (postReorgForJoin fixedAbs S₀) := by
  unfold postReorgForJoin
  apply symEvalStmt_of_postReorgOutcomes heval
  intro r Ω₀
  split
  · exact reorg_runPostReorgLoop _ 10 Ω₀
  · exact .none Ω₀

/-- Post-reorganize `.cont 0` loop-body outcomes prior to loop-invariant checking/widening by ending
    borrows in variables that were `.bot` at loop entry `Ω₀`, dead shared/reserved borrows in `.unnamed`,
    and orphaned shared loans. -/
def postReorgForLoopBody (fixedAbs : List AbsId) (Ω₀ : State) (S_body : List (Outcome × State)) :
    List (Outcome × State) :=
  let botVars := Ω₀.botVars
  let keepLoans := Ω₀.allLoansInNamedVars.filter (fun ℓ => !Ω₀.hasBorrowShrRes ℓ)
  postReorgOutcomes
    (fun r Ω =>
      if r == Outcome.cont 0 then
        runPostReorgLoop (pickPostReorgStep? fixedAbs botVars keepLoans) 10 Ω
      else Ω)
    S_body

theorem symEvalStmt_of_postReorgForLoopBody {prog : Prog} {fixedAbs : List AbsId}
    {Ω₀ Ω_inv : State} {body : Stmt} {S_body : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω_inv body S_body) :
    SymEvalStmt prog Ω_inv body (postReorgForLoopBody fixedAbs Ω₀ S_body) := by
  unfold postReorgForLoopBody
  apply symEvalStmt_of_postReorgOutcomes heval
  intro r Ω_b
  split
  · exact reorg_runPostReorgLoop _ 10 Ω_b
  · exact .none Ω_b

private theorem mem_unitStates {S : List (Outcome × State)} {Ω : State}
    (h : (Outcome.unit, Ω) ∈ S) : Ω ∈ unitStates S := by
  unfold unitStates
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨h, by simp⟩)

private theorem of_mem_unitStates {S : List (Outcome × State)} {Ω : State}
    (h : Ω ∈ unitStates S) : (Outcome.unit, Ω) ∈ S := by
  unfold unitStates at h
  obtain ⟨⟨r, Ω'⟩, hmem_f, rfl⟩ := List.mem_map.mp h
  obtain ⟨hmem, hr⟩ := List.mem_filter.mp hmem_f
  simp only [beq_iff_eq] at hr
  subst hr
  exact hmem

private theorem mem_nonUnitBranches {S : List (Outcome × State)} {r : Outcome} {Ω : State}
    (h : (r, Ω) ∈ S) (hne : r ≠ Outcome.unit) : (r, Ω) ∈ nonUnitBranches S := by
  unfold nonUnitBranches
  exact List.mem_filter.mpr ⟨h, bne_iff_ne.mpr hne⟩

private theorem of_mem_nonUnitBranches {S : List (Outcome × State)} {r : Outcome} {Ω : State}
    (h : (r, Ω) ∈ nonUnitBranches S) : (r, Ω) ∈ S :=
  (List.mem_filter.mp h).1

/-- Try joining all `.unit` outcomes in `S₀` without post-reorganization, returning `some S_joined`
    if there are at least 2 `.unit` branches and `joinStateList?` succeeds. -/
def joinUnitOutcomesRaw? (S₀ : List (Outcome × State)) : Option (List (Outcome × State)) :=
  match unitStates S₀ with
  | Ω₀ :: Ω₁ :: rest =>
    match joinStateList? Ω₀ (Ω₁ :: rest) with
    | some Ω_joined => some ((.unit, Ω_joined) :: nonUnitBranches S₀)
    | none => none
  | _ => none

theorem symEvalStmt_of_joinUnitOutcomesRaw? {prog : Prog} {Ω : State} {s : Stmt}
    {S₀ S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S₀)
    (h : joinUnitOutcomesRaw? S₀ = some S) :
    SymEvalStmt prog Ω s S := by
  unfold joinUnitOutcomesRaw? at h
  cases hu : unitStates S₀ with
  | nil => simp [hu] at h
  | cons Ω₀ tl =>
    cases tl with
    | nil => simp [hu] at h
    | cons Ω₁ rest =>
      simp only [hu] at h
      cases hj : joinStateList? Ω₀ (Ω₁ :: rest) with
      | none => simp [hj] at h
      | some Ω_joined =>
        simp only [hj, Option.some.injEq] at h
        subst h
        have ⟨hrel₀, hrel_rest⟩ := stateRel_of_joinStateList? hj
        refine .join heval ?_ ?_
        · intro r Ω_b hmem
          by_cases hr : r = Outcome.unit
          · subst hr
            have hmem_u : Ω_b ∈ Ω₀ :: Ω₁ :: rest := hu ▸ mem_unitStates hmem
            rcases List.mem_cons.mp hmem_u with rfl | htl
            · exact ⟨Ω_joined, List.mem_cons_self, hrel₀⟩
            · exact ⟨Ω_joined, List.mem_cons_self, hrel_rest Ω_b htl⟩
          · exact ⟨Ω_b, List.mem_cons_of_mem _ (mem_nonUnitBranches hmem hr), StateRel.refl Ω_b⟩
        · intro r Ω_t hmem
          rcases List.mem_cons.mp hmem with hhead | htl
          · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
            have hmem₀ : Ω₀ ∈ unitStates S₀ := by rw [hu]; exact List.mem_cons_self
            exact ⟨Ω₀, of_mem_unitStates hmem₀, hrel₀⟩
          · exact ⟨Ω_t, of_mem_nonUnitBranches htl, StateRel.refl Ω_t⟩

/-- Post-reorganize `.unit` outcomes via `postReorgForJoin` (`SymEvalStmt.postReorg`) and fold
    `joinAndCollapse?` over them (`SymEvalStmt.join`), falling back to raw join or `S₀` if needed. -/
def joinUnitOutcomes (fixedAbs : List AbsId := []) (S₀ : List (Outcome × State)) : List (Outcome × State) :=
  match S₀ with
  | [] | [_] => S₀
  | _ :: _ :: _ =>
    match joinUnitOutcomesRaw? (postReorgForJoin fixedAbs S₀) with
    | some S_joined => S_joined
    | none =>
      match joinUnitOutcomesRaw? S₀ with
      | some S_joined_raw => S_joined_raw
      | none => S₀

theorem symEvalStmt_of_joinUnitOutcomes {prog : Prog} {fixedAbs : List AbsId} {Ω : State} {s : Stmt}
    {S₀ : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S₀) :
    SymEvalStmt prog Ω s (joinUnitOutcomes fixedAbs S₀) := by
  unfold joinUnitOutcomes
  split
  · exact heval
  · exact heval
  · split
    · rename_i S_joined hj
      exact symEvalStmt_of_joinUnitOutcomesRaw? (symEvalStmt_of_postReorgForJoin heval) hj
    · split
      · rename_i S_joined_raw hj_raw
        exact symEvalStmt_of_joinUnitOutcomesRaw? heval hj_raw
      · exact heval

/-- Whether any branch in `S` exits early or jumps to a loop (`brk`, `cont`, `ret`). -/
def hasEarlyExitOrJump (S : List (Outcome × State)) : Bool :=
  S.any (fun (r, _) => match r with | .brk _ | .cont _ | .ret => Bool.true | _ => Bool.false)

/-- Join `.unit` outcomes across `S₀ ++ S₁` when no branch in `S₀ ++ S₁` produces `brk`, `cont`, or `ret`
    (matching Aeneas `InterpStatements.ml`). -/
def joinBranchesIfNoExit (fixedAbs : List AbsId := []) (S₀ S₁ : List (Outcome × State)) : List (Outcome × State) :=
  if hasEarlyExitOrJump (S₀ ++ S₁) then S₀ ++ S₁ else joinUnitOutcomes fixedAbs (S₀ ++ S₁)

theorem symEvalStmt_of_joinBranchesIfNoExit {prog : Prog} {fixedAbs : List AbsId} {Ω : State} {s : Stmt}
    {S₀ S₁ : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s (S₀ ++ S₁)) :
    SymEvalStmt prog Ω s (joinBranchesIfNoExit fixedAbs S₀ S₁) := by
  unfold joinBranchesIfNoExit
  split
  · exact heval
  · exact symEvalStmt_of_joinUnitOutcomes heval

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

/-- Check whether `StateRel Ω Ω_target` holds either directly via `steps` or via `clearVarsToTargetBotSteps`
    followed by `joinAndCollapse? Ω_cleared Ω_target` and `solveStateRelSteps Ω_joined Ω_target`. -/
def checkStateRelWithJoin (Ω : State) (steps : List StateRelStep) (Ω_target : State) : Bool :=
  if checkStateRelToTarget Ω steps Ω_target then Bool.true
  else
    match runStateRelSteps? Ω (clearVarsToTargetBotSteps Ω_target Ω) with
    | some Ω_cleared =>
      match joinAndCollapse? Ω_cleared Ω_target with
      | some Ω_joined =>
        checkStateRelToTarget Ω_joined (solveStateRelSteps Ω_joined Ω_target) Ω_target
      | none => Bool.false
    | none => Bool.false

theorem stateRel_of_checkStateRelWithJoin {Ω : State} {steps : List StateRelStep} {Ω_target : State}
    (h : checkStateRelWithJoin Ω steps Ω_target = Bool.true) :
    StateRel Ω Ω_target := by
  unfold checkStateRelWithJoin at h
  split at h
  · rename_i hdirect
    exact stateRel_of_checkStateRelToTarget hdirect
  · split at h <;> try contradiction
    rename_i Ω_cleared hclear
    split at h <;> try contradiction
    rename_i Ω_joined hjoin
    exact StateRel.trans (stateRel_of_runStateRelSteps? hclear)
      (StateRel.trans (stateRel_of_joinAndCollapse? hjoin).1
        (stateRel_of_checkStateRelToTarget h))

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
  if !fastSteps.isEmpty && checkStateRelToTarget Ω_body fastSteps Ω_inv then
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
            !fastSteps.isEmpty && checkStateRelToTarget Ω_body fastSteps Ω_inv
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
            contStates.all (fun Ω_b => checkStateRelToTarget Ω_b (solveStateRelSteps Ω_b Ω_cand) Ω_cand)
          else
            contStates.all (fun Ω_b => checkStateRelWithJoin Ω_b (solveStateRelSteps Ω_b Ω_cand) Ω_cand)
        if okNow then
          some (Ω_cand, solveStateRelSteps Ω₀ Ω_cand)
        else
          let clearedCont := contStates.map (clearVarsToTargetBot Ω_cand)
          let (Ω_plain, changed) := widenStatePlainList Ω_cand clearedCont
          let tryPlain? :=
            if changed && contStates.all (fun Ω_b => checkStateRelToTarget Ω_b (solveStateRelSteps Ω_b Ω_plain) Ω_plain) then
              match evalBody Ω_plain with
              | some S_plain =>
                let contPlain := (S_plain.filter (fun (r, _) => r == Outcome.cont 0)).map Prod.snd
                if contPlain.all (fun Ω_b => checkStateRelToTarget Ω_b (solveStateRelSteps Ω_b Ω_plain) Ω_plain) then
                  some (Ω_plain, solveStateRelSteps Ω₀ Ω_plain)
                else none
              | none => none
            else none
          tryPlain?.orElse fun _ =>
            match joinStateList? Ω_plain clearedCont with
            | some Ω_next => widen k' Ω_next
            | none => none
  widen iterFuel Ω_start

/-- Symbolic statement evaluator parameterized by `joinBranches` (`true` for borrow-checking via `evalStmtAuto?`,
    `false` only for `TranslateHLLC`'s untrusted continuation-count lookahead `evalStmtUnjoined?`). -/
def evalStmtAutoCore? (joinBranches : Bool) (fixedAbs : List AbsId)
    (fuel : Nat) (prog : Prog) (Ω : State) (s : Stmt) (retVar : Var := "ret") :
    Option (List (Outcome × State)) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match s with
    | .skip => some [(.unit, Ω)]
    | .panic => some [(.panic, Ω)]
    | .brk i => some [(.brk i, Ω)]
    | .cont i => some [(.cont i, Ω)]
    | .ret =>
      match pickReorgForStmt? fixedAbs Ω .ret retVar with
      | some step =>
        match runReorgStep? Ω step with
        | some Ω₁ => evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω₁ .ret retVar
        | none => some [(.ret, Ω)]
      | none => some [(.ret, Ω)]
    | .seq s₀ s₁ =>
      match evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω s₀ retVar with
      | some S₀ => evalContAuto? (fun Ω' s' => evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω' s' retVar) S₀ s₁
      | none => none
    | .assign p rv =>
      match stepAssign? Ω p rv with
      | some Ω' => some [(.unit, Ω')]
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.assign p rv) retVar with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω₁ (.assign p rv) retVar
          | none => none
        | none => none
    | .output p =>
      match stepOutput? Ω p with
      | some Ω' => some [(.unit, Ω')]
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.output p) retVar with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω₁ (.output p) retVar
          | none => none
        | none => none
    | .call dest fnName args =>
      match stepCall? prog Ω dest fnName args with
      | some Ω' => some [(.unit, Ω')]
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.call dest fnName args) retVar with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω₁ (.call dest fnName args) retVar
          | none => none
        | none => none
    | .ite cond s₀ s₁ =>
      match evalOp? Ω Ω.nextSym cond with
      | some (v, Ω') =>
        if Ω.envTypesPreserved Ω' then
          match v with
          | .lit (.bool Bool.true) => evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω' s₀ retVar
          | .lit (.bool Bool.false) => evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω' s₁ retVar
          | _ =>
            match v.stripLoans with
            | .sym σ .bool =>
              match evalStmtAutoCore? joinBranches fixedAbs fuel prog (Ω'.substSymFast σ .true) s₀ retVar,
                    evalStmtAutoCore? joinBranches fixedAbs fuel prog (Ω'.substSymFast σ .false) s₁ retVar with
              | some S₀, some S₁ =>
                some (if joinBranches then joinBranchesIfNoExit fixedAbs S₀ S₁ else S₀ ++ S₁)
              | _, _ => none
            | _ => none
        else none
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.ite cond s₀ s₁) retVar with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω₁ (.ite cond s₀ s₁) retVar
          | none => none
        | none => none
    | .matchSum p s₀ s₁ =>
      match readPlace? Ω .imm p with
      | some v =>
        match v.stripLoans with
        | .left _ _ => evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω s₀ retVar
        | .right _ _ => evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω s₁ retVar
        | .sym σ (.sum τ₀ τ₁) =>
          let σ₀ := Ω.nextSym
          let σ₁ := Ω.nextSym + 1
          if !Ω.hasSym σ₀ && !Ω.hasSym σ₁ then
            match evalStmtAutoCore? joinBranches fixedAbs fuel prog (Ω.substSymFast σ (.left (.sym σ₀ τ₀) τ₁)) s₀ retVar,
                  evalStmtAutoCore? joinBranches fixedAbs fuel prog (Ω.substSymFast σ (.right (.sym σ₁ τ₁) τ₀)) s₁ retVar with
            | some S₀, some S₁ =>
              some (if joinBranches then joinBranchesIfNoExit fixedAbs S₀ S₁ else S₀ ++ S₁)
            | _, _ => none
          else none
        | _ =>
          match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) retVar with
          | some step =>
            match runReorgStep? Ω step with
            | some Ω₁ => evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω₁ (.matchSum p s₀ s₁) retVar
            | none => none
          | none => none
      | none =>
        match pickReorgForStmt? fixedAbs Ω (.matchSum p s₀ s₁) retVar with
        | some step =>
          match runReorgStep? Ω step with
          | some Ω₁ => evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω₁ (.matchSum p s₀ s₁) retVar
          | none => none
        | none => none
    | .loop body =>
      match synthesizeLoopInvariant? fixedAbs
              (fun Ω_c => (evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω_c body retVar).map (postReorgForLoopBody fixedAbs Ω)) Ω with
      | some (Ω_inv, steps_init) =>
        if checkStateRelWithJoin Ω steps_init Ω_inv then
          match evalStmtAutoCore? joinBranches fixedAbs fuel prog Ω_inv body retVar with
          | some S_body_raw =>
            let S_body := postReorgForLoopBody fixedAbs Ω S_body_raw
            let cont_branches := S_body.filter (fun (r, _) => r == Outcome.cont 0)
            let exit_branches := S_body.filter (fun (r, _) => r != Outcome.cont 0)
            let checkContBranch : Outcome × State → Bool := fun (_, Ω_body) =>
              checkStateRelWithJoin Ω_body
                (solveLoopContSteps Ω_inv Ω_body (fastLoopContSteps fixedAbs Ω Ω_inv Ω_body)) Ω_inv
            if cont_branches.all checkContBranch then
              match evalLoopContAuto? exit_branches with
              | some S_exit =>
                some (if joinBranches then joinUnitOutcomes fixedAbs S_exit else S_exit)
              | none => none
            else none
          | none => none
        else none
      | none => none

/-- Multi-path symbolic statement evaluator with automatic reorganization and branch joining. -/
abbrev evalStmtAuto? (fixedAbs : List AbsId) (fuel : Nat) (prog : Prog) (Ω : State) (s : Stmt)
    (retVar : Var := "ret") : Option (List (Outcome × State)) :=
  evalStmtAutoCore? Bool.true fixedAbs fuel prog Ω s retVar

/-- Unjoined lookahead oracle used only by `TranslateHLLC` continuation synthesis
    (since `SymEvalStmtHLLC` duplicates continuations across branches rather than emitting joinpoints). -/
abbrev evalStmtUnjoined? (fixedAbs : List AbsId) (fuel : Nat) (prog : Prog) (Ω : State) (s : Stmt)
    (retVar : Var := "ret") : Option (List (Outcome × State)) :=
  evalStmtAutoCore? Bool.false fixedAbs fuel prog Ω s retVar

theorem symEvalStmt_of_evalStmtAuto? {fixedAbs : List AbsId} {fuel : Nat} {prog : Prog} {Ω : State} {s : Stmt}
    {retVar : Var} {S : List (Outcome × State)}
    (h : evalStmtAuto? fixedAbs fuel prog Ω s retVar = some S := by decide) :
    SymEvalStmt prog Ω s S := by
  induction fuel generalizing Ω s S with
  | zero => simp [evalStmtAuto?, evalStmtAutoCore?] at h
  | succ fuel ih =>
    cases s with
    | skip =>
      simp only [evalStmtAuto?, evalStmtAutoCore?, Option.some.injEq] at h
      subst h; exact .skip Ω
    | panic =>
      simp only [evalStmtAuto?, evalStmtAutoCore?, Option.some.injEq] at h
      subst h; exact .panic Ω
    | brk i =>
      simp only [evalStmtAuto?, evalStmtAutoCore?, Option.some.injEq] at h
      subst h; exact .brk Ω i
    | cont i =>
      simp only [evalStmtAuto?, evalStmtAutoCore?, Option.some.injEq] at h
      subst h; exact .cont Ω i
    | ret =>
      simp only [evalStmtAuto?, evalStmtAutoCore?] at h
      split at h
      · rename_i step _
        split at h
        · rename_i Ω₁ hstep
          exact .reorg (reorg_of_runReorgStep? hstep) (ih h)
        · injection h with hEq; subst hEq; exact .ret Ω
      · injection h with hEq; subst hEq; exact .ret Ω
    | seq s₀ s₁ =>
      simp only [evalStmtAuto?, evalStmtAutoCore?] at h
      split at h <;> try contradiction
      rename_i S₀ hs₀
      exact .seq (ih hs₀) (symEvalCont_of_evalContAuto? (fun _ _ _ h' => ih h') h)
    | assign p rv =>
      simp only [evalStmtAuto?, evalStmtAutoCore?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; subst hEq
        exact symEvalStmt_assign_of_stepAssign? hstep
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | output p =>
      simp only [evalStmtAuto?, evalStmtAutoCore?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; subst hEq
        exact symEvalStmt_output_of_stepOutput? hstep
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | call dest fnName args =>
      simp only [evalStmtAuto?, evalStmtAutoCore?] at h
      split at h
      · rename_i Ω' hstep
        injection h with hEq; subst hEq
        exact symEvalStmt_call_of_stepCall? hstep
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | ite cond s₀ s₁ =>
      simp only [evalStmtAuto?, evalStmtAutoCore?, ↓reduceIte] at h
      split at h
      · rename_i v Ω' hcond
        split at h <;> try contradiction
        rename_i htys
        split at h
        · exact .ifTrue (evalOp_of_evalOp? hcond) (ih h) htys
        · exact .ifFalse (evalOp_of_evalOp? hcond) (ih h) htys
        · split at h <;> try contradiction
          rename_i σ hstrip
          split at h <;> try contradiction
          rename_i S₀ S₁ hs₀ hs₁
          injection h with hEq; subst hEq
          have hs₀' := ih hs₀
          have hs₁' := ih hs₁
          rw [State.substSymFast_eq_substSym] at hs₀' hs₁'
          exact symEvalStmt_of_joinBranchesIfNoExit
            (.ifSymbolic (evalOp_of_evalOp? hcond) hstrip hs₀' hs₁' htys)
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | matchSum p s₀ s₁ =>
      simp only [evalStmtAuto?, evalStmtAutoCore?, ↓reduceIte] at h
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
          exact symEvalStmt_of_joinBranchesIfNoExit
            (.matchSymbolic (readPlace_of_readPlace? hrd) hstrip
              (State.freshSym_of_hasSym_false hfresh.1)
              (State.freshSym_of_hasSym_false hfresh.2)
              hs₀' hs₁')
        · split at h <;> try contradiction
          split at h <;> try contradiction
          rename_i Ω₁ hreorg
          exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
      · split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i Ω₁ hreorg
        exact .reorg (reorg_of_runReorgStep? hreorg) (ih h)
    | loop body =>
      simp only [evalStmtAuto?, evalStmtAutoCore?, ↓reduceIte] at h
      split at h <;> try contradiction
      rename_i Ω_inv steps_init _
      split at h <;> try contradiction
      rename_i hinit
      split at h <;> try contradiction
      rename_i S_body_raw hbody
      split at h <;> try contradiction
      rename_i hcont_ok
      split at h <;> try contradiction
      rename_i S_exit hloopCont
      injection h with hEq; subst hEq
      let S_body := postReorgForLoopBody fixedAbs Ω S_body_raw
      have hloop : SymEvalStmt prog Ω (.loop body) S_exit :=
        .loopFixpoint (S_exit := S_body.filter (fun (r, _) => r != Outcome.cont 0))
          (stateRel_of_checkStateRelWithJoin hinit)
          (symEvalStmt_of_postReorgForLoopBody (ih hbody))
          (by
            intro r Ω' hmem
            by_cases hr : (r == Outcome.cont 0)
            · have hr_eq : r = Outcome.cont 0 := eq_of_beq hr
              subst hr_eq
              have hmem_cont : (Outcome.cont 0, Ω') ∈ S_body.filter (fun (r, _) => r == Outcome.cont 0) :=
                List.mem_filter.mpr ⟨hmem, by simp⟩
              have hrel := List.all_eq_true.mp hcont_ok (Outcome.cont 0, Ω') hmem_cont
              exact Or.inl ⟨rfl, stateRel_of_checkStateRelWithJoin hrel⟩
            · have hr_bne : (r != Outcome.cont 0) = Bool.true := by
                simp only [bne, hr, Bool.not_false]
              exact Or.inr (List.mem_filter.mpr ⟨hmem, hr_bne⟩))
          (by
            intro r Ω' hmem
            exact (List.mem_filter.mp hmem).1)
          (symEvalLoopCont_of_evalLoopContAuto? hloopCont)
      exact symEvalStmt_of_joinUnitOutcomes hloop

end LeanDev.LLBCSharp
