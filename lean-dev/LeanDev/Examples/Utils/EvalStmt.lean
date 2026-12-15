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
    withNat Ω.nextSym fun σ_next =>
    match copyVal? Ω σ_next v with
    | some _ => some Ω
    | none => none
  | none => none

/-- Computable argument list evaluation `EvalArgs .llbcSharp`. -/
def evalArgs? (Ω : State) : List Operand → Option (List Val × State)
  | [] => some ([], Ω)
  | op :: ops =>
    withNat Ω.nextSym fun σ_next =>
    match evalOp? Ω σ_next op with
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
    simp only [evalArgs?, withNat_eq] at h
    split at h <;> try contradiction
    rename_i v Ω₁ hop
    split at h <;> try contradiction
    rename_i vs₁ Ω₂ hops
    injection h with hEq; injection hEq with hvs hΩ; subst hvs hΩ
    exact .cons (evalOp_of_evalOp? hop) (ih hops)

mutual
private theorem llbc_mem_allRegions_of_containsRegion_ty (τ : LLBC.Ty) (r : RegionVar)
    (h : τ.containsRegion r = Bool.true) : r ∈ τ.allRegions := by
  cases τ with
  | bool | int | unit | rawPtr _ => simp [LLBC.Ty.containsRegion] at h
  | unsafeCell τ' =>
    simp only [LLBC.Ty.containsRegion] at h
    exact llbc_mem_allRegions_of_containsRegion_ty τ' r h
  | pair τ₀ τ₁ | sum τ₀ τ₁ =>
    simp only [LLBC.Ty.containsRegion, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · exact List.mem_append_left _ (llbc_mem_allRegions_of_containsRegion_ty τ₀ r h₀)
    · exact List.mem_append_right _ (llbc_mem_allRegions_of_containsRegion_ty τ₁ r h₁)
  | ref ρ' τ' | refMut ρ' τ' =>
    simp only [LLBC.Ty.containsRegion, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h₀
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (llbc_mem_allRegions_of_containsRegion_ty τ' r h₀)
  | adt s =>
    exact llbc_mem_allRegions_of_containsRegion_adt s r h
termination_by sizeOf τ

private theorem llbc_mem_allRegions_of_containsRegion_list (τs : LLBC.TyList) (r : RegionVar)
    (h : τs.containsRegion r = Bool.true) : r ∈ τs.allRegions := by
  cases τs with
  | nil => simp [LLBC.TyList.containsRegion] at h
  | cons hd tl =>
    simp only [LLBC.TyList.containsRegion, Bool.or_eq_true] at h
    simp only [LLBC.TyList.allRegions, List.mem_append]
    rcases h with h₀ | h₁
    · exact Or.inl (llbc_mem_allRegions_of_containsRegion_ty hd r h₀)
    · exact Or.inr (llbc_mem_allRegions_of_containsRegion_list tl r h₁)
termination_by sizeOf τs

private theorem llbc_mem_allRegions_of_containsRegion_adt (s : LLBC.AdtSpec) (r : RegionVar)
    (h : s.containsRegion r = Bool.true) : r ∈ s.allRegions := by
  cases s with
  | mk _ args _ _ _ rs _ =>
    simp only [LLBC.AdtSpec.containsRegion, Bool.or_eq_true, List.contains_eq_mem,
      decide_eq_true_eq] at h
    simp only [LLBC.AdtSpec.allRegions, List.mem_append]
    rcases h with hr | ha
    · exact Or.inl hr
    · exact Or.inr (llbc_mem_allRegions_of_containsRegion_list args r ha)
termination_by sizeOf s
end

private theorem mem_allRegions_of_containsRegion {τ : Ty} {r : RegionVar}
    (h : τ.containsRegion r = Bool.true) : r ∈ τ.allRegions := by
  induction τ with
  | bool | int | unit | rawPtr _ => simp [Ty.containsRegion] at h
  | unsafeCell _ ih =>
    simp only [Ty.containsRegion] at h
    exact ih h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · exact List.mem_append_left _ (ih₀ h₀)
    · exact List.mem_append_right _ (ih₁ h₁)
  | ref ρ' _ ih | refMut ρ' _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h₀
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h₀)
  | adt s =>
    exact llbc_mem_allRegions_of_containsRegion_adt s r h

/-- Whether `τ` contains a shared reference `&'r τ'` whose pointee can be unfolded (`sharedNested`),
    which is the only case where `projInput?` / `projInputNested?` inspects `Ω`. -/
def Ty.hasUnfoldableRef : Ty → Bool
  | .pair τ₀ τ₁ => τ₀.hasUnfoldableRef || τ₁.hasUnfoldableRef
  | .sum τ₀ τ₁ => τ₀.hasUnfoldableRef || τ₁.hasUnfoldableRef
  | .ref _ τ₀ => (τ₀.hasBorrows && τ₀.canUnfoldShared) || τ₀.hasUnfoldableRef
  | .refMut _ τ₀ => τ₀.hasUnfoldableRef
  | _ => Bool.false

/-- Computable `ProjInput Ω ρ v τ`. -/
def projInput? (Ω : State) (ρ : RegionVar) :
    Val → Ty → Option (List Val × List AbsProj)
  | v, .pair τ₀ τ₁ =>
    if !(.pair τ₀ τ₁ : Ty).containsRegion ρ then some ([], [])
    else match v with
    | .pair v₀ v₁ =>
      match projInput? Ω ρ v₀ τ₀, projInput? Ω ρ v₁ τ₁ with
      | some (vs₀, ps₀), some (vs₁, ps₁) => some (vs₀ ++ vs₁, ps₀ ++ ps₁)
      | _, _ => none
    | _ => none
  | v, .sum τ₀ τ₁ =>
    if !(.sum τ₀ τ₁ : Ty).containsRegion ρ then some ([], [])
    else match v with
    | .left v₀ τ₁' =>
      if decide (EqUpToRegions τ₁' τ₁) && (giveBackDataTy? [ρ] (.sum τ₀ τ₁)).isNone then
        projInput? Ω ρ v₀ τ₀
      else none
    | .right v₁ τ₀' =>
      if decide (EqUpToRegions τ₀' τ₀) && (giveBackDataTy? [ρ] (.sum τ₀ τ₁)).isNone then
        projInput? Ω ρ v₁ τ₁
      else none
    | .symB σ τ_sv =>
      if (.sum τ₀ τ₁ : Ty).flatMut && decide (EqUpToRegions τ_sv (.sum τ₀ τ₁)) &&
         (.sum τ₀ τ₁ : Ty).noRefInRef then
        some ([], [.projBorrows σ (.sum τ₀ τ₁) [ρ]])
      else none
    | _ => none
  | v, .ref ρ' τ' =>
    if !(.ref ρ' τ' : Ty).containsRegion ρ then some ([], [])
    else match v with
    | .borrowShr ℓ τ_b =>
      if ρ' == ρ && !τ'.hasBorrows && τ_b == τ' then
        some ([.borrowShr ℓ τ'], [])
      else if τ'.hasBorrows && τ'.canUnfoldShared && decide (EqUpToRegions τ_b τ') then
        match Ω.findSharedLoanVal? ℓ with
        | some v_shr =>
          (projInput? Ω ρ v_shr τ').map fun (vals_in, projs_in) =>
            ((if ρ == ρ' then [.borrowShr ℓ τ'] else []) ++ vals_in, projs_in)
        | none => none
      else if (ρ == ρ' || τ'.containsRegion ρ) && τ'.flatMut && τ'.hasBorrows &&
              decide (EqUpToRegions τ_b τ') && !τ'.hasTopRef then
        some (if ρ == ρ' then [.borrowShr ℓ τ'] else [], [])
      else none
    | _ => none
  | v, .refMut ρ' τ' =>
    if !(.refMut ρ' τ' : Ty).containsRegion ρ then some ([], [])
    else match v with
    | .borrowMut ℓ v₀ =>
      if ρ' == ρ && v₀.hasNoBorrows then some ([.borrowMut ℓ (.ignored τ')], []) else none
    | _ => none
  | v, .adt s =>
    if !(.adt s : Ty).containsRegion ρ then some ([], [])
    else match v with
    | .symB σ τ_sv =>
      if (.adt s : Ty).flatMut && decide (EqUpToRegions τ_sv (.adt s)) && (.adt s : Ty).noRefInRef then
        some ([], [.projBorrows σ (.adt s) [ρ]])
      else none
    | _ => none
  | _, τ =>
    if !τ.containsRegion ρ then some ([], []) else none

theorem projInput_of_projInput? {Ω : State} {ρ : RegionVar} {v : Val} {τ : Ty}
    {vals : List Val} {projs : List AbsProj}
    (h : projInput? Ω ρ v τ = some (vals, projs)) : ProjInput Ω ρ v τ vals projs := by
  induction τ generalizing v vals projs with
  | bool | int | unit | rawPtr _ | unsafeCell _ =>
    simp only [projInput?] at h
    split at h <;> try contradiction
    rename_i hnoReg
    simp only [Bool.not_eq_true'] at hnoReg
    injection h with hEq; injection hEq with hv hp; subst hv hp
    exact .ignore hnoReg
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold projInput? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; injection hEq with hv hp; subst hv hp
      exact .ignore hnoReg
    · rename_i hhasReg
      simp only [Bool.not_eq_true'] at hhasReg
      have hreg : (Ty.pair τ₀ τ₁).containsRegion ρ = Bool.true := by
        cases h' : (Ty.pair τ₀ τ₁).containsRegion ρ <;> simp_all
      cases v <;> try contradiction
      rename_i v₀ v₁
      simp only at h
      split at h <;> try contradiction
      rename_i vs₀ ps₀ vs₁ ps₁ h₀ h₁
      injection h with hEq; injection hEq with hv hp; subst hv hp
      exact .pair (ih₀ h₀) (ih₁ h₁)
  | sum τ₀ τ₁ ih₀ ih₁ =>
    unfold projInput? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; injection hEq with hv hp; subst hv hp
      exact .ignore hnoReg
    · rename_i hhasReg
      simp only [Bool.not_eq_true'] at hhasReg
      have hreg : (Ty.sum τ₀ τ₁).containsRegion ρ = Bool.true := by
        cases h' : (Ty.sum τ₀ τ₁).containsRegion ρ <;> simp_all
      cases v <;> try contradiction
      · rename_i v₀ τ₁'
        simp only at h
        split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact .sumLeft (ih₀ h) hcond.1 (Option.isNone_iff_eq_none.mp hcond.2)
      · rename_i v₁ τ₀'
        simp only at h
        split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact .sumRight (ih₁ h) hcond.1 (Option.isNone_iff_eq_none.mp hcond.2)
      · rename_i σ τ_sv
        simp only at h
        split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        injection h with hEq; injection hEq with hv hp; subst hv hp
        exact .symProj hreg hcond.1.1 hcond.1.2 rfl hcond.2
  | ref ρ' τ' ih =>
    unfold projInput? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; injection hEq with hv hp; subst hv hp
      exact .ignore hnoReg
    · rename_i hhasReg
      simp only [Bool.not_eq_true'] at hhasReg
      cases v <;> try contradiction
      rename_i ℓ τ_b
      simp only at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
        rcases hcond with ⟨⟨rfl, hnoBor⟩, rfl⟩
        injection h with hEq; injection hEq with hv hp; subst hv hp
        exact .shared hnoBor
      · split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨hbor, hunf⟩, heq⟩
          split at h <;> try contradiction
          rename_i v_shr hfind
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨vals_in, projs_in⟩, hinner, rfl, rfl⟩ := h
          exact .sharedNested hbor hunf heq hfind (ih hinner)
        · split at h <;> try contradiction
          rename_i hcond
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨hmem, hflat⟩, hbor⟩, heq⟩, hnoTopRef⟩
          injection h with hEq; injection hEq with hv hp; subst hv hp
          exact .sharedOpaque hmem hflat hbor heq hnoTopRef
  | refMut ρ' τ' _ =>
    unfold projInput? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; injection hEq with hv hp; subst hv hp
      exact .ignore hnoReg
    · rename_i hhasReg
      simp only [Bool.not_eq_true'] at hhasReg
      cases v <;> try contradiction
      rename_i ℓ v₀
      simp only at h
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, hnoBor⟩
      injection h with hEq; injection hEq with hv hp; subst hv hp
      exact .mut hnoBor
  | adt s =>
    unfold projInput? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; injection hEq with hv hp; subst hv hp
      exact .ignore hnoReg
    · rename_i hhasReg
      simp only [Bool.not_eq_true'] at hhasReg
      have hreg : (Ty.adt s).containsRegion ρ = Bool.true := by
        cases h' : (Ty.adt s).containsRegion ρ <;> simp_all
      cases v <;> try contradiction
      rename_i σ τ_sv
      simp only at h
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection h with hEq; injection hEq with hv hp; subst hv hp
      exact .symProj hreg hcond.1.1 hcond.1.2 rfl hcond.2

/-- Computable `ProjInputs Ω ρ vs τs`. -/
def projInputs? (Ω : State) (ρ : RegionVar) :
    List Val → List Ty → Option (List Val × List AbsProj)
  | [], [] => some ([], [])
  | v :: vs, τ :: τs =>
    match projInput? Ω ρ v τ, projInputs? Ω ρ vs τs with
    | some (vs₁, ps₁), some (vs₂, ps₂) => some (vs₁ ++ vs₂, ps₁ ++ ps₂)
    | _, _ => none
  | _, _ => none

theorem projInputs_of_projInputs? {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : projInputs? Ω ρ vs τs = some (vals, projs)) :
    ProjInputs Ω ρ vs τs vals projs := by
  induction vs generalizing τs vals projs with
  | nil =>
    cases τs <;> simp [projInputs?] at h
    rcases h with ⟨rfl, rfl⟩; exact .nil
  | cons v vs ih =>
    cases τs with
    | nil => simp [projInputs?] at h
    | cons τ τs =>
      simp only [projInputs?] at h
      split at h <;> try contradiction
      rename_i vs₁ ps₁ vs₂ ps₂ hv hvs
      injection h with hEq; injection hEq with hv_eq hp_eq; subst hv_eq hp_eq
      exact .cons (projInput_of_projInput? hv) (ih hvs)

/-- Total wrapper around `projInputs?` for use in `InstSig`. -/
def projInputsMap (Ω : State) (vs : List Val) (τs : List Ty)
    (ρ : RegionVar) : List Val × List AbsProj :=
  (projInputs? Ω ρ vs τs).getD ([], [])

theorem projInput?_eq_of_hasUnfoldableRef_false {Ω₁ Ω₂ : State} {ρ : RegionVar}
    {v : Val} {τ : Ty} (h : τ.hasUnfoldableRef = Bool.false) :
    projInput? Ω₁ ρ v τ = projInput? Ω₂ ρ v τ := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasUnfoldableRef, Bool.or_eq_false_iff] at h
    cases v <;> simp only [projInput?, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasUnfoldableRef, Bool.or_eq_false_iff] at h
    cases v <;> simp only [projInput?, ih₀ h.1, ih₁ h.2]
  | ref ρ' τ' _ =>
    simp only [Ty.hasUnfoldableRef, Bool.or_eq_false_iff] at h
    cases v <;> simp only [projInput?]
    split
    · rfl
    · split
      · rfl
      · simp only [h.1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | refMut ρ' τ' _ =>
    cases v <;> simp only [projInput?]
  | adt _ | bool | int | unit | rawPtr _ | unsafeCell _ =>
    cases v <;> simp only [projInput?]

theorem projInputs?_eq_of_any_hasUnfoldableRef_false {Ω₁ Ω₂ : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} (h : τs.any Ty.hasUnfoldableRef = Bool.false) :
    projInputs? Ω₁ ρ vs τs = projInputs? Ω₂ ρ vs τs := by
  induction vs generalizing τs with
  | nil => cases τs <;> rfl
  | cons v vs ih =>
    cases τs with
    | nil => rfl
    | cons τ τs =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      simp only [projInputs?, projInput?_eq_of_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂) h.1, ih h.2]

theorem projInputsMap_eq_of_any_hasUnfoldableRef_false {Ω₁ Ω₂ : State}
    {vs : List Val} {τs : List Ty} (h : τs.any Ty.hasUnfoldableRef = Bool.false) :
    projInputsMap Ω₁ vs τs = projInputsMap Ω₂ vs τs := by
  funext ρ; simp only [projInputsMap, projInputs?_eq_of_any_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂) h]

/-- Computable `WellTypedArg Ω regions v τ`. -/
def wellTypedArg? (Ω : State) (regions : List RegionVar) :
    Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    wellTypedArg? Ω regions v₀ τ₀ && wellTypedArg? Ω regions v₁ τ₁
  | .left v₀ τ₁', .sum τ₀ τ₁ =>
    wellTypedArg? Ω regions v₀ τ₀ && decide (EqUpToRegions τ₁' τ₁)
  | .right v₁ τ₀', .sum τ₀ τ₁ =>
    wellTypedArg? Ω regions v₁ τ₁ && decide (EqUpToRegions τ₀' τ₀)
  | .borrowMut ℓ v₀, .refMut ρ τ =>
    if ρ == staticRegion then
      !τ.hasBorrows && τ.noRawPtrRegions && v₀.isPlainVal && decide (v₀.sizeof = τ.sizeof) &&
      decide (v₀.ty = τ) &&
      Ω.abs.any (fun A => A.isStatic && A.vals.contains (.loanMut ℓ τ))
    else
      decide (ρ ∈ regions) && !τ.hasBorrows && v₀.isPlainVal && decide (v₀.sizeof = τ.sizeof) &&
      decide (v₀.ty = τ)
  | .borrowShr ℓ τ_b, .ref ρ τ =>
    if ρ == staticRegion then
      τ_b == τ && !τ.hasBorrows && τ.noRawPtrRegions &&
      match Ω.findSharedLoanHole? ℓ with
      | some h_loan =>
        h_loan.insideStaticAbs Ω &&
        match Ω.lookup h_loan with
        | some (.loanShr ℓ' v_shr) =>
          ℓ' == ℓ && v_shr.isPlainVal && decide (v_shr.sizeof = τ.sizeof) && decide (v_shr.ty = τ)
        | _ => Bool.false
      | none => Bool.false
    else
      match Ω.findSharedLoanHole? ℓ with
      | some h_loan =>
        if τ.hasBorrows && τ.canUnfoldShared then
          match Ω.lookup h_loan with
          | some (.loanShr ℓ' v_shr) =>
            ℓ' == ℓ && decide (ρ ∈ regions) && decide (EqUpToRegions τ_b τ) &&
            wellTypedArg? Ω regions v_shr τ
          | _ => Bool.false
        else
          match Ω.lookup h_loan with
          | some (.loanShr ℓ' (.symB _ τ_sv)) =>
            ℓ' == ℓ && decide (ρ ∈ regions) && τ.hasBorrows && τ.flatMut &&
            decide (EqUpToRegions τ_b τ) && decide (EqUpToRegions τ_sv τ) && τ.noRawPtrRegions &&
            !τ.hasTopRef
          | some (.loanShr ℓ' v_shr) =>
            ℓ' == ℓ && τ_b == τ && decide (ρ ∈ regions) && !τ.hasBorrows && v_shr.isPlainVal &&
            decide (v_shr.sizeof = τ.sizeof) && decide (v_shr.ty = τ)
          | _ => Bool.false
      | none => Bool.false
  | .symB _ τ_sv, τ =>
    τ.isSymProjHead && τ.hasBorrows && τ.flatMut && τ.allRegions.all (fun r => regions.contains r) &&
    decide (EqUpToRegions τ_sv τ) && τ.noRefInRef && τ.noRawPtrRegions
  | v, τ =>
    !τ.hasBorrows && v.isPlainVal && decide (v.sizeof = τ.sizeof) && decide (v.ty = τ)

theorem wellTypedArg_of_wellTypedArg? {Ω : State} {regions : List RegionVar}
    {v : Val} {τ : Ty}
    (h : wellTypedArg? Ω regions v τ = Bool.true) : WellTypedArg Ω regions v τ := by
  induction τ generalizing v with
  | bool | int | unit | rawPtr _ | unsafeCell _ =>
    cases v with
    | symB _ _ => simp [wellTypedArg?, Ty.isSymProjHead] at h
    | _ =>
      simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | adt _ =>
    cases v <;> simp only [wellTypedArg?, Ty.isSymProjHead, Bool.true_and,
      Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.contains_eq_mem,
      decide_eq_true_eq] at h
    all_goals first
      | exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
      | exact .symProj h.1.1.1.1.1 h.1.1.1.1.2
          (fun r hr => h.1.1.1.2 r (mem_allRegions_of_containsRegion hr)) h.1.1.2 rfl h.1.2 h.2
  | pair τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ =>
      simp only [wellTypedArg?, Bool.and_eq_true] at h
      exact .pair (ih₀ h.1) (ih₁ h.2)
    | symB _ _ =>
      simp [wellTypedArg?, Ty.isSymProjHead] at h
    | _ =>
      simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | left v₀ τ₁' =>
      simp only [wellTypedArg?, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .sumLeft (ih₀ h.1) h.2
    | right v₁ τ₀' =>
      simp only [wellTypedArg?, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .sumRight (ih₁ h.1) h.2
    | symB σ τ_sv =>
      simp only [wellTypedArg?, Ty.isSymProjHead, Bool.true_and,
        Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
      exact .symProj h.1.1.1.1.1 h.1.1.1.1.2
        (fun r hr => h.1.1.1.2 r (mem_allRegions_of_containsRegion hr)) h.1.1.2 rfl h.1.2 h.2
    | _ =>
      simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | ref ρ τ₀ ih =>
    cases v with
    | borrowShr ℓ τ_b =>
      simp only [wellTypedArg?] at h
      split at h
      · rename_i hst
        rw [beq_iff_eq.mp hst]
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
        rcases h with ⟨⟨⟨rfl, hnoBor⟩, hnr⟩, hm⟩
        split at hm <;> try contradiction
        rename_i h_loan _
        rcases (Bool.and_eq_true _ _).mp hm with ⟨hinSt, hlookM⟩
        split at hlookM <;> try contradiction
        rename_i ℓ' v_shr hlook
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlookM
        rcases hlookM with ⟨⟨⟨rfl, hplain⟩, hsz⟩, hty⟩
        exact .staticShared hnoBor hinSt hlook hplain hsz hty hnr
      · split at h <;> try contradiction
        rename_i h_loan hfind
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          split at h <;> try contradiction
          rename_i ℓ' v_shr hlook
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          rcases h with ⟨⟨⟨rfl, hmem⟩, heqb⟩, hinner⟩
          exact .sharedNested hmem hcond.1 hcond.2 hlook (ih hinner) heqb
        · split at h <;> try contradiction
          · rename_i ℓ' σ τ_sv hlook
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
            rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, hmem⟩, hbor⟩, hflat⟩, heqb⟩, heqsv⟩, hnoRawPtr⟩, hnoTopRef⟩
            exact .sharedOpaque hmem hbor hflat hlook heqb heqsv hnoRawPtr hnoTopRef
          · rename_i ℓ' v_shr hlook
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
            rcases h with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hmem⟩, hnoBor⟩, hplain⟩, hsz⟩, hty⟩
            exact .shared hmem hnoBor hlook hplain hsz hty
    | symB σ τ_sv =>
      simp [wellTypedArg?, Ty.isSymProjHead] at h
    | _ =>
      simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | refMut ρ τ₀ _ =>
    cases v with
    | borrowMut ℓ v₀ =>
      simp only [wellTypedArg?] at h
      split at h
      · rename_i hst
        rw [beq_iff_eq.mp hst]
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.contains_eq_mem,
          decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨⟨hnoBor, hnr⟩, hplain⟩, hsz⟩, hty⟩, A, hA, hAs, hloan⟩
        exact .staticMut hnoBor hA hAs hloan hplain hsz hty hnr
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        exact .mut h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
    | symB σ τ_sv =>
      simp [wellTypedArg?, Ty.isSymProjHead] at h
    | _ =>
      simp only [wellTypedArg?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2

/-- Computable `WellTypedArgs Ω regions vs τs`. -/
def wellTypedArgs? (Ω : State) (regions : List RegionVar) :
    List Val → List Ty → Bool
  | [], [] => Bool.true
  | v :: vs, τ :: τs =>
    wellTypedArg? Ω regions v τ &&
    wellTypedArgs? Ω regions vs τs
  | _, _ => Bool.false

theorem wellTypedArgs_of_wellTypedArgs? {Ω : State} {regions : List RegionVar}
    {vs : List Val} {τs : List Ty}
    (h : wellTypedArgs? Ω regions vs τs = Bool.true) :
    WellTypedArgs Ω regions vs τs := by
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
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .sym _ _ | .symB _ _ | .ignored _ => Bool.true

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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ =>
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
  | .ref _ τ₀ =>
    if τ₀.hasBorrows && τ₀.canUnfoldShared then τ₀.projSymCount else 1
  | _ => 1

/-- Number of fresh loans consumed by `projOutputVal?` and `initExternAbs` on type `τ`. -/
def Ty.projLoanCount : Ty → Nat
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then τ₀.projLoanCount + τ₁.projLoanCount else 0
  | .ref _ τ₀ =>
    if τ₀.hasBorrows && τ₀.canUnfoldShared then 1 + τ₀.projLoanCount else 1
  | .refMut _ _ => 1
  | _ => 0

/-- Number of fresh symbolic values consumed by `initExternAbs` on type `τ`. -/
def Ty.initExternSymCount : Ty → Nat
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then τ₀.initExternSymCount + τ₁.initExternSymCount else 0
  | .ref _ τ₀ =>
    if τ₀.hasBorrows && τ₀.canUnfoldShared then τ₀.initExternSymCount else 0
  | .refMut _ _ => 0
  | τ => if τ.isSymProjHead && τ.hasBorrows && τ.flatMut then 1 else 0

theorem Ty.initExternSymCount_eq_zero_of_canUnfoldShared :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.initExternSymCount = 0 := by
  intro τ h
  induction τ with
  | bool | int | unit => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at h
    simp only [Ty.initExternSymCount]
    split
    · simp [ih₀ h.1, ih₁ h.2]
    · rfl
  | ref _ τ₀ ih =>
    simp only [Ty.canUnfoldShared] at h
    simp only [Ty.initExternSymCount]
    split
    · exact ih h
    · rfl
  | rawPtr _ | refMut _ _ | sum _ _ | unsafeCell _ | adt _ =>
    simp [Ty.canUnfoldShared] at h

/-- Pure value constructed by `projOutputVal?` whenever it succeeds. -/
def projOutputPureVal (σ₀ : SymId) (ℓ₀ : Loan) : Ty → Val
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      .pair (projOutputPureVal σ₀ ℓ₀ τ₀)
        (projOutputPureVal (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁)
    else .sym σ₀ (.pair τ₀ τ₁)
  | .ref _ τ₀ => .borrowShr ℓ₀ τ₀
  | .refMut _ τ₀ => .borrowMut ℓ₀ (.sym σ₀ τ₀)
  | τ => if !τ.hasBorrows then .sym σ₀ τ else .symB σ₀ τ

/-- Region abstraction loan & projector map produced by `projOutputVal?`. -/
def projOutputAbs (σ₀ : SymId) (ℓ₀ : Loan) : Ty → RegionVar → List Val × List AbsProj
  | .pair τ₀ τ₁, ρ' =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      let p₀ := projOutputAbs σ₀ ℓ₀ τ₀ ρ'
      let p₁ := projOutputAbs (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ'
      (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)
    else ([], [])
  | .ref ρ τ₀, ρ' =>
    if τ₀.hasBorrows && τ₀.canUnfoldShared then
      let p_in := projOutputAbs σ₀ (ℓ₀ + 1) τ₀ ρ'
      ((if ρ' == ρ then [.loanShr ℓ₀ (projOutputPureVal σ₀ (ℓ₀ + 1) τ₀)] else []) ++ p_in.1,
       p_in.2)
    else
      (if ρ' == ρ then [.loanShr ℓ₀ (Val.mkSym σ₀ τ₀)] else [], [])
  | .refMut ρ τ₀, ρ' =>
    (if ρ' == ρ then [.loanMut ℓ₀ τ₀] else [], [])
  | τ, ρ' =>
    if τ.isSymProjHead && τ.hasBorrows && τ.flatMut && τ.containsRegion ρ' then ([], [.projLoans σ₀ τ [ρ']])
    else ([], [])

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
    if τ₀.hasBorrows && τ₀.canUnfoldShared then
      if !Ω.hasLoan ℓ₀ && (projOutputVal? Ω σ₀ (ℓ₀ + 1) τ₀).isSome then
        some (.borrowShr ℓ₀ τ₀)
      else none
    else if τ₀.flatMut && !Ω.hasSym σ₀ && !Ω.hasLoan ℓ₀ && τ₀.noRefInRef && !τ₀.hasTopRef then
      some (.borrowShr ℓ₀ τ₀)
    else none
  | .refMut _ τ₀ =>
    if !τ₀.hasBorrows && !Ω.hasSym σ₀ && !Ω.hasLoan ℓ₀ then
      some (.borrowMut ℓ₀ (.sym σ₀ τ₀))
    else none
  | τ =>
    if !τ.hasBorrows && !Ω.hasSym σ₀ then
      some (.sym σ₀ τ)
    else if τ.isSymProjHead && τ.hasBorrows && τ.flatMut && !Ω.hasSym σ₀ && τ.noRefInRef then
      some (.symB σ₀ τ)
    else none

theorem projOutputPureVal_eq_of_projOutputVal? {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan}
    {τ : Ty} {v_out : Val} (h : projOutputVal? Ω σ₀ ℓ₀ τ = some v_out) :
    projOutputPureVal σ₀ ℓ₀ τ = v_out := by
  induction τ generalizing σ₀ ℓ₀ v_out with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold projOutputVal? at h
    unfold projOutputPureVal
    split at h
    · rename_i hbor
      simp only [hbor, ↓reduceIte]
      split at h <;> try contradiction
      rename_i v₀ v₁ h₀ h₁
      injection h with hEq; subst hEq
      rw [ih₀ h₀, ih₁ h₁]
    · rename_i hnoBor
      have hnoBor' : (Ty.pair τ₀ τ₁).hasBorrows = Bool.false := Bool.eq_false_iff.mpr hnoBor
      simp only [hnoBor', Bool.false_eq_true, ↓reduceIte]
      split at h <;> try contradiction
      exact Option.some.inj h
  | ref _ τ₀ _ =>
    simp only [projOutputVal?, projOutputPureVal] at h ⊢
    split at h <;> split at h <;> simp_all
  | refMut _ τ₀ _ =>
    simp only [projOutputVal?, projOutputPureVal] at h ⊢
    split at h <;> simp_all
  | bool | int | unit | rawPtr _ | sum _ _ | unsafeCell _ | adt _ =>
    simp only [projOutputVal?, projOutputPureVal] at h ⊢
    first
    | (split at h <;> simp_all)
    | (split at h
       · rename_i hc; simp only [Bool.and_eq_true] at hc
         simp only [hc.1, ↓reduceIte]; exact Option.some.inj h
       · split at h <;> try contradiction
         rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
         simp only [hc.1.1.1.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
         exact Option.some.inj h)

private theorem not_bool_of_imp_bounds {b : Bool} {P : Prop} {x lo hi : Nat}
    (h_imp : b = Bool.true ∨ P → lo ≤ x ∧ x < hi) (h_lt : x < lo) :
    b = Bool.false ∧ ¬ P := by
  refine ⟨Bool.eq_false_iff.mpr fun hb => ?_, fun hp => ?_⟩
  · exact False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inl hb)).1))
  · exact False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inr hp)).1))

private theorem not_of_imp_bounds {P : Prop} {x lo hi : Nat}
    (h_imp : P → lo ≤ x ∧ x < hi) (h_lt : x < lo) : ¬ P :=
  fun hp => False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp hp).1))

private theorem bounds_left {x a n₀ n₁ : Nat} (h : a ≤ x ∧ x < a + n₀) :
    a ≤ x ∧ x < a + (n₀ + n₁) :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_assoc a n₀ n₁ ▸ Nat.le_add_right (a + n₀) n₁)⟩

private theorem bounds_right {x a n₀ n₁ : Nat} (h : a + n₀ ≤ x ∧ x < a + n₀ + n₁) :
    a ≤ x ∧ x < a + (n₀ + n₁) :=
  ⟨Nat.le_trans (Nat.le_add_right a n₀) h.1, Nat.add_assoc a n₀ n₁ ▸ h.2⟩

private theorem projOutputAbs_symbolic_of_leaf {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a)
    (hb : τ.hasBorrows = Bool.false) :
    projOutputAbs σ₀ ℓ₀ τ = fun _ => ([], []) := by
  funext ρ; cases τ <;> simp_all [projOutputAbs]

private theorem projOutputAbs_symProj_of_leaf {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a)
    (hh : τ.isSymProjHead = Bool.true) (hb : τ.hasBorrows = Bool.true) (hf : τ.flatMut = Bool.true) :
    projOutputAbs σ₀ ℓ₀ τ =
      fun ρ' => if τ.containsRegion ρ' then ([], [.projLoans σ₀ τ [ρ']]) else ([], []) := by
  funext ρ; cases τ <;> simp_all [projOutputAbs]

private theorem projOutputVal?_spec_leaf {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty} {v_out : Val}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a)
    (h_val : (if !τ.hasBorrows && !Ω.hasSym σ₀ then some (.sym σ₀ τ)
              else if τ.isSymProjHead && τ.hasBorrows && τ.flatMut && !Ω.hasSym σ₀ && τ.noRefInRef then some (.symB σ₀ τ)
              else none) = some v_out) :
    ProjOutput Ω τ v_out (projOutputAbs σ₀ ℓ₀ τ) ∧
    (∀ σ, (v_out.containsSym σ = Bool.true ∨ AbsMap.containsSym (projOutputAbs σ₀ ℓ₀ τ) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + τ.projSymCount) ∧
    (∀ ℓ, (v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan (projOutputAbs σ₀ ℓ₀ τ) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + τ.projLoanCount) := by
  split at h_val
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    injection h_val with hEq; subst hEq
    rw [projOutputAbs_symbolic_of_leaf h_np h_nr h_nrm hcond.1]
    refine ⟨.symbolic hcond.1 (State.freshSym_of_hasSym_false hcond.2), ?_, ?_⟩
    · rintro σ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩)
      · simp only [Val.containsSym, beq_iff_eq] at h₁
        subst h₁; simp [Ty.projSymCount]
      · simp at hw
      · simp at hp
    · rintro ℓ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩)
      · simp [Val.containsLoan] at h₁
      · simp at hw
      · simp at hp
  · split at h_val <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    injection h_val with hEq; subst hEq
    rw [projOutputAbs_symProj_of_leaf h_np h_nr h_nrm hcond.1.1.1.1 hcond.1.1.1.2 hcond.1.1.2]
    refine ⟨.symProj hcond.1.1.1.2 hcond.1.1.2 (State.freshSym_of_hasSym_false hcond.1.2)
      hcond.1.1.1.1 hcond.2, ?_, ?_⟩
    · rintro σ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, h₂⟩⟩)
      · simp only [Val.containsSym, beq_iff_eq] at h₁
        subst h₁; simp [Ty.projSymCount]
      · dsimp only at hw; split at hw <;> simp at hw
      · dsimp only at hp; split at hp
        · simp only [List.mem_singleton] at hp; subst hp
          simp only [AbsProj.containsSym, beq_iff_eq] at h₂
          subst h₂; simp [Ty.projSymCount]
        · simp at hp
    · rintro ℓ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, h₂⟩⟩)
      · simp [Val.containsLoan] at h₁
      · dsimp only at hw; split at hw <;> simp at hw
      · dsimp only at hp; split at hp
        · simp only [List.mem_singleton] at hp; subst hp
          simp [AbsProj.containsLoan] at h₂
        · simp at hp

theorem projOutputVal?_spec {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty} {v_out : Val}
    (h : projOutputVal? Ω σ₀ ℓ₀ τ = some v_out) :
    ProjOutput Ω τ v_out (projOutputAbs σ₀ ℓ₀ τ) ∧
    (∀ σ, (v_out.containsSym σ = Bool.true ∨ AbsMap.containsSym (projOutputAbs σ₀ ℓ₀ τ) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + τ.projSymCount) ∧
    (∀ ℓ, (v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan (projOutputAbs σ₀ ℓ₀ τ) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + τ.projLoanCount) := by
  induction τ generalizing σ₀ ℓ₀ v_out with
  | bool | int | unit | rawPtr _ | sum _ _ | unsafeCell _ | adt _ =>
    exact projOutputVal?_spec_leaf (by simp) (by simp) (by simp) h
  | ref ρ τ₀ ih =>
    unfold projOutputVal? at h
    split at h
    · rename_i h_unf
      simp only [Bool.and_eq_true] at h_unf
      rcases h_unf with ⟨hbor, hunf⟩
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      injection h with hEq; subst hEq
      cases hv_in : projOutputVal? Ω σ₀ (ℓ₀ + 1) τ₀ with
      | none => simp [hv_in] at hcond
      | some v_in =>
        obtain ⟨hp_in, hsym_in, hloan_in⟩ := ih hv_in
        have hpure := projOutputPureVal_eq_of_projOutputVal? hv_in
        have habs : projOutputAbs σ₀ ℓ₀ (.ref ρ τ₀) =
            fun ρ' => ((if ρ' == ρ then [.loanShr ℓ₀ v_in] else []) ++
              (projOutputAbs σ₀ (ℓ₀ + 1) τ₀ ρ').1,
              (projOutputAbs σ₀ (ℓ₀ + 1) τ₀ ρ').2) := by
          funext ρ'; simp [projOutputAbs, hbor, hunf, hpure]
        rw [habs]
        refine ⟨.sharedUnfold hbor hunf (State.freshLoan_of_hasLoan_false hcond.1) hp_in
          (not_bool_of_imp_bounds (hloan_in ℓ₀) (Nat.lt_succ_self ℓ₀)), ?_, ?_⟩
        · rintro σ (h₁ | ⟨ρ', ⟨w, hw, h₂⟩ | ⟨p, hp, h₂⟩⟩)
          · simp [Val.containsSym] at h₁
          · simp only [Ty.projSymCount, hbor, hunf, Bool.and_self, ↓reduceIte]
            rcases List.mem_append.mp hw with hw_hd | hw_in
            · by_cases hρ : ρ' == ρ
              · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw_hd; subst hw_hd
                simp only [Val.containsSym] at h₂
                exact hsym_in σ (Or.inl h₂)
              · simp [hρ] at hw_hd
            · exact hsym_in σ (Or.inr ⟨ρ', Or.inl ⟨w, hw_in, h₂⟩⟩)
          · simp only [Ty.projSymCount, hbor, hunf, Bool.and_self, ↓reduceIte]
            exact hsym_in σ (Or.inr ⟨ρ', Or.inr ⟨p, hp, h₂⟩⟩)
        · rintro ℓ (h₁ | ⟨ρ', ⟨w, hw, h₂⟩ | ⟨p, hp, h₂⟩⟩)
          · simp only [Val.containsLoan, beq_iff_eq] at h₁; subst h₁
            simp only [Ty.projLoanCount, hbor, hunf, Bool.and_self, ↓reduceIte]
            exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.add_comm 1 _ ▸ Nat.succ_pos _)⟩
          · simp only [Ty.projLoanCount, hbor, hunf, Bool.and_self, ↓reduceIte]
            rcases List.mem_append.mp hw with hw_hd | hw_in
            · by_cases hρ : ρ' == ρ
              · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw_hd; subst hw_hd
                simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at h₂
                rcases h₂ with rfl | h_in
                · exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.add_comm 1 _ ▸ Nat.succ_pos _)⟩
                · have hl := hloan_in ℓ (Or.inl h_in)
                  exact ⟨Nat.le_trans (Nat.le_succ _) hl.1, Nat.add_assoc _ _ _ ▸ hl.2⟩
              · simp [hρ] at hw_hd
            · have hl := hloan_in ℓ (Or.inr ⟨ρ', Or.inl ⟨w, hw_in, h₂⟩⟩)
              exact ⟨Nat.le_trans (Nat.le_succ _) hl.1, Nat.add_assoc _ _ _ ▸ hl.2⟩
          · simp only [Ty.projLoanCount, hbor, hunf, Bool.and_self, ↓reduceIte]
            have hl := hloan_in ℓ (Or.inr ⟨ρ', Or.inr ⟨p, hp, h₂⟩⟩)
            exact ⟨Nat.le_trans (Nat.le_succ _) hl.1, Nat.add_assoc _ _ _ ▸ hl.2⟩
    · rename_i h_not_unf
      have hn : (τ₀.hasBorrows && τ₀.canUnfoldShared) = Bool.false := Bool.eq_false_iff.mpr h_not_unf
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      injection h with hEq; subst hEq
      have habs : projOutputAbs σ₀ ℓ₀ (.ref ρ τ₀) =
          fun ρ' => (if ρ' == ρ then [.loanShr ℓ₀ (Val.mkSym σ₀ τ₀)] else [], []) := by
        funext ρ'; simp [projOutputAbs, hn]
      rw [habs]
      refine ⟨.shared hcond.1.1.1.1 (State.freshSym_of_hasSym_false hcond.1.1.1.2)
        (State.freshLoan_of_hasLoan_false hcond.1.1.2) hcond.1.2 hcond.2, ?_, ?_⟩
      · rintro σ (h₁ | ⟨ρ', ⟨w, hw, h₂⟩ | ⟨p, hp, _⟩⟩)
        · simp [Val.containsSym] at h₁
        · dsimp only at hw
          by_cases hρ : ρ' == ρ
          · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
            subst hw
            simp only [Val.containsSym, Val.mkSym_containsSym, beq_iff_eq] at h₂
            subst h₂; simp [Ty.projSymCount, hn]
          · simp [hρ] at hw
        · simp at hp
      · rintro ℓ (h₁ | ⟨ρ', ⟨w, hw, h₂⟩ | ⟨p, hp, _⟩⟩)
        · simp only [Val.containsLoan, beq_iff_eq] at h₁
          subst h₁; simp [Ty.projLoanCount, hn]
        · dsimp only at hw
          by_cases hρ : ρ' == ρ
          · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
            subst hw
            simp only [Val.containsLoan, Val.mkSym_containsLoan, Bool.or_false, beq_iff_eq] at h₂
            subst h₂; simp [Ty.projLoanCount, hn]
          · simp [hρ] at hw
        · simp at hp
  | refMut ρ τ₀ _ =>
    simp only [projOutputVal?, Bool.and_eq_true, Bool.not_eq_true'] at h
    split at h <;> try contradiction
    rename_i hcond
    injection h with hEq; subst hEq
    refine ⟨.mut hcond.1.1 (State.freshSym_of_hasSym_false hcond.1.2)
      (State.freshLoan_of_hasLoan_false hcond.2), ?_, ?_⟩
    · rintro σ (h₁ | ⟨ρ', ⟨w, hw, h₂⟩ | ⟨p, hp, _⟩⟩)
      · simp only [Val.containsSym, beq_iff_eq] at h₁
        subst h₁; simp [Ty.projSymCount]
      · simp only [projOutputAbs] at hw
        by_cases hρ : ρ' == ρ
        · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
          subst hw; simp [Val.containsSym] at h₂
        · simp [hρ] at hw
      · simp [projOutputAbs] at hp
    · rintro ℓ (h₁ | ⟨ρ', ⟨w, hw, h₂⟩ | ⟨p, hp, _⟩⟩)
      · simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at h₁
        subst h₁; simp [Ty.projLoanCount]
      · simp only [projOutputAbs] at hw
        by_cases hρ : ρ' == ρ
        · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
          subst hw
          simp only [Val.containsLoan, beq_iff_eq] at h₂
          subst h₂; simp [Ty.projLoanCount]
        · simp [hρ] at hw
      · simp [projOutputAbs] at hp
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
          fun ρ => ((projOutputAbs σ₀ ℓ₀ τ₀ ρ).1 ++
            (projOutputAbs (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ).1,
            (projOutputAbs σ₀ ℓ₀ τ₀ ρ).2 ++
            (projOutputAbs (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ).2) := by
        funext ρ; simp [projOutputAbs, hbor]
      rw [h_abs]
      refine ⟨.pair hp₀ hp₁ ⟨?_, ?_⟩, ?_, ?_⟩
      · intro σ hσ
        exact not_bool_of_imp_bounds (hsym₁ σ) (hsym₀ σ hσ).2
      · intro ℓ hℓ
        exact not_bool_of_imp_bounds (hloan₁ ℓ) (hloan₀ ℓ hℓ).2
      · intro σ hσ
        simp only [Ty.projSymCount, hbor, ↓reduceIte]
        rcases hσ with h_v | ⟨ρ, ⟨w, hw, hw_s⟩ | ⟨p, hp, hp_s⟩⟩
        · simp only [Val.containsSym, Bool.or_eq_true] at h_v
          rcases h_v with hv₀ | hv₁
          · exact bounds_left (hsym₀ σ (Or.inl hv₀))
          · exact bounds_right (hsym₁ σ (Or.inl hv₁))
        · rcases List.mem_append.mp hw with hw₀ | hw₁
          · exact bounds_left (hsym₀ σ (Or.inr ⟨ρ, Or.inl ⟨w, hw₀, hw_s⟩⟩))
          · exact bounds_right (hsym₁ σ (Or.inr ⟨ρ, Or.inl ⟨w, hw₁, hw_s⟩⟩))
        · rcases List.mem_append.mp hp with hp₀' | hp₁'
          · exact bounds_left (hsym₀ σ (Or.inr ⟨ρ, Or.inr ⟨p, hp₀', hp_s⟩⟩))
          · exact bounds_right (hsym₁ σ (Or.inr ⟨ρ, Or.inr ⟨p, hp₁', hp_s⟩⟩))
      · intro ℓ hℓ
        simp only [Ty.projLoanCount, hbor, ↓reduceIte]
        rcases hℓ with h_v | ⟨ρ, ⟨w, hw, hw_l⟩ | ⟨p, hp, hp_l⟩⟩
        · simp only [Val.containsLoan, Bool.or_eq_true] at h_v
          rcases h_v with hv₀ | hv₁
          · exact bounds_left (hloan₀ ℓ (Or.inl hv₀))
          · exact bounds_right (hloan₁ ℓ (Or.inl hv₁))
        · rcases List.mem_append.mp hw with hw₀ | hw₁
          · exact bounds_left (hloan₀ ℓ (Or.inr ⟨ρ, Or.inl ⟨w, hw₀, hw_l⟩⟩))
          · exact bounds_right (hloan₁ ℓ (Or.inr ⟨ρ, Or.inl ⟨w, hw₁, hw_l⟩⟩))
        · rcases List.mem_append.mp hp with hp₀' | hp₁'
          · exact bounds_left (hloan₀ ℓ (Or.inr ⟨ρ, Or.inr ⟨p, hp₀', hp_l⟩⟩))
          · exact bounds_right (hloan₁ ℓ (Or.inr ⟨ρ, Or.inr ⟨p, hp₁', hp_l⟩⟩))
    · rename_i hnoBor
      have hnoBor' : (Ty.pair τ₀ τ₁).hasBorrows = Bool.false :=
        Bool.eq_false_iff.mpr hnoBor
      split at h <;> try contradiction
      rename_i hsym
      simp only [Bool.not_eq_true'] at hsym
      injection h with hEq; subst hEq
      have h_abs : projOutputAbs σ₀ ℓ₀ (.pair τ₀ τ₁) = fun _ => ([], []) := by
        funext ρ; simp [projOutputAbs, hnoBor']
      rw [h_abs]
      refine ⟨.symbolic hnoBor' (State.freshSym_of_hasSym_false hsym), ?_, ?_⟩
      · rintro σ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩)
        · simp only [Val.containsSym, beq_iff_eq] at h₁
          subst h₁; simp [Ty.projSymCount, hnoBor']
        · simp at hw
        · simp at hp
      · rintro ℓ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩)
        · simp [Val.containsLoan] at h₁
        · simp at hw
        · simp at hp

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

/-- Total number of symbolic values consumed by `initExternListAbs` across `τs`. -/
def initExternSymCountList : List Ty → Nat
  | [] => 0
  | τ :: τs => τ.initExternSymCount + initExternSymCountList τs

/-- Region abstraction loan & projector map produced by `projOutputListVal?`. -/
def projOutputListAbs (σ₀ : SymId) (ℓ₀ : Loan) : List Ty → RegionVar → List Val × List AbsProj
  | [], _ => ([], [])
  | τ :: τs, ρ =>
    let p₀ := projOutputAbs σ₀ ℓ₀ τ ρ
    let p₁ := projOutputListAbs (σ₀ + τ.projSymCount) (ℓ₀ + τ.projLoanCount) τs ρ
    (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)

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
    · rintro σ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩)
      · simp at h₁
      · simp [projOutputListAbs] at hw
      · simp [projOutputListAbs] at hp
    · rintro ℓ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩)
      · simp at h₁
      · simp [projOutputListAbs] at hw
      · simp [projOutputListAbs] at hp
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
      rcases hσ with h_v | ⟨ρ, ⟨w, hw, hw_s⟩ | ⟨p, hp, hp_s⟩⟩
      · simp only [List.any_cons, Bool.or_eq_true] at h_v
        rcases h_v with hv₀ | hv₁
        · exact bounds_left (hsym_hd σ (Or.inl hv₀))
        · exact bounds_right (hsym_tl σ (Or.inl hv₁))
      · rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact bounds_left (hsym_hd σ (Or.inr ⟨ρ, Or.inl ⟨w, hw₀, hw_s⟩⟩))
        · exact bounds_right (hsym_tl σ (Or.inr ⟨ρ, Or.inl ⟨w, hw₁, hw_s⟩⟩))
      · rcases List.mem_append.mp hp with hp₀' | hp₁'
        · exact bounds_left (hsym_hd σ (Or.inr ⟨ρ, Or.inr ⟨p, hp₀', hp_s⟩⟩))
        · exact bounds_right (hsym_tl σ (Or.inr ⟨ρ, Or.inr ⟨p, hp₁', hp_s⟩⟩))
    · intro ℓ hℓ
      simp only [projLoanCountList]
      rcases hℓ with h_v | ⟨ρ, ⟨w, hw, hw_l⟩ | ⟨p, hp, hp_l⟩⟩
      · simp only [List.any_cons, Bool.or_eq_true] at h_v
        rcases h_v with hv₀ | hv₁
        · exact bounds_left (hloan_hd ℓ (Or.inl hv₀))
        · exact bounds_right (hloan_tl ℓ (Or.inl hv₁))
      · rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact bounds_left (hloan_hd ℓ (Or.inr ⟨ρ, Or.inl ⟨w, hw₀, hw_l⟩⟩))
        · exact bounds_right (hloan_tl ℓ (Or.inr ⟨ρ, Or.inl ⟨w, hw₁, hw_l⟩⟩))
      · rcases List.mem_append.mp hp with hp₀' | hp₁'
        · exact bounds_left (hloan_hd ℓ (Or.inr ⟨ρ, Or.inr ⟨p, hp₀', hp_l⟩⟩))
        · exact bounds_right (hloan_tl ℓ (Or.inr ⟨ρ, Or.inr ⟨p, hp₁', hp_l⟩⟩))

/-- Region abstraction external-borrow & projector map for `InitExtern` starting at `(σ₀, ℓ₀)`. -/
def initExternAbs (σ₀ : SymId) (ℓ₀ : Loan) : Ty → RegionVar → List Val × List AbsProj
  | .pair τ₀ τ₁, ρ' =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      let p₀ := initExternAbs σ₀ ℓ₀ τ₀ ρ'
      let p₁ := initExternAbs (σ₀ + τ₀.initExternSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ'
      (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)
    else ([], [])
  | .ref ρ τ₀, ρ' =>
    if τ₀.hasBorrows && τ₀.canUnfoldShared then
      let p_in := initExternAbs σ₀ (ℓ₀ + 1) τ₀ ρ'
      ((if ρ' == ρ then [.borrowShr ℓ₀ τ₀] else []) ++ p_in.1, p_in.2)
    else if !τ₀.hasBorrows || τ₀.flatMut then
      (if ρ' == ρ then [.borrowShr ℓ₀ τ₀] else [], [])
    else ([], [])
  | .refMut ρ τ₀, ρ' =>
    (if !τ₀.hasBorrows && ρ' == ρ then [.borrowMut ℓ₀ (.ignored τ₀)] else [], [])
  | τ, ρ' =>
    if τ.isSymProjHead && τ.hasBorrows && τ.flatMut && τ.containsRegion ρ' then
      ([], [.projBorrows σ₀ τ [ρ']])
    else ([], [])

/-- Computable check for `InitExtern Ω τ (initExternAbs σ₀ ℓ₀ τ)`. -/
def initExternCheck (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : Ty → Bool
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      initExternCheck Ω σ₀ ℓ₀ τ₀ &&
      initExternCheck Ω (σ₀ + τ₀.initExternSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁
    else Bool.true
  | .ref _ τ₀ =>
    if !τ₀.hasBorrows then !Ω.hasLoan ℓ₀
    else if τ₀.canUnfoldShared then
      !Ω.hasLoan ℓ₀ && initExternCheck Ω σ₀ (ℓ₀ + 1) τ₀
    else τ₀.flatMut && !Ω.hasLoan ℓ₀ && τ₀.noRefInRef && !τ₀.hasTopRef
  | .refMut _ τ₀ => !τ₀.hasBorrows && !Ω.hasLoan ℓ₀
  | τ => !τ.hasBorrows || (τ.isSymProjHead && τ.flatMut && !Ω.hasSym σ₀ && τ.noRefInRef)

private theorem initExternAbs_symbolic_of_leaf {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a)
    (hb : τ.hasBorrows = Bool.false) :
    initExternAbs σ₀ ℓ₀ τ = fun _ => ([], []) := by
  funext ρ; cases τ <;> simp_all [initExternAbs]

private theorem initExternAbs_symProj_of_leaf {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a)
    (hh : τ.isSymProjHead = Bool.true) (hb : τ.hasBorrows = Bool.true) (hf : τ.flatMut = Bool.true) :
    initExternAbs σ₀ ℓ₀ τ =
      fun ρ' => if τ.containsRegion ρ' then ([], [.projBorrows σ₀ τ [ρ']]) else ([], []) := by
  funext ρ; cases τ <;> simp_all [initExternAbs]

private theorem initExternCheck_spec_leaf {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a)
    (h : (!τ.hasBorrows || (τ.isSymProjHead && τ.flatMut && !Ω.hasSym σ₀ && τ.noRefInRef)) = Bool.true) :
    InitExtern Ω τ (initExternAbs σ₀ ℓ₀ τ) ∧
    (∀ σ, AbsMap.containsSym (initExternAbs σ₀ ℓ₀ τ) σ → σ₀ ≤ σ ∧ σ < σ₀ + τ.initExternSymCount) ∧
    (∀ ℓ, AbsMap.containsLoan (initExternAbs σ₀ ℓ₀ τ) ℓ → ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + τ.projLoanCount) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with hnoBor | ⟨⟨⟨hhead, hflat⟩, hfresh⟩, hnoRefInRef⟩
  · rw [initExternAbs_symbolic_of_leaf h_np h_nr h_nrm hnoBor]
    refine ⟨.symbolic hnoBor, ?_, ?_⟩
    · rintro σ ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩
      · simp at hw
      · simp at hp
    · rintro ℓ ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩
      · simp at hw
      · simp at hp
  · by_cases hnoBor : τ.hasBorrows = Bool.true
    · rw [initExternAbs_symProj_of_leaf h_np h_nr h_nrm hhead hnoBor hflat]
      refine ⟨.symProj hnoBor hflat (State.freshSym_of_hasSym_false hfresh)
        hhead hnoRefInRef, ?_, ?_⟩
      · rintro σ ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, hs⟩⟩
        · dsimp only at hw; split at hw <;> simp at hw
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp only [AbsProj.containsSym, beq_iff_eq] at hs; subst hs
            simp [Ty.initExternSymCount, hhead, hnoBor, hflat]
          · simp at hp
      · rintro ℓ ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, hl⟩⟩
        · dsimp only at hw; split at hw <;> simp at hw
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp [AbsProj.containsLoan] at hl
          · simp at hp
    · have hnoBor' : τ.hasBorrows = Bool.false := by cases h' : τ.hasBorrows <;> simp_all
      rw [initExternAbs_symbolic_of_leaf h_np h_nr h_nrm hnoBor']
      refine ⟨.symbolic hnoBor', ?_, ?_⟩
      · rintro σ ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩
        · simp at hw
        · simp at hp
      · rintro ℓ ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩
        · simp at hw
        · simp at hp

theorem initExternCheck_spec {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h : initExternCheck Ω σ₀ ℓ₀ τ = Bool.true) :
    InitExtern Ω τ (initExternAbs σ₀ ℓ₀ τ) ∧
    (∀ σ, AbsMap.containsSym (initExternAbs σ₀ ℓ₀ τ) σ → σ₀ ≤ σ ∧ σ < σ₀ + τ.initExternSymCount) ∧
    (∀ ℓ, AbsMap.containsLoan (initExternAbs σ₀ ℓ₀ τ) ℓ → ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + τ.projLoanCount) := by
  induction τ generalizing σ₀ ℓ₀ with
  | bool | int | unit | rawPtr _ | sum _ _ | unsafeCell _ | adt _ =>
    exact initExternCheck_spec_leaf (by simp) (by simp) (by simp) h
  | ref ρ τ₀ ih =>
    unfold initExternCheck at h
    split at h
    · rename_i hnoBor
      simp only [Bool.not_eq_true'] at h
      have hnoBor' : τ₀.hasBorrows = Bool.false := by cases h' : τ₀.hasBorrows <;> simp_all
      have h_abs : initExternAbs σ₀ ℓ₀ (.ref ρ τ₀) =
          fun ρ' => if ρ' == ρ then ([.borrowShr ℓ₀ τ₀], []) else ([], []) := by
        funext ρ'; simp [initExternAbs, hnoBor']; split <;> rfl
      rw [h_abs]
      refine ⟨.shared hnoBor' (State.freshLoan_of_hasLoan_false h), ?_, ?_⟩
      · rintro σ ⟨ρ', ⟨w, hw, hs⟩ | ⟨p, hp, _⟩⟩
        · dsimp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw; simp [Val.containsSym] at hs
          · simp at hw
        · dsimp only at hp; split at hp <;> simp at hp
      · rintro ℓ ⟨ρ', ⟨w, hw, hℓ⟩ | ⟨p, hp, _⟩⟩
        · dsimp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw
            simp only [Val.containsLoan, beq_iff_eq] at hℓ; subst hℓ
            simp [Ty.projLoanCount, hnoBor']
          · simp at hw
        · dsimp only at hp; split at hp <;> simp at hp
    · rename_i hbor
      have hbor' : τ₀.hasBorrows = Bool.true := by cases h' : τ₀.hasBorrows <;> simp_all
      split at h
      · rename_i hunf
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨he_in, hsym_in, hloan_in⟩ := ih h.2
        have h_abs : initExternAbs σ₀ ℓ₀ (.ref ρ τ₀) =
            fun ρ' => ((if ρ' == ρ then [.borrowShr ℓ₀ τ₀] else []) ++
              (initExternAbs σ₀ (ℓ₀ + 1) τ₀ ρ').1,
              (initExternAbs σ₀ (ℓ₀ + 1) τ₀ ρ').2) := by
          funext ρ'; simp [initExternAbs, hbor', hunf]
        rw [h_abs]
        refine ⟨.sharedUnfold hbor' hunf (State.freshLoan_of_hasLoan_false h.1) he_in
          (not_of_imp_bounds (hloan_in ℓ₀) (Nat.lt_succ_self ℓ₀)), ?_, ?_⟩
        · rintro σ ⟨ρ', ⟨w, hw, hs⟩ | ⟨p, hp, hs⟩⟩
          · simp only [Ty.initExternSymCount, hbor', hunf, Bool.and_self, ↓reduceIte]
            rcases List.mem_append.mp hw with hw_hd | hw_in
            · by_cases hρ : ρ' == ρ
              · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw_hd; subst hw_hd
                simp [Val.containsSym] at hs
              · simp [hρ] at hw_hd
            · exact hsym_in σ ⟨ρ', Or.inl ⟨w, hw_in, hs⟩⟩
          · simp only [Ty.initExternSymCount, hbor', hunf, Bool.and_self, ↓reduceIte]
            exact hsym_in σ ⟨ρ', Or.inr ⟨p, hp, hs⟩⟩
        · rintro ℓ ⟨ρ', ⟨w, hw, hℓ⟩ | ⟨p, hp, hℓ⟩⟩
          · simp only [Ty.projLoanCount, hbor', hunf, Bool.and_self, ↓reduceIte]
            rcases List.mem_append.mp hw with hw_hd | hw_in
            · by_cases hρ : ρ' == ρ
              · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw_hd; subst hw_hd
                simp only [Val.containsLoan, beq_iff_eq] at hℓ; subst hℓ
                exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.add_comm 1 _ ▸ Nat.succ_pos _)⟩
              · simp [hρ] at hw_hd
            · have hl := hloan_in ℓ ⟨ρ', Or.inl ⟨w, hw_in, hℓ⟩⟩
              exact ⟨Nat.le_trans (Nat.le_succ _) hl.1, Nat.add_assoc _ _ _ ▸ hl.2⟩
          · simp only [Ty.projLoanCount, hbor', hunf, Bool.and_self, ↓reduceIte]
            have hl := hloan_in ℓ ⟨ρ', Or.inr ⟨p, hp, hℓ⟩⟩
            exact ⟨Nat.le_trans (Nat.le_succ _) hl.1, Nat.add_assoc _ _ _ ▸ hl.2⟩
      · rename_i hnot_unf
        have hunf' : τ₀.canUnfoldShared = Bool.false := Bool.eq_false_iff.mpr hnot_unf
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        rcases h with ⟨⟨⟨hflat, hfreshLoan⟩, hnoRefInRef⟩, hnoTopRef⟩
        have h_abs : initExternAbs σ₀ ℓ₀ (.ref ρ τ₀) =
            fun ρ' => if ρ' == ρ then ([.borrowShr ℓ₀ τ₀], []) else ([], []) := by
          funext ρ'; simp [initExternAbs, hunf', hflat]; split <;> rfl
        rw [h_abs]
        refine ⟨.sharedOpaque hbor' hflat (State.freshLoan_of_hasLoan_false hfreshLoan)
          hnoRefInRef hnoTopRef, ?_, ?_⟩
        · rintro σ ⟨ρ', ⟨w, hw, hs⟩ | ⟨p, hp, _⟩⟩
          · dsimp only at hw; split at hw
            · simp only [List.mem_singleton] at hw; subst hw; simp [Val.containsSym] at hs
            · simp at hw
          · dsimp only at hp; split at hp <;> simp at hp
        · rintro ℓ ⟨ρ', ⟨w, hw, hℓ⟩ | ⟨p, hp, _⟩⟩
          · dsimp only at hw; split at hw
            · simp only [List.mem_singleton] at hw; subst hw
              simp only [Val.containsLoan, beq_iff_eq] at hℓ; subst hℓ
              simp [Ty.projLoanCount, hunf']
            · simp at hw
          · dsimp only at hp; split at hp <;> simp at hp
  | refMut ρ τ₀ _ =>
    simp only [initExternCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    have h_abs : initExternAbs σ₀ ℓ₀ (.refMut ρ τ₀) =
        fun ρ' => if ρ' == ρ then ([.borrowMut ℓ₀ (.ignored τ₀)], []) else ([], []) := by
      funext ρ'; simp [initExternAbs, h.1]; split <;> rfl
    rw [h_abs]
    refine ⟨.mut h.1 (State.freshLoan_of_hasLoan_false h.2), ?_, ?_⟩
    · rintro σ ⟨ρ', ⟨w, hw, hs⟩ | ⟨p, hp, _⟩⟩
      · dsimp only at hw; split at hw
        · simp only [List.mem_singleton] at hw; subst hw; simp [Val.containsSym] at hs
        · simp at hw
      · dsimp only at hp; split at hp <;> simp at hp
    · rintro ℓ ⟨ρ', ⟨w, hw, hℓ⟩ | ⟨p, hp, _⟩⟩
      · dsimp only at hw; split at hw
        · simp only [List.mem_singleton] at hw; subst hw
          simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at hℓ; subst hℓ; simp [Ty.projLoanCount]
        · simp at hw
      · dsimp only at hp; split at hp <;> simp at hp
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold initExternCheck at h
    split at h
    · rename_i hbor
      simp only [Bool.and_eq_true] at h
      obtain ⟨he₀, hsym₀, hloan₀⟩ := ih₀ h.1
      obtain ⟨he₁, hsym₁, hloan₁⟩ := ih₁ h.2
      have h_abs : initExternAbs σ₀ ℓ₀ (.pair τ₀ τ₁) =
          fun ρ => ((initExternAbs σ₀ ℓ₀ τ₀ ρ).1 ++
            (initExternAbs (σ₀ + τ₀.initExternSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ).1,
            (initExternAbs σ₀ ℓ₀ τ₀ ρ).2 ++
            (initExternAbs (σ₀ + τ₀.initExternSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ).2) := by
        funext ρ; simp [initExternAbs, hbor]
      rw [h_abs]
      refine ⟨.pair he₀ he₁ ?_ ?_, ?_, ?_⟩
      · intro ℓ hℓ₀ hℓ₁
        exact False.elim (Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le (hloan₀ ℓ hℓ₀).2 (hloan₁ ℓ hℓ₁).1))
      · intro σ hσ₀ hσ₁
        exact False.elim (Nat.lt_irrefl σ (Nat.lt_of_lt_of_le (hsym₀ σ hσ₀).2 (hsym₁ σ hσ₁).1))
      · rintro σ ⟨ρ, ⟨w, hw, hs⟩ | ⟨p, hp, hs⟩⟩
        · simp only [Ty.initExternSymCount, hbor, ↓reduceIte]
          rcases List.mem_append.mp hw with hw₀ | hw₁
          · exact bounds_left (hsym₀ σ ⟨ρ, Or.inl ⟨w, hw₀, hs⟩⟩)
          · exact bounds_right (hsym₁ σ ⟨ρ, Or.inl ⟨w, hw₁, hs⟩⟩)
        · simp only [Ty.initExternSymCount, hbor, ↓reduceIte]
          rcases List.mem_append.mp hp with hp₀ | hp₁
          · exact bounds_left (hsym₀ σ ⟨ρ, Or.inr ⟨p, hp₀, hs⟩⟩)
          · exact bounds_right (hsym₁ σ ⟨ρ, Or.inr ⟨p, hp₁, hs⟩⟩)
      · rintro ℓ ⟨ρ, ⟨w, hw, hl⟩ | ⟨p, hp, hl⟩⟩
        · simp only [Ty.projLoanCount, hbor, ↓reduceIte]
          rcases List.mem_append.mp hw with hw₀ | hw₁
          · exact bounds_left (hloan₀ ℓ ⟨ρ, Or.inl ⟨w, hw₀, hl⟩⟩)
          · exact bounds_right (hloan₁ ℓ ⟨ρ, Or.inl ⟨w, hw₁, hl⟩⟩)
        · simp only [Ty.projLoanCount, hbor, ↓reduceIte]
          rcases List.mem_append.mp hp with hp₀ | hp₁
          · exact bounds_left (hloan₀ ℓ ⟨ρ, Or.inr ⟨p, hp₀, hl⟩⟩)
          · exact bounds_right (hloan₁ ℓ ⟨ρ, Or.inr ⟨p, hp₁, hl⟩⟩)
    · rename_i hnoBor
      have hnoBor' : (Ty.pair τ₀ τ₁).hasBorrows = Bool.false :=
        Bool.eq_false_iff.mpr hnoBor
      have h_abs : initExternAbs σ₀ ℓ₀ (.pair τ₀ τ₁) = fun _ => ([], []) := by
        funext ρ; simp [initExternAbs, hnoBor']
      rw [h_abs]
      refine ⟨.symbolic hnoBor', ?_, ?_⟩
      · rintro σ ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩
        · simp at hw
        · simp at hp
      · rintro ℓ ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩
        · simp at hw
        · simp at hp

/-- Region abstraction external-borrow & projector map across parameter types `τs` starting at `(σ₀, ℓ₀)`. -/
def initExternListAbs (σ₀ : SymId) (ℓ₀ : Loan) : List Ty → RegionVar → List Val × List AbsProj
  | [], _ => ([], [])
  | τ :: τs, ρ =>
    let p₀ := initExternAbs σ₀ ℓ₀ τ ρ
    let p₁ := initExternListAbs (σ₀ + τ.initExternSymCount) (ℓ₀ + τ.projLoanCount) τs ρ
    (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)

/-- Computable check for `InitExternList Ω τs (initExternListAbs σ₀ ℓ₀ τs)`. -/
def initExternListCheck (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : List Ty → Bool
  | [] => Bool.true
  | τ :: τs =>
    initExternCheck Ω σ₀ ℓ₀ τ &&
    initExternListCheck Ω (σ₀ + τ.initExternSymCount) (ℓ₀ + τ.projLoanCount) τs

theorem initExternListCheck_spec {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τs : List Ty}
    (h : initExternListCheck Ω σ₀ ℓ₀ τs = Bool.true) :
    InitExternList Ω τs (initExternListAbs σ₀ ℓ₀ τs) ∧
    (∀ σ, AbsMap.containsSym (initExternListAbs σ₀ ℓ₀ τs) σ → σ₀ ≤ σ ∧ σ < σ₀ + initExternSymCountList τs) ∧
    (∀ ℓ, AbsMap.containsLoan (initExternListAbs σ₀ ℓ₀ τs) ℓ → ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + projLoanCountList τs) := by
  induction τs generalizing σ₀ ℓ₀ with
  | nil =>
    refine ⟨.nil, ?_, ?_⟩
    · rintro σ ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩
      · simp [initExternListAbs] at hw
      · simp [initExternListAbs] at hp
    · rintro ℓ ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩
      · simp [initExternListAbs] at hw
      · simp [initExternListAbs] at hp
  | cons τ τs ih =>
    simp only [initExternListCheck, Bool.and_eq_true] at h
    obtain ⟨he_hd, hsym_hd, hloan_hd⟩ := initExternCheck_spec h.1
    obtain ⟨he_tl, hsym_tl, hloan_tl⟩ := ih h.2
    refine ⟨.cons he_hd he_tl ?_ ?_, ?_, ?_⟩
    · intro ℓ hℓ₀ hℓ₁
      exact Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le (hloan_hd ℓ hℓ₀).2 (hloan_tl ℓ hℓ₁).1)
    · intro σ hσ₀ hσ₁
      exact Nat.lt_irrefl σ (Nat.lt_of_lt_of_le (hsym_hd σ hσ₀).2 (hsym_tl σ hσ₁).1)
    · rintro σ ⟨ρ, ⟨w, hw, hs⟩ | ⟨p, hp, hs⟩⟩
      · simp only [initExternSymCountList]
        rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact bounds_left (hsym_hd σ ⟨ρ, Or.inl ⟨w, hw₀, hs⟩⟩)
        · exact bounds_right (hsym_tl σ ⟨ρ, Or.inl ⟨w, hw₁, hs⟩⟩)
      · simp only [initExternSymCountList]
        rcases List.mem_append.mp hp with hp₀ | hp₁
        · exact bounds_left (hsym_hd σ ⟨ρ, Or.inr ⟨p, hp₀, hs⟩⟩)
        · exact bounds_right (hsym_tl σ ⟨ρ, Or.inr ⟨p, hp₁, hs⟩⟩)
    · rintro ℓ ⟨ρ, ⟨w, hw, hl⟩ | ⟨p, hp, hl⟩⟩
      · simp only [projLoanCountList]
        rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact bounds_left (hloan_hd ℓ ⟨ρ, Or.inl ⟨w, hw₀, hl⟩⟩)
        · exact bounds_right (hloan_tl ℓ ⟨ρ, Or.inl ⟨w, hw₁, hl⟩⟩)
      · simp only [projLoanCountList]
        rcases List.mem_append.mp hp with hp₀ | hp₁
        · exact bounds_left (hloan_hd ℓ ⟨ρ, Or.inr ⟨p, hp₀, hl⟩⟩)
        · exact bounds_right (hloan_tl ℓ ⟨ρ, Or.inr ⟨p, hp₁, hl⟩⟩)

/-! ### Stage 1b Nested-Borrow Computable Helpers (`InstSig.mkNested`, `ProjOutputNested`, `InitExternNested`) -/

private theorem not_nested_of_imp_bounds {b : Bool} {P Q : Prop} {x lo hi : Nat}
    (h_imp : (b = Bool.true ∨ P ∨ Q) → lo ≤ x ∧ x < hi) (h_lt : x < lo) :
    b = Bool.false ∧ ¬ P ∧ ¬ Q := by
  refine ⟨Bool.eq_false_iff.mpr fun hb => ?_, fun hp => ?_, fun hq => ?_⟩
  · exact False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inl hb)).1))
  · exact False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inr (Or.inl hp))).1))
  · exact False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inr (Or.inr hq))).1))

/-- Computable `ProjInputNested Ω ρ allowAny v τ` returning `(dirVals, nestVals, mainProjs, pipeProjs)`. -/
def projInputNested? (Ω : State) (ρ : RegionVar) (allowAny : Bool) :
    Val → Ty → Option (List Val × List Val × List AbsProj × List AbsProj)
  | v, .pair τ₀ τ₁ =>
    if !(.pair τ₀ τ₁ : Ty).containsRegion ρ then some ([], [], [], [])
    else match v with
    | .pair v₀ v₁ =>
      match projInputNested? Ω ρ allowAny v₀ τ₀,
            projInputNested? Ω ρ allowAny v₁ τ₁ with
      | some (dir₀, nest₀, ps₀, pipe₀), some (dir₁, nest₁, ps₁, pipe₁) =>
        some (dir₀ ++ dir₁, nest₀ ++ nest₁, ps₀ ++ ps₁, pipe₀ ++ pipe₁)
      | _, _ => none
    | _ => none
  | v, .sum τ₀ τ₁ =>
    if !(.sum τ₀ τ₁ : Ty).containsRegion ρ then some ([], [], [], [])
    else match v with
    | .left v₀ τ₁' =>
      if decide (EqUpToRegions τ₁' τ₁) && (giveBackDataTy? [ρ] (.sum τ₀ τ₁)).isNone then
        projInputNested? Ω ρ allowAny v₀ τ₀
      else none
    | .right v₁ τ₀' =>
      if decide (EqUpToRegions τ₀' τ₀) && (giveBackDataTy? [ρ] (.sum τ₀ τ₁)).isNone then
        projInputNested? Ω ρ allowAny v₁ τ₁
      else none
    | .symB σ τ_sv =>
      if (.sum τ₀ τ₁ : Ty).flatMut && decide (EqUpToRegions τ_sv (.sum τ₀ τ₁)) &&
         (.sum τ₀ τ₁ : Ty).noRefInRef then
        some ([], [], [.projBorrows σ (.sum τ₀ τ₁) [ρ]], [])
      else none
    | _ => none
  | v, .refMut ρ' τ_in =>
    if τ_in.hasBorrows && τ_in.flatMut && !τ_in.containsRegion ρ' then
      match v with
      | .borrowMut ℓ v_in =>
        (projInputNested? Ω ρ Bool.true v_in τ_in).map fun (idir, inest, ips, ipipe) =>
          (if ρ == ρ' then [.borrowMut ℓ (.ignored τ_in)] else [],
           if ρ == ρ' then [] else idir ++ inest,
           if ρ == ρ' then [] else ips,
           if ρ != ρ' && τ_in.containsRegion ρ then [.pendingProjLoans ℓ τ_in [ρ]] ++ ipipe else [])
      | .symB σ τ_sv =>
        if allowAny && (.refMut ρ' τ_in : Ty).containsRegion ρ &&
           (.refMut ρ' τ_in : Ty).flatMut &&
           decide (EqUpToRegions τ_sv (.refMut ρ' τ_in)) &&
           (.refMut ρ' τ_in : Ty).noRefInRef then
          some ([], [], [.projBorrows σ (.refMut ρ' τ_in) [ρ]], [])
        else
          (projInput? Ω ρ v (.refMut ρ' τ_in)).map fun (vs, ps) => (vs, [], ps, [])
      | _ => (projInput? Ω ρ v (.refMut ρ' τ_in)).map fun (vs, ps) => (vs, [], ps, [])
    else
      match v with
      | .symB σ τ_sv =>
        if allowAny && (.refMut ρ' τ_in : Ty).containsRegion ρ &&
           (.refMut ρ' τ_in : Ty).flatMut &&
           decide (EqUpToRegions τ_sv (.refMut ρ' τ_in)) &&
           (.refMut ρ' τ_in : Ty).noRefInRef then
          some ([], [], [.projBorrows σ (.refMut ρ' τ_in) [ρ]], [])
        else
          (projInput? Ω ρ v (.refMut ρ' τ_in)).map fun (vs, ps) => (vs, [], ps, [])
      | _ => (projInput? Ω ρ v (.refMut ρ' τ_in)).map fun (vs, ps) => (vs, [], ps, [])
  | v, τ =>
    match v with
    | .symB σ τ_sv =>
      if allowAny && τ.containsRegion ρ && τ.flatMut &&
         decide (EqUpToRegions τ_sv τ) && τ.noRefInRef then
        some ([], [], [.projBorrows σ τ [ρ]], [])
      else (projInput? Ω ρ v τ).map fun (vs, ps) => (vs, [], ps, [])
    | _ => (projInput? Ω ρ v τ).map fun (vs, ps) => (vs, [], ps, [])

theorem projInputNested_of_projInputNested? {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : projInputNested? Ω ρ allowAny v τ = some (dir, nest, projs, pipe)) :
    ProjInputNested Ω ρ allowAny v τ dir nest projs pipe := by
  induction τ generalizing allowAny v dir nest projs pipe with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ _ | adt _ =>
    cases v with
    | symB σ τ_sv =>
      cases allowAny with
      | true =>
        simp only [projInputNested?] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          exact .symProjInner (σ := σ) hcond.1.1.1.2 hcond.1.1.2 hcond.1.2 hcond.2
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨vs, ps⟩, hp, rfl, rfl, rfl, rfl⟩ := h
          exact .base (projInput_of_projInput? hp)
      | false =>
        simp only [projInputNested?, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨vs, ps⟩, hp, rfl, rfl, rfl, rfl⟩ := h
        exact .base (projInput_of_projInput? hp)
    | _ =>
      simp only [projInputNested?, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨vs, ps⟩, hp, rfl, rfl, rfl, rfl⟩ := h
      exact .base (projInput_of_projInput? hp)
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold projInputNested? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact .base (.ignore hnoReg)
    · cases v <;> try contradiction
      simp only at h
      split at h <;> try contradiction
      rename_i dir₀ nest₀ ps₀ pipe₀ dir₁ nest₁ ps₁ pipe₁ h₀ h₁
      injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact .pair (ih₀ h₀) (ih₁ h₁)
  | sum τ₀ τ₁ ih₀ ih₁ =>
    unfold projInputNested? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact .base (.ignore hnoReg)
    · rename_i hhasReg
      simp only [Bool.not_eq_true'] at hhasReg
      have hreg : (Ty.sum τ₀ τ₁).containsRegion ρ = Bool.true := by
        cases h' : (Ty.sum τ₀ τ₁).containsRegion ρ <;> simp_all
      cases v <;> try contradiction
      · rename_i v₀ τ₁'
        simp only at h; split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact .sumLeft (ih₀ h) hcond.1 (Option.isNone_iff_eq_none.mp hcond.2)
      · rename_i v₁ τ₀'
        simp only at h; split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact .sumRight (ih₁ h) hcond.1 (Option.isNone_iff_eq_none.mp hcond.2)
      · rename_i σ τ_sv
        simp only at h; split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
        exact .base (.symProj hreg hcond.1.1 hcond.1.2 rfl hcond.2)
  | refMut ρ' τ_in ih =>
    unfold projInputNested? at h
    split at h
    · rename_i hnest
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnest
      cases v with
      | borrowMut ℓ v_in =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨idir, inest, ips, ipipe⟩, hi, hEq⟩ := h
        rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
        exact .mutNested hnest.1.1 hnest.1.2 hnest.2 (ih hi)
      | symB σ τ_sv =>
        cases allowAny with
        | true =>
          simp only at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
            exact .symProjInner (σ := σ) hcond.1.1.1.2 hcond.1.1.2 hcond.1.2 hcond.2
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
            obtain ⟨⟨vs, ps⟩, hp, rfl, rfl, rfl, rfl⟩ := h
            exact .base (projInput_of_projInput? hp)
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨vs, ps⟩, hp, rfl, rfl, rfl, rfl⟩ := h
          exact .base (projInput_of_projInput? hp)
      | _ =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨vs, ps⟩, hp, rfl, rfl, rfl, rfl⟩ := h
        exact .base (projInput_of_projInput? hp)
    · cases v with
      | symB σ τ_sv =>
        cases allowAny with
        | true =>
          simp only at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
            exact .symProjInner (σ := σ) hcond.1.1.1.2 hcond.1.1.2 hcond.1.2 hcond.2
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
            obtain ⟨⟨vs, ps⟩, hp, rfl, rfl, rfl, rfl⟩ := h
            exact .base (projInput_of_projInput? hp)
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨vs, ps⟩, hp, rfl, rfl, rfl, rfl⟩ := h
          exact .base (projInput_of_projInput? hp)
      | _ =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨vs, ps⟩, hp, rfl, rfl, rfl, rfl⟩ := h
        exact .base (projInput_of_projInput? hp)

/-- Computable `ProjInputsNested Ω ρ vs τs` returning `(dirVals, nestVals, mainProjs, pipeProjs)`. -/
def projInputsNested? (Ω : State) (ρ : RegionVar) :
    List Val → List Ty → Option (List Val × List Val × List AbsProj × List AbsProj)
  | [], [] => some ([], [], [], [])
  | v :: vs, τ :: τs =>
    match projInputNested? Ω ρ Bool.false v τ,
          projInputsNested? Ω ρ vs τs with
    | some (dir₁, nest₁, ps₁, pipe₁), some (dir₂, nest₂, ps₂, pipe₂) =>
      some (dir₁ ++ dir₂, nest₁ ++ nest₂, ps₁ ++ ps₂, pipe₁ ++ pipe₂)
    | _, _ => none
  | _, _ => none

theorem projInputsNested_of_projInputsNested? {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty}
    {dir nest : List Val} {projs pipe : List AbsProj}
    (h : projInputsNested? Ω ρ vs τs = some (dir, nest, projs, pipe)) :
    ProjInputsNested Ω ρ vs τs dir nest projs pipe := by
  induction vs generalizing τs dir nest projs pipe with
  | nil =>
    cases τs <;> simp [projInputsNested?] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .nil
  | cons v vs ih =>
    cases τs with
    | nil => simp [projInputsNested?] at h
    | cons τ τs =>
      simp only [projInputsNested?] at h
      split at h <;> try contradiction
      rename_i dir₁ nest₁ ps₁ pipe₁ dir₂ nest₂ ps₂ pipe₂ h₁ h₂
      injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact .cons (projInputNested_of_projInputNested? h₁) (ih h₂)

/-- Total main direct `vals` wrapper around `projInputsNested?` for `InstSig.mkNested`. -/
def projInputsNestedDir (Ω : State) (vs : List Val) (τs : List Ty)
    (ρ : RegionVar) : List Val :=
  match projInputsNested? Ω ρ vs τs with
  | some (dir, _, _, _) => dir
  | none => []

/-- Total main nested `vals` wrapper around `projInputsNested?` for `InstSig.mkNested`. -/
def projInputsNestedNest (Ω : State) (vs : List Val) (τs : List Ty)
    (ρ : RegionVar) : List Val :=
  match projInputsNested? Ω ρ vs τs with
  | some (_, nest, _, _) => nest
  | none => []

/-- Total main `(vals, projs)` wrapper around `projInputsNested?` for `InstSig.mkNested`,
    ordering `directVals ++ nestedVals`. -/
def projInputsNestedMain (Ω : State) (vs : List Val) (τs : List Ty)
    (ρ : RegionVar) : List Val × List AbsProj :=
  match projInputsNested? Ω ρ vs τs with
  | some (dir, nest, projs, _) => (dir ++ nest, projs)
  | none => ([], [])

/-- Total pipe `projs` wrapper around `projInputsNested?` for `InstSig.mkNested`. -/
def projInputsNestedPipe (Ω : State) (vs : List Val) (τs : List Ty)
    (ρ : RegionVar) : List AbsProj :=
  match projInputsNested? Ω ρ vs τs with
  | some (_, _, _, pipe) => pipe
  | none => []

theorem projInputNested?_eq_of_hasUnfoldableRef_false {Ω₁ Ω₂ : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} (h : τ.hasUnfoldableRef = Bool.false) :
    projInputNested? Ω₁ ρ allowAny v τ = projInputNested? Ω₂ ρ allowAny v τ := by
  induction τ generalizing allowAny v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasUnfoldableRef, Bool.or_eq_false_iff] at h
    cases v <;> simp only [projInputNested?, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasUnfoldableRef, Bool.or_eq_false_iff] at h
    cases v <;> simp only [projInputNested?, ih₀ h.1, ih₁ h.2]
  | refMut ρ' τ' ih =>
    simp only [Ty.hasUnfoldableRef] at h
    cases v <;> simp only [projInputNested?, ih h,
      projInput?_eq_of_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂)
        (τ := .refMut ρ' τ') (by simpa [Ty.hasUnfoldableRef] using h)]
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ | adt _ =>
    cases v <;> simp only [projInputNested?,
      projInput?_eq_of_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂) h]

theorem projInputsNested?_eq_of_any_hasUnfoldableRef_false {Ω₁ Ω₂ : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} (h : τs.any Ty.hasUnfoldableRef = Bool.false) :
    projInputsNested? Ω₁ ρ vs τs = projInputsNested? Ω₂ ρ vs τs := by
  induction vs generalizing τs with
  | nil => cases τs <;> rfl
  | cons v vs ih =>
    cases τs with
    | nil => rfl
    | cons τ τs =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      simp only [projInputsNested?,
        projInputNested?_eq_of_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂) h.1, ih h.2]

theorem projInputsNestedDir_eq_of_any_hasUnfoldableRef_false {Ω₁ Ω₂ : State}
    {vs : List Val} {τs : List Ty} (h : τs.any Ty.hasUnfoldableRef = Bool.false) :
    projInputsNestedDir Ω₁ vs τs = projInputsNestedDir Ω₂ vs τs := by
  funext ρ; simp only [projInputsNestedDir,
    projInputsNested?_eq_of_any_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂) h]

theorem projInputsNestedNest_eq_of_any_hasUnfoldableRef_false {Ω₁ Ω₂ : State}
    {vs : List Val} {τs : List Ty} (h : τs.any Ty.hasUnfoldableRef = Bool.false) :
    projInputsNestedNest Ω₁ vs τs = projInputsNestedNest Ω₂ vs τs := by
  funext ρ; simp only [projInputsNestedNest,
    projInputsNested?_eq_of_any_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂) h]

theorem projInputsNestedMain_eq_of_any_hasUnfoldableRef_false {Ω₁ Ω₂ : State}
    {vs : List Val} {τs : List Ty} (h : τs.any Ty.hasUnfoldableRef = Bool.false) :
    projInputsNestedMain Ω₁ vs τs = projInputsNestedMain Ω₂ vs τs := by
  funext ρ; simp only [projInputsNestedMain,
    projInputsNested?_eq_of_any_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂) h]

theorem projInputsNestedPipe_eq_of_any_hasUnfoldableRef_false {Ω₁ Ω₂ : State}
    {vs : List Val} {τs : List Ty} (h : τs.any Ty.hasUnfoldableRef = Bool.false) :
    projInputsNestedPipe Ω₁ vs τs = projInputsNestedPipe Ω₂ vs τs := by
  funext ρ; simp only [projInputsNestedPipe,
    projInputsNested?_eq_of_any_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂) h]

/-- Computable `WellTypedArgNested Ω regions allowAny v τ`. -/
def wellTypedArgNested? (Ω : State) (regions : List RegionVar)
    (allowAny : Bool) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    wellTypedArgNested? Ω regions allowAny v₀ τ₀ &&
    wellTypedArgNested? Ω regions allowAny v₁ τ₁
  | .left v₀ τ₁', .sum τ₀ τ₁ =>
    wellTypedArgNested? Ω regions allowAny v₀ τ₀ && decide (EqUpToRegions τ₁' τ₁)
  | .right v₁ τ₀', .sum τ₀ τ₁ =>
    wellTypedArgNested? Ω regions allowAny v₁ τ₁ && decide (EqUpToRegions τ₀' τ₀)
  | .borrowMut ℓ v_in, .refMut ρ' τ_in =>
    if τ_in.hasBorrows && τ_in.flatMut && !τ_in.containsRegion ρ' then
      decide (ρ' ∈ regions) &&
      wellTypedArgNested? Ω regions Bool.true v_in τ_in
    else
      wellTypedArg? Ω regions (.borrowMut ℓ v_in) (.refMut ρ' τ_in)
  | .symB σ τ_sv, τ =>
    if allowAny then
      τ.hasBorrows && τ.flatMut && τ.allRegions.all (fun r => regions.contains r) &&
      decide (EqUpToRegions τ_sv τ) && τ.noRefInRef && τ.noRawPtrRegions
    else
      wellTypedArg? Ω regions (.symB σ τ_sv) τ
  | v, τ => wellTypedArg? Ω regions v τ

theorem wellTypedArgNested_of_wellTypedArgNested? {Ω : State}
    {regions : List RegionVar} {allowAny : Bool} {v : Val} {τ : Ty}
    (h : wellTypedArgNested? Ω regions allowAny v τ = Bool.true) :
    WellTypedArgNested Ω regions allowAny v τ := by
  induction τ generalizing allowAny v with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | ref _ _ _ =>
    cases v with
    | symB σ τ_sv =>
      cases allowAny with
      | true =>
        simp only [wellTypedArgNested?, Bool.and_eq_true, List.all_eq_true,
          List.contains_eq_mem, decide_eq_true_eq, ↓reduceIte] at h
        exact .symProjInner (Ω := Ω) (σ := σ) h.1.1.1.1.1 h.1.1.1.1.2
          (fun r hr => h.1.1.1.2 r (mem_allRegions_of_containsRegion hr)) h.1.1.2 h.1.2 h.2
      | false =>
        simp only [wellTypedArgNested?, Bool.false_eq_true, ↓reduceIte] at h
        exact .base (wellTypedArg_of_wellTypedArg? h)
    | _ =>
      simp only [wellTypedArgNested?] at h
      exact .base (wellTypedArg_of_wellTypedArg? h)
  | pair τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ =>
      simp only [wellTypedArgNested?, Bool.and_eq_true] at h
      exact .pair (ih₀ h.1) (ih₁ h.2)
    | symB σ τ_sv =>
      cases allowAny with
      | true =>
        simp only [wellTypedArgNested?, Bool.and_eq_true, List.all_eq_true,
          List.contains_eq_mem, decide_eq_true_eq, ↓reduceIte] at h
        exact .symProjInner (Ω := Ω) (σ := σ) h.1.1.1.1.1 h.1.1.1.1.2
          (fun r hr => h.1.1.1.2 r (mem_allRegions_of_containsRegion hr)) h.1.1.2 h.1.2 h.2
      | false =>
        simp only [wellTypedArgNested?, Bool.false_eq_true, ↓reduceIte] at h
        exact .base (wellTypedArg_of_wellTypedArg? h)
    | _ =>
      simp only [wellTypedArgNested?] at h
      exact .base (wellTypedArg_of_wellTypedArg? h)
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | left v₀ τ₁' =>
      simp only [wellTypedArgNested?, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .sumLeft (ih₀ h.1) h.2
    | right v₁ τ₀' =>
      simp only [wellTypedArgNested?, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .sumRight (ih₁ h.1) h.2
    | symB σ τ_sv =>
      cases allowAny with
      | true =>
        simp only [wellTypedArgNested?, Bool.and_eq_true, List.all_eq_true,
          List.contains_eq_mem, decide_eq_true_eq, ↓reduceIte] at h
        exact .symProjInner (Ω := Ω) (σ := σ) h.1.1.1.1.1 h.1.1.1.1.2
          (fun r hr => h.1.1.1.2 r (mem_allRegions_of_containsRegion hr)) h.1.1.2 h.1.2 h.2
      | false =>
        simp only [wellTypedArgNested?, Bool.false_eq_true, ↓reduceIte] at h
        exact .base (wellTypedArg_of_wellTypedArg? h)
    | _ =>
      simp only [wellTypedArgNested?] at h
      exact .base (wellTypedArg_of_wellTypedArg? h)
  | refMut ρ' τ_in ih =>
    cases v with
    | borrowMut ℓ v_in =>
      simp only [wellTypedArgNested?] at h
      split at h
      · rename_i hnest
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h hnest
        exact .mutNested h.1 hnest.1.1 hnest.1.2 hnest.2 (ih h.2)
      · exact .base (wellTypedArg_of_wellTypedArg? h)
    | symB σ τ_sv =>
      cases allowAny with
      | true =>
        simp only [wellTypedArgNested?, Bool.and_eq_true, List.all_eq_true,
          List.contains_eq_mem, decide_eq_true_eq, ↓reduceIte] at h
        exact .symProjInner (Ω := Ω) (σ := σ) h.1.1.1.1.1 h.1.1.1.1.2
          (fun r hr => h.1.1.1.2 r (mem_allRegions_of_containsRegion hr)) h.1.1.2 h.1.2 h.2
      | false =>
        simp only [wellTypedArgNested?, Bool.false_eq_true, ↓reduceIte] at h
        exact .base (wellTypedArg_of_wellTypedArg? h)
    | _ =>
      simp only [wellTypedArgNested?] at h
      exact .base (wellTypedArg_of_wellTypedArg? h)

/-- Computable `WellTypedArgsNested Ω regions vs τs`. -/
def wellTypedArgsNested? (Ω : State) (regions : List RegionVar) :
    List Val → List Ty → Bool
  | [], [] => Bool.true
  | v :: vs, τ :: τs =>
    wellTypedArgNested? Ω regions Bool.false v τ &&
    wellTypedArgsNested? Ω regions vs τs
  | _, _ => Bool.false

theorem wellTypedArgsNested_of_wellTypedArgsNested? {Ω : State} {regions : List RegionVar}
    {vs : List Val} {τs : List Ty}
    (h : wellTypedArgsNested? Ω regions vs τs = Bool.true) :
    WellTypedArgsNested Ω regions vs τs := by
  induction vs generalizing τs with
  | nil =>
    cases τs <;> simp [wellTypedArgsNested?] at h
    exact .nil
  | cons v vs ih =>
    cases τs with
    | nil => simp [wellTypedArgsNested?] at h
    | cons τ τs =>
      simp only [wellTypedArgsNested?, Bool.and_eq_true] at h
      exact .cons (wellTypedArgNested_of_wellTypedArgNested? h.1) (ih h.2)

/-- Main region abstraction loan & projector map produced by `projOutputNestedVal?`. -/
def projOutputNestedAbs (σ₀ : SymId) (ℓ₀ : Loan) : Ty → RegionVar → List Val × List AbsProj
  | .pair τ₀ τ₁, ρ' =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      let p₀ := projOutputNestedAbs σ₀ ℓ₀ τ₀ ρ'
      let p₁ := projOutputNestedAbs (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ'
      (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)
    else ([], [])
  | .refMut ρ τ₀, ρ' =>
    if τ₀.hasBorrows && τ₀.flatMut && !τ₀.containsRegion ρ then
      (if ρ' == ρ then [.loanMut ℓ₀ τ₀] else [],
       if τ₀.containsRegion ρ' then [.projLoans σ₀ τ₀ [ρ']] else [])
    else projOutputAbs σ₀ ℓ₀ (.refMut ρ τ₀) ρ'
  | τ, ρ' => projOutputAbs σ₀ ℓ₀ τ ρ'

/-- Pipe projector map produced by `projOutputNestedVal?`. -/
def projOutputNestedPipe (ℓ₀ : Loan) : Ty → RegionVar → List AbsProj
  | .pair τ₀ τ₁, ρ' =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      projOutputNestedPipe ℓ₀ τ₀ ρ' ++ projOutputNestedPipe (ℓ₀ + τ₀.projLoanCount) τ₁ ρ'
    else []
  | .refMut ρ τ₀, ρ' =>
    if τ₀.hasBorrows && τ₀.flatMut && !τ₀.containsRegion ρ then
      if τ₀.containsRegion ρ' then [.pendingProjBorrows ℓ₀ τ₀ [ρ']] else []
    else []
  | _, _ => []

/-- Computable `ProjOutputNested` value generator for arbitrary `Ty`. -/
def projOutputNestedVal? (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : Ty → Option Val
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      match projOutputNestedVal? Ω σ₀ ℓ₀ τ₀,
            projOutputNestedVal? Ω (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ with
      | some v₀, some v₁ => some (.pair v₀ v₁)
      | _, _ => none
    else
      projOutputVal? Ω σ₀ ℓ₀ (.pair τ₀ τ₁)
  | .refMut ρ' τ₀ =>
    if τ₀.hasBorrows && τ₀.flatMut && !τ₀.containsRegion ρ' &&
       !Ω.hasSym σ₀ && !Ω.hasLoan ℓ₀ && τ₀.noRefInRef then
      some (.borrowMut ℓ₀ (.symB σ₀ τ₀))
    else
      projOutputVal? Ω σ₀ ℓ₀ (.refMut ρ' τ₀)
  | τ => projOutputVal? Ω σ₀ ℓ₀ τ

private theorem projOutputNestedAbs_nonPair_nonMut {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nrm : ∀ r a, τ ≠ .refMut r a) :
    projOutputNestedAbs σ₀ ℓ₀ τ = projOutputAbs σ₀ ℓ₀ τ := by
  funext ρ; cases τ <;> simp_all [projOutputNestedAbs]

private theorem projOutputNestedPipe_nonPair_nonMut {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nrm : ∀ r a, τ ≠ .refMut r a) :
    projOutputNestedPipe ℓ₀ τ = fun _ => [] := by
  funext ρ; cases τ <;> simp_all [projOutputNestedPipe]

theorem projOutputNestedVal?_spec {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty} {v_out : Val}
    (h : projOutputNestedVal? Ω σ₀ ℓ₀ τ = some v_out) :
    ProjOutputNested Ω τ v_out (projOutputNestedAbs σ₀ ℓ₀ τ) (projOutputNestedPipe ℓ₀ τ) ∧
    (∀ σ, (v_out.containsSym σ = Bool.true ∨ AbsMap.containsSym (projOutputNestedAbs σ₀ ℓ₀ τ) σ ∨
        PipeProjMap.containsSym (projOutputNestedPipe ℓ₀ τ) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + τ.projSymCount) ∧
    (∀ ℓ, (v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan (projOutputNestedAbs σ₀ ℓ₀ τ) ℓ ∨
        PipeProjMap.containsLoan (projOutputNestedPipe ℓ₀ τ) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + τ.projLoanCount) := by
  induction τ generalizing σ₀ ℓ₀ v_out with
  | bool | int | unit | rawPtr _ | sum _ _ | unsafeCell _ | adt _ | ref _ _ _ =>
    simp only [projOutputNestedVal?] at h
    obtain ⟨hp, hsym, hloan⟩ := projOutputVal?_spec h
    rw [projOutputNestedAbs_nonPair_nonMut (by simp) (by simp),
        projOutputNestedPipe_nonPair_nonMut (by simp) (by simp)]
    refine ⟨.base hp, ?_, ?_⟩
    · rintro σ (hs | hs | ⟨ρ, p, hp', _⟩)
      · exact hsym σ (Or.inl hs)
      · exact hsym σ (Or.inr hs)
      · simp at hp'
    · rintro ℓ (hl | hl | ⟨ρ, p, hp', _⟩)
      · exact hloan ℓ (Or.inl hl)
      · exact hloan ℓ (Or.inr hl)
      · simp at hp'
  | refMut ρ' τ₀ _ =>
    simp only [projOutputNestedVal?] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hbor, hflat⟩, hnoSelf⟩, hfs⟩, hfl⟩, hnr⟩
      injection h with hEq; subst hEq
      have habs : projOutputNestedAbs σ₀ ℓ₀ (.refMut ρ' τ₀) =
          fun ρ => (if ρ == ρ' then [.loanMut ℓ₀ τ₀] else [],
                    if τ₀.containsRegion ρ then [.projLoans σ₀ τ₀ [ρ]] else []) := by
        funext ρ; simp [projOutputNestedAbs, hbor, hflat, hnoSelf]
      have hpipe : projOutputNestedPipe ℓ₀ (.refMut ρ' τ₀) =
          fun ρ => if τ₀.containsRegion ρ then [.pendingProjBorrows ℓ₀ τ₀ [ρ]] else [] := by
        funext ρ; simp [projOutputNestedPipe, hbor, hflat, hnoSelf]
      rw [habs, hpipe]
      refine ⟨.refMutNested hbor hflat hnoSelf
        (State.freshLoan_of_hasLoan_false hfl) (State.freshSym_of_hasSym_false hfs) hnr, ?_, ?_⟩
      · rintro σ (h₁ | ⟨ρ, ⟨w, hw, hw_s⟩ | ⟨p, hp, hp_s⟩⟩ | ⟨ρ, p, hp, hp_s⟩)
        · simp only [Val.containsSym, beq_iff_eq] at h₁
          subst h₁; simp [Ty.projSymCount]
        · dsimp only at hw; split at hw <;> simp_all [Val.containsSym]
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp only [AbsProj.containsSym, beq_iff_eq] at hp_s
            subst hp_s; simp [Ty.projSymCount]
          · simp at hp
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp [AbsProj.containsSym] at hp_s
          · simp at hp
      · rintro ℓ (h₁ | ⟨ρ, ⟨w, hw, hw_l⟩ | ⟨p, hp, hp_l⟩⟩ | ⟨ρ, p, hp, hp_l⟩)
        · simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at h₁
          subst h₁; simp [Ty.projLoanCount]
        · dsimp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw
            simp only [Val.containsLoan, beq_iff_eq] at hw_l
            subst hw_l; simp [Ty.projLoanCount]
          · simp at hw
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp [AbsProj.containsLoan] at hp_l
          · simp at hp
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp only [AbsProj.containsLoan, beq_iff_eq] at hp_l
            subst hp_l; simp [Ty.projLoanCount]
          · simp at hp
    · rename_i hnot
      obtain ⟨hp, hsym, hloan⟩ := projOutputVal?_spec h
      have hn : (τ₀.hasBorrows && τ₀.flatMut && !τ₀.containsRegion ρ') = Bool.false := by
        cases h' : τ₀.hasBorrows <;> simp_all [projOutputVal?]
      have habs : projOutputNestedAbs σ₀ ℓ₀ (.refMut ρ' τ₀) = projOutputAbs σ₀ ℓ₀ (.refMut ρ' τ₀) := by
        funext ρ; simp [projOutputNestedAbs, hn]
      have hpipe : projOutputNestedPipe ℓ₀ (.refMut ρ' τ₀) = fun _ => [] := by
        funext ρ; simp [projOutputNestedPipe, hn]
      rw [habs, hpipe]
      refine ⟨.base hp, ?_, ?_⟩
      · rintro σ (hs | hs | ⟨ρ, p, hp', _⟩)
        · exact hsym σ (Or.inl hs)
        · exact hsym σ (Or.inr hs)
        · simp at hp'
      · rintro ℓ (hl | hl | ⟨ρ, p, hp', _⟩)
        · exact hloan ℓ (Or.inl hl)
        · exact hloan ℓ (Or.inr hl)
        · simp at hp'
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold projOutputNestedVal? at h
    split at h
    · rename_i hbor
      split at h <;> try contradiction
      rename_i v₀ v₁ h₀ h₁
      injection h with hEq; subst hEq
      obtain ⟨hp₀, hsym₀, hloan₀⟩ := ih₀ h₀
      obtain ⟨hp₁, hsym₁, hloan₁⟩ := ih₁ h₁
      have h_abs : projOutputNestedAbs σ₀ ℓ₀ (.pair τ₀ τ₁) =
          fun ρ => ((projOutputNestedAbs σ₀ ℓ₀ τ₀ ρ).1 ++
            (projOutputNestedAbs (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ).1,
            (projOutputNestedAbs σ₀ ℓ₀ τ₀ ρ).2 ++
            (projOutputNestedAbs (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ).2) := by
        funext ρ; simp [projOutputNestedAbs, hbor]
      have h_pipe : projOutputNestedPipe ℓ₀ (.pair τ₀ τ₁) =
          fun ρ => projOutputNestedPipe ℓ₀ τ₀ ρ ++ projOutputNestedPipe (ℓ₀ + τ₀.projLoanCount) τ₁ ρ := by
        funext ρ; simp [projOutputNestedPipe, hbor]
      rw [h_abs, h_pipe]
      refine ⟨.pair hp₀ hp₁ ⟨?_, ?_⟩, ?_, ?_⟩
      · intro σ hσ
        exact not_nested_of_imp_bounds (hsym₁ σ) (hsym₀ σ hσ).2
      · intro ℓ hℓ
        exact not_nested_of_imp_bounds (hloan₁ ℓ) (hloan₀ ℓ hℓ).2
      · intro σ hσ
        simp only [Ty.projSymCount, hbor, ↓reduceIte]
        rcases hσ with h_v | ⟨ρ, ⟨w, hw, hw_s⟩ | ⟨p, hp, hp_s⟩⟩ | ⟨ρ, p, hp, hp_s⟩
        · simp only [Val.containsSym, Bool.or_eq_true] at h_v
          rcases h_v with hv₀ | hv₁
          · exact bounds_left (hsym₀ σ (Or.inl hv₀))
          · exact bounds_right (hsym₁ σ (Or.inl hv₁))
        · rcases List.mem_append.mp hw with hw₀ | hw₁
          · exact bounds_left (hsym₀ σ (Or.inr (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hw_s⟩⟩)))
          · exact bounds_right (hsym₁ σ (Or.inr (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hw_s⟩⟩)))
        · rcases List.mem_append.mp hp with hp₀' | hp₁'
          · exact bounds_left (hsym₀ σ (Or.inr (Or.inl ⟨ρ, Or.inr ⟨p, hp₀', hp_s⟩⟩)))
          · exact bounds_right (hsym₁ σ (Or.inr (Or.inl ⟨ρ, Or.inr ⟨p, hp₁', hp_s⟩⟩)))
        · rcases List.mem_append.mp hp with hp₀' | hp₁'
          · exact bounds_left (hsym₀ σ (Or.inr (Or.inr ⟨ρ, p, hp₀', hp_s⟩)))
          · exact bounds_right (hsym₁ σ (Or.inr (Or.inr ⟨ρ, p, hp₁', hp_s⟩)))
      · intro ℓ hℓ
        simp only [Ty.projLoanCount, hbor, ↓reduceIte]
        rcases hℓ with h_v | ⟨ρ, ⟨w, hw, hw_l⟩ | ⟨p, hp, hp_l⟩⟩ | ⟨ρ, p, hp, hp_l⟩
        · simp only [Val.containsLoan, Bool.or_eq_true] at h_v
          rcases h_v with hv₀ | hv₁
          · exact bounds_left (hloan₀ ℓ (Or.inl hv₀))
          · exact bounds_right (hloan₁ ℓ (Or.inl hv₁))
        · rcases List.mem_append.mp hw with hw₀ | hw₁
          · exact bounds_left (hloan₀ ℓ (Or.inr (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hw_l⟩⟩)))
          · exact bounds_right (hloan₁ ℓ (Or.inr (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hw_l⟩⟩)))
        · rcases List.mem_append.mp hp with hp₀' | hp₁'
          · exact bounds_left (hloan₀ ℓ (Or.inr (Or.inl ⟨ρ, Or.inr ⟨p, hp₀', hp_l⟩⟩)))
          · exact bounds_right (hloan₁ ℓ (Or.inr (Or.inl ⟨ρ, Or.inr ⟨p, hp₁', hp_l⟩⟩)))
        · rcases List.mem_append.mp hp with hp₀' | hp₁'
          · exact bounds_left (hloan₀ ℓ (Or.inr (Or.inr ⟨ρ, p, hp₀', hp_l⟩)))
          · exact bounds_right (hloan₁ ℓ (Or.inr (Or.inr ⟨ρ, p, hp₁', hp_l⟩)))
    · rename_i hnoBor
      have hnoBor' : (Ty.pair τ₀ τ₁).hasBorrows = Bool.false := Bool.eq_false_iff.mpr hnoBor
      obtain ⟨hp, hsym, hloan⟩ := projOutputVal?_spec h
      have h_abs : projOutputNestedAbs σ₀ ℓ₀ (.pair τ₀ τ₁) = projOutputAbs σ₀ ℓ₀ (.pair τ₀ τ₁) := by
        funext ρ; simp [projOutputNestedAbs, projOutputAbs, hnoBor']
      have h_pipe : projOutputNestedPipe ℓ₀ (.pair τ₀ τ₁) = fun _ => [] := by
        funext ρ; simp [projOutputNestedPipe, hnoBor']
      rw [h_abs, h_pipe]
      refine ⟨.base hp, ?_, ?_⟩
      · rintro σ (hs | hs | ⟨ρ, p, hp', _⟩)
        · exact hsym σ (Or.inl hs)
        · exact hsym σ (Or.inr hs)
        · simp at hp'
      · rintro ℓ (hl | hl | ⟨ρ, p, hp', _⟩)
        · exact hloan ℓ (Or.inl hl)
        · exact hloan ℓ (Or.inr hl)
        · simp at hp'

/-- Main region abstraction loan & projector map produced by `projOutputNestedListVal?`. -/
def projOutputNestedListAbs (σ₀ : SymId) (ℓ₀ : Loan) : List Ty → RegionVar → List Val × List AbsProj
  | [], _ => ([], [])
  | τ :: τs, ρ =>
    let p₀ := projOutputNestedAbs σ₀ ℓ₀ τ ρ
    let p₁ := projOutputNestedListAbs (σ₀ + τ.projSymCount) (ℓ₀ + τ.projLoanCount) τs ρ
    (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)

/-- Pipe projector map produced by `projOutputNestedListVal?`. -/
def projOutputNestedListPipe (ℓ₀ : Loan) : List Ty → RegionVar → List AbsProj
  | [], _ => []
  | τ :: τs, ρ =>
    projOutputNestedPipe ℓ₀ τ ρ ++ projOutputNestedListPipe (ℓ₀ + τ.projLoanCount) τs ρ

/-- Computable `ProjOutputNestedList` value generator across a list of parameter types. -/
def projOutputNestedListVal? (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : List Ty → Option (List Val)
  | [] => some []
  | τ :: τs =>
    match projOutputNestedVal? Ω σ₀ ℓ₀ τ,
          projOutputNestedListVal? Ω (σ₀ + τ.projSymCount) (ℓ₀ + τ.projLoanCount) τs with
    | some v, some vs => some (v :: vs)
    | _, _ => none

theorem projOutputNestedListVal?_spec {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τs : List Ty}
    {vs : List Val} (h : projOutputNestedListVal? Ω σ₀ ℓ₀ τs = some vs) :
    ProjOutputNestedList Ω τs vs (projOutputNestedListAbs σ₀ ℓ₀ τs) (projOutputNestedListPipe ℓ₀ τs) ∧
    (∀ σ, ((vs.any (fun v => v.containsSym σ)) = Bool.true ∨
        AbsMap.containsSym (projOutputNestedListAbs σ₀ ℓ₀ τs) σ ∨
        PipeProjMap.containsSym (projOutputNestedListPipe ℓ₀ τs) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + projSymCountList τs) ∧
    (∀ ℓ, ((vs.any (fun v => v.containsLoan ℓ)) = Bool.true ∨
        AbsMap.containsLoan (projOutputNestedListAbs σ₀ ℓ₀ τs) ℓ ∨
        PipeProjMap.containsLoan (projOutputNestedListPipe ℓ₀ τs) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + projLoanCountList τs) := by
  induction τs generalizing σ₀ ℓ₀ vs with
  | nil =>
    simp only [projOutputNestedListVal?, Option.some.injEq] at h; subst h
    refine ⟨.nil, ?_, ?_⟩
    · rintro σ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩)
      · simp at h₁
      · simp [projOutputNestedListAbs] at hw
      · simp [projOutputNestedListAbs] at hp
      · simp [projOutputNestedListPipe] at hp
    · rintro ℓ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩)
      · simp at h₁
      · simp [projOutputNestedListAbs] at hw
      · simp [projOutputNestedListAbs] at hp
      · simp [projOutputNestedListPipe] at hp
  | cons τ τs ih =>
    simp only [projOutputNestedListVal?] at h
    split at h <;> try contradiction
    rename_i v vs_tl hv hvs
    injection h with hEq; subst hEq
    obtain ⟨hp_hd, hsym_hd, hloan_hd⟩ := projOutputNestedVal?_spec hv
    obtain ⟨hp_tl, hsym_tl, hloan_tl⟩ := ih hvs
    refine ⟨.cons hp_hd hp_tl ⟨?_, ?_⟩, ?_, ?_⟩
    · intro σ hσ
      exact not_nested_of_imp_bounds (hsym_tl σ) (hsym_hd σ hσ).2
    · intro ℓ hℓ
      exact not_nested_of_imp_bounds (hloan_tl ℓ) (hloan_hd ℓ hℓ).2
    · intro σ hσ
      simp only [projSymCountList]
      rcases hσ with h_v | ⟨ρ, ⟨w, hw, hw_s⟩ | ⟨p, hp, hp_s⟩⟩ | ⟨ρ, p, hp, hp_s⟩
      · simp only [List.any_cons, Bool.or_eq_true] at h_v
        rcases h_v with hv₀ | hv₁
        · exact bounds_left (hsym_hd σ (Or.inl hv₀))
        · exact bounds_right (hsym_tl σ (Or.inl hv₁))
      · rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact bounds_left (hsym_hd σ (Or.inr (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hw_s⟩⟩)))
        · exact bounds_right (hsym_tl σ (Or.inr (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hw_s⟩⟩)))
      · rcases List.mem_append.mp hp with hp₀' | hp₁'
        · exact bounds_left (hsym_hd σ (Or.inr (Or.inl ⟨ρ, Or.inr ⟨p, hp₀', hp_s⟩⟩)))
        · exact bounds_right (hsym_tl σ (Or.inr (Or.inl ⟨ρ, Or.inr ⟨p, hp₁', hp_s⟩⟩)))
      · rcases List.mem_append.mp hp with hp₀' | hp₁'
        · exact bounds_left (hsym_hd σ (Or.inr (Or.inr ⟨ρ, p, hp₀', hp_s⟩)))
        · exact bounds_right (hsym_tl σ (Or.inr (Or.inr ⟨ρ, p, hp₁', hp_s⟩)))
    · intro ℓ hℓ
      simp only [projLoanCountList]
      rcases hℓ with h_v | ⟨ρ, ⟨w, hw, hw_l⟩ | ⟨p, hp, hp_l⟩⟩ | ⟨ρ, p, hp, hp_l⟩
      · simp only [List.any_cons, Bool.or_eq_true] at h_v
        rcases h_v with hv₀ | hv₁
        · exact bounds_left (hloan_hd ℓ (Or.inl hv₀))
        · exact bounds_right (hloan_tl ℓ (Or.inl hv₁))
      · rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact bounds_left (hloan_hd ℓ (Or.inr (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hw_l⟩⟩)))
        · exact bounds_right (hloan_tl ℓ (Or.inr (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hw_l⟩⟩)))
      · rcases List.mem_append.mp hp with hp₀' | hp₁'
        · exact bounds_left (hloan_hd ℓ (Or.inr (Or.inl ⟨ρ, Or.inr ⟨p, hp₀', hp_l⟩⟩)))
        · exact bounds_right (hloan_tl ℓ (Or.inr (Or.inl ⟨ρ, Or.inr ⟨p, hp₁', hp_l⟩⟩)))
      · rcases List.mem_append.mp hp with hp₀' | hp₁'
        · exact bounds_left (hloan_hd ℓ (Or.inr (Or.inr ⟨ρ, p, hp₀', hp_l⟩)))
        · exact bounds_right (hloan_tl ℓ (Or.inr (Or.inr ⟨ρ, p, hp₁', hp_l⟩)))

/-- Number of fresh symbolic values consumed by `initExternNestedAbs` on type `τ`. -/
def Ty.initExternNestedSymCount : Ty → Nat
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then τ₀.initExternNestedSymCount + τ₁.initExternNestedSymCount else 0
  | .ref _ _ => 0
  | .refMut _ τ₀ => if τ₀.hasBorrows && τ₀.flatMut then 1 else 0
  | τ => if τ.isSymProjHead && τ.hasBorrows && τ.flatMut then 1 else 0

/-- Total number of symbolic values consumed by `initExternNestedListAbs` across `τs`. -/
def initExternNestedSymCountList : List Ty → Nat
  | [] => 0
  | τ :: τs => τ.initExternNestedSymCount + initExternNestedSymCountList τs

/-- Main abstraction external-borrow & projector map for `InitExternNested`. -/
def initExternNestedAbs (σ₀ : SymId) (ℓ₀ : Loan) : Ty → RegionVar → List Val × List AbsProj
  | .pair τ₀ τ₁, ρ' =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      let p₀ := initExternNestedAbs σ₀ ℓ₀ τ₀ ρ'
      let p₁ := initExternNestedAbs (σ₀ + τ₀.initExternNestedSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ'
      (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)
    else ([], [])
  | .refMut ρ τ₀, ρ' =>
    if τ₀.hasBorrows && τ₀.flatMut && !τ₀.containsRegion ρ then
      (if ρ' == ρ then [.borrowMut ℓ₀ (.ignored τ₀)] else [],
       if τ₀.containsRegion ρ' then [.projBorrows σ₀ τ₀ [ρ']] else [])
    else initExternAbs σ₀ ℓ₀ (.refMut ρ τ₀) ρ'
  | τ, ρ' => initExternAbs σ₀ ℓ₀ τ ρ'

/-- Pipe projector map for `InitExternNested`. -/
def initExternNestedPipe (ℓ₀ : Loan) : Ty → RegionVar → List AbsProj
  | .pair τ₀ τ₁, ρ' =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      initExternNestedPipe ℓ₀ τ₀ ρ' ++ initExternNestedPipe (ℓ₀ + τ₀.projLoanCount) τ₁ ρ'
    else []
  | .refMut ρ τ₀, ρ' =>
    if τ₀.hasBorrows && τ₀.flatMut && !τ₀.containsRegion ρ then
      if τ₀.containsRegion ρ' then [.pendingProjLoans ℓ₀ τ₀ [ρ']] else []
    else []
  | _, _ => []

/-- Computable check for `InitExternNested Ω τ (initExternNestedAbs σ₀ ℓ₀ τ) (initExternNestedPipe ℓ₀ τ)`. -/
def initExternNestedCheck (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : Ty → Bool
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      initExternNestedCheck Ω σ₀ ℓ₀ τ₀ &&
      initExternNestedCheck Ω (σ₀ + τ₀.initExternNestedSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁
    else Bool.true
  | .refMut ρ τ₀ =>
    if τ₀.hasBorrows && τ₀.flatMut && !τ₀.containsRegion ρ then
      !Ω.hasLoan ℓ₀ && !Ω.hasSym σ₀ && τ₀.noRefInRef
    else initExternCheck Ω σ₀ ℓ₀ (.refMut ρ τ₀)
  | τ => initExternCheck Ω σ₀ ℓ₀ τ

private theorem initExternSymCount_eq_nested_nonPair_nonMut {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nrm : ∀ r a, τ ≠ .refMut r a) :
    τ.initExternNestedSymCount = τ.initExternSymCount := by
  cases τ with
  | ref _ τ₀ =>
    simp only [Ty.initExternNestedSymCount, Ty.initExternSymCount]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact (Ty.initExternSymCount_eq_zero_of_canUnfoldShared hc.2).symm
    · rfl
  | pair _ _ => exact absurd rfl (h_np _ _)
  | refMut _ _ => exact absurd rfl (h_nrm _ _)
  | _ => rfl

private theorem initExternNestedAbs_nonPair_nonMut {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nrm : ∀ r a, τ ≠ .refMut r a) :
    initExternNestedAbs σ₀ ℓ₀ τ = initExternAbs σ₀ ℓ₀ τ := by
  funext ρ; cases τ <;> simp_all [initExternNestedAbs]

private theorem initExternNestedPipe_nonPair_nonMut {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nrm : ∀ r a, τ ≠ .refMut r a) :
    initExternNestedPipe ℓ₀ τ = fun _ => [] := by
  funext ρ; cases τ <;> simp_all [initExternNestedPipe]

theorem initExternNestedCheck_spec {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h : initExternNestedCheck Ω σ₀ ℓ₀ τ = Bool.true) :
    InitExternNested Ω τ (initExternNestedAbs σ₀ ℓ₀ τ) (initExternNestedPipe ℓ₀ τ) ∧
    (∀ σ, (AbsMap.containsSym (initExternNestedAbs σ₀ ℓ₀ τ) σ ∨
        PipeProjMap.containsSym (initExternNestedPipe ℓ₀ τ) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + τ.initExternNestedSymCount) ∧
    (∀ ℓ, (AbsMap.containsLoan (initExternNestedAbs σ₀ ℓ₀ τ) ℓ ∨
        PipeProjMap.containsLoan (initExternNestedPipe ℓ₀ τ) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + τ.projLoanCount) := by
  induction τ generalizing σ₀ ℓ₀ with
  | bool | int | unit | rawPtr _ | sum _ _ | unsafeCell _ | adt _ | ref _ _ _ =>
    simp only [initExternNestedCheck] at h
    obtain ⟨he, hsym, hloan⟩ := initExternCheck_spec h
    rw [initExternNestedAbs_nonPair_nonMut (by simp) (by simp),
        initExternNestedPipe_nonPair_nonMut (by simp) (by simp),
        initExternSymCount_eq_nested_nonPair_nonMut (by simp) (by simp)]
    refine ⟨.base he, ?_, ?_⟩
    · rintro σ (hs | ⟨ρ, p, hp, _⟩)
      · exact hsym σ hs
      · simp at hp
    · rintro ℓ (hl | ⟨ρ, p, hp, _⟩)
      · exact hloan ℓ hl
      · simp at hp
  | refMut ρ τ₀ _ =>
    simp only [initExternNestedCheck] at h
    split at h
    · rename_i hnest
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h hnest
      rcases hnest with ⟨⟨hbor, hflat⟩, hnoSelf⟩
      rcases h with ⟨⟨hfl, hfs⟩, hnr⟩
      have habs : initExternNestedAbs σ₀ ℓ₀ (.refMut ρ τ₀) =
          fun ρ' => (if ρ' == ρ then [.borrowMut ℓ₀ (.ignored τ₀)] else [],
                     if τ₀.containsRegion ρ' then [.projBorrows σ₀ τ₀ [ρ']] else []) := by
        funext ρ'; simp [initExternNestedAbs, hbor, hflat, hnoSelf]
      have hpipe : initExternNestedPipe ℓ₀ (.refMut ρ τ₀) =
          fun ρ' => if τ₀.containsRegion ρ' then [.pendingProjLoans ℓ₀ τ₀ [ρ']] else [] := by
        funext ρ'; simp [initExternNestedPipe, hbor, hflat, hnoSelf]
      rw [habs, hpipe]
      refine ⟨.refMutNested hbor hflat hnoSelf
        (State.freshLoan_of_hasLoan_false hfl) (State.freshSym_of_hasSym_false hfs) hnr, ?_, ?_⟩
      · rintro σ (⟨ρ', ⟨w, hw, hw_s⟩ | ⟨p, hp, hp_s⟩⟩ | ⟨ρ', p, hp, hp_s⟩)
        · dsimp only at hw; split at hw <;> simp_all [Val.containsSym]
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp only [AbsProj.containsSym, beq_iff_eq] at hp_s
            subst hp_s; simp [Ty.initExternNestedSymCount, hbor, hflat]
          · simp at hp
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp [AbsProj.containsSym] at hp_s
          · simp at hp
      · rintro ℓ (⟨ρ', ⟨w, hw, hw_l⟩ | ⟨p, hp, hp_l⟩⟩ | ⟨ρ', p, hp, hp_l⟩)
        · dsimp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw
            simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at hw_l
            subst hw_l; simp [Ty.projLoanCount]
          · simp at hw
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp [AbsProj.containsLoan] at hp_l
          · simp at hp
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp only [AbsProj.containsLoan, beq_iff_eq] at hp_l
            subst hp_l; simp [Ty.projLoanCount]
          · simp at hp
    · rename_i hnot
      obtain ⟨he, hsym, hloan⟩ := initExternCheck_spec h
      have hn : (τ₀.hasBorrows && τ₀.flatMut && !τ₀.containsRegion ρ) = Bool.false :=
        Bool.eq_false_iff.mpr hnot
      have habs : initExternNestedAbs σ₀ ℓ₀ (.refMut ρ τ₀) = initExternAbs σ₀ ℓ₀ (.refMut ρ τ₀) := by
        funext ρ'; simp [initExternNestedAbs, hn]
      have hpipe : initExternNestedPipe ℓ₀ (.refMut ρ τ₀) = fun _ => [] := by
        funext ρ'; simp [initExternNestedPipe, hn]
      rw [habs, hpipe]
      refine ⟨.base he, ?_, ?_⟩
      · rintro σ (hs | ⟨ρ', p, hp, _⟩)
        · have hs' := hsym σ hs
          simp only [Ty.initExternSymCount] at hs'
          exact ⟨hs'.1, Nat.lt_of_lt_of_le hs'.2 (Nat.add_le_add_left (Nat.zero_le _) _)⟩
        · simp at hp
      · rintro ℓ (hl | ⟨ρ', p, hp, _⟩)
        · exact hloan ℓ hl
        · simp at hp
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold initExternNestedCheck at h
    split at h
    · rename_i hbor
      simp only [Bool.and_eq_true] at h
      obtain ⟨he₀, hsym₀, hloan₀⟩ := ih₀ h.1
      obtain ⟨he₁, hsym₁, hloan₁⟩ := ih₁ h.2
      have h_abs : initExternNestedAbs σ₀ ℓ₀ (.pair τ₀ τ₁) =
          fun ρ => ((initExternNestedAbs σ₀ ℓ₀ τ₀ ρ).1 ++
            (initExternNestedAbs (σ₀ + τ₀.initExternNestedSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ).1,
            (initExternNestedAbs σ₀ ℓ₀ τ₀ ρ).2 ++
            (initExternNestedAbs (σ₀ + τ₀.initExternNestedSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ).2) := by
        funext ρ; simp [initExternNestedAbs, hbor]
      have h_pipe : initExternNestedPipe ℓ₀ (.pair τ₀ τ₁) =
          fun ρ => initExternNestedPipe ℓ₀ τ₀ ρ ++ initExternNestedPipe (ℓ₀ + τ₀.projLoanCount) τ₁ ρ := by
        funext ρ; simp [initExternNestedPipe, hbor]
      rw [h_abs, h_pipe]
      refine ⟨.pair he₀ he₁
        (fun ℓ hℓ₀ => ⟨fun hℓ₁ => Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le (hloan₀ ℓ hℓ₀).2 (hloan₁ ℓ (Or.inl hℓ₁)).1),
                       fun hℓ₁ => Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le (hloan₀ ℓ hℓ₀).2 (hloan₁ ℓ (Or.inr hℓ₁)).1)⟩)
        (fun σ hσ₀ => ⟨fun hσ₁ => Nat.lt_irrefl σ (Nat.lt_of_lt_of_le (hsym₀ σ hσ₀).2 (hsym₁ σ (Or.inl hσ₁)).1),
                       fun hσ₁ => Nat.lt_irrefl σ (Nat.lt_of_lt_of_le (hsym₀ σ hσ₀).2 (hsym₁ σ (Or.inr hσ₁)).1)⟩),
        ?_, ?_⟩
      · rintro σ (⟨ρ, ⟨w, hw, hs⟩ | ⟨p, hp, hs⟩⟩ | ⟨ρ, p, hp, hs⟩)
        · simp only [Ty.initExternNestedSymCount, hbor, ↓reduceIte]
          rcases List.mem_append.mp hw with hw₀ | hw₁
          · exact bounds_left (hsym₀ σ (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hs⟩⟩))
          · exact bounds_right (hsym₁ σ (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hs⟩⟩))
        · simp only [Ty.initExternNestedSymCount, hbor, ↓reduceIte]
          rcases List.mem_append.mp hp with hp₀ | hp₁
          · exact bounds_left (hsym₀ σ (Or.inl ⟨ρ, Or.inr ⟨p, hp₀, hs⟩⟩))
          · exact bounds_right (hsym₁ σ (Or.inl ⟨ρ, Or.inr ⟨p, hp₁, hs⟩⟩))
        · simp only [Ty.initExternNestedSymCount, hbor, ↓reduceIte]
          rcases List.mem_append.mp hp with hp₀ | hp₁
          · exact bounds_left (hsym₀ σ (Or.inr ⟨ρ, p, hp₀, hs⟩))
          · exact bounds_right (hsym₁ σ (Or.inr ⟨ρ, p, hp₁, hs⟩))
      · rintro ℓ (⟨ρ, ⟨w, hw, hl⟩ | ⟨p, hp, hl⟩⟩ | ⟨ρ, p, hp, hl⟩)
        · simp only [Ty.projLoanCount, hbor, ↓reduceIte]
          rcases List.mem_append.mp hw with hw₀ | hw₁
          · exact bounds_left (hloan₀ ℓ (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hl⟩⟩))
          · exact bounds_right (hloan₁ ℓ (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hl⟩⟩))
        · simp only [Ty.projLoanCount, hbor, ↓reduceIte]
          rcases List.mem_append.mp hp with hp₀ | hp₁
          · exact bounds_left (hloan₀ ℓ (Or.inl ⟨ρ, Or.inr ⟨p, hp₀, hl⟩⟩))
          · exact bounds_right (hloan₁ ℓ (Or.inl ⟨ρ, Or.inr ⟨p, hp₁, hl⟩⟩))
        · simp only [Ty.projLoanCount, hbor, ↓reduceIte]
          rcases List.mem_append.mp hp with hp₀ | hp₁
          · exact bounds_left (hloan₀ ℓ (Or.inr ⟨ρ, p, hp₀, hl⟩))
          · exact bounds_right (hloan₁ ℓ (Or.inr ⟨ρ, p, hp₁, hl⟩))
    · rename_i hnoBor
      have hnoBor' : (Ty.pair τ₀ τ₁).hasBorrows = Bool.false := Bool.eq_false_iff.mpr hnoBor
      have h_abs : initExternNestedAbs σ₀ ℓ₀ (.pair τ₀ τ₁) = fun _ => ([], []) := by
        funext ρ; simp [initExternNestedAbs, hnoBor']
      have h_pipe : initExternNestedPipe ℓ₀ (.pair τ₀ τ₁) = fun _ => [] := by
        funext ρ; simp [initExternNestedPipe, hnoBor']
      rw [h_abs, h_pipe]
      refine ⟨.base (.symbolic hnoBor'), ?_, ?_⟩
      · rintro σ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;> simp at *
      · rintro ℓ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;> simp at *

/-- Main abstraction external-borrow & projector map across `τs` for `InitExternNestedList`. -/
def initExternNestedListAbs (σ₀ : SymId) (ℓ₀ : Loan) : List Ty → RegionVar → List Val × List AbsProj
  | [], _ => ([], [])
  | τ :: τs, ρ =>
    let p₀ := initExternNestedAbs σ₀ ℓ₀ τ ρ
    let p₁ := initExternNestedListAbs (σ₀ + τ.initExternNestedSymCount) (ℓ₀ + τ.projLoanCount) τs ρ
    (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)

/-- Pipe projector map across `τs` for `InitExternNestedList`. -/
def initExternNestedListPipe (ℓ₀ : Loan) : List Ty → RegionVar → List AbsProj
  | [], _ => []
  | τ :: τs, ρ =>
    initExternNestedPipe ℓ₀ τ ρ ++ initExternNestedListPipe (ℓ₀ + τ.projLoanCount) τs ρ

/-- Computable check for `InitExternNestedList Ω τs ...`. -/
def initExternNestedListCheck (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : List Ty → Bool
  | [] => Bool.true
  | τ :: τs =>
    initExternNestedCheck Ω σ₀ ℓ₀ τ &&
    initExternNestedListCheck Ω (σ₀ + τ.initExternNestedSymCount) (ℓ₀ + τ.projLoanCount) τs

theorem initExternNestedListCheck_spec {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τs : List Ty}
    (h : initExternNestedListCheck Ω σ₀ ℓ₀ τs = Bool.true) :
    InitExternNestedList Ω τs (initExternNestedListAbs σ₀ ℓ₀ τs) (initExternNestedListPipe ℓ₀ τs) ∧
    (∀ σ, (AbsMap.containsSym (initExternNestedListAbs σ₀ ℓ₀ τs) σ ∨
        PipeProjMap.containsSym (initExternNestedListPipe ℓ₀ τs) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + initExternNestedSymCountList τs) ∧
    (∀ ℓ, (AbsMap.containsLoan (initExternNestedListAbs σ₀ ℓ₀ τs) ℓ ∨
        PipeProjMap.containsLoan (initExternNestedListPipe ℓ₀ τs) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + projLoanCountList τs) := by
  induction τs generalizing σ₀ ℓ₀ with
  | nil =>
    refine ⟨.nil, ?_, ?_⟩
    · rintro σ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;>
        simp [initExternNestedListAbs, initExternNestedListPipe] at *
    · rintro ℓ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;>
        simp [initExternNestedListAbs, initExternNestedListPipe] at *
  | cons τ τs ih =>
    simp only [initExternNestedListCheck, Bool.and_eq_true] at h
    obtain ⟨he_hd, hsym_hd, hloan_hd⟩ := initExternNestedCheck_spec h.1
    obtain ⟨he_tl, hsym_tl, hloan_tl⟩ := ih h.2
    refine ⟨.cons he_hd he_tl
      (fun ℓ hℓ₀ => ⟨fun hℓ₁ => Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le (hloan_hd ℓ hℓ₀).2 (hloan_tl ℓ (Or.inl hℓ₁)).1),
                     fun hℓ₁ => Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le (hloan_hd ℓ hℓ₀).2 (hloan_tl ℓ (Or.inr hℓ₁)).1)⟩)
      (fun σ hσ₀ => ⟨fun hσ₁ => Nat.lt_irrefl σ (Nat.lt_of_lt_of_le (hsym_hd σ hσ₀).2 (hsym_tl σ (Or.inl hσ₁)).1),
                     fun hσ₁ => Nat.lt_irrefl σ (Nat.lt_of_lt_of_le (hsym_hd σ hσ₀).2 (hsym_tl σ (Or.inr hσ₁)).1)⟩),
      ?_, ?_⟩
    · rintro σ (⟨ρ, ⟨w, hw, hs⟩ | ⟨p, hp, hs⟩⟩ | ⟨ρ, p, hp, hs⟩)
      · simp only [initExternNestedSymCountList]
        rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact bounds_left (hsym_hd σ (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hs⟩⟩))
        · exact bounds_right (hsym_tl σ (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hs⟩⟩))
      · simp only [initExternNestedSymCountList]
        rcases List.mem_append.mp hp with hp₀ | hp₁
        · exact bounds_left (hsym_hd σ (Or.inl ⟨ρ, Or.inr ⟨p, hp₀, hs⟩⟩))
        · exact bounds_right (hsym_tl σ (Or.inl ⟨ρ, Or.inr ⟨p, hp₁, hs⟩⟩))
      · simp only [initExternNestedSymCountList]
        rcases List.mem_append.mp hp with hp₀ | hp₁
        · exact bounds_left (hsym_hd σ (Or.inr ⟨ρ, p, hp₀, hs⟩))
        · exact bounds_right (hsym_tl σ (Or.inr ⟨ρ, p, hp₁, hs⟩))
    · rintro ℓ (⟨ρ, ⟨w, hw, hl⟩ | ⟨p, hp, hl⟩⟩ | ⟨ρ, p, hp, hl⟩)
      · simp only [projLoanCountList]
        rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact bounds_left (hloan_hd ℓ (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hl⟩⟩))
        · exact bounds_right (hloan_tl ℓ (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hl⟩⟩))
      · simp only [projLoanCountList]
        rcases List.mem_append.mp hp with hp₀ | hp₁
        · exact bounds_left (hloan_hd ℓ (Or.inl ⟨ρ, Or.inr ⟨p, hp₀, hl⟩⟩))
        · exact bounds_right (hloan_tl ℓ (Or.inl ⟨ρ, Or.inr ⟨p, hp₁, hl⟩⟩))
      · simp only [projLoanCountList]
        rcases List.mem_append.mp hp with hp₀ | hp₁
        · exact bounds_left (hloan_hd ℓ (Or.inr ⟨ρ, p, hp₀, hl⟩))
        · exact bounds_right (hloan_tl ℓ (Or.inr ⟨ρ, p, hp₁, hl⟩))

/-- Enumerate all loan IDs (`loan^m`, `loan^s`, `borrow^m`, `borrow^s`, `borrow^r`) in `v`. -/
def Val.allLoans : Val → List Loan
  | .loanMut ℓ _ | .borrowShr ℓ _ | .borrowRes ℓ _ => [ℓ]
  | .borrowMut ℓ v | .loanShr ℓ v => ℓ :: v.allLoans
  | .left v _ | .right v _ => v.allLoans
  | .pair v₀ v₁ => v₀.allLoans ++ v₁.allLoans
  | .lit _ | .rawPtr _ _ _ | .bot _ | .sym _ _ | .symB _ _ | .ignored _ => []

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
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ =>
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
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => none

/-- Find the first mutable loan (`loan^m`) occurring in a value `v`. -/
def Val.firstMutLoan? : Val → Option Loan
  | .loanMut ℓ _ => some ℓ
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.firstMutLoan?
  | .pair v₀ v₁ => v₀.firstMutLoan?.orElse (fun _ => v₁.firstMutLoan?)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => none

/-- Find the first loan (`loan^m` or `loan^s`) occurring in `v` that is not in `skip`. -/
def Val.firstLoanExcept? (skip : List Loan) : Val → Option Loan
  | .loanMut ℓ _ => if skip.contains ℓ then none else some ℓ
  | .loanShr ℓ v => if skip.contains ℓ then v.firstLoanExcept? skip else some ℓ
  | .left v _ | .right v _ | .borrowMut _ v => v.firstLoanExcept? skip
  | .pair v₀ v₁ => (v₀.firstLoanExcept? skip).orElse (fun _ => v₁.firstLoanExcept? skip)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => none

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

/-- Computable check for whether `v` can be split out of a pending mutable borrow.
    Factored into a 1-line helper matching `ReorgITreeM.splitPendingMutBorrow`. -/
def canSplitPendingMutCheck (v : Val) : Bool :=
  v.canSplitPendingMut

private def endAbsStepFor (Ω : State) (A : RegionAbs) : ReorgStep :=
  let needsNested :=
    (Ω.abs.any fun C => C.waitsOn.contains A.absId) ||
    A.vals.any (fun v => match v with
      | .borrowMut _ (.ignored τ_in) => τ_in.hasBorrows && τ_in.nestedMutShapeOk
      | _ => Bool.false)
  if needsNested then .endAbsNested A.absId else .endAbs A.absId

private def Val.allBorrowMutLoans : Val → List Loan
  | .borrowMut ℓ v => ℓ :: v.allBorrowMutLoans
  | .loanShr _ v | .left v _ | .right v _ => v.allBorrowMutLoans
  | .pair v₀ v₁ => v₀.allBorrowMutLoans ++ v₁.allBorrowMutLoans
  | _ => []

/-- Extract the root identifier of a hole, if it is rooted at an environment identifier. -/
private def holeRootIdent? : Hole → Option Ident
  | .id id => some id
  | .abs _ _ => none
  | .step h _ => holeRootIdent? h

/-- Enumerate all `loan^m` / `loan^s` IDs occurring inside `v`. -/
private def valAllLoanIds : Val → List Loan
  | .loanMut ℓ _ => [ℓ]
  | .loanShr ℓ v => ℓ :: valAllLoanIds v
  | .left v _ | .right v _ | .borrowMut _ v => valAllLoanIds v
  | .pair v₀ v₁ => valAllLoanIds v₀ ++ valAllLoanIds v₁
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => []

private def stepToClearAbsProjsOrLoan? (fixedAbs : List AbsId) (Ω : State)
    (fuel : Nat) (A : RegionAbs) (skipRetVar? : Option Var := none)
    (skipLoans : List Loan := []) : Option (ReorgStep ⊕ Loan) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if !A.waitsOn.isEmpty then
      A.waitsOn.findSome? fun waitId =>
        if !fixedAbs.contains waitId then
          (Ω.findAbs? waitId).bind (fun B =>
            if !B.isStatic then stepToClearAbsProjsOrLoan? fixedAbs Ω fuel' B skipRetVar? skipLoans
            else none)
        else none
    else if A.hasNoActiveLoans then some (.inl (endAbsStepFor Ω A))
    else
      match A.vals.findSome? (Val.firstLoanExcept? skipLoans) with
      | some ℓ' => some (.inr ℓ')
      | none =>
        A.projs.findSome? fun
          | .projLoans σ _ _ =>
            (Ω.abs.findSome? fun B =>
              if B.absId != A.absId && !fixedAbs.contains B.absId && !B.isStatic &&
                 B.projs.any (fun p => p.isProjBorrows && (p.symId == σ)) then
                stepToClearAbsProjsOrLoan? fixedAbs Ω fuel' B skipRetVar? skipLoans
              else none).orElse fun _ =>
              (Ω.allHoles.findSome? fun h =>
                if skipRetVar?.any (fun rv => holeRootIdent? h == some (.var rv)) then none else
                match Ω.lookup h with
                | some (.symB σ' (.refMut _ τ₀)) =>
                  if σ' == σ && !h.insideAbs then
                    some (if τ₀.hasBorrows then .expandSymRefMutNested h else .expandSymRefMut h)
                  else none
                | some (.symB σ' (.ref _ _)) =>
                  if σ' == σ && (!h.insideAbs || h.insideSharedValue) then some (.expandSymRef h) else none
                | some (.symB σ' (.pair _ _)) =>
                  if σ' == σ && (!h.insideAbs || h.insideSharedValue) then some (.expandSymPair h) else none
                | _ => none).map Sum.inl
          | _ => none

/-- Heuristic to find the next `ReorgStep` needed to end loan `ℓ` in `Ω`. -/
def stepToEndLoan? (fixedAbs : List AbsId) (Ω : State)
    (fuel : Nat) (ℓ : Loan) (skipRetVar? : Option Var := none)
    (skipLoans : List Loan := []) : Option ReorgStep :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let clearAbs (A : RegionAbs) : Option ReorgStep :=
      match stepToClearAbsProjsOrLoan? fixedAbs Ω 10 A skipRetVar? skipLoans with
      | some (.inl step) => some step
      | some (.inr ℓ') => stepToEndLoan? fixedAbs Ω fuel' ℓ' skipRetVar? skipLoans
      | none => none
    match Ω.findMutLoanHole? ℓ with
    | some h_loan =>
      match Ω.findAnyMutBorrowHole? ℓ with
      | some h_bor =>
        if skipRetVar?.any (fun rv => holeRootIdent? h_bor == some (.var rv)) then none else
        match enclosingMutBorrowLoan? Ω h_bor with
        | some ℓ_outer => stepToEndLoan? fixedAbs Ω fuel' ℓ_outer skipRetVar? skipLoans
        | none =>
          match Ω.lookup h_bor with
          | some (.borrowMut _ v) =>
            if Ω.abs.any (fun B => B.projs.any (fun p => p.isPendingProjBorrows && p.containsLoan ℓ)) then
              if canSplitPendingMutCheck v then some (.splitPendingMut ℓ)
              else
                match v.firstLoan? with
                | some ℓ' => stepToEndLoan? fixedAbs Ω fuel' ℓ' skipRetVar? skipLoans
                | none => none
            else if h_loan.insideStaticAbs Ω then
              if v.isPlainVal then some (.dropStaticMut h_bor)
              else
                match v.firstLoan? with
                | some ℓ' => stepToEndLoan? fixedAbs Ω fuel' ℓ' skipRetVar? skipLoans
                | none => none
            else if v.canEndMutBor then some (.endMut ℓ)
            else
              match v.firstLoan? with
              | some ℓ' => stepToEndLoan? fixedAbs Ω fuel' ℓ' skipRetVar? skipLoans
              | none => none
          | _ => none
      | none =>
        match Ω.abs.find? (fun A => !fixedAbs.contains A.absId && !A.isStatic &&
            A.vals.any (fun w => match w with | .borrowMut ℓ' _ => ℓ' == ℓ | _ => Bool.false)) with
        | some A =>
          match A.vals.findSome? (Val.firstLoanExcept? skipLoans) with
          | some ℓ' => stepToEndLoan? fixedAbs Ω fuel' ℓ' skipRetVar? skipLoans
          | none => clearAbs A
        | none =>
          match h_loan with
          | .abs absId idx =>
            if h_loan.insideStaticAbs Ω && !Ω.hasBorrowMut ℓ then
              withNat absId fun absId =>
              withNat idx fun idx =>
              some (.dropStaticLoanMut absId idx)
            else none
          | _ => none
    | none =>
      match Ω.findSharedLoanHole? ℓ with
      | some h_shr_loan =>
        match Ω.findAnyShrBorrowHole? ℓ with
        | some h_bor =>
          if skipRetVar?.any (fun rv => holeRootIdent? h_bor == some (.var rv)) then none else
          match enclosingMutBorrowLoan? Ω h_bor with
          | some ℓ_outer => stepToEndLoan? fixedAbs Ω fuel' ℓ_outer skipRetVar? skipLoans
          | none => some (.endShrBor ℓ)
        | none =>
          match Ω.abs.find? (fun A => !fixedAbs.contains A.absId && !A.isStatic && A.containsBorrowShrRes ℓ) with
          | some A =>
            match A.vals.findSome? (Val.firstLoanExcept? skipLoans) with
            | some ℓ' => stepToEndLoan? fixedAbs Ω fuel' ℓ' skipRetVar? skipLoans
            | none => clearAbs A
          | none =>
            if !Ω.hasBorrowShrRes ℓ && (!h_shr_loan.insideStaticAbs Ω || h_shr_loan.insideSharedValue) then
              some (.endShrLoan ℓ)
            else none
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
              match Ω.abs.find? (fun A => !fixedAbs.contains A.absId && !A.isStatic && A.containsBorrowShrRes ℓ) with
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
    | some v => if k == .imm then v.firstMutLoan? else v.firstLoan?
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

/-- Find a symbolic expansion `ReorgStep` (`expandPair`, `expandSymPair`,
    `expandSymRefMut`, or `expandSymRef`) blocking projection or dereferencing along `p` in `Ω`. -/
def findExpandSymStepForPlace? (Ω : State) (k : Cap) : Place → Option ReorgStep
  | .var _ _ => none
  | .proj q f =>
    match findExpandSymStepForPlace? Ω k q with
    | some step => some step
    | none =>
      if f == .fst || f == .snd then
        match resolvePlace? Ω k q with
        | some h₀ =>
          let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀
          match Ω.lookup h with
          | some (.sym _ (.pair _ _)) => some (.expandPair h)
          | some (.symB _ (.pair _ _)) => some (.expandSymPair h)
          | _ => none
        | none => none
      else none
  | .deref q =>
    match findExpandSymStepForPlace? Ω k q with
    | some step => some step
    | none =>
      match resolvePlace? Ω k q with
      | some h₀ =>
        let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀
        match Ω.lookup h with
        | some (.symB _ (.refMut _ τ₀)) =>
          some (if τ₀.hasBorrows then .expandSymRefMutNested h else .expandSymRefMut h)
        | some (.symB _ (.ref _ _)) => some (.expandSymRef h)
        | _ => none
      | none => none

/-- Find a symbolic pair hole blocking operand evaluation in `Ω`. -/
def findExpandPairHoleForOp? (Ω : State) : Operand → Option Hole
  | .move p => findExpandPairHoleForPlace? Ω .mov p
  | .copy p => findExpandPairHoleForPlace? Ω .imm p
  | .lit _ => none
  | .left op _ | .right op _ => findExpandPairHoleForOp? Ω op
  | .pair op₀ op₁ => (findExpandPairHoleForOp? Ω op₀).orElse (fun _ => findExpandPairHoleForOp? Ω op₁)

/-- Find a symbolic expansion `ReorgStep` blocking operand evaluation in `Ω`,
    including expanding a `Val.symB` at the root of `.copy p` if copyable by structure. -/
def findExpandSymStepForOp? (Ω : State) : Operand → Option ReorgStep
  | .move p => findExpandSymStepForPlace? Ω .mov p
  | .copy p =>
    match findExpandSymStepForPlace? Ω .imm p with
    | some step => some step
    | none =>
      match resolvePlace? Ω .imm p with
      | some h₀ =>
        let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k_imm h₀ v₀ | none => h₀
        match Ω.lookup h with
        | some (.symB _ (.pair _ _)) => some (.expandSymPair h)
        | some (.symB _ (.refMut _ τ₀)) =>
          some (if τ₀.hasBorrows then .expandSymRefMutNested h else .expandSymRefMut h)
        | some (.symB _ (.ref _ _)) => some (.expandSymRef h)
        | _ => none
      | none => none
  | .lit _ => none
  | .left op _ | .right op _ => findExpandSymStepForOp? Ω op
  | .pair op₀ op₁ => (findExpandSymStepForOp? Ω op₀).orElse (fun _ => findExpandSymStepForOp? Ω op₁)
  where
    k_imm := Cap.imm

/-- Find a symbolic pair hole blocking rvalue evaluation in `Ω`. -/
def findExpandPairHoleForRval? (Ω : State) : Rval → Option Hole
  | .op o | .unop _ o => findExpandPairHoleForOp? Ω o
  | .binop _ o₀ o₁ => (findExpandPairHoleForOp? Ω o₀).orElse (fun _ => findExpandPairHoleForOp? Ω o₁)
  | .mutBorrow p | .reservedBorrow p => findExpandPairHoleForPlace? Ω .mut p
  | .sharedBorrow p | .rawPtr p => findExpandPairHoleForPlace? Ω .imm p

/-- Find a symbolic expansion `ReorgStep` blocking rvalue evaluation in `Ω`. -/
def findExpandSymStepForRval? (Ω : State) : Rval → Option ReorgStep
  | .op o | .unop _ o => findExpandSymStepForOp? Ω o
  | .binop _ o₀ o₁ => (findExpandSymStepForOp? Ω o₀).orElse (fun _ => findExpandSymStepForOp? Ω o₁)
  | .mutBorrow p | .reservedBorrow p => findExpandSymStepForPlace? Ω .mut p
  | .sharedBorrow p | .rawPtr p => findExpandSymStepForPlace? Ω .imm p

/-- All holes `(h, w)` in `v` (starting from `base`) that are not inside a borrowed value (`!h.insideBorrowedValue`). -/
def Val.nonBorrowedHoles (base : Hole) : Val → List (Hole × Val)
  | .pair v₀ v₁ =>
    (base, .pair v₀ v₁) ::
      (v₀.nonBorrowedHoles (.step base .fst) ++ v₁.nonBorrowedHoles (.step base .snd))
  | .left v τ => (base, .left v τ) :: v.nonBorrowedHoles (.step base .left)
  | .right v τ => (base, .right v τ) :: v.nonBorrowedHoles (.step base .right)
  | v => [(base, v)]

/-- Whether `τ` contains any `'static` shared reference `.ref staticRegion _`. -/
def Ty.hasStaticSharedRef : Ty → Bool
  | .ref ρ τ => (ρ == staticRegion) || τ.hasStaticSharedRef
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasStaticSharedRef || τ₁.hasStaticSharedRef
  | .refMut _ τ | .unsafeCell τ => τ.hasStaticSharedRef
  | _ => Bool.false

private def valBorrowShrLoans : Val → List Loan
  | .borrowShr ℓ _ => [ℓ]
  | .pair a b => valBorrowShrLoans a ++ valBorrowShrLoans b
  | .left a _ | .right a _ | .borrowMut _ a | .loanShr _ a => valBorrowShrLoans a
  | _ => []

/-- Check if `h_bor` holds `.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)` backed by
    `.loanMut ℓ_leak τ ∈ A_static.vals` and can be frozen via `ReorgStep.freezeStatic`. -/
def tryFreezeStaticAtHole? (Ω : State) (h_bor : Hole) : Option ReorgStep :=
  match Ω.lookup h_bor with
  | some (.borrowMut ℓ_leak (.loanShr _ _)) =>
    if !h_bor.insideBorrowedValue && !h_bor.insideAbs then
      match findStaticLoanMutIdx? Ω ℓ_leak with
      | some (absId, idx, _) =>
        withNat absId fun absId =>
        withNat idx fun idx =>
        let step := ReorgStep.freezeStatic h_bor absId idx
        if (runReorgStep? Ω step).isSome then some step else none
      | none => none
    else none
  | _ => none

/-- Check if shared loan `ℓ_s` sits directly inside `h_bor : .borrowMut ℓ_leak (.loanShr ℓ_s v_plain)`
    backed by `A_static` and can be frozen via `ReorgStep.freezeStatic`. -/
def findFreezeStaticForShrLoan? (Ω : State) (ℓ_s : Loan) : Option ReorgStep :=
  match Ω.findSharedLoanHole? ℓ_s with
  | some (.step h_bor .borrowMut) => tryFreezeStaticAtHole? Ω h_bor
  | _ => none

/-- Check if `h_bor` holds `.borrowMut ℓ_leak (.loanShr ℓ_s v_shr)` backed by
    `.loanMut ℓ_leak τ ∈ A_static.vals`, ending any dead inner sub-loans inside `v_shr` first
    and then freezing via `ReorgStep.freezeStatic`. -/
def prepOrFreezeStaticAtHole? (fixedAbs : List AbsId) (Ω : State) (h_bor : Hole)
    (skipRetVar? : Option Var := none) (skipLoans : List Loan := []) : Option ReorgStep :=
  match Ω.lookup h_bor with
  | some (.borrowMut ℓ_leak (.loanShr _ v_shr)) =>
    if !h_bor.insideBorrowedValue && !h_bor.insideAbs &&
       (findStaticLoanMutIdx? Ω ℓ_leak).isSome then
      if !v_shr.isPlainVal then
        match v_shr.firstLoanExcept? skipLoans with
        | some ℓ_sub =>
          (stepToEndLoan? fixedAbs Ω 10 ℓ_sub skipRetVar? skipLoans).filter
            (fun step => (runReorgStep? Ω step).isSome)
        | none => none
      else
        tryFreezeStaticAtHole? Ω h_bor
    else none
  | _ => none

/-- End any dead inner sub-loans inside `.loanShr ℓ_s v_shr` (whether in `A_static` or in an
    unfrozen `'static` `.borrowMut`), and when `needStatic = true` freeze `ℓ_s` into `A_static`. -/
def prepOrFreezeStaticForShrLoan? (fixedAbs : List AbsId) (Ω : State) (ℓ_s : Loan)
    (needStatic : Bool) (skipRetVar? : Option Var := none) (skipLoans : List Loan := []) :
    Option ReorgStep :=
  match Ω.findSharedLoanHole? ℓ_s with
  | some h_loan =>
    let endInner? : Option ReorgStep :=
      match Ω.lookup h_loan with
      | some (.loanShr _ v_shr) =>
        if !v_shr.isPlainVal then
          match v_shr.firstLoanExcept? skipLoans with
          | some ℓ_sub =>
            (stepToEndLoan? fixedAbs Ω 10 ℓ_sub skipRetVar? skipLoans).filter
              (fun step => (runReorgStep? Ω step).isSome)
          | none => none
        else none
      | _ => none
    endInner?.orElse fun _ =>
      if needStatic then findFreezeStaticForShrLoan? Ω ℓ_s else none
  | none => none

private def findCallShrArgReorgInVal? (fixedAbs : List AbsId) (Ω : State) (skipLoans : List Loan) :
    Val → Ty → Option ReorgStep
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    (findCallShrArgReorgInVal? fixedAbs Ω skipLoans v₀ τ₀).orElse fun _ =>
      findCallShrArgReorgInVal? fixedAbs Ω skipLoans v₁ τ₁
  | .left v₀ _, .sum τ₀ _ =>
    findCallShrArgReorgInVal? fixedAbs Ω skipLoans v₀ τ₀
  | .right v₁ _, .sum _ τ₁ =>
    findCallShrArgReorgInVal? fixedAbs Ω skipLoans v₁ τ₁
  | .borrowShr ℓ_s _, .ref ρ τ_in =>
    if !τ_in.hasBorrows then
      prepOrFreezeStaticForShrLoan? fixedAbs Ω ℓ_s (ρ == staticRegion) none skipLoans
    else none
  | _, _ => none

private def evalOrReadArgOp? (Ω : State) (op : Operand) : Option Val :=
  match evalOp? Ω Ω.nextSym op with
  | some (v, _) => some v
  | none =>
    match op with
    | .move p | .copy p => (resolvePlace? Ω .imm p).bind Ω.lookup
    | _ => none

private def collectOpBorrowShrLoans (Ω : State) : Operand → List Loan
  | .pair op₀ op₁ => collectOpBorrowShrLoans Ω op₀ ++ collectOpBorrowShrLoans Ω op₁
  | .left op₀ _ | .right op₀ _ => collectOpBorrowShrLoans Ω op₀
  | op =>
    match evalOrReadArgOp? Ω op with
    | some v => valBorrowShrLoans v
    | none => []

private def findCallShrArgReorgInOp? (fixedAbs : List AbsId) (Ω : State) (skipLoans : List Loan) :
    Operand → Ty → Option ReorgStep
  | .pair op₀ op₁, .pair τ₀ τ₁ =>
    (findCallShrArgReorgInOp? fixedAbs Ω skipLoans op₀ τ₀).orElse fun _ =>
      findCallShrArgReorgInOp? fixedAbs Ω skipLoans op₁ τ₁
  | .left op₀ _, .sum τ₀ _ =>
    findCallShrArgReorgInOp? fixedAbs Ω skipLoans op₀ τ₀
  | .right op₁ _, .sum _ τ₁ =>
    findCallShrArgReorgInOp? fixedAbs Ω skipLoans op₁ τ₁
  | op, τ =>
    (evalOrReadArgOp? Ω op).bind fun v =>
      findCallShrArgReorgInVal? fixedAbs Ω skipLoans v τ

/-- Shared function-exit reorganization policy for `.ret` (`skipRetVar? = some retVar`) and
    `.panic` (`skipRetVar? = none`, where `retVar` is dropped to `.bot` rather than returned). -/
def pickExitReorgStep? (fixedAbs : List AbsId) (Ω : State) (skipRetVar? : Option Var := none) :
    Option ReorgStep :=
  let tryRunStep? (step : ReorgStep) : Option ReorgStep :=
    if (runReorgStep? Ω step).isSome then some step else none
  let isSkippedIdent (id : Ident) : Bool :=
    skipRetVar?.any (fun rv => id == .var rv)
  let v_ret? := skipRetVar?.bind (fun rv => Ω (.var rv))
  match (v_ret?.bind Val.firstResBorrow?).bind (fun ℓ_res =>
      (stepToActivateReserved? fixedAbs Ω 10 ℓ_res).bind tryRunStep?) with
  | some step => some step
  | none =>
    let retLoans := match v_ret? with | some v_ret => v_ret.allLoans | none => []
    match retLoans.findSome? (fun ℓ_s =>
        prepOrFreezeStaticForShrLoan? fixedAbs Ω ℓ_s Bool.true skipRetVar? retLoans) with
    | some step => some step
    | none =>
      let tryEndStep? (ℓ : Loan) : Option ReorgStep :=
        (stepToEndLoan? fixedAbs Ω 10 ℓ (skipRetVar? := skipRetVar?) (skipLoans := retLoans)).bind tryRunStep?
      let envList := Iris.Std.FiniteMap.toList (M := StateF) Ω.env
      let envFast? :=
        envList.findSome? (fun (_, v) =>
          (v.firstLoanExcept? retLoans).bind tryEndStep?)
      envFast?.orElse fun _ =>
        let pendingSplitStep? :=
          envList.findSome? fun (id, v) =>
            if isSkippedIdent id then none
            else v.allBorrowMutLoans.findSome? fun ℓ =>
              if Ω.abs.any (fun B => B.projs.any (fun p => p.isPendingProjBorrows && p.containsLoan ℓ)) then
                tryEndStep? ℓ
              else none
        pendingSplitStep?.orElse fun _ =>
        (Ω.abs.findSome? fun A =>
          if !fixedAbs.contains A.absId && !A.isStatic && A.hasNoActiveLoans && A.waitsOn.isEmpty then
            tryRunStep? (endAbsStepFor Ω A)
          else none)
        |>.orElse fun _ =>
        (Ω.abs.findSome? fun A =>
          if !fixedAbs.contains A.absId && !A.isStatic then
            match stepToClearAbsProjsOrLoan? fixedAbs Ω 10 A (skipRetVar? := skipRetVar?) (skipLoans := retLoans) with
            | some (.inl step) => tryRunStep? step
            | some (.inr ℓ') => tryEndStep? ℓ'
            | none => none
          else none).orElse fun _ =>
        (Ω.abs.findSome? fun A =>
          if !fixedAbs.contains A.absId && !A.isStatic && A.waitsOn.isEmpty then
            (A.vals.findSome? (Val.firstLoanExcept? retLoans)).bind tryEndStep?
          else none).orElse fun _ =>
        (envList.findSome? (fun (_, v) =>
          (valAllLoanIds v).findSome? fun ℓ =>
            if retLoans.contains ℓ then none else tryEndStep? ℓ))
        |>.orElse fun _ =>
        (Ω.abs.findSome? fun A =>
          if !fixedAbs.contains A.absId && !A.isStatic && A.waitsOn.isEmpty then
            ((A.vals.flatMap valAllLoanIds).findSome? fun ℓ' =>
              if retLoans.contains ℓ' then none else tryEndStep? ℓ').orElse fun _ =>
              tryRunStep? (endAbsStepFor Ω A)
          else none).orElse fun _ =>
        let dropStaticShrRet? :=
          envList.findSome? fun (id, v) =>
            if isSkippedIdent id then none
            else
              (v.nonBorrowedHoles (.id id)).findSome? fun (h_bor, w) =>
                match w with
                | .borrowShr ℓ_s _ | .borrowRes ℓ_s _ =>
                  if !retLoans.contains ℓ_s && (findStaticLoanShrAbs? Ω ℓ_s).isSome then
                    (Ω.findSharedLoanHole? ℓ_s).bind (fun h_loan =>
                      tryRunStep? (.endShrBorHole h_bor h_loan))
                  else none
                | _ => none
        dropStaticShrRet?.orElse fun _ =>
        let endStaticInnerShrLoanRet? :=
          Ω.abs.findSome? fun A =>
            if !A.isStatic then none
            else
              (List.range A.vals.length).findSome? fun idx =>
                match (A.vals[idx]? : Option Val) with
                | some v =>
                  (v.allSubHoles (.abs A.absId idx)).reverse.findSome? fun h =>
                    if h.insideSharedValue then
                      match Ω.lookup h with
                      | some (.loanShr ℓ' _) =>
                        if !retLoans.contains ℓ' && !Ω.hasBorrowShrRes ℓ' then
                          tryRunStep? (.endShrLoan ℓ')
                        else none
                      | _ => none
                    else none
                | none => none
        endStaticInnerShrLoanRet?.orElse fun _ =>
        let dropOrFreezeStaticMutRet? :=
          envList.findSome? fun (id, v) =>
            if isSkippedIdent id then none
            else
              (v.nonBorrowedHoles (.id id)).findSome? fun (h_bor, w) =>
                match w with
                | .borrowMut ℓ v_in =>
                  if !retLoans.contains ℓ && (findStaticLoanMut? Ω ℓ).isSome then
                    if v_in.isPlainVal then tryRunStep? (.dropStaticMut h_bor)
                    else
                      match v_in.firstLoanExcept? retLoans with
                      | some ℓ_in => tryEndStep? ℓ_in
                      | none => prepOrFreezeStaticAtHole? fixedAbs Ω h_bor skipRetVar? retLoans
                  else none
                | _ => none
        dropOrFreezeStaticMutRet?.orElse fun _ =>
        let dropStaticLoanMutRet? :=
          Ω.abs.findSome? fun A =>
            if !A.isStatic then none
            else
              (List.range A.vals.length).findSome? fun idx =>
                match (A.vals[idx]? : Option Val) with
                | some (.loanMut ℓ _) =>
                  if !retLoans.contains ℓ && !Ω.hasBorrowMut ℓ then
                    withNat A.absId fun aid =>
                    withNat idx fun i =>
                    tryRunStep? (.dropStaticLoanMut aid i)
                  else none
                | _ => none
        dropStaticLoanMutRet?.orElse fun _ =>
          Ω.abs.findSome? fun A =>
            if A.isStatic && A.vals.isEmpty && A.projs.isEmpty then
              withNat A.absId fun aid =>
              tryRunStep? (.clearStaticAbs aid)
            else none

/-- Heuristic selecting the next `ReorgStep` when statement `s` is blocked by a loan,
    reserved borrow, symbolic pair, `Val.symB`, or un-frozen `'static` shared borrow in `Ω`. -/
def pickReorgForStmt? (fixedAbs : List AbsId) (Ω : State) (s : Stmt) (retVar : Var := "ret")
    (prog : Prog := []) : Option ReorgStep :=
  match s with
  | .assign p rv =>
    match (findBlockingLoanForRval? Ω rv).orElse (fun _ => findBlockingLoanForPlace? Ω .mut p) with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none =>
      match (findExpandSymStepForRval? Ω rv).orElse (fun _ => findExpandSymStepForPlace? Ω .mut p) with
      | some step => some step
      | none =>
        match (findResBorrowForRval? Ω rv).orElse (fun _ => findResBorrowForPlace? Ω .mut p) with
        | some ℓ => stepToActivateReserved? fixedAbs Ω 10 ℓ
        | none => none
  | .output p | .matchSum p _ _ =>
    match findBlockingLoanForPlace? Ω .imm p with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none =>
      match findExpandSymStepForPlace? Ω .imm p with
      | some step => some step
      | none =>
        match findResBorrowForPlace? Ω .imm p with
        | some ℓ => stepToActivateReserved? fixedAbs Ω 10 ℓ
        | none => none
  | .ite cond _ _ =>
    match findBlockingLoanForOp? Ω cond with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none =>
      match findExpandSymStepForOp? Ω cond with
      | some step => some step
      | none =>
        match findResBorrowForOp? Ω cond with
        | some ℓ => stepToActivateReserved? fixedAbs Ω 10 ℓ
        | none => none
  | .call dest fnName args _ =>
    match (args.findSome? (findBlockingLoanForOp? Ω)).orElse (fun _ => findBlockingLoanForPlace? Ω .mut dest) with
    | some ℓ => stepToEndLoan? fixedAbs Ω 10 ℓ
    | none =>
      match (args.findSome? (findExpandSymStepForOp? Ω)).orElse (fun _ => findExpandSymStepForPlace? Ω .mut dest) with
      | some step => some step
      | none =>
        match (args.findSome? (findResBorrowForOp? Ω)).orElse (fun _ => findResBorrowForPlace? Ω .mut dest) with
        | some ℓ => stepToActivateReserved? fixedAbs Ω 10 ℓ
        | none =>
          match prog.findFun? fnName with
          | some fd =>
            let callArgLoans := args.flatMap (collectOpBorrowShrLoans Ω)
            (args.zip (fd.params.map Prod.snd)).findSome? fun (op, τ_p) =>
              findCallShrArgReorgInOp? fixedAbs Ω callArgLoans op τ_p
          | none => none
  | .ret => pickExitReorgStep? fixedAbs Ω (some retVar)
  | .panic => pickExitReorgStep? fixedAbs Ω none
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
  match Ω.abs.find? (fun A => !fixedAbs.contains A.absId && !A.isStatic) with
  | some A =>
    if v₀ == .sym 0 τ then
      (A.absId, ℓ_cur, [])
    else
      withNat Ω.nextLoan fun ℓ =>
      withNat Ω.nextAbsId fun a =>
      (a, ℓ, [.eraseAllAnons,
              .reborrowMutBorAbs (.id (.var p)) ℓ a,
              .toSym (.step (.id (.var p)) .borrowMut) 0 τ])
  | none =>
    withNat Ω.nextLoan fun ℓ =>
    withNat Ω.nextAbsId fun a =>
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
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .sym _ _ | .symB _ _ | .ignored _ => none

/-- Find the loan ID `ℓ` of the first mutable borrow (`borrow^m ℓ _`) in `v`. -/
def Val.firstMutBorrowLoan? : Val → Option Loan
  | .borrowMut ℓ _ => some ℓ
  | .left v _ | .right v _ | .loanShr _ v => v.firstMutBorrowLoan?
  | .pair v₀ v₁ => v₀.firstMutBorrowLoan?.orElse (fun _ => v₁.firstMutBorrowLoan?)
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

/-- Find a shared or reserved borrow `.borrowShr ℓ` or `.borrowRes ℓ` at a non-borrowed hole in
    a dead `botVars` variable of `Ω`, together with the hole of `.loanShr ℓ`. -/
def findBotShrResBorrow? (Ω : State) (botVars : List Var) : Option (Hole × Hole) :=
  botVars.findSome? fun x =>
    match Ω (.var x) with
    | some v =>
      (v.nonBorrowedHoles (.id (.var x))).findSome? fun (h_bor, w) =>
        match w with
        | .borrowShr ℓ _ | .borrowRes ℓ _ =>
          match Ω.findSharedLoanHole? ℓ with
          | some h_loan => some (h_bor, h_loan)
          | none => none
        | _ => none
    | none => none

/-- Whether loan `ℓ'` has any matching borrow in `Ω` outside `botVars` (e.g., in a live variable or abstraction). -/
private def loanHasLiveBorrowOutsideBotVars (Ω : State) (botVars : List Var) (ℓ' : Loan) : Bool :=
  Ω.allHoles.any fun h =>
    match Ω.lookup h with
    | some (.borrowMut ℓ'' _) | some (.borrowShr ℓ'' _) | some (.borrowRes ℓ'' _) =>
      ℓ'' == ℓ' &&
      match holeRootIdent? h with
      | some (.var y) => !botVars.contains y
      | _ => Bool.true
    | _ => Bool.false

/-- Whether symbolic ID `σ` occurs in any live named variable outside `botVars`. -/
private def symHasLiveRefOutsideBotVars (Ω : State) (botVars : List Var) (σ : SymId) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any fun (id, v) =>
    match id with
    | .var y => !botVars.contains y && v.containsSym σ
    | .unnamed _ => Bool.false

/-- Expand a dead `.symB σ` hole rooted in `botVars` or `.unnamed u` when a non-fixed abstraction
    holds `.projLoans σ _ _` and no live variable outside `botVars` references `σ`. -/
private def findDeadSymBExpandStep? (fixedAbs : List AbsId) (botVars : List Var) (Ω : State) :
    Option ReorgStep :=
  Ω.allHoles.findSome? fun h =>
    let isDeadRoot := match holeRootIdent? h with
      | some (.var x) => botVars.contains x
      | some (.unnamed _) => Bool.true
      | none => Bool.false
    if !isDeadRoot then none
    else
      match Ω.lookup h with
      | some (.symB σ τ) =>
        let hasProjLoan := Ω.abs.any fun A =>
          !fixedAbs.contains A.absId && !A.isStatic && A.projs.any (fun p => p.isProjLoans && p.symId == σ)
        if hasProjLoan && !symHasLiveRefOutsideBotVars Ω botVars σ then
          let step? := match τ with
            | .refMut _ τ₀ => some (if τ₀.hasBorrows then ReorgStep.expandSymRefMutNested h else ReorgStep.expandSymRefMut h)
            | .ref _ _ => some (ReorgStep.expandSymRef h)
            | .pair _ _ => some (ReorgStep.expandSymPair h)
            | _ => none
          step?.bind fun step => if (runReorgStep? Ω step).isSome then some step else none
        else none
      | _ => none

/-- Freeze a dead `'static` mutable borrow `h_bor : .borrowMut ℓ_leak (.loanShr ℓ_s v_plain)` rooted
    in `botVars` or `.unnamed u` when `ℓ_s` still has a live shared/reserved borrow in `Ω`. -/
private def findDeadFreezeStaticStep? (fixedAbs : List AbsId) (botVars : List Var) (Ω : State) :
    Option ReorgStep :=
  Ω.allHoles.findSome? fun h_bor =>
    let isDeadRoot := match holeRootIdent? h_bor with
      | some (.var x) => botVars.contains x
      | some (.unnamed _) => Bool.true
      | none => Bool.false
    if !isDeadRoot then none
    else
      match Ω.lookup h_bor with
      | some (.borrowMut _ (.loanShr ℓ_s _)) =>
        if Ω.hasBorrowShrRes ℓ_s then prepOrFreezeStaticAtHole? fixedAbs Ω h_bor else none
      | _ => none

/-- Select a post-statement `ReorgStep` to clean up dead borrows (`botVars`),
    anonymous shared/reserved borrows, dead `.symB` holes, or orphaned shared loans in `Ω`. -/
def pickPostReorgStep? (fixedAbs : List AbsId) (botVars : List Var) (keepLoans : List Loan)
    (Ω : State) :
    Option ReorgStep :=
  let envList := Iris.Std.FiniteMap.toList (M := StateF) Ω.env
  let botBorrowLoan? := botVars.findSome? fun x =>
    match Ω (.var x) with
    | some v =>
      if (valAllLoanIds v).any (loanHasLiveBorrowOutsideBotVars Ω botVars) then none
      else v.firstMutBorrowLoan?.orElse (fun _ => v.firstLoan?)
    | none => none
  match botBorrowLoan?.bind (fun ℓ =>
      (stepToEndLoan? fixedAbs Ω 10 ℓ).filter (fun step => (runReorgStep? Ω step).isSome)) with
  | some step => some step
  | none =>
    match ((findBotShrResBorrow? Ω botVars).orElse (fun _ => findAnonShrResBorrow? Ω)).bind
        (fun (h_bor, h_loan) =>
          let step := ReorgStep.endShrBorHole h_bor h_loan
          if (runReorgStep? Ω step).isSome then some step else none) with
    | some step => some step
    | none =>
      let tryEndShrLoan? (ℓ : Loan) : Option ReorgStep :=
        if !keepLoans.contains ℓ && (runReorgStep? Ω (.endShrLoan ℓ)).isSome then
          some (.endShrLoan ℓ)
        else none
      let orphanShrStep? :=
        (envList.findSome? fun (_, v) =>
          v.allLoansShr.findSome? tryEndShrLoan?).orElse fun _ =>
        Ω.abs.findSome? fun A =>
          if !fixedAbs.contains A.absId || A.isStatic then
            (A.vals.flatMap Val.allLoansShr).reverse.findSome? tryEndShrLoan?
          else none
      orphanShrStep?.orElse fun _ =>
        let anonBorrow? := envList.findSome? fun (id, v) =>
          match id with
          | .unnamed _ =>
            if (valAllLoanIds v).any (loanHasLiveBorrowOutsideBotVars Ω botVars) then none
            else v.firstMutBorrowLoan?.bind (fun ℓ =>
              (stepToEndLoan? fixedAbs Ω 10 ℓ).filter (fun step => (runReorgStep? Ω step).isSome))
          | .var _ => none
        anonBorrow?.orElse fun _ =>
          (findDeadFreezeStaticStep? fixedAbs botVars Ω).orElse fun _ =>
            (findDeadSymBExpandStep? fixedAbs botVars Ω).orElse fun _ =>
              Ω.abs.findSome? fun A =>
                if !(fixedAbs.contains A.absId) && !A.isStatic && A.hasNoActiveLoans && A.waitsOn.isEmpty &&
                   (!A.regions.isEmpty ||
                    Ω.abs.any (fun C => C.waitsOn.contains A.absId)) then
                  let step := endAbsStepFor Ω A
                  if (runReorgStep? Ω step).isSome then some step else none
                else none

/-- Select a post-`break` `ReorgStep` after ending regionless loop abstractions:
    discharges released `.unnamed` shared/reserved/mutable borrows (whose loans live in `Ω.env`
    or regionless non-fixed abstractions) and resulting orphaned shared loans outside `keepLoans`,
    without prematurely ending non-empty-region `[ρ]` call abstractions or touching named variables. -/
def pickBrkPostReorgStep? (fixedAbs : List AbsId) (keepLoans : List Loan) (Ω : State) :
    Option ReorgStep :=
  let envList := Iris.Std.FiniteMap.toList (M := StateF) Ω.env
  (Ω.abs.findSome? fun A =>
    if !(fixedAbs.contains A.absId) && A.regions.isEmpty && A.projs.isEmpty &&
       A.hasNoActiveLoans && A.waitsOn.isEmpty then
      let step := ReorgStep.endAbs A.absId
      if (runReorgStep? Ω step).isSome then some step else none
    else none).orElse fun _ =>
  ((findAnonShrResBorrow? Ω).bind fun (h_bor, h_loan) =>
    let step := ReorgStep.endShrBorHole h_bor h_loan
    if (runReorgStep? Ω step).isSome then some step else none).orElse fun _ =>
  let tryEndShrLoan? (ℓ : Loan) : Option ReorgStep :=
    if !keepLoans.contains ℓ && (runReorgStep? Ω (.endShrLoan ℓ)).isSome then
      some (.endShrLoan ℓ)
    else none
  let orphanShrStep? :=
    (envList.findSome? fun (_, v) =>
      v.allLoansShr.findSome? tryEndShrLoan?).orElse fun _ =>
    Ω.abs.findSome? fun A =>
      if !fixedAbs.contains A.absId && A.regions.isEmpty then
        (A.vals.flatMap Val.allLoansShr).findSome? tryEndShrLoan?
      else none
  orphanShrStep?.orElse fun _ =>
    envList.findSome? fun (id, v) =>
      match id with
      | .unnamed _ =>
        if (valAllLoanIds v).any (loanHasLiveBorrowOutsideBotVars Ω []) then none
        else
          v.firstMutBorrowLoan?.bind fun ℓ =>
            match Ω.findMutLoanHole? ℓ with
            | some h_loan =>
              let loanInLocalOrRegionless :=
                !h_loan.insideAbs ||
                (h_loan.absId?.bind Ω.findAbs?).any (fun A =>
                  !fixedAbs.contains A.absId && A.regions.isEmpty)
              if loanInLocalOrRegionless && (runReorgStep? Ω (.endMut ℓ)).isSome then
                some (.endMut ℓ)
              else none
            | none => none
      | .var _ => none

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
            anonDropStaticAndToAbsSteps Ω' acc' u []
        | _, _ => (Ω, acc)
      | .unnamed _ => (Ω, acc)) (Ω₀, [])
  let (Ω₁', acc₁') :=
    Ω₁.allUnnamed.foldl (fun (Ω, acc) u =>
      match Ω (.unnamed u) with
      | some v => if v.hasNoLoansOrBorrows then (Ω, acc) else anonDropStaticAndToAbsSteps Ω acc u []
      | none => (Ω, acc)) (Ω₁, acc₁)
  let (Ω₂, acc₂) := emitStep Ω₁' acc₁' .eraseAllAnons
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
    withNat Ω_inv.nextAbsId fun abs_tmp =>
    withNat (match Ω_body (.var p) with
      | some (.borrowMut ℓ' _) => ℓ'
      | _ => ℓ_inv + 1) fun ℓ_step =>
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

/-- Certified back-edge refinement check matching `TranslateITree.lean`:
    `Ω_b` refines `Ω_cand` via `solveStateRelSteps` or after `clearVarsToTargetBotSteps`. -/
def loopContRefines (Ω_b Ω_cand : State) : Bool :=
  stateRelStepsReachTarget Ω_b (solveStateRelSteps Ω_b Ω_cand) Ω_cand ||
  stateRelStepsReachTarget Ω_b
    (clearVarsToTargetBotSteps Ω_cand Ω_b ++ solveStateRelSteps (clearVarsToTargetBot Ω_cand Ω_b) Ω_cand)
    Ω_cand

/-- Synthesize verified initial `StateRelStep`s from loop entry `Ω₀` to candidate invariant `Ω_cand`. -/
def synthInitSteps? (Ω₀ Ω_cand : State) : Option (List StateRelStep) :=
  let s1 := solveStateRelSteps Ω₀ Ω_cand
  if stateRelStepsReachTarget Ω₀ s1 Ω_cand then some s1
  else
    let s2 := clearVarsToTargetBotSteps Ω_cand Ω₀ ++ solveStateRelSteps (clearVarsToTargetBot Ω_cand Ω₀) Ω_cand
    if stateRelStepsReachTarget Ω₀ s2 Ω_cand then some s2
    else none

private def forceBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with | Bool.true => k Bool.true | Bool.false => k Bool.false

private def forceListAux {β α : Type} (f : β → (β → α) → α) :
    List β → List β → (List β → α) → α
  | [], acc, k => k acc.reverse
  | x :: xs, acc, k => f x fun x' => forceListAux f xs (x' :: acc) k

private def forceList {β α : Type} (f : β → (β → α) → α) (xs : List β) (k : List β → α) : α :=
  forceListAux f xs [] k

private def forceRegionVar {α : Type} (r : RegionVar) (k : RegionVar → α) : α :=
  if r == staticRegion then k staticRegion else withNat r k

private def forceTy {α : Type} : LLBCSharp.Ty → (LLBCSharp.Ty → α) → α
  | .int, k => k .int
  | .bool, k => k .bool
  | .unit, k => k .unit
  | .rawPtr τ, k => forceTy τ fun τ' => k (.rawPtr τ')
  | .unsafeCell τ, k => forceTy τ fun τ' => k (.unsafeCell τ')
  | .sum τ₀ τ₁, k => forceTy τ₀ fun τ₀' => forceTy τ₁ fun τ₁' => k (.sum τ₀' τ₁')
  | .pair τ₀ τ₁, k => forceTy τ₀ fun τ₀' => forceTy τ₁ fun τ₁' => k (.pair τ₀' τ₁')
  | .ref r τ, k => forceRegionVar r fun r' => forceTy τ fun τ' => k (.ref r' τ')
  | .refMut r τ, k => forceRegionVar r fun r' => forceTy τ fun τ' => k (.refMut r' τ')
  | .adt spec, k => k (.adt spec)

private def forceVal {α : Type} : LLBCSharp.Val → (LLBCSharp.Val → α) → α
  | .lit l, k => k (.lit l)
  | .rawPtr b o τ, k => forceTy τ fun τ' => k (.rawPtr b o τ')
  | .bot τ, k => forceTy τ fun τ' => k (.bot τ')
  | .loanMut ℓ τ, k => withNat ℓ fun ℓ' => forceTy τ fun τ' => k (.loanMut ℓ' τ')
  | .borrowMut ℓ v, k => withNat ℓ fun ℓ' => forceVal v fun v' => k (.borrowMut ℓ' v')
  | .loanShr ℓ v, k => withNat ℓ fun ℓ' => forceVal v fun v' => k (.loanShr ℓ' v')
  | .borrowShr ℓ τ, k => withNat ℓ fun ℓ' => forceTy τ fun τ' => k (.borrowShr ℓ' τ')
  | .borrowRes ℓ τ, k => withNat ℓ fun ℓ' => forceTy τ fun τ' => k (.borrowRes ℓ' τ')
  | .left v τ, k => forceVal v fun v' => forceTy τ fun τ' => k (.left v' τ')
  | .right v τ, k => forceVal v fun v' => forceTy τ fun τ' => k (.right v' τ')
  | .pair v₀ v₁, k => forceVal v₀ fun v₀' => forceVal v₁ fun v₁' => k (.pair v₀' v₁')
  | .sym σ τ, k => withNat σ fun σ' => forceTy τ fun τ' => k (.sym σ' τ')
  | .symB σ τ, k => withNat σ fun σ' => forceTy τ fun τ' => k (.symB σ' τ')
  | .ignored τ, k => forceTy τ fun τ' => k (.ignored τ')

private def forceIdent {α : Type} : LLBCSharp.Ident → (LLBCSharp.Ident → α) → α
  | .var x, k => k (.var x)
  | .unnamed n, k => withNat n fun n' => k (.unnamed n')

private def forceAbsProj {α : Type} : AbsProj → (AbsProj → α) → α
  | .projLoans σ τ R, k => withNat σ fun σ' => forceTy τ fun τ' => forceList forceRegionVar R fun R' => k (.projLoans σ' τ' R')
  | .projBorrows σ τ R, k => withNat σ fun σ' => forceTy τ fun τ' => forceList forceRegionVar R fun R' => k (.projBorrows σ' τ' R')
  | .pendingProjLoans σ τ R, k => withNat σ fun σ' => forceTy τ fun τ' => forceList forceRegionVar R fun R' => k (.pendingProjLoans σ' τ' R')
  | .pendingProjBorrows σ τ R, k => withNat σ fun σ' => forceTy τ fun τ' => forceList forceRegionVar R fun R' => k (.pendingProjBorrows σ' τ' R')

private def forceRegionAbs {α : Type} (A : RegionAbs) (k : RegionAbs → α) : α :=
  withNat A.absId fun id' =>
  forceList forceRegionVar A.regions fun regs' =>
  forceList forceVal A.vals fun vals' =>
  forceList forceAbsProj A.projs fun projs' =>
  forceList withNat A.waitsOn fun waits' =>
  forceList (fun (cid, tys) k2 => withNat cid fun cid' => k2 (cid', tys)) A.edgeOutTys fun eot' =>
  forceBool A.noPureShr fun nps' =>
  k { absId := id', regions := regs', vals := vals', projs := projs',
      waitsOn := waits', edgeOutTys := eot', noPureShr := nps' }

/-- Force `Ω` into a constructor-reduced `State` once before passing it to `k`, preventing
    exponential call-by-name thunk duplication during kernel `whnf` loop widening. -/
private def forceState {α : Type} (Ω : LLBCSharp.State) (k : LLBCSharp.State → α) : α :=
  forceList (fun (id, v) k2 => forceIdent id fun id' => forceVal v fun v' => k2 (id', v'))
    (Iris.Std.FiniteMap.toList (M := StateF) Ω.env) fun ps =>
  forceList forceRegionAbs Ω.abs fun abs' =>
  k { env := ps.foldl (fun acc (id, v) => Iris.Std.PartialMap.insert (M := StateF) acc id v) ∅, abs := abs' }

/-- Synthesize a loop invariant `(Ω_inv, steps_init)` for `.loop body` starting from `Ω₀`. -/
def synthesizeLoopInvariant?
    (fixedAbs : List AbsId)
    (evalBody : State → Option (List (Outcome × State)))
    (Ω₀ : State)
    (iterFuel : Nat := 4) : Option (State × List StateRelStep) :=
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
  let acceptCand? (Ω_cand : State) : Option (State × List StateRelStep) :=
    match evalBody Ω_cand with
    | none => none
    | some S_body =>
      let contStates := (S_body.filter (fun (r, _) => r == Outcome.cont 0)).map Prod.snd
      if contStates.all (fun Ω_b => loopContRefines Ω_b Ω_cand) then
        (synthInitSteps? Ω₀ Ω_cand).map (fun steps_init => (Ω_cand, steps_init))
      else none
  let rec widen (k : Nat) (Ω_cand : State) : Option (State × List StateRelStep) :=
    match k with
    | 0 => acceptCand? Ω_cand
    | k' + 1 =>
      match evalBody Ω_cand with
      | none => none
      | some S_body =>
        let contStates := (S_body.filter (fun (r, _) => r == Outcome.cont 0)).map Prod.snd
        let okNow? :=
          if contStates.all (fun Ω_b => loopContRefines Ω_b Ω_cand) then
            (synthInitSteps? Ω₀ Ω_cand).map (fun steps_init => (Ω_cand, steps_init))
          else none
        okNow?.orElse fun _ =>
          let clearedCont := contStates.map (clearVarsToTargetBot Ω_cand)
          let (Ω_plain, changed) := widenStatePlainList Ω_cand clearedCont
          let tryPlain? :=
            if changed && contStates.all (fun Ω_b => loopContRefines Ω_b Ω_plain) then
              acceptCand? Ω_plain
            else none
          tryPlain?.orElse fun _ =>
            match joinStateList? Ω_plain clearedCont with
            | some Ω_next => forceState Ω_next fun Ω_next' => widen k' Ω_next'
            | none => none
  widen iterFuel Ω_start

/-! ## Syntactic Unwind & Control-Flow Analysis (`Stmt.mayUnwind`, `Prog.mayUnwind`) -/

/-- Conservative check whether `s` may fall through sequentially (`Outcome.unit`). -/
def Stmt.mayFallThrough : Stmt → Bool
  | .skip | .assign _ _ | .output _ | .loop _ | .call _ _ _ _ => Bool.true
  | .ret | .panic | .abort | .brk _ | .cont _ => Bool.false
  | .seq s₀ s₁ => s₀.mayFallThrough && s₁.mayFallThrough
  | .ite _ s₀ s₁ | .matchSum _ s₀ s₁ => s₀.mayFallThrough || s₁.mayFallThrough

/-- Conservative check whether `s` contains an executable `.ret` statement. -/
def Stmt.mayReturn : Stmt → Bool
  | .ret => Bool.true
  | .skip | .assign _ _ | .output _ | .panic | .abort | .brk _ | .cont _ => Bool.false
  | .seq s₀ s₁ => s₀.mayReturn || (s₀.mayFallThrough && s₁.mayReturn)
  | .ite _ s₀ s₁ | .matchSum _ s₀ s₁ => s₀.mayReturn || s₁.mayReturn
  | .loop body => body.mayReturn
  | .call _ _ _ onUnwind => onUnwind.mayReturn

/-- Monotone conservative check whether `s` may exit via unwinding `.panic` (`UnwindResume`). -/
def Stmt.mayUnwind (fnMay : FunName → Bool) : Stmt → Bool
  | .panic => Bool.true
  | .abort | .skip | .assign _ _ | .output _ | .ret | .brk _ | .cont _ => Bool.false
  | .call _ fnName _ onUnwind => fnMay fnName && onUnwind.mayUnwind fnMay
  | .seq s₀ s₁ => s₀.mayUnwind fnMay || (s₀.mayFallThrough && s₁.mayUnwind fnMay)
  | .ite _ s₀ s₁ | .matchSum _ s₀ s₁ => s₀.mayUnwind fnMay || s₁.mayUnwind fnMay
  | .loop body => body.mayUnwind fnMay

/-- Whether `fd` is a bodyless external signature stub (`LLBC.FunSig.toSymbolicStub`). -/
def FunDecl.isExternStub (fd : FunDecl) : Bool :=
  fd.retVar == "_extern_ret"

private def progMayUnwindStep (prog : Prog) (externMayUnwind : FunName → Bool)
    (cur : List FunName) : List FunName :=
  let fnMay (fn : FunName) : Bool :=
    match prog.findFun? fn with
    | some fd => if fd.isExternStub then externMayUnwind fn else cur.contains fn
    | none => externMayUnwind fn
  prog.filterMap fun fd =>
    if !fd.isExternStub && fd.body.mayUnwind fnMay then some fd.name else none

private def progMayUnwindLoop (prog : Prog) (externMayUnwind : FunName → Bool) :
    Nat → List FunName → List FunName
  | 0, cur => cur
  | fuel + 1, cur =>
    let next := progMayUnwindStep prog externMayUnwind cur
    if next.length == cur.length && next.all cur.contains then cur
    else progMayUnwindLoop prog externMayUnwind fuel next

/-- Monotone conservative whole-program unwind analysis (least fixpoint bounded by
    `prog.length + 1` iterations). External signature stubs (`fd.isExternStub`) and functions
    absent from `prog` delegate to `externMayUnwind`. -/
def Prog.mayUnwind (prog : Prog) (externMayUnwind : FunName → Bool := fun _ => Bool.false)
    (fn : FunName) : Bool :=
  let unwSet := progMayUnwindLoop prog externMayUnwind (prog.length + 1) []
  match prog.findFun? fn with
  | some fd => if fd.isExternStub then externMayUnwind fn else unwSet.contains fn
  | none => externMayUnwind fn

end LeanDev.LLBCSharp
