import LeanDev.Examples.Utils.EvalStmt
import LeanDev.LLBCSharp.Basic.SemanticsDag

namespace LeanDev.LLBCSharp

/-! ## Stage 2b General-DAG Computable Checkers (`ProjInputsDag`, `WellTypedArgsDag`, `ProjOutputDag`, `InitExternDag`) -/

private theorem not_bool_of_imp_bounds {b : Bool} {P : Prop} {x lo hi : Nat}
    (h_imp : b = Bool.true ∨ P → lo ≤ x ∧ x < hi) (h_lt : x < lo) :
    b = Bool.false ∧ ¬ P := by
  refine ⟨Bool.eq_false_iff.mpr fun hb => ?_, fun hp => ?_⟩
  · exact False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inl hb)).1))
  · exact False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inr hp)).1))

private theorem not_bool_and_of_imp_bounds {b : Bool} {P Q : Prop} {x lo hi : Nat}
    (h_imp : b = Bool.true ∨ P ∨ Q → lo ≤ x ∧ x < hi) (h_lt : x < lo) :
    b = Bool.false ∧ ¬ P ∧ ¬ Q :=
  ⟨Bool.eq_false_iff.mpr fun hb => False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inl hb)).1)),
   fun hp => False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inr (Or.inl hp))).1)),
   fun hq => False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inr (Or.inr hq))).1))⟩

private theorem bool_eq_true_of_not_eq_false {b : Bool} (h : ¬ b = Bool.false) :
    b = Bool.true := by
  cases b <;> simp_all

private theorem not_of_imp_bounds {P : Prop} {x lo hi : Nat}
    (h_imp : P → lo ≤ x ∧ x < hi) (h_lt : x < lo) : ¬ P :=
  fun hp => False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp hp).1))

private theorem not_and_of_imp_bounds {P Q : Prop} {x lo hi : Nat}
    (h_imp : P ∨ Q → lo ≤ x ∧ x < hi) (h_lt : x < lo) : ¬ P ∧ ¬ Q :=
  ⟨fun hp => False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inl hp)).1)),
   fun hq => False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h_lt (h_imp (Or.inr hq)).1))⟩

private theorem bounds_left {x a n₀ n₁ : Nat} (h : a ≤ x ∧ x < a + n₀) :
    a ≤ x ∧ x < a + (n₀ + n₁) :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_assoc a n₀ n₁ ▸ Nat.le_add_right (a + n₀) n₁)⟩

private theorem bounds_right {x a n₀ n₁ : Nat} (h : a + n₀ ≤ x ∧ x < a + n₀ + n₁) :
    a ≤ x ∧ x < a + (n₀ + n₁) :=
  ⟨Nat.le_trans (Nat.le_add_right a n₀) h.1, Nat.add_assoc a n₀ n₁ ▸ h.2⟩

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

private theorem mem_allRegions_of_containsRegion_dag {τ : Ty} {r : RegionVar}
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

/-! ### 1. `ProjInputDag` & `ProjInputsDag` -/

/-- Computable `ProjInputDag Ω ρ allowAny v τ` returning `(dirVals, nestVals, mainProjs, pipeProjs)`.
    For `.mutNested`, `pipeProjs` emits only `[.pendingProjLoans ℓ τ_in [ρ]]` (matching
    `ProjInputDag.mutNested`). -/
def projInputDag? (Ω : State) (ρ : RegionVar) (allowAny : Bool) :
    Val → Ty → Option (List Val × List Val × List AbsProj × List AbsProj)
  | v, .pair τ₀ τ₁ =>
    if !(.pair τ₀ τ₁ : Ty).containsRegion ρ then some ([], [], [], [])
    else match v with
    | .pair v₀ v₁ =>
      match projInputDag? Ω ρ allowAny v₀ τ₀, projInputDag? Ω ρ allowAny v₁ τ₁ with
      | some (dir₀, nest₀, ps₀, pipe₀), some (dir₁, nest₁, ps₁, pipe₁) =>
        some (dir₀ ++ dir₁, nest₀ ++ nest₁, ps₀ ++ ps₁, pipe₀ ++ pipe₁)
      | _, _ => none
    | .symB σ τ_sv =>
      if allowAny && (.pair τ₀ τ₁ : Ty).nestedMutShapeOk &&
         decide (EqUpToRegions τ_sv (.pair τ₀ τ₁)) && (.pair τ₀ τ₁ : Ty).noRefInRef then
        some ([], [], [.projBorrows σ (.pair τ₀ τ₁) [ρ]], [])
      else none
    | _ => none
  | v, .sum τ₀ τ₁ =>
    if !(.sum τ₀ τ₁ : Ty).containsRegion ρ then some ([], [], [], [])
    else match v with
    | .left v₀ τ₁' =>
      if decide (EqUpToRegions τ₁' τ₁) && (giveBackDataTyDag? [ρ] (.sum τ₀ τ₁)).isNone then
        projInputDag? Ω ρ allowAny v₀ τ₀
      else none
    | .right v₁ τ₀' =>
      if decide (EqUpToRegions τ₀' τ₀) && (giveBackDataTyDag? [ρ] (.sum τ₀ τ₁)).isNone then
        projInputDag? Ω ρ allowAny v₁ τ₁
      else none
    | .symB σ τ_sv =>
      if allowAny && (.sum τ₀ τ₁ : Ty).nestedMutShapeOk &&
         decide (EqUpToRegions τ_sv (.sum τ₀ τ₁)) && (.sum τ₀ τ₁ : Ty).noRefInRef then
        some ([], [], [.projBorrows σ (.sum τ₀ τ₁) [ρ]], [])
      else if (.sum τ₀ τ₁ : Ty).flatMut &&
              decide (EqUpToRegions τ_sv (.sum τ₀ τ₁)) && (.sum τ₀ τ₁ : Ty).noRefInRef then
        some ([], [], [.projBorrows σ (.sum τ₀ τ₁) [ρ]], [])
      else none
    | _ => none
  | v, .ref ρ_b τ_in =>
    if !(.ref ρ_b τ_in : Ty).containsRegion ρ then some ([], [], [], [])
    else match v with
    | .borrowShr ℓ τ_b =>
      if !τ_in.hasBorrows then
        if ρ == ρ_b && τ_b == τ_in then some ([.borrowShr ℓ τ_in], [], [], [])
        else none
      else if τ_in.canUnfoldShared then
        if decide (EqUpToRegions τ_b τ_in) then
          match Ω.findSharedLoanVal? ℓ with
          | some v_shr =>
            (projInputDag? Ω ρ Bool.false v_shr τ_in).map fun (dir_in, nest_in, ps_in, pipe_in) =>
              ((if ρ == ρ_b then [.borrowShr ℓ τ_in] else []) ++ dir_in, nest_in, ps_in, pipe_in)
          | none => none
        else none
      else if τ_in.flatMut && decide (EqUpToRegions τ_b τ_in) && !τ_in.hasTopRef then
        some (if ρ == ρ_b then [.borrowShr ℓ τ_in] else [], [], [], [])
      else none
    | .symB σ τ_sv =>
      if allowAny && (.ref ρ_b τ_in : Ty).nestedMutShapeOk &&
         decide (EqUpToRegions τ_sv (.ref ρ_b τ_in)) && (.ref ρ_b τ_in : Ty).noRefInRef then
        some ([], [], [.projBorrows σ (.ref ρ_b τ_in) [ρ]], [])
      else none
    | _ => none
  | v, .refMut ρ' τ_in =>
    if !(.refMut ρ' τ_in : Ty).containsRegion ρ then some ([], [], [], [])
    else match v with
    | .borrowMut ℓ v_in =>
      if τ_in.hasBorrows && τ_in.nestedMutShapeOk && !τ_in.containsRegion ρ' then
        (projInputDag? Ω ρ Bool.true v_in τ_in).map fun (idir, inest, ips, _) =>
          (if ρ == ρ' && !allowAny then [.borrowMut ℓ (.ignored τ_in)] else [],
           if ρ == ρ' then (if allowAny then [.borrowMut ℓ (.ignored τ_in)] else []) else idir ++ inest,
           if ρ == ρ' then [] else ips,
           if ρ != ρ' && τ_in.containsRegion ρ then [.pendingProjLoans ℓ τ_in [ρ]] else [])
      else if ρ == ρ' && v_in.hasNoBorrows then
        some (if allowAny then [] else [.borrowMut ℓ (.ignored τ_in)],
          if allowAny then [.borrowMut ℓ (.ignored τ_in)] else [], [], [])
      else none
    | .symB σ τ_sv =>
      if allowAny && (.refMut ρ' τ_in : Ty).nestedMutShapeOk &&
         decide (EqUpToRegions τ_sv (.refMut ρ' τ_in)) && (.refMut ρ' τ_in : Ty).noRefInRef then
        some ([], [], [.projBorrows σ (.refMut ρ' τ_in) [ρ]], [])
      else none
    | _ => none
  | v, τ =>
    if !τ.containsRegion ρ then some ([], [], [], [])
    else match v with
    | .symB σ τ_sv =>
      if allowAny && τ.nestedMutShapeOk &&
         decide (EqUpToRegions τ_sv τ) && τ.noRefInRef then
        some ([], [], [.projBorrows σ τ [ρ]], [])
      else if τ.isSymProjHeadDag && τ.flatMut &&
              decide (EqUpToRegions τ_sv τ) && τ.noRefInRef then
        some ([], [], [.projBorrows σ τ [ρ]], [])
      else none
    | _ => none

theorem projInputDag_of_projInputDag? {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : projInputDag? Ω ρ allowAny v τ = some (dir, nest, projs, pipe)) :
    ProjInputDag Ω ρ allowAny v τ dir nest projs pipe := by
  induction τ generalizing allowAny v dir nest projs pipe with
  | bool | int | unit | rawPtr _ =>
    unfold projInputDag? at h
    simp only [Ty.containsRegion, Bool.not_false, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact .ignore rfl
  | unsafeCell _ =>
    unfold projInputDag? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact .ignore hnoReg
    · rename_i hhasReg
      simp only [Bool.not_eq_true'] at hhasReg
      have hreg := bool_eq_true_of_not_eq_false hhasReg
      cases v with
      | symB σ τ_sv =>
        simp only [Ty.isSymProjHeadDag, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
        rcases hcond with ⟨⟨⟨ha, hsh⟩, heq⟩, hnr⟩
        subst ha
        exact .symProjInner hreg hsh heq hnr
      | _ => contradiction
  | adt _ =>
    unfold projInputDag? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact .ignore hnoReg
    · rename_i hhasReg
      simp only [Bool.not_eq_true'] at hhasReg
      have hreg := bool_eq_true_of_not_eq_false hhasReg
      cases v with
      | symB σ τ_sv =>
        simp only at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          rcases hcond with ⟨⟨⟨ha, hsh⟩, heq⟩, hnr⟩
          subst ha
          exact .symProjInner hreg hsh heq hnr
        · split at h <;> try contradiction
          rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          exact .symProj hreg hcond.1.1.2 hcond.1.2 hcond.1.1.1 hcond.2
      | _ => contradiction
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold projInputDag? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact .ignore hnoReg
    · rename_i hhasReg
      simp only [Bool.not_eq_true'] at hhasReg
      have hreg : (Ty.pair τ₀ τ₁).containsRegion ρ = Bool.true := by
        cases h' : (Ty.pair τ₀ τ₁).containsRegion ρ <;> simp_all
      cases v <;> try contradiction
      · rename_i v₀ v₁
        simp only at h
        split at h <;> try contradiction
        rename_i dir₀ nest₀ ps₀ pipe₀ dir₁ nest₁ ps₁ pipe₁ h₀ h₁
        injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
        exact .pair (ih₀ h₀) (ih₁ h₁)
      · rename_i σ τ_sv
        simp only at h; split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
        rcases hcond with ⟨⟨⟨ha, hsh⟩, heq⟩, hnr⟩
        subst ha
        exact .symProjInner hreg hsh heq hnr
  | sum τ₀ τ₁ ih₀ ih₁ =>
    unfold projInputDag? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact .ignore hnoReg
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
        simp only at h; split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          rcases hcond with ⟨⟨⟨ha, hsh⟩, heq⟩, hnr⟩
          subst ha
          exact .symProjInner hreg hsh heq hnr
        · split at h <;> try contradiction
          rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          exact .symProj hreg hcond.1.1 hcond.1.2 rfl hcond.2
  | ref ρ_b τ_in ih =>
    unfold projInputDag? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact .ignore hnoReg
    · rename_i hhasReg
      simp only [Bool.not_eq_true'] at hhasReg
      have hreg : (Ty.ref ρ_b τ_in).containsRegion ρ = Bool.true := by
        cases h' : (Ty.ref ρ_b τ_in).containsRegion ρ <;> simp_all
      cases v <;> try contradiction
      · rename_i ℓ τ_b
        simp only at h
        split at h
        · rename_i hnoBor
          simp only [Bool.not_eq_true'] at hnoBor
          split at h <;> try contradiction
          rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, rfl⟩
          injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          exact .shared hnoBor
        · rename_i hbor_not
          have hbor : τ_in.hasBorrows = Bool.true := by
            cases h' : τ_in.hasBorrows <;> simp_all
          split at h
          · rename_i hunf
            split at h <;> try contradiction
            rename_i heq
            simp only [decide_eq_true_eq] at heq
            split at h <;> try contradiction
            rename_i v_shr hfind
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
            obtain ⟨⟨dir_in, nest_in, ps_in, pipe_in⟩, hin, rfl, rfl, rfl, rfl⟩ := h
            exact .sharedNested hbor hunf heq hfind (ih hin)
          · split at h <;> try contradiction
            rename_i hcond
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
            injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
            have hmem : ρ = ρ_b ∨ τ_in.containsRegion ρ = Bool.true := by
              simp only [Ty.containsRegion, Bool.or_eq_true, beq_iff_eq] at hreg
              exact hreg
            exact .sharedOpaque hmem hcond.1.1 hbor hcond.1.2 hcond.2
      · rename_i σ τ_sv
        simp only at h; split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
        rcases hcond with ⟨⟨⟨ha, hsh⟩, heq⟩, hnr⟩
        subst ha
        exact .symProjInner hreg hsh heq hnr
  | refMut ρ' τ_in ih =>
    unfold projInputDag? at h
    split at h
    · rename_i hnoReg
      simp only [Bool.not_eq_true'] at hnoReg
      injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact .ignore hnoReg
    · rename_i hhasReg
      simp only [Bool.not_eq_true'] at hhasReg
      have hreg : (Ty.refMut ρ' τ_in).containsRegion ρ = Bool.true := by
        cases h' : (Ty.refMut ρ' τ_in).containsRegion ρ <;> simp_all
      cases v <;> try contradiction
      · rename_i ℓ v_in
        simp only at h; split at h
        · rename_i hnest
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnest
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨idir, inest, ips, ipipe⟩, hi, hEq⟩ := h
          rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          exact .mutNested hnest.1.1 hnest.1.2 hnest.2 (ih hi)
        · split at h <;> try contradiction
          rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨rfl, hnb⟩
          injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          exact .mut hnb
      · rename_i σ τ_sv
        simp only at h; split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
        rcases hcond with ⟨⟨⟨ha, hsh⟩, heq⟩, hnr⟩
        subst ha
        exact .symProjInner hreg hsh heq hnr

/-- Computable `ProjInputsDag Ω ρ vs τs` returning `(dirVals, nestVals, mainProjs, pipeProjs)`. -/
def projInputsDag? (Ω : State) (ρ : RegionVar) :
    List Val → List Ty → Option (List Val × List Val × List AbsProj × List AbsProj)
  | [], [] => some ([], [], [], [])
  | v :: vs, τ :: τs =>
    match projInputDag? Ω ρ Bool.false v τ, projInputsDag? Ω ρ vs τs with
    | some (dir₁, nest₁, ps₁, pipe₁), some (dir₂, nest₂, ps₂, pipe₂) =>
      some (dir₁ ++ dir₂, nest₁ ++ nest₂, ps₁ ++ ps₂, pipe₁ ++ pipe₂)
    | _, _ => none
  | _, _ => none

theorem projInputsDag_of_projInputsDag? {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty}
    {dir nest : List Val} {projs pipe : List AbsProj}
    (h : projInputsDag? Ω ρ vs τs = some (dir, nest, projs, pipe)) :
    ProjInputsDag Ω ρ vs τs dir nest projs pipe := by
  induction vs generalizing τs dir nest projs pipe with
  | nil =>
    cases τs <;> simp [projInputsDag?] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .nil
  | cons v vs ih =>
    cases τs with
    | nil => simp [projInputsDag?] at h
    | cons τ τs =>
      simp only [projInputsDag?] at h
      split at h <;> try contradiction
      rename_i dir₁ nest₁ ps₁ pipe₁ dir₂ nest₂ ps₂ pipe₂ h₁ h₂
      injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact .cons (projInputDag_of_projInputDag? h₁) (ih h₂)

/-- Total main direct `vals` wrapper around `projInputsDag?` for `InstSigDag`. -/
def projInputsDagDir (Ω : State) (vs : List Val) (τs : List Ty)
    (ρ : RegionVar) : List Val :=
  match projInputsDag? Ω ρ vs τs with
  | some (dir, _, _, _) => dir
  | none => []

/-- Total main nested `vals` wrapper around `projInputsDag?` for `InstSigDag`. -/
def projInputsDagNest (Ω : State) (vs : List Val) (τs : List Ty)
    (ρ : RegionVar) : List Val :=
  match projInputsDag? Ω ρ vs τs with
  | some (_, nest, _, _) => nest
  | none => []

/-- Total main `(vals, projs)` wrapper around `projInputsDag?` for `InstSigDag`,
    ordering `directVals ++ nestedVals`. -/
def projInputsDagMain (Ω : State) (vs : List Val) (τs : List Ty)
    (ρ : RegionVar) : List Val × List AbsProj :=
  match projInputsDag? Ω ρ vs τs with
  | some (dir, nest, projs, _) => (dir ++ nest, projs)
  | none => ([], [])

/-- Total pipe `projs` wrapper around `projInputsDag?` for `InstSigDag`. -/
def projInputsDagPipe (Ω : State) (vs : List Val) (τs : List Ty)
    (ρ : RegionVar) : List AbsProj :=
  match projInputsDag? Ω ρ vs τs with
  | some (_, _, _, pipe) => pipe
  | none => []

theorem projInputDag?_eq_of_hasUnfoldableRef_false {Ω₁ Ω₂ : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} (h : τ.hasUnfoldableRef = Bool.false) :
    projInputDag? Ω₁ ρ allowAny v τ = projInputDag? Ω₂ ρ allowAny v τ := by
  induction τ generalizing allowAny v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasUnfoldableRef, Bool.or_eq_false_iff] at h
    cases v <;> simp only [projInputDag?, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasUnfoldableRef, Bool.or_eq_false_iff] at h
    cases v <;> simp only [projInputDag?, ih₀ h.1, ih₁ h.2]
  | ref ρ_b τ_in ih =>
    simp only [Ty.hasUnfoldableRef] at h
    cases v with
    | borrowShr ℓ τ_b =>
      simp only [projInputDag?]
      split
      · rfl
      · split
        · rfl
        · split
          · rename_i hcan
            exfalso
            have hcan' : (τ_in.hasBorrows && τ_in.canUnfoldShared) = Bool.true := by
              cases h1 : τ_in.hasBorrows <;> simp_all
            simp [hcan'] at h
          · rfl
    | symB _ _ => simp only [projInputDag?]
    | _ => simp only [projInputDag?]
  | refMut ρ' τ' ih =>
    simp only [Ty.hasUnfoldableRef] at h
    cases v <;> simp only [projInputDag?, ih h]
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    cases v <;> simp only [projInputDag?]

theorem projInputsDag?_eq_of_any_hasUnfoldableRef_false {Ω₁ Ω₂ : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} (h : τs.any Ty.hasUnfoldableRef = Bool.false) :
    projInputsDag? Ω₁ ρ vs τs = projInputsDag? Ω₂ ρ vs τs := by
  induction vs generalizing τs with
  | nil => cases τs <;> rfl
  | cons v vs ih =>
    cases τs with
    | nil => rfl
    | cons τ τs =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      simp only [projInputsDag?,
        projInputDag?_eq_of_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂) h.1, ih h.2]

theorem projInputsDagDir_eq_of_any_hasUnfoldableRef_false {Ω₁ Ω₂ : State}
    {vs : List Val} {τs : List Ty} (h : τs.any Ty.hasUnfoldableRef = Bool.false) :
    projInputsDagDir Ω₁ vs τs = projInputsDagDir Ω₂ vs τs := by
  funext ρ; simp only [projInputsDagDir,
    projInputsDag?_eq_of_any_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂) h]

theorem projInputsDagNest_eq_of_any_hasUnfoldableRef_false {Ω₁ Ω₂ : State}
    {vs : List Val} {τs : List Ty} (h : τs.any Ty.hasUnfoldableRef = Bool.false) :
    projInputsDagNest Ω₁ vs τs = projInputsDagNest Ω₂ vs τs := by
  funext ρ; simp only [projInputsDagNest,
    projInputsDag?_eq_of_any_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂) h]

theorem projInputsDagMain_eq_of_any_hasUnfoldableRef_false {Ω₁ Ω₂ : State}
    {vs : List Val} {τs : List Ty} (h : τs.any Ty.hasUnfoldableRef = Bool.false) :
    projInputsDagMain Ω₁ vs τs = projInputsDagMain Ω₂ vs τs := by
  funext ρ; simp only [projInputsDagMain,
    projInputsDag?_eq_of_any_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂) h]

theorem projInputsDagPipe_eq_of_any_hasUnfoldableRef_false {Ω₁ Ω₂ : State}
    {vs : List Val} {τs : List Ty} (h : τs.any Ty.hasUnfoldableRef = Bool.false) :
    projInputsDagPipe Ω₁ vs τs = projInputsDagPipe Ω₂ vs τs := by
  funext ρ; simp only [projInputsDagPipe,
    projInputsDag?_eq_of_any_hasUnfoldableRef_false (Ω₁ := Ω₁) (Ω₂ := Ω₂) h]

/-! ### 2. `WellTypedArgDag` & `WellTypedArgsDag` -/

/-- Computable `WellTypedArgDag Ω regions allowAny v τ`. -/
def wellTypedArgDag? (Ω : State) (regions : List RegionVar)
    (allowAny : Bool) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    wellTypedArgDag? Ω regions allowAny v₀ τ₀ &&
    wellTypedArgDag? Ω regions allowAny v₁ τ₁
  | .left v₀ τ₁', .sum τ₀ τ₁ =>
    wellTypedArgDag? Ω regions allowAny v₀ τ₀ && decide (EqUpToRegions τ₁' τ₁)
  | .right v₁ τ₀', .sum τ₀ τ₁ =>
    wellTypedArgDag? Ω regions allowAny v₁ τ₁ && decide (EqUpToRegions τ₀' τ₀)
  | .borrowShr ℓ τ_b, .ref ρ τ =>
    if ρ == staticRegion then
      !allowAny && τ_b == τ && !τ.hasBorrows && τ.noRawPtrRegions &&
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
            wellTypedArgDag? Ω regions Bool.false v_shr τ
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
  | .borrowMut ℓ v_in, .refMut ρ' τ_in =>
    if ρ' == staticRegion then
      !allowAny && !τ_in.hasBorrows && τ_in.noRawPtrRegions && v_in.isPlainVal &&
      decide (v_in.sizeof = τ_in.sizeof) && decide (v_in.ty = τ_in) &&
      Ω.abs.any (fun A => A.isStatic && A.vals.contains (.loanMut ℓ τ_in))
    else if τ_in.hasBorrows && τ_in.nestedMutShapeOk && !τ_in.containsRegion ρ' then
      decide (ρ' ∈ regions) &&
      wellTypedArgDag? Ω regions Bool.true v_in τ_in
    else
      decide (ρ' ∈ regions) && !τ_in.hasBorrows && v_in.isPlainVal &&
      decide (v_in.sizeof = τ_in.sizeof) && decide (v_in.ty = τ_in)
  | .symB _ τ_sv, τ =>
    if allowAny then
      τ.hasBorrows && τ.nestedMutShapeOk && τ.allRegions.all (fun r => regions.contains r) &&
      decide (EqUpToRegions τ_sv τ) && τ.noRefInRef && τ.noRawPtrRegions
    else
      τ.isSymProjHeadDag && τ.hasBorrows && τ.flatMut &&
      τ.allRegions.all (fun r => regions.contains r) &&
      decide (EqUpToRegions τ_sv τ) && τ.noRefInRef && τ.noRawPtrRegions
  | v, τ =>
    !τ.hasBorrows && v.isPlainVal && decide (v.sizeof = τ.sizeof) && decide (v.ty = τ)

private theorem wellTypedArgDag_symB {Ω : State} {regions : List RegionVar}
    {allowAny : Bool} {σ : SymId} {τ_sv τ : Ty}
    (h : (if allowAny then
            τ.hasBorrows && τ.nestedMutShapeOk && τ.allRegions.all (fun r => regions.contains r) &&
            decide (EqUpToRegions τ_sv τ) && τ.noRefInRef && τ.noRawPtrRegions
          else
            τ.isSymProjHeadDag && τ.hasBorrows && τ.flatMut &&
            τ.allRegions.all (fun r => regions.contains r) &&
            decide (EqUpToRegions τ_sv τ) && τ.noRefInRef && τ.noRawPtrRegions) = Bool.true) :
    WellTypedArgDag Ω regions allowAny (.symB σ τ_sv) τ := by
  cases allowAny with
  | true =>
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
      decide_eq_true_eq, ↓reduceIte] at h
    exact .symProjInner h.1.1.1.1.1 h.1.1.1.1.2
      (fun r hr => h.1.1.1.2 r (mem_allRegions_of_containsRegion_dag hr)) h.1.1.2 h.1.2 h.2
  | false =>
    simp only [Bool.false_eq_true, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
      decide_eq_true_eq, ↓reduceIte] at h
    exact .symProj h.1.1.1.1.1.2 h.1.1.1.1.2
      (fun r hr => h.1.1.1.2 r (mem_allRegions_of_containsRegion_dag hr))
      h.1.1.2 h.1.1.1.1.1.1 h.1.2 h.2

theorem wellTypedArgDag_of_wellTypedArgDag? {Ω : State}
    {regions : List RegionVar} {allowAny : Bool} {v : Val} {τ : Ty}
    (h : wellTypedArgDag? Ω regions allowAny v τ = Bool.true) :
    WellTypedArgDag Ω regions allowAny v τ := by
  induction τ generalizing allowAny v with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    cases v with
    | symB σ τ_sv =>
      exact wellTypedArgDag_symB (by simpa [wellTypedArgDag?] using h)
    | _ =>
      simp only [wellTypedArgDag?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | pair τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ =>
      simp only [wellTypedArgDag?, Bool.and_eq_true] at h
      exact .pair (ih₀ h.1) (ih₁ h.2)
    | symB σ τ_sv =>
      exact wellTypedArgDag_symB (by simpa [wellTypedArgDag?] using h)
    | _ =>
      simp only [wellTypedArgDag?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | left v₀ τ₁' =>
      simp only [wellTypedArgDag?, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .sumLeft (ih₀ h.1) h.2
    | right v₁ τ₀' =>
      simp only [wellTypedArgDag?, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .sumRight (ih₁ h.1) h.2
    | symB σ τ_sv =>
      exact wellTypedArgDag_symB (by simpa [wellTypedArgDag?] using h)
    | _ =>
      simp only [wellTypedArgDag?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | ref ρ τ₀ ih =>
    cases v with
    | borrowShr ℓ τ_b =>
      simp only [wellTypedArgDag?] at h
      split at h
      · rename_i hst
        rw [beq_iff_eq.mp hst]
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
        rcases h with ⟨⟨⟨⟨hallow, rfl⟩, hnoBor⟩, hnr⟩, hm⟩
        subst hallow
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
      exact wellTypedArgDag_symB (by simpa [wellTypedArgDag?] using h)
    | _ =>
      simp only [wellTypedArgDag?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2
  | refMut ρ' τ_in ih =>
    cases v with
    | borrowMut ℓ v_in =>
      simp only [wellTypedArgDag?] at h
      split at h
      · rename_i hst
        rw [beq_iff_eq.mp hst]
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.contains_eq_mem,
          decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨hallow, hnoBor⟩, hnr⟩, hplain⟩, hsz⟩, hty⟩, A, hA, hAs, hloan⟩
        subst hallow
        exact .staticMut hnoBor hA hAs hloan hplain hsz hty hnr
      · split at h
        · rename_i hnest
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h hnest
          exact .mutNested h.1 hnest.1.1 hnest.1.2 hnest.2 (ih h.2)
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
          exact .mut h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
    | symB σ τ_sv =>
      exact wellTypedArgDag_symB (by simpa [wellTypedArgDag?] using h)
    | _ =>
      simp only [wellTypedArgDag?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact .symbolic h.1.1.1 h.1.1.2 h.1.2 h.2

/-- Computable `WellTypedArgsDag Ω regions vs τs`. -/
def wellTypedArgsDag? (Ω : State) (regions : List RegionVar) :
    List Val → List Ty → Bool
  | [], [] => Bool.true
  | v :: vs, τ :: τs =>
    wellTypedArgDag? Ω regions Bool.false v τ &&
    wellTypedArgsDag? Ω regions vs τs
  | _, _ => Bool.false

theorem wellTypedArgsDag_of_wellTypedArgsDag? {Ω : State} {regions : List RegionVar}
    {vs : List Val} {τs : List Ty}
    (h : wellTypedArgsDag? Ω regions vs τs = Bool.true) :
    WellTypedArgsDag Ω regions vs τs := by
  induction vs generalizing τs with
  | nil =>
    cases τs <;> simp [wellTypedArgsDag?] at h
    exact .nil
  | cons v vs ih =>
    cases τs with
    | nil => simp [wellTypedArgsDag?] at h
    | cons τ τs =>
      simp only [wellTypedArgsDag?, Bool.and_eq_true] at h
      exact .cons (wellTypedArgDag_of_wellTypedArgDag? h.1) (ih h.2)

/-! ### 3. `ProjOutputDag` & `ProjOutputDagList` -/

/-- Pure value constructed by `projOutputDagVal?` whenever it succeeds. -/
def projOutputPureDagVal (σ₀ : SymId) (ℓ₀ : Loan) : Ty → Val
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      .pair (projOutputPureDagVal σ₀ ℓ₀ τ₀)
        (projOutputPureDagVal (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁)
    else .sym σ₀ (.pair τ₀ τ₁)
  | .ref _ τ₀ => .borrowShr ℓ₀ τ₀
  | .refMut _ τ₀ => if !τ₀.hasBorrows then .borrowMut ℓ₀ (.sym σ₀ τ₀) else .borrowMut ℓ₀ (.symB σ₀ τ₀)
  | τ => if !τ.hasBorrows then .sym σ₀ τ else .symB σ₀ τ

/-- Main region abstraction loan & projector map produced by `projOutputDagVal?`. -/
def projOutputDagAbs (σ₀ : SymId) (ℓ₀ : Loan) : Ty → RegionVar → List Val × List AbsProj
  | .pair τ₀ τ₁, ρ' =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      let p₀ := projOutputDagAbs σ₀ ℓ₀ τ₀ ρ'
      let p₁ := projOutputDagAbs (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ'
      (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)
    else ([], [])
  | .ref ρ τ₀, ρ' =>
    if τ₀.hasBorrows && τ₀.canUnfoldShared then
      let p_in := projOutputDagAbs σ₀ (ℓ₀ + 1) τ₀ ρ'
      ((if ρ' == ρ then [.loanShr ℓ₀ (projOutputPureDagVal σ₀ (ℓ₀ + 1) τ₀)] else []) ++ p_in.1,
       p_in.2)
    else
      (if ρ' == ρ then [.loanShr ℓ₀ (Val.mkSym σ₀ τ₀)] else [], [])
  | .refMut ρ τ₀, ρ' =>
    if !τ₀.hasBorrows then
      (if ρ' == ρ then [.loanMut ℓ₀ τ₀] else [], [])
    else if τ₀.nestedMutShapeOk && !τ₀.containsRegion ρ then
      (if ρ' == ρ then [.loanMut ℓ₀ τ₀] else [],
       if τ₀.containsRegion ρ' then [.projLoans σ₀ τ₀ [ρ']] else [])
    else ([], [])
  | τ, ρ' =>
    if τ.isSymProjHeadDag && τ.hasBorrows && τ.flatMut && τ.containsRegion ρ' then
      ([], [.projLoans σ₀ τ [ρ']])
    else ([], [])

/-- Pipe projector map produced by `projOutputDagVal?`. -/
def projOutputDagPipe (ℓ₀ : Loan) : Ty → RegionVar → List AbsProj
  | .pair τ₀ τ₁, ρ' =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      projOutputDagPipe ℓ₀ τ₀ ρ' ++ projOutputDagPipe (ℓ₀ + τ₀.projLoanCount) τ₁ ρ'
    else []
  | .ref _ τ₀, ρ' =>
    if τ₀.hasBorrows && τ₀.canUnfoldShared then
      projOutputDagPipe (ℓ₀ + 1) τ₀ ρ'
    else []
  | .refMut ρ τ₀, ρ' =>
    if τ₀.hasBorrows && τ₀.nestedMutShapeOk && !τ₀.containsRegion ρ then
      if τ₀.containsRegion ρ' then [.pendingProjBorrows ℓ₀ τ₀ [ρ']] else []
    else []
  | _, _ => []

/-- Computable `ProjOutputDag` value generator for arbitrary `Ty`. -/
def projOutputDagVal? (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : Ty → Option Val
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      match projOutputDagVal? Ω σ₀ ℓ₀ τ₀,
            projOutputDagVal? Ω (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ with
      | some v₀, some v₁ => some (.pair v₀ v₁)
      | _, _ => none
    else if !Ω.hasSym σ₀ then
      some (.sym σ₀ (.pair τ₀ τ₁))
    else none
  | .ref _ τ₀ =>
    if τ₀.hasBorrows && τ₀.canUnfoldShared then
      if !Ω.hasLoan ℓ₀ && (projOutputDagVal? Ω σ₀ (ℓ₀ + 1) τ₀).isSome then
        some (.borrowShr ℓ₀ τ₀)
      else none
    else if τ₀.flatMut && !Ω.hasSym σ₀ && !Ω.hasLoan ℓ₀ && τ₀.noRefInRef && !τ₀.hasTopRef then
      some (.borrowShr ℓ₀ τ₀)
    else none
  | .refMut ρ' τ₀ =>
    if !τ₀.hasBorrows && !Ω.hasSym σ₀ && !Ω.hasLoan ℓ₀ then
      some (.borrowMut ℓ₀ (.sym σ₀ τ₀))
    else if τ₀.hasBorrows && τ₀.nestedMutShapeOk && !τ₀.containsRegion ρ' &&
            !Ω.hasSym σ₀ && !Ω.hasLoan ℓ₀ && τ₀.noRefInRef then
      some (.borrowMut ℓ₀ (.symB σ₀ τ₀))
    else none
  | τ =>
    if !τ.hasBorrows && !Ω.hasSym σ₀ then
      some (.sym σ₀ τ)
    else if τ.isSymProjHeadDag && τ.hasBorrows && τ.flatMut && !Ω.hasSym σ₀ && τ.noRefInRef then
      some (.symB σ₀ τ)
    else none

theorem projOutputPureDagVal_eq_of_projOutputDagVal? {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan}
    {τ : Ty} {v_out : Val} (h : projOutputDagVal? Ω σ₀ ℓ₀ τ = some v_out) :
    projOutputPureDagVal σ₀ ℓ₀ τ = v_out := by
  induction τ generalizing σ₀ ℓ₀ v_out with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold projOutputDagVal? at h
    unfold projOutputPureDagVal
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
    simp only [projOutputDagVal?, projOutputPureDagVal] at h ⊢
    split at h <;> split at h <;> simp_all
  | refMut _ τ₀ _ =>
    simp only [projOutputDagVal?, projOutputPureDagVal] at h ⊢
    split at h
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      simp only [hc.1.1, ↓reduceIte]; exact Option.some.inj h
    · split at h <;> try contradiction
      rename_i hc; simp only [Bool.and_eq_true] at hc
      have hnb : (τ₀.hasBorrows) = Bool.true := hc.1.1.1.1.1
      simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Option.some.inj h
  | bool | int | unit | rawPtr _ | sum _ _ | unsafeCell _ | adt _ =>
    simp only [projOutputDagVal?, projOutputPureDagVal] at h ⊢
    first
    | (split at h <;> simp_all)
    | (split at h
       · rename_i hc; simp only [Bool.and_eq_true] at hc
         simp only [hc.1, ↓reduceIte]; exact Option.some.inj h
       · split at h <;> try contradiction
         rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
         simp only [hc.1.1.1.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
         exact Option.some.inj h)

private theorem projOutputDagAbs_symbolic_of_leaf {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a)
    (hb : τ.hasBorrows = Bool.false) :
    projOutputDagAbs σ₀ ℓ₀ τ = fun _ => ([], []) := by
  funext ρ; cases τ <;> simp_all [projOutputDagAbs]

private theorem projOutputDagAbs_symProj_of_leaf {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a)
    (hh : τ.isSymProjHeadDag = Bool.true) (hb : τ.hasBorrows = Bool.true) (hf : τ.flatMut = Bool.true) :
    projOutputDagAbs σ₀ ℓ₀ τ =
      fun ρ' => if τ.containsRegion ρ' then ([], [.projLoans σ₀ τ [ρ']]) else ([], []) := by
  funext ρ; cases τ <;> simp_all [projOutputDagAbs]

private theorem projOutputDagPipe_of_leaf {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a) :
    projOutputDagPipe ℓ₀ τ = fun _ => [] := by
  funext ρ; cases τ <;> simp_all [projOutputDagPipe]

private theorem projOutputDagVal?_spec_leaf {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty} {v_out : Val}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a)
    (h_val : (if !τ.hasBorrows && !Ω.hasSym σ₀ then some (.sym σ₀ τ)
              else if τ.isSymProjHeadDag && τ.hasBorrows && τ.flatMut && !Ω.hasSym σ₀ && τ.noRefInRef then some (.symB σ₀ τ)
              else none) = some v_out) :
    ProjOutputDag Ω τ v_out (projOutputDagAbs σ₀ ℓ₀ τ) (projOutputDagPipe ℓ₀ τ) ∧
    (∀ σ, (v_out.containsSym σ = Bool.true ∨ AbsMapDag.containsSym (projOutputDagAbs σ₀ ℓ₀ τ) σ ∨
        PipeProjMapDag.containsSym (projOutputDagPipe ℓ₀ τ) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + τ.projSymCount) ∧
    (∀ ℓ, (v_out.containsLoan ℓ = Bool.true ∨ AbsMapDag.containsLoan (projOutputDagAbs σ₀ ℓ₀ τ) ℓ ∨
        PipeProjMapDag.containsLoan (projOutputDagPipe ℓ₀ τ) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + τ.projLoanCount) := by
  rw [projOutputDagPipe_of_leaf h_np h_nr h_nrm]
  split at h_val
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    injection h_val with hEq; subst hEq
    rw [projOutputDagAbs_symbolic_of_leaf h_np h_nr h_nrm hcond.1]
    refine ⟨.symbolic hcond.1 (State.freshSym_of_hasSym_false hcond.2), ?_, ?_⟩
    · rintro σ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;> simp_all [Val.containsSym, Ty.projSymCount]
    · rintro ℓ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;> simp_all [Val.containsLoan]
  · split at h_val <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    injection h_val with hEq; subst hEq
    rw [projOutputDagAbs_symProj_of_leaf h_np h_nr h_nrm hcond.1.1.1.1 hcond.1.1.1.2 hcond.1.1.2]
    refine ⟨.symProj hcond.1.1.1.2 hcond.1.1.2 (State.freshSym_of_hasSym_false hcond.1.2)
      hcond.1.1.1.1 hcond.2, ?_, ?_⟩
    · rintro σ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, h₂⟩⟩ | ⟨ρ, p, hp, _⟩)
      · simp only [Val.containsSym, beq_iff_eq] at h₁
        subst h₁; simp [Ty.projSymCount]
      · dsimp only at hw; split at hw <;> simp at hw
      · dsimp only at hp; split at hp
        · simp only [List.mem_singleton] at hp; subst hp
          simp only [AbsProj.containsSym, beq_iff_eq] at h₂
          subst h₂; simp [Ty.projSymCount]
        · simp at hp
      · simp at hp
    · rintro ℓ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, h₂⟩⟩ | ⟨ρ, p, hp, _⟩)
      · simp [Val.containsLoan] at h₁
      · dsimp only at hw; split at hw <;> simp at hw
      · dsimp only at hp; split at hp
        · simp only [List.mem_singleton] at hp; subst hp
          simp [AbsProj.containsLoan] at h₂
        · simp at hp
      · simp at hp

theorem projOutputDagVal?_spec {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty} {v_out : Val}
    (h : projOutputDagVal? Ω σ₀ ℓ₀ τ = some v_out) :
    ProjOutputDag Ω τ v_out (projOutputDagAbs σ₀ ℓ₀ τ) (projOutputDagPipe ℓ₀ τ) ∧
    (∀ σ, (v_out.containsSym σ = Bool.true ∨ AbsMapDag.containsSym (projOutputDagAbs σ₀ ℓ₀ τ) σ ∨
        PipeProjMapDag.containsSym (projOutputDagPipe ℓ₀ τ) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + τ.projSymCount) ∧
    (∀ ℓ, (v_out.containsLoan ℓ = Bool.true ∨ AbsMapDag.containsLoan (projOutputDagAbs σ₀ ℓ₀ τ) ℓ ∨
        PipeProjMapDag.containsLoan (projOutputDagPipe ℓ₀ τ) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + τ.projLoanCount) := by
  induction τ generalizing σ₀ ℓ₀ v_out with
  | bool | int | unit | rawPtr _ | sum _ _ | unsafeCell _ | adt _ =>
    exact projOutputDagVal?_spec_leaf (by simp) (by simp) (by simp) h
  | ref ρ τ₀ ih =>
    unfold projOutputDagVal? at h
    split at h
    · rename_i h_unf
      simp only [Bool.and_eq_true] at h_unf
      rcases h_unf with ⟨hbor, hunf⟩
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      injection h with hEq; subst hEq
      cases hv_in : projOutputDagVal? Ω σ₀ (ℓ₀ + 1) τ₀ with
      | none => simp [hv_in] at hcond
      | some v_in =>
        obtain ⟨hp_in, hsym_in, hloan_in⟩ := ih hv_in
        have hpure := projOutputPureDagVal_eq_of_projOutputDagVal? hv_in
        have habs : projOutputDagAbs σ₀ ℓ₀ (.ref ρ τ₀) =
            fun ρ' => ((if ρ' == ρ then [.loanShr ℓ₀ v_in] else []) ++
              (projOutputDagAbs σ₀ (ℓ₀ + 1) τ₀ ρ').1,
              (projOutputDagAbs σ₀ (ℓ₀ + 1) τ₀ ρ').2) := by
          funext ρ'; simp [projOutputDagAbs, hbor, hunf, hpure]
        have hpipe : projOutputDagPipe ℓ₀ (.ref ρ τ₀) = projOutputDagPipe (ℓ₀ + 1) τ₀ := by
          funext ρ'; simp [projOutputDagPipe, hbor, hunf]
        rw [habs, hpipe]
        refine ⟨.sharedUnfold hbor hunf (State.freshLoan_of_hasLoan_false hcond.1) hp_in
          (not_bool_and_of_imp_bounds (hloan_in ℓ₀) (Nat.lt_succ_self ℓ₀)), ?_, ?_⟩
        · rintro σ (h₁ | ⟨ρ', ⟨w, hw, h₂⟩ | ⟨p, hp, h₂⟩⟩ | ⟨ρ', p, hp, h₂⟩)
          · simp [Val.containsSym] at h₁
          · simp only [Ty.projSymCount, hbor, hunf, Bool.and_self, ↓reduceIte]
            rcases List.mem_append.mp hw with hw_hd | hw_in
            · by_cases hρ : ρ' == ρ
              · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw_hd; subst hw_hd
                simp only [Val.containsSym] at h₂
                exact hsym_in σ (Or.inl h₂)
              · simp [hρ] at hw_hd
            · exact hsym_in σ (Or.inr (Or.inl ⟨ρ', Or.inl ⟨w, hw_in, h₂⟩⟩))
          · simp only [Ty.projSymCount, hbor, hunf, Bool.and_self, ↓reduceIte]
            exact hsym_in σ (Or.inr (Or.inl ⟨ρ', Or.inr ⟨p, hp, h₂⟩⟩))
          · simp only [Ty.projSymCount, hbor, hunf, Bool.and_self, ↓reduceIte]
            exact hsym_in σ (Or.inr (Or.inr ⟨ρ', p, hp, h₂⟩))
        · rintro ℓ (h₁ | ⟨ρ', ⟨w, hw, h₂⟩ | ⟨p, hp, h₂⟩⟩ | ⟨ρ', p, hp, h₂⟩)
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
            · have hl := hloan_in ℓ (Or.inr (Or.inl ⟨ρ', Or.inl ⟨w, hw_in, h₂⟩⟩))
              exact ⟨Nat.le_trans (Nat.le_succ _) hl.1, Nat.add_assoc _ _ _ ▸ hl.2⟩
          · simp only [Ty.projLoanCount, hbor, hunf, Bool.and_self, ↓reduceIte]
            have hl := hloan_in ℓ (Or.inr (Or.inl ⟨ρ', Or.inr ⟨p, hp, h₂⟩⟩))
            exact ⟨Nat.le_trans (Nat.le_succ _) hl.1, Nat.add_assoc _ _ _ ▸ hl.2⟩
          · simp only [Ty.projLoanCount, hbor, hunf, Bool.and_self, ↓reduceIte]
            have hl := hloan_in ℓ (Or.inr (Or.inr ⟨ρ', p, hp, h₂⟩))
            exact ⟨Nat.le_trans (Nat.le_succ _) hl.1, Nat.add_assoc _ _ _ ▸ hl.2⟩
    · rename_i h_not_unf
      have hn : (τ₀.hasBorrows && τ₀.canUnfoldShared) = Bool.false := Bool.eq_false_iff.mpr h_not_unf
      split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      injection h with hEq; subst hEq
      have habs : projOutputDagAbs σ₀ ℓ₀ (.ref ρ τ₀) =
          fun ρ' => (if ρ' == ρ then [.loanShr ℓ₀ (Val.mkSym σ₀ τ₀)] else [], []) := by
        funext ρ'; simp [projOutputDagAbs, hn]
      have hpipe : projOutputDagPipe ℓ₀ (.ref ρ τ₀) = fun _ => [] := by
        funext ρ'; simp [projOutputDagPipe, hn]
      rw [habs, hpipe]
      refine ⟨.shared hcond.1.1.1.1 (State.freshSym_of_hasSym_false hcond.1.1.1.2)
        (State.freshLoan_of_hasLoan_false hcond.1.1.2) hcond.1.2 hcond.2, ?_, ?_⟩
      · rintro σ (h₁ | ⟨ρ', ⟨w, hw, h₂⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ', p, hp, _⟩)
        · simp [Val.containsSym] at h₁
        · dsimp only at hw; by_cases hρ : ρ' == ρ
          · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw; subst hw
            simp only [Val.containsSym, Val.mkSym_containsSym, beq_iff_eq] at h₂
            subst h₂; simp [Ty.projSymCount, hn]
          · simp [hρ] at hw
        · simp at hp
        · simp at hp
      · rintro ℓ (h₁ | ⟨ρ', ⟨w, hw, h₂⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ', p, hp, _⟩)
        · simp only [Val.containsLoan, beq_iff_eq] at h₁
          subst h₁; simp [Ty.projLoanCount, hn]
        · dsimp only at hw; by_cases hρ : ρ' == ρ
          · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw; subst hw
            simp only [Val.containsLoan, Val.mkSym_containsLoan, Bool.or_false, beq_iff_eq] at h₂
            subst h₂; simp [Ty.projLoanCount, hn]
          · simp [hρ] at hw
        · simp at hp
        · simp at hp
  | refMut ρ' τ₀ _ =>
    unfold projOutputDagVal? at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      injection h with hEq; subst hEq
      have habs : projOutputDagAbs σ₀ ℓ₀ (.refMut ρ' τ₀) =
          fun ρ => (if ρ == ρ' then [.loanMut ℓ₀ τ₀] else [], []) := by
        funext ρ; simp [projOutputDagAbs, hcond.1.1]
      have hpipe : projOutputDagPipe ℓ₀ (.refMut ρ' τ₀) = fun _ => [] := by
        funext ρ; simp [projOutputDagPipe, hcond.1.1]
      rw [habs, hpipe]
      refine ⟨.mut hcond.1.1 (State.freshSym_of_hasSym_false hcond.1.2)
        (State.freshLoan_of_hasLoan_false hcond.2), ?_, ?_⟩
      · rintro σ (h₁ | ⟨ρ, ⟨w, hw, h₂⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩)
        · simp only [Val.containsSym, beq_iff_eq] at h₁
          subst h₁; simp [Ty.projSymCount]
        · dsimp only at hw; split at hw <;> simp_all [Val.containsSym]
        · simp at hp
        · simp at hp
      · rintro ℓ (h₁ | ⟨ρ, ⟨w, hw, h₂⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩)
        · simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at h₁
          subst h₁; simp [Ty.projLoanCount]
        · dsimp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw
            simp only [Val.containsLoan, beq_iff_eq] at h₂
            subst h₂; simp [Ty.projLoanCount]
          · simp at hw
        · simp at hp
        · simp at hp
    · split at h <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hbor, hshape⟩, hnoSelf⟩, hfs⟩, hfl⟩, hnr⟩
      injection h with hEq; subst hEq
      have habs : projOutputDagAbs σ₀ ℓ₀ (.refMut ρ' τ₀) =
          fun ρ => (if ρ == ρ' then [.loanMut ℓ₀ τ₀] else [],
                    if τ₀.containsRegion ρ then [.projLoans σ₀ τ₀ [ρ]] else []) := by
        funext ρ; simp [projOutputDagAbs, hbor, hshape, hnoSelf]
      have hpipe : projOutputDagPipe ℓ₀ (.refMut ρ' τ₀) =
          fun ρ => if τ₀.containsRegion ρ then [.pendingProjBorrows ℓ₀ τ₀ [ρ]] else [] := by
        funext ρ; simp [projOutputDagPipe, hbor, hshape, hnoSelf]
      rw [habs, hpipe]
      refine ⟨.refMutNested hbor hshape hnoSelf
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
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold projOutputDagVal? at h
    split at h
    · rename_i hbor
      split at h <;> try contradiction
      rename_i v₀ v₁ h₀ h₁
      injection h with hEq; subst hEq
      obtain ⟨hp₀, hsym₀, hloan₀⟩ := ih₀ h₀
      obtain ⟨hp₁, hsym₁, hloan₁⟩ := ih₁ h₁
      have h_abs : projOutputDagAbs σ₀ ℓ₀ (.pair τ₀ τ₁) =
          fun ρ => ((projOutputDagAbs σ₀ ℓ₀ τ₀ ρ).1 ++
            (projOutputDagAbs (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ).1,
            (projOutputDagAbs σ₀ ℓ₀ τ₀ ρ).2 ++
            (projOutputDagAbs (σ₀ + τ₀.projSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ).2) := by
        funext ρ; simp [projOutputDagAbs, hbor]
      have h_pipe : projOutputDagPipe ℓ₀ (.pair τ₀ τ₁) =
          fun ρ => projOutputDagPipe ℓ₀ τ₀ ρ ++ projOutputDagPipe (ℓ₀ + τ₀.projLoanCount) τ₁ ρ := by
        funext ρ; simp [projOutputDagPipe, hbor]
      rw [h_abs, h_pipe]
      refine ⟨.pair hp₀ hp₁ ⟨?_, ?_⟩, ?_, ?_⟩
      · intro σ hσ
        exact not_bool_and_of_imp_bounds (hsym₁ σ) (hsym₀ σ hσ).2
      · intro ℓ hℓ
        exact not_bool_and_of_imp_bounds (hloan₁ ℓ) (hloan₀ ℓ hℓ).2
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
      split at h <;> try contradiction
      rename_i hsym
      simp only [Bool.not_eq_true'] at hsym
      injection h with hEq; subst hEq
      have h_abs : projOutputDagAbs σ₀ ℓ₀ (.pair τ₀ τ₁) = fun _ => ([], []) := by
        funext ρ; simp [projOutputDagAbs, hnoBor']
      have h_pipe : projOutputDagPipe ℓ₀ (.pair τ₀ τ₁) = fun _ => [] := by
        funext ρ; simp [projOutputDagPipe, hnoBor']
      rw [h_abs, h_pipe]
      refine ⟨.symbolic hnoBor' (State.freshSym_of_hasSym_false hsym), ?_, ?_⟩
      · rintro σ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩)
        · simp only [Val.containsSym, beq_iff_eq] at h₁
          subst h₁; simp [Ty.projSymCount, hnoBor']
        · simp at hw
        · simp at hp
        · simp at hp
      · rintro ℓ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;>
          simp [Val.containsLoan] at *

/-- Main region abstraction loan & projector map produced by `projOutputDagListVal?`. -/
def projOutputDagListAbs (σ₀ : SymId) (ℓ₀ : Loan) : List Ty → RegionVar → List Val × List AbsProj
  | [], _ => ([], [])
  | τ :: τs, ρ =>
    let p₀ := projOutputDagAbs σ₀ ℓ₀ τ ρ
    let p₁ := projOutputDagListAbs (σ₀ + τ.projSymCount) (ℓ₀ + τ.projLoanCount) τs ρ
    (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)

/-- Pipe projector map produced by `projOutputDagListVal?`. -/
def projOutputDagListPipe (ℓ₀ : Loan) : List Ty → RegionVar → List AbsProj
  | [], _ => []
  | τ :: τs, ρ =>
    projOutputDagPipe ℓ₀ τ ρ ++ projOutputDagListPipe (ℓ₀ + τ.projLoanCount) τs ρ

/-- Computable `ProjOutputDagList` value generator across a list of parameter types. -/
def projOutputDagListVal? (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : List Ty → Option (List Val)
  | [] => some []
  | τ :: τs =>
    match projOutputDagVal? Ω σ₀ ℓ₀ τ,
          projOutputDagListVal? Ω (σ₀ + τ.projSymCount) (ℓ₀ + τ.projLoanCount) τs with
    | some v, some vs => some (v :: vs)
    | _, _ => none

theorem projOutputDagListVal?_spec {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τs : List Ty}
    {vs : List Val} (h : projOutputDagListVal? Ω σ₀ ℓ₀ τs = some vs) :
    ProjOutputDagList Ω τs vs (projOutputDagListAbs σ₀ ℓ₀ τs) (projOutputDagListPipe ℓ₀ τs) ∧
    (∀ σ, ((vs.any (fun v => v.containsSym σ)) = Bool.true ∨
        AbsMapDag.containsSym (projOutputDagListAbs σ₀ ℓ₀ τs) σ ∨
        PipeProjMapDag.containsSym (projOutputDagListPipe ℓ₀ τs) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + projSymCountList τs) ∧
    (∀ ℓ, ((vs.any (fun v => v.containsLoan ℓ)) = Bool.true ∨
        AbsMapDag.containsLoan (projOutputDagListAbs σ₀ ℓ₀ τs) ℓ ∨
        PipeProjMapDag.containsLoan (projOutputDagListPipe ℓ₀ τs) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + projLoanCountList τs) := by
  induction τs generalizing σ₀ ℓ₀ vs with
  | nil =>
    simp only [projOutputDagListVal?, Option.some.injEq] at h; subst h
    refine ⟨.nil, ?_, ?_⟩
    · rintro σ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;>
        simp [projOutputDagListAbs, projOutputDagListPipe] at *
    · rintro ℓ (h₁ | ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;>
        simp [projOutputDagListAbs, projOutputDagListPipe] at *
  | cons τ τs ih =>
    simp only [projOutputDagListVal?] at h
    split at h <;> try contradiction
    rename_i v vs_tl hv hvs
    injection h with hEq; subst hEq
    obtain ⟨hp_hd, hsym_hd, hloan_hd⟩ := projOutputDagVal?_spec hv
    obtain ⟨hp_tl, hsym_tl, hloan_tl⟩ := ih hvs
    refine ⟨.cons hp_hd hp_tl ⟨?_, ?_⟩, ?_, ?_⟩
    · intro σ hσ
      exact not_bool_and_of_imp_bounds (hsym_tl σ) (hsym_hd σ hσ).2
    · intro ℓ hℓ
      exact not_bool_and_of_imp_bounds (hloan_tl ℓ) (hloan_hd ℓ hℓ).2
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

/-! ### 4. `InitExternDag` & `InitExternDagList` -/

/-- Number of fresh symbolic values consumed by `initExternDagAbs` on type `τ`. -/
def Ty.initExternDagSymCount : Ty → Nat
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then τ₀.initExternDagSymCount + τ₁.initExternDagSymCount else 0
  | .ref _ τ₀ =>
    if τ₀.hasBorrows && τ₀.canUnfoldShared then τ₀.initExternDagSymCount else 0
  | .refMut _ τ₀ => if τ₀.hasBorrows && τ₀.nestedMutShapeOk then 1 else 0
  | τ => if τ.isSymProjHeadDag && τ.hasBorrows && τ.flatMut then 1 else 0

/-- Total number of symbolic values consumed by `initExternDagListAbs` across `τs`. -/
def initExternDagSymCountList : List Ty → Nat
  | [] => 0
  | τ :: τs => τ.initExternDagSymCount + initExternDagSymCountList τs

/-- Main abstraction external-borrow & projector map for `InitExternDag`. -/
def initExternDagAbs (σ₀ : SymId) (ℓ₀ : Loan) : Ty → RegionVar → List Val × List AbsProj
  | .pair τ₀ τ₁, ρ' =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      let p₀ := initExternDagAbs σ₀ ℓ₀ τ₀ ρ'
      let p₁ := initExternDagAbs (σ₀ + τ₀.initExternDagSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ'
      (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)
    else ([], [])
  | .ref ρ τ₀, ρ' =>
    if τ₀.hasBorrows && τ₀.canUnfoldShared then
      let p_in := initExternDagAbs σ₀ (ℓ₀ + 1) τ₀ ρ'
      ((if ρ' == ρ then [.borrowShr ℓ₀ τ₀] else []) ++ p_in.1, p_in.2)
    else if !τ₀.hasBorrows || τ₀.flatMut then
      (if ρ' == ρ then [.borrowShr ℓ₀ τ₀] else [], [])
    else ([], [])
  | .refMut ρ τ₀, ρ' =>
    if !τ₀.hasBorrows then
      (if ρ' == ρ then [.borrowMut ℓ₀ (.ignored τ₀)] else [], [])
    else if τ₀.nestedMutShapeOk && !τ₀.containsRegion ρ then
      (if ρ' == ρ then [.borrowMut ℓ₀ (.ignored τ₀)] else [],
       if τ₀.containsRegion ρ' then [.projBorrows σ₀ τ₀ [ρ']] else [])
    else ([], [])
  | τ, ρ' =>
    if τ.isSymProjHeadDag && τ.hasBorrows && τ.flatMut && τ.containsRegion ρ' then
      ([], [.projBorrows σ₀ τ [ρ']])
    else ([], [])

/-- Pipe projector map for `InitExternDag`. -/
def initExternDagPipe (ℓ₀ : Loan) : Ty → RegionVar → List AbsProj
  | .pair τ₀ τ₁, ρ' =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      initExternDagPipe ℓ₀ τ₀ ρ' ++ initExternDagPipe (ℓ₀ + τ₀.projLoanCount) τ₁ ρ'
    else []
  | .ref _ τ₀, ρ' =>
    if τ₀.hasBorrows && τ₀.canUnfoldShared then
      initExternDagPipe (ℓ₀ + 1) τ₀ ρ'
    else []
  | .refMut ρ τ₀, ρ' =>
    if τ₀.hasBorrows && τ₀.nestedMutShapeOk && !τ₀.containsRegion ρ then
      if τ₀.containsRegion ρ' then [.pendingProjLoans ℓ₀ τ₀ [ρ']] else []
    else []
  | _, _ => []

/-- Computable check for `InitExternDag Ω τ (initExternDagAbs σ₀ ℓ₀ τ) (initExternDagPipe ℓ₀ τ)`. -/
def initExternDagCheck (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : Ty → Bool
  | .pair τ₀ τ₁ =>
    if (.pair τ₀ τ₁ : Ty).hasBorrows then
      initExternDagCheck Ω σ₀ ℓ₀ τ₀ &&
      initExternDagCheck Ω (σ₀ + τ₀.initExternDagSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁
    else Bool.true
  | .ref _ τ₀ =>
    if !τ₀.hasBorrows then !Ω.hasLoan ℓ₀
    else if τ₀.canUnfoldShared then
      !Ω.hasLoan ℓ₀ && initExternDagCheck Ω σ₀ (ℓ₀ + 1) τ₀
    else τ₀.flatMut && !Ω.hasLoan ℓ₀ && τ₀.noRefInRef && !τ₀.hasTopRef
  | .refMut ρ τ₀ =>
    if !τ₀.hasBorrows then !Ω.hasLoan ℓ₀
    else τ₀.nestedMutShapeOk && !τ₀.containsRegion ρ && !Ω.hasLoan ℓ₀ && !Ω.hasSym σ₀ && τ₀.noRefInRef
  | τ => !τ.hasBorrows || (τ.isSymProjHeadDag && τ.flatMut && !Ω.hasSym σ₀ && τ.noRefInRef)

private theorem initExternDagAbs_symbolic_of_leaf {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a)
    (hb : τ.hasBorrows = Bool.false) :
    initExternDagAbs σ₀ ℓ₀ τ = fun _ => ([], []) := by
  funext ρ; cases τ <;> simp_all [initExternDagAbs]

private theorem initExternDagAbs_symProj_of_leaf {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a)
    (hh : τ.isSymProjHeadDag = Bool.true) (hb : τ.hasBorrows = Bool.true) (hf : τ.flatMut = Bool.true) :
    initExternDagAbs σ₀ ℓ₀ τ =
      fun ρ' => if τ.containsRegion ρ' then ([], [.projBorrows σ₀ τ [ρ']]) else ([], []) := by
  funext ρ; cases τ <;> simp_all [initExternDagAbs]

private theorem initExternDagPipe_of_leaf {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a) :
    initExternDagPipe ℓ₀ τ = fun _ => [] := by
  funext ρ; cases τ <;> simp_all [initExternDagPipe]

private theorem initExternDagCheck_spec_leaf {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h_np : ∀ a b, τ ≠ .pair a b) (h_nr : ∀ r a, τ ≠ .ref r a) (h_nrm : ∀ r a, τ ≠ .refMut r a)
    (h : (!τ.hasBorrows || (τ.isSymProjHeadDag && τ.flatMut && !Ω.hasSym σ₀ && τ.noRefInRef)) = Bool.true) :
    InitExternDag Ω τ (initExternDagAbs σ₀ ℓ₀ τ) (initExternDagPipe ℓ₀ τ) ∧
    (∀ σ, (AbsMapDag.containsSym (initExternDagAbs σ₀ ℓ₀ τ) σ ∨
        PipeProjMapDag.containsSym (initExternDagPipe ℓ₀ τ) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + τ.initExternDagSymCount) ∧
    (∀ ℓ, (AbsMapDag.containsLoan (initExternDagAbs σ₀ ℓ₀ τ) ℓ ∨
        PipeProjMapDag.containsLoan (initExternDagPipe ℓ₀ τ) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + τ.projLoanCount) := by
  rw [initExternDagPipe_of_leaf h_np h_nr h_nrm]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with hnoBor | ⟨⟨⟨hhead, hflat⟩, hfresh⟩, hnoRefInRef⟩
  · rw [initExternDagAbs_symbolic_of_leaf h_np h_nr h_nrm hnoBor]
    refine ⟨.symbolic hnoBor, ?_, ?_⟩
    · rintro σ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;> simp at *
    · rintro ℓ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;> simp at *
  · by_cases hnoBor : τ.hasBorrows = Bool.true
    · rw [initExternDagAbs_symProj_of_leaf h_np h_nr h_nrm hhead hnoBor hflat]
      refine ⟨.symProj hnoBor hflat (State.freshSym_of_hasSym_false hfresh) hhead hnoRefInRef, ?_, ?_⟩
      · rintro σ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, hs⟩⟩ | ⟨ρ, p, hp, _⟩)
        · dsimp only at hw; split at hw <;> simp at hw
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp only [AbsProj.containsSym, beq_iff_eq] at hs; subst hs
            simp [Ty.initExternDagSymCount, hhead, hnoBor, hflat]
          · simp at hp
        · simp at hp
      · rintro ℓ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, hl⟩⟩ | ⟨ρ, p, hp, _⟩)
        · dsimp only at hw; split at hw <;> simp at hw
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp [AbsProj.containsLoan] at hl
          · simp at hp
        · simp at hp
    · have hnoBor' : τ.hasBorrows = Bool.false := by cases h' : τ.hasBorrows <;> simp_all
      rw [initExternDagAbs_symbolic_of_leaf h_np h_nr h_nrm hnoBor']
      refine ⟨.symbolic hnoBor', ?_, ?_⟩
      · rintro σ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;> simp at *
      · rintro ℓ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;> simp at *

theorem initExternDagCheck_spec {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τ : Ty}
    (h : initExternDagCheck Ω σ₀ ℓ₀ τ = Bool.true) :
    InitExternDag Ω τ (initExternDagAbs σ₀ ℓ₀ τ) (initExternDagPipe ℓ₀ τ) ∧
    (∀ σ, (AbsMapDag.containsSym (initExternDagAbs σ₀ ℓ₀ τ) σ ∨
        PipeProjMapDag.containsSym (initExternDagPipe ℓ₀ τ) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + τ.initExternDagSymCount) ∧
    (∀ ℓ, (AbsMapDag.containsLoan (initExternDagAbs σ₀ ℓ₀ τ) ℓ ∨
        PipeProjMapDag.containsLoan (initExternDagPipe ℓ₀ τ) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + τ.projLoanCount) := by
  induction τ generalizing σ₀ ℓ₀ with
  | bool | int | unit | rawPtr _ | sum _ _ | unsafeCell _ | adt _ =>
    exact initExternDagCheck_spec_leaf (by simp) (by simp) (by simp) h
  | ref ρ τ₀ ih =>
    unfold initExternDagCheck at h
    split at h
    · rename_i hnoBor
      simp only [Bool.not_eq_true'] at h
      have hnoBor' : τ₀.hasBorrows = Bool.false := by cases h' : τ₀.hasBorrows <;> simp_all
      have h_abs : initExternDagAbs σ₀ ℓ₀ (.ref ρ τ₀) =
          fun ρ' => if ρ' == ρ then ([.borrowShr ℓ₀ τ₀], []) else ([], []) := by
        funext ρ'; simp [initExternDagAbs, hnoBor']; split <;> rfl
      have h_pipe : initExternDagPipe ℓ₀ (.ref ρ τ₀) = fun _ => [] := by
        funext ρ'; simp [initExternDagPipe, hnoBor']
      rw [h_abs, h_pipe]
      refine ⟨.shared hnoBor' (State.freshLoan_of_hasLoan_false h), ?_, ?_⟩
      · rintro σ (⟨ρ', ⟨w, hw, hs⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ', p, hp, _⟩)
        · dsimp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw; simp [Val.containsSym] at hs
          · simp at hw
        · dsimp only at hp; split at hp <;> simp at hp
        · simp at hp
      · rintro ℓ (⟨ρ', ⟨w, hw, hℓ⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ', p, hp, _⟩)
        · dsimp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw
            simp only [Val.containsLoan, beq_iff_eq] at hℓ; subst hℓ
            simp [Ty.projLoanCount, hnoBor']
          · simp at hw
        · dsimp only at hp; split at hp <;> simp at hp
        · simp at hp
    · rename_i hbor
      have hbor' : τ₀.hasBorrows = Bool.true := by cases h' : τ₀.hasBorrows <;> simp_all
      split at h
      · rename_i hunf
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨he_in, hsym_in, hloan_in⟩ := ih h.2
        have h_abs : initExternDagAbs σ₀ ℓ₀ (.ref ρ τ₀) =
            fun ρ' => ((if ρ' == ρ then [.borrowShr ℓ₀ τ₀] else []) ++
              (initExternDagAbs σ₀ (ℓ₀ + 1) τ₀ ρ').1,
              (initExternDagAbs σ₀ (ℓ₀ + 1) τ₀ ρ').2) := by
          funext ρ'; simp [initExternDagAbs, hbor', hunf]
        have h_pipe : initExternDagPipe ℓ₀ (.ref ρ τ₀) = initExternDagPipe (ℓ₀ + 1) τ₀ := by
          funext ρ'; simp [initExternDagPipe, hbor', hunf]
        rw [h_abs, h_pipe]
        refine ⟨.sharedUnfold hbor' hunf (State.freshLoan_of_hasLoan_false h.1) he_in
          (not_and_of_imp_bounds (hloan_in ℓ₀) (Nat.lt_succ_self ℓ₀)), ?_, ?_⟩
        · rintro σ (⟨ρ', ⟨w, hw, hs⟩ | ⟨p, hp, hs⟩⟩ | ⟨ρ', p, hp, hs⟩)
          · simp only [Ty.initExternDagSymCount, hbor', hunf, Bool.and_self, ↓reduceIte]
            rcases List.mem_append.mp hw with hw_hd | hw_in
            · by_cases hρ : ρ' == ρ
              · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw_hd; subst hw_hd
                simp [Val.containsSym] at hs
              · simp [hρ] at hw_hd
            · exact hsym_in σ (Or.inl ⟨ρ', Or.inl ⟨w, hw_in, hs⟩⟩)
          · simp only [Ty.initExternDagSymCount, hbor', hunf, Bool.and_self, ↓reduceIte]
            exact hsym_in σ (Or.inl ⟨ρ', Or.inr ⟨p, hp, hs⟩⟩)
          · simp only [Ty.initExternDagSymCount, hbor', hunf, Bool.and_self, ↓reduceIte]
            exact hsym_in σ (Or.inr ⟨ρ', p, hp, hs⟩)
        · rintro ℓ (⟨ρ', ⟨w, hw, hℓ⟩ | ⟨p, hp, hℓ⟩⟩ | ⟨ρ', p, hp, hℓ⟩)
          · simp only [Ty.projLoanCount, hbor', hunf, Bool.and_self, ↓reduceIte]
            rcases List.mem_append.mp hw with hw_hd | hw_in
            · by_cases hρ : ρ' == ρ
              · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw_hd; subst hw_hd
                simp only [Val.containsLoan, beq_iff_eq] at hℓ; subst hℓ
                exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.add_comm 1 _ ▸ Nat.succ_pos _)⟩
              · simp [hρ] at hw_hd
            · have hl := hloan_in ℓ (Or.inl ⟨ρ', Or.inl ⟨w, hw_in, hℓ⟩⟩)
              exact ⟨Nat.le_trans (Nat.le_succ _) hl.1, Nat.add_assoc _ _ _ ▸ hl.2⟩
          · simp only [Ty.projLoanCount, hbor', hunf, Bool.and_self, ↓reduceIte]
            have hl := hloan_in ℓ (Or.inl ⟨ρ', Or.inr ⟨p, hp, hℓ⟩⟩)
            exact ⟨Nat.le_trans (Nat.le_succ _) hl.1, Nat.add_assoc _ _ _ ▸ hl.2⟩
          · simp only [Ty.projLoanCount, hbor', hunf, Bool.and_self, ↓reduceIte]
            have hl := hloan_in ℓ (Or.inr ⟨ρ', p, hp, hℓ⟩)
            exact ⟨Nat.le_trans (Nat.le_succ _) hl.1, Nat.add_assoc _ _ _ ▸ hl.2⟩
      · rename_i hnot_unf
        have hunf' : τ₀.canUnfoldShared = Bool.false := Bool.eq_false_iff.mpr hnot_unf
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        rcases h with ⟨⟨⟨hflat, hfreshLoan⟩, hnoRefInRef⟩, hnoTopRef⟩
        have h_abs : initExternDagAbs σ₀ ℓ₀ (.ref ρ τ₀) =
            fun ρ' => if ρ' == ρ then ([.borrowShr ℓ₀ τ₀], []) else ([], []) := by
          funext ρ'; simp [initExternDagAbs, hunf', hflat]; split <;> rfl
        have h_pipe : initExternDagPipe ℓ₀ (.ref ρ τ₀) = fun _ => [] := by
          funext ρ'; simp [initExternDagPipe, hunf']
        rw [h_abs, h_pipe]
        refine ⟨.sharedOpaque hbor' hflat (State.freshLoan_of_hasLoan_false hfreshLoan)
          hnoRefInRef hnoTopRef, ?_, ?_⟩
        · rintro σ (⟨ρ', ⟨w, hw, hs⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ', p, hp, _⟩)
          · dsimp only at hw; split at hw
            · simp only [List.mem_singleton] at hw; subst hw; simp [Val.containsSym] at hs
            · simp at hw
          · dsimp only at hp; split at hp <;> simp at hp
          · simp at hp
        · rintro ℓ (⟨ρ', ⟨w, hw, hℓ⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ', p, hp, _⟩)
          · dsimp only at hw; split at hw
            · simp only [List.mem_singleton] at hw; subst hw
              simp only [Val.containsLoan, beq_iff_eq] at hℓ; subst hℓ
              simp [Ty.projLoanCount, hunf']
            · simp at hw
          · dsimp only at hp; split at hp <;> simp at hp
          · simp at hp
  | refMut ρ τ₀ _ =>
    unfold initExternDagCheck at h
    split at h
    · rename_i hnoBor
      have hnoBor' : τ₀.hasBorrows = Bool.false := by
        revert hnoBor; cases τ₀.hasBorrows <;> simp
      simp only [Bool.not_eq_true'] at h
      have h_abs : initExternDagAbs σ₀ ℓ₀ (.refMut ρ τ₀) =
          fun ρ' => if ρ' == ρ then ([.borrowMut ℓ₀ (.ignored τ₀)], []) else ([], []) := by
        funext ρ'; simp [initExternDagAbs, hnoBor']; split <;> rfl
      have h_pipe : initExternDagPipe ℓ₀ (.refMut ρ τ₀) = fun _ => [] := by
        funext ρ'; simp [initExternDagPipe, hnoBor']
      rw [h_abs, h_pipe]
      refine ⟨.mut hnoBor' (State.freshLoan_of_hasLoan_false h), ?_, ?_⟩
      · rintro σ (⟨ρ', ⟨w, hw, hs⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ', p, hp, _⟩)
        · dsimp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw; simp [Val.containsSym] at hs
          · simp at hw
        · dsimp only at hp; split at hp <;> simp at hp
        · simp at hp
      · rintro ℓ (⟨ρ', ⟨w, hw, hℓ⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ', p, hp, _⟩)
        · dsimp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw
            simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at hℓ; subst hℓ
            simp [Ty.projLoanCount]
          · simp at hw
        · dsimp only at hp; split at hp <;> simp at hp
        · simp at hp
    · rename_i hnotNoBor
      have hbor : τ₀.hasBorrows = Bool.true := by cases h' : τ₀.hasBorrows <;> simp_all
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨⟨⟨⟨hshape, hnoSelf⟩, hfl⟩, hfs⟩, hnr⟩
      have h_abs : initExternDagAbs σ₀ ℓ₀ (.refMut ρ τ₀) =
          fun ρ' => (if ρ' == ρ then [.borrowMut ℓ₀ (.ignored τ₀)] else [],
                     if τ₀.containsRegion ρ' then [.projBorrows σ₀ τ₀ [ρ']] else []) := by
        funext ρ'; simp [initExternDagAbs, hbor, hshape, hnoSelf]
      have h_pipe : initExternDagPipe ℓ₀ (.refMut ρ τ₀) =
          fun ρ' => if τ₀.containsRegion ρ' then [.pendingProjLoans ℓ₀ τ₀ [ρ']] else [] := by
        funext ρ'; simp [initExternDagPipe, hbor, hshape, hnoSelf]
      rw [h_abs, h_pipe]
      refine ⟨.refMutNested hbor hshape hnoSelf
        (State.freshLoan_of_hasLoan_false hfl) (State.freshSym_of_hasSym_false hfs) hnr, ?_, ?_⟩
      · rintro σ (⟨ρ', ⟨w, hw, hw_s⟩ | ⟨p, hp, hp_s⟩⟩ | ⟨ρ', p, hp, hp_s⟩)
        · dsimp only at hw; split at hw <;> simp_all [Val.containsSym]
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp only [AbsProj.containsSym, beq_iff_eq] at hp_s; subst hp_s
            simp [Ty.initExternDagSymCount, hbor, hshape]
          · simp at hp
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp [AbsProj.containsSym] at hp_s
          · simp at hp
      · rintro ℓ (⟨ρ', ⟨w, hw, hw_l⟩ | ⟨p, hp, hp_l⟩⟩ | ⟨ρ', p, hp, hp_l⟩)
        · dsimp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw
            simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at hw_l; subst hw_l
            simp [Ty.projLoanCount]
          · simp at hw
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp [AbsProj.containsLoan] at hp_l
          · simp at hp
        · dsimp only at hp; split at hp
          · simp only [List.mem_singleton] at hp; subst hp
            simp only [AbsProj.containsLoan, beq_iff_eq] at hp_l; subst hp_l
            simp [Ty.projLoanCount]
          · simp at hp
  | pair τ₀ τ₁ ih₀ ih₁ =>
    unfold initExternDagCheck at h
    split at h
    · rename_i hbor
      simp only [Bool.and_eq_true] at h
      obtain ⟨he₀, hsym₀, hloan₀⟩ := ih₀ h.1
      obtain ⟨he₁, hsym₁, hloan₁⟩ := ih₁ h.2
      have h_abs : initExternDagAbs σ₀ ℓ₀ (.pair τ₀ τ₁) =
          fun ρ => ((initExternDagAbs σ₀ ℓ₀ τ₀ ρ).1 ++
            (initExternDagAbs (σ₀ + τ₀.initExternDagSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ).1,
            (initExternDagAbs σ₀ ℓ₀ τ₀ ρ).2 ++
            (initExternDagAbs (σ₀ + τ₀.initExternDagSymCount) (ℓ₀ + τ₀.projLoanCount) τ₁ ρ).2) := by
        funext ρ; simp [initExternDagAbs, hbor]
      have h_pipe : initExternDagPipe ℓ₀ (.pair τ₀ τ₁) =
          fun ρ => initExternDagPipe ℓ₀ τ₀ ρ ++ initExternDagPipe (ℓ₀ + τ₀.projLoanCount) τ₁ ρ := by
        funext ρ; simp [initExternDagPipe, hbor]
      rw [h_abs, h_pipe]
      refine ⟨.pair he₀ he₁
        (fun ℓ hℓ₀ => ⟨fun hℓ₁ => Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le (hloan₀ ℓ hℓ₀).2 (hloan₁ ℓ (Or.inl hℓ₁)).1),
                       fun hℓ₁ => Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le (hloan₀ ℓ hℓ₀).2 (hloan₁ ℓ (Or.inr hℓ₁)).1)⟩)
        (fun σ hσ₀ => ⟨fun hσ₁ => Nat.lt_irrefl σ (Nat.lt_of_lt_of_le (hsym₀ σ hσ₀).2 (hsym₁ σ (Or.inl hσ₁)).1),
                       fun hσ₁ => Nat.lt_irrefl σ (Nat.lt_of_lt_of_le (hsym₀ σ hσ₀).2 (hsym₁ σ (Or.inr hσ₁)).1)⟩),
        ?_, ?_⟩
      · rintro σ (⟨ρ, ⟨w, hw, hs⟩ | ⟨p, hp, hs⟩⟩ | ⟨ρ, p, hp, hs⟩)
        · simp only [Ty.initExternDagSymCount, hbor, ↓reduceIte]
          rcases List.mem_append.mp hw with hw₀ | hw₁
          · exact bounds_left (hsym₀ σ (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hs⟩⟩))
          · exact bounds_right (hsym₁ σ (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hs⟩⟩))
        · simp only [Ty.initExternDagSymCount, hbor, ↓reduceIte]
          rcases List.mem_append.mp hp with hp₀ | hp₁
          · exact bounds_left (hsym₀ σ (Or.inl ⟨ρ, Or.inr ⟨p, hp₀, hs⟩⟩))
          · exact bounds_right (hsym₁ σ (Or.inl ⟨ρ, Or.inr ⟨p, hp₁, hs⟩⟩))
        · simp only [Ty.initExternDagSymCount, hbor, ↓reduceIte]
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
      have h_abs : initExternDagAbs σ₀ ℓ₀ (.pair τ₀ τ₁) = fun _ => ([], []) := by
        funext ρ; simp [initExternDagAbs, hnoBor']
      have h_pipe : initExternDagPipe ℓ₀ (.pair τ₀ τ₁) = fun _ => [] := by
        funext ρ; simp [initExternDagPipe, hnoBor']
      rw [h_abs, h_pipe]
      refine ⟨.symbolic hnoBor', ?_, ?_⟩
      · rintro σ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;> simp at *
      · rintro ℓ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;> simp at *

/-- Main abstraction external-borrow & projector map across `τs` for `InitExternDagList`. -/
def initExternDagListAbs (σ₀ : SymId) (ℓ₀ : Loan) : List Ty → RegionVar → List Val × List AbsProj
  | [], _ => ([], [])
  | τ :: τs, ρ =>
    let p₀ := initExternDagAbs σ₀ ℓ₀ τ ρ
    let p₁ := initExternDagListAbs (σ₀ + τ.initExternDagSymCount) (ℓ₀ + τ.projLoanCount) τs ρ
    (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)

/-- Pipe projector map across `τs` for `InitExternDagList`. -/
def initExternDagListPipe (ℓ₀ : Loan) : List Ty → RegionVar → List AbsProj
  | [], _ => []
  | τ :: τs, ρ =>
    initExternDagPipe ℓ₀ τ ρ ++ initExternDagListPipe (ℓ₀ + τ.projLoanCount) τs ρ

/-- Computable check for `InitExternDagList Ω τs ...`. -/
def initExternDagListCheck (Ω : State) (σ₀ : SymId) (ℓ₀ : Loan) : List Ty → Bool
  | [] => Bool.true
  | τ :: τs =>
    initExternDagCheck Ω σ₀ ℓ₀ τ &&
    initExternDagListCheck Ω (σ₀ + τ.initExternDagSymCount) (ℓ₀ + τ.projLoanCount) τs

theorem initExternDagListCheck_spec {Ω : State} {σ₀ : SymId} {ℓ₀ : Loan} {τs : List Ty}
    (h : initExternDagListCheck Ω σ₀ ℓ₀ τs = Bool.true) :
    InitExternDagList Ω τs (initExternDagListAbs σ₀ ℓ₀ τs) (initExternDagListPipe ℓ₀ τs) ∧
    (∀ σ, (AbsMapDag.containsSym (initExternDagListAbs σ₀ ℓ₀ τs) σ ∨
        PipeProjMapDag.containsSym (initExternDagListPipe ℓ₀ τs) σ) →
      σ₀ ≤ σ ∧ σ < σ₀ + initExternDagSymCountList τs) ∧
    (∀ ℓ, (AbsMapDag.containsLoan (initExternDagListAbs σ₀ ℓ₀ τs) ℓ ∨
        PipeProjMapDag.containsLoan (initExternDagListPipe ℓ₀ τs) ℓ) →
      ℓ₀ ≤ ℓ ∧ ℓ < ℓ₀ + projLoanCountList τs) := by
  induction τs generalizing σ₀ ℓ₀ with
  | nil =>
    refine ⟨.nil, ?_, ?_⟩
    · rintro σ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;>
        simp [initExternDagListAbs, initExternDagListPipe] at *
    · rintro ℓ (⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨ρ, p, hp, _⟩) <;>
        simp [initExternDagListAbs, initExternDagListPipe] at *
  | cons τ τs ih =>
    simp only [initExternDagListCheck, Bool.and_eq_true] at h
    obtain ⟨he_hd, hsym_hd, hloan_hd⟩ := initExternDagCheck_spec h.1
    obtain ⟨he_tl, hsym_tl, hloan_tl⟩ := ih h.2
    refine ⟨.cons he_hd he_tl
      (fun ℓ hℓ₀ => ⟨fun hℓ₁ => Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le (hloan_hd ℓ hℓ₀).2 (hloan_tl ℓ (Or.inl hℓ₁)).1),
                     fun hℓ₁ => Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le (hloan_hd ℓ hℓ₀).2 (hloan_tl ℓ (Or.inr hℓ₁)).1)⟩)
      (fun σ hσ₀ => ⟨fun hσ₁ => Nat.lt_irrefl σ (Nat.lt_of_lt_of_le (hsym_hd σ hσ₀).2 (hsym_tl σ (Or.inl hσ₁)).1),
                     fun hσ₁ => Nat.lt_irrefl σ (Nat.lt_of_lt_of_le (hsym_hd σ hσ₀).2 (hsym_tl σ (Or.inr hσ₁)).1)⟩),
      ?_, ?_⟩
    · rintro σ (⟨ρ, ⟨w, hw, hs⟩ | ⟨p, hp, hs⟩⟩ | ⟨ρ, p, hp, hs⟩)
      · simp only [initExternDagSymCountList]
        rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact bounds_left (hsym_hd σ (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hs⟩⟩))
        · exact bounds_right (hsym_tl σ (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hs⟩⟩))
      · simp only [initExternDagSymCountList]
        rcases List.mem_append.mp hp with hp₀ | hp₁
        · exact bounds_left (hsym_hd σ (Or.inl ⟨ρ, Or.inr ⟨p, hp₀, hs⟩⟩))
        · exact bounds_right (hsym_tl σ (Or.inl ⟨ρ, Or.inr ⟨p, hp₁, hs⟩⟩))
      · simp only [initExternDagSymCountList]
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

end LeanDev.LLBCSharp
