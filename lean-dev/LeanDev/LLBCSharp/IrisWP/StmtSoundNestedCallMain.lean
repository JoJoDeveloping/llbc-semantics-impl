import LeanDev.LLBCSharp.IrisWP.FnCallSoundStatic

/-!
# Stage 1b Nested Call Soundness Assembly (`StmtSoundNestedCallMain`)

Proves:
1. `InstSig.preserves_waitsOnWF_ws2`, `InstSig.preserves_pendingProjWF_ws2`, and
   `pendingProjWF_of_call_assign_nl`.
2. `PartialStateWF`, `UniqueLoanShr`, `LoanShrClean`, `EnvBorrowsHaveLoan`,
   `SharedLoansBorrowsHaveLoan`, and `StateProjWF` preservation for `callSymbolic`
   (`callSymbolic_nested_wf`, `callSymbolic_flat_wf`).
3. Section 3 main theorems: `symEvalStmt_call_nested_sound`,
   `symEvalStmt_call_flat_in_nested_sound`, `box_leak_mut_wellShapedNested2Sig`,
   and `box_leak_mut_retNestedChildMatchesErase`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: `WaitsOnWF` and `PendingProjWF` Across Nested `callSymbolic` -/

section CallNestedWaitsPendingWF

theorem InstSig.preserves_waitsOnWF_ws2 {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out)
    (hwaits : Ω.WaitsOnWF)
    (hws2 : wellShapedNested2Sig regions paramTys retTy = Bool.true) :
    (Ω.pushAbsList As).WaitsOnWF := by
  refine InstSig.preserves_waitsOnWF hinst hwaits
    ⟨fun ρ => if (nestedInnerRegionsOf regions paramTys retTy).contains ρ then 1 else 0,
      fun ρ hρ ρ' hρ' _ => ?_⟩
  have hne : nestedInnerRegionsOf regions paramTys retTy ≠ [] :=
    fun h => by rw [h] at hρ; cases hρ
  have hρ'_all := wellShapedNested2Sig_outer_closed hne hws2 hρ ρ' hρ'
  have hni_ρ : (nestedInnerRegionsOf regions paramTys retTy).contains ρ = Bool.true :=
    List.contains_iff_mem.mpr hρ
  simp only [hni_ρ, hρ'_all.2, Bool.false_eq_true, ↓reduceIte]; omega

private theorem ProjInput.no_pending_nl {Ω : State} {r : RegionVar}
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω r v τ vals projs) : ∀ p ∈ projs, p.isPending = Bool.false := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ => intro _ hp; cases hp
  | sharedNested _ _ _ _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ =>
    intro p hp; rcases List.mem_append.mp hp with h | h
    · exact ih₀ p h
    · exact ih₁ p h
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | symProj _ _ _ _ _ =>
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; rfl

private theorem ProjInputs.no_pending_nl {Ω : State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj},
      ProjInputs Ω r vs τs vals projs → ∀ p ∈ projs, p.isPending = Bool.false
  | _, _, _, _, .nil, _, hp => by cases hp
  | _, _, _, _, .cons hh htl, p, hp => by
    rcases List.mem_append.mp hp with h | h
    · exact ProjInput.no_pending_nl hh p h
    · exact ProjInputs.no_pending_nl htl p h

private theorem ProjInputNested.main_no_pending_nl {Ω : State} {r : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω r allowAny v τ dir nest projs pipe) :
    ∀ p ∈ projs, p.isPending = Bool.false := by
  induction h with
  | base hb => exact ProjInput.no_pending_nl hb
  | symProjInner _ _ _ _ =>
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; rfl
  | pair _ _ ih₀ ih₁ =>
    intro p hp; rcases List.mem_append.mp hp with h | h
    · exact ih₀ p h
    · exact ih₁ p h
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | mutNested _ _ _ _ ih =>
    intro p hp; split at hp
    · cases hp
    · exact ih p hp

private theorem ProjInputsNested.main_no_pending_nl {Ω : State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      ∀ p ∈ projs, p.isPending = Bool.false
  | _, _, _, _, _, _, .nil, _, hp => by cases hp
  | _, _, _, _, _, _, .cons hh htl, p, hp => by
    rcases List.mem_append.mp hp with h | h
    · exact ProjInputNested.main_no_pending_nl hh p h
    · exact ProjInputsNested.main_no_pending_nl htl p h

private theorem ProjOutput.no_pending_nl {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A_out : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A_out → ∀ r p, p ∈ (A_out r).2 → p.isPending = Bool.false
  | _, _, _, .symbolic _ _, _, _, hp => by cases hp
  | _, _, _, .«mut» _ _ _, _, _, hp => by dsimp only at hp; cases hp
  | _, _, _, .shared _ _ _ _ _, _, _, hp => by dsimp only at hp; cases hp
  | _, _, _, .sharedUnfold _ _ _ hinner _, r, p, hp => ProjOutput.no_pending_nl hinner r p hp
  | _, _, _, .symProj _ _ _ _ _, _, _, hp => by
    dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · cases hp
  | _, _, _, .pair h₀ h₁ _, r, p, hp => by
    rcases List.mem_append.mp hp with h | h
    · exact ProjOutput.no_pending_nl h₀ r p h
    · exact ProjOutput.no_pending_nl h₁ r p h

private theorem projInput_pipe_empty_of_hasNoBorrows_nl {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω ρ allowAny v τ dir nest projs pipe) :
    v.hasNoBorrows = Bool.true → ∀ p ∈ pipe, False := by
  induction h with
  | base _ | symProjInner _ _ _ _ => intro _ _ hp; cases hp
  | pair _ _ ih₀ ih₁ =>
    intro hnb p hp
    simp only [Val.hasNoBorrows, Bool.and_eq_true] at hnb
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ih₀ hnb.1 p hp₀
    · exact ih₁ hnb.2 p hp₁
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | mutNested _ _ _ _ _ => intro hnb; simp [Val.hasNoBorrows] at hnb

private theorem projInput_vals_borrowMut_of_ignore_false_nl {Ω : State} {ρ' : RegionVar}
    {ℓ : Loan} {v_in : Val} {τ_in : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω ρ' (.borrowMut ℓ v_in) (.refMut ρ' τ_in) vals projs) :
    Val.borrowMut ℓ (.ignored τ_in) ∈ vals := by
  cases h with
  | ignore hno => simp [Ty.containsRegion] at hno
  | «mut» => exact List.mem_cons_self

private theorem mem_collectNestedOuterRegions_refMut_nl {ρ ρ' : RegionVar} {τ_in : Ty}
    (hne : ρ' ≠ ρ) (hbor : τ_in.hasBorrows = Bool.true) (hflat : τ_in.flatMut = Bool.true)
    (hreg : τ_in.containsRegion ρ = Bool.true) :
    ρ' ∈ (Ty.refMut ρ' τ_in).collectNestedOuterRegions ρ := by
  simp [Ty.collectNestedOuterRegions, hne, hbor, hflat, hreg]

private theorem ProjInputNested.pipe_pendingProjLoans_only_nl {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω ρ allowAny v τ dir nest projs pipe) :
    ∀ p ∈ pipe, p.isPendingProjLoans = Bool.true := by
  induction h with
  | base _ | symProjInner _ _ _ _ => intro _ hp; cases hp
  | pair _ _ ih₀ ih₁ =>
    intro p hp; rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ih₀ p hp₀
    · exact ih₁ p hp₁
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | mutNested _ _ _ _ ih =>
    intro p hp; split at hp
    · rcases List.mem_cons.mp hp with rfl | htl
      · rfl
      · exact ih p htl
    · cases hp

private theorem ProjInputsNested.pipe_pendingProjLoans_only_nl {Ω : State} {ρ : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested Ω ρ vs τs dir nest projs pipe →
      ∀ p ∈ pipe, p.isPendingProjLoans = Bool.true
  | _, _, _, _, _, _, .nil, _, hp => by cases hp
  | _, _, _, _, _, _, .cons hh htl, p, hp => by
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ProjInputNested.pipe_pendingProjLoans_only_nl hh p hp₀
    · exact ProjInputsNested.pipe_pendingProjLoans_only_nl htl p hp₁

private theorem ProjInputNested.pendingProjLoans_outer_nl
    {Ω : State} {ρ : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω ρ allowAny v τ dir nest projs pipe →
      ∀ {ℓ : Loan} {τ_in : Ty} {R : List RegionVar},
        AbsProj.pendingProjLoans ℓ τ_in R ∈ pipe →
        τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true ∧
        ∃ ρ', τ.containsRegion ρ' = Bool.true ∧ ρ' ∈ τ.collectNestedOuterRegions ρ ∧
          ∀ {allowAny' dir' nest' projs' pipe'},
            ProjInputNested Ω ρ' allowAny' v τ dir' nest' projs' pipe' →
            Val.borrowMut ℓ (.ignored τ_in) ∈ dir' ++ nest' := by
  intro allowAny v τ dir nest projs pipe hpi
  induction hpi with
  | base _ | symProjInner _ _ _ _ => intro _ _ _ hp; cases hp
  | pair h₀ h₁ ih₀ ih₁ =>
    intro ℓ τ_in R hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨hb, hf, ρ', hcr, hcol, hmem⟩ := ih₀ hp₀
      refine ⟨hb, hf, ρ', by simp [Ty.containsRegion, hcr], by
        simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol], fun hp' => ?_⟩
      cases hp' with
      | base hb' =>
        cases hb' with
        | ignore hno => simp [Ty.containsRegion, hcr] at hno
        | pair h₀' _ =>
          have hmem₀ := hmem (allowAny' := Bool.false) (.base h₀')
          simp only [List.append_nil] at hmem₀ ⊢
          exact List.mem_append_left _ hmem₀
      | pair h₀' _ =>
        rcases List.mem_append.mp (hmem h₀') with hd | hn
        · exact List.mem_append_left _ (List.mem_append_left _ hd)
        · exact List.mem_append_right _ (List.mem_append_left _ hn)
    · obtain ⟨hb, hf, ρ', hcr, hcol, hmem⟩ := ih₁ hp₁
      refine ⟨hb, hf, ρ', by simp [Ty.containsRegion, hcr], by
        simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol], fun hp' => ?_⟩
      cases hp' with
      | base hb' =>
        cases hb' with
        | ignore hno => simp [Ty.containsRegion, hcr] at hno
        | pair _ h₁' =>
          have hmem₁ := hmem (allowAny' := Bool.false) (.base h₁')
          simp only [List.append_nil] at hmem₁ ⊢
          exact List.mem_append_right _ hmem₁
      | pair _ h₁' =>
        rcases List.mem_append.mp (hmem h₁') with hd | hn
        · exact List.mem_append_left _ (List.mem_append_right _ hd)
        · exact List.mem_append_right _ (List.mem_append_right _ hn)
  | sumLeft _ _ _ ih =>
    intro ℓ τ_in R hp
    obtain ⟨hb, hf, ρ', hcr, hcol, hmem⟩ := ih hp
    refine ⟨hb, hf, ρ', by simp [Ty.containsRegion, hcr], by
      simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol], fun hp' => ?_⟩
    cases hp' with
    | base hb' =>
      cases hb' with
      | ignore hno => simp [Ty.containsRegion, hcr] at hno
      | sumLeft hinner' => exact hmem (allowAny' := Bool.false) (.base hinner')
    | sumLeft hinner' => exact hmem hinner'
  | sumRight _ _ _ ih =>
    intro ℓ τ_in R hp
    obtain ⟨hb, hf, ρ', hcr, hcol, hmem⟩ := ih hp
    refine ⟨hb, hf, ρ', by simp [Ty.containsRegion, hcr], by
      simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol], fun hp' => ?_⟩
    cases hp' with
    | base hb' =>
      cases hb' with
      | ignore hno => simp [Ty.containsRegion, hcr] at hno
      | sumRight hinner' => exact hmem (allowAny' := Bool.false) (.base hinner')
    | sumRight hinner' => exact hmem hinner'
  | @mutNested _ ℓ₀ v_in ρ'₀ τ₀ _ _ _ _ hbor hflat hnoSelf hinner ih =>
    intro ℓ τ_in R hp
    split at hp
    · rename_i hcond
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      rcases List.mem_cons.mp hp with heq | htl
      · cases heq
        refine ⟨hbor, hflat, ρ'₀, by simp [Ty.containsRegion],
          mem_collectNestedOuterRegions_refMut_nl (Ne.symm hcond.1) hbor hflat hcond.2, fun hp' => ?_⟩
        cases hp' with
        | base hb' => exact List.mem_append_left _ (projInput_vals_borrowMut_of_ignore_false_nl hb')
        | mutNested => simp
      · obtain ⟨hb, hf, r', hcr, hcol, hmem⟩ := ih htl
        have hr_ne : r' ≠ ρ'₀ := fun he => by subst he; rw [hcr] at hnoSelf; cases hnoSelf
        refine ⟨hb, hf, r', by simp [Ty.containsRegion, hcr], ?_, fun hp' => ?_⟩
        · simp only [Ty.collectNestedOuterRegions]
          split
          · exact List.mem_eraseDups.mpr (List.mem_cons_of_mem _ hcol)
          · exact hcol
        · cases hp' with
          | base hb' =>
            cases hb' with
            | ignore hno => simp [Ty.containsRegion, hcr] at hno
            | «mut» hnb => exact False.elim (projInput_pipe_empty_of_hasNoBorrows_nl hinner hnb _ htl)
          | mutNested _ _ _ hinner' =>
            simp only [beq_false_of_ne hr_ne, Bool.false_eq_true, ↓reduceIte, List.nil_append]
            exact hmem hinner'
    · cases hp

private theorem ProjInputsNested.pendingProjLoans_outer_nl {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty}
    {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsNested Ω ρ vs τs dirVals nestVals projs pipe) {ℓ : Loan} {τ_in : Ty}
    {R : List RegionVar} (hp : AbsProj.pendingProjLoans ℓ τ_in R ∈ pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true ∧
    ∃ τ ∈ τs, ∃ ρ', ρ' ∈ τ.collectNestedOuterRegions ρ ∧
      ∀ {dirVals' nestVals' projs' pipe'},
        ProjInputsNested Ω ρ' vs τs dirVals' nestVals' projs' pipe' →
        Val.borrowMut ℓ (.ignored τ_in) ∈ dirVals' ++ nestVals' := by
  induction h with
  | nil => cases hp
  | @cons _ _ τ₀ _ _ _ _ _ _ _ _ _ hhd _ ih =>
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨hb, hf, ρ', _, hcol, hmem⟩ := ProjInputNested.pendingProjLoans_outer_nl hhd hp₀
      refine ⟨hb, hf, τ₀, .head _, ρ', hcol, fun h' => ?_⟩
      cases h' with
      | cons hhd' _ =>
        rcases List.mem_append.mp (hmem hhd') with hd | hn
        · exact List.mem_append_left _ (List.mem_append_left _ hd)
        · exact List.mem_append_right _ (List.mem_append_left _ hn)
    · obtain ⟨hb, hf, τ', hτ', ρ', hcol, hmem⟩ := ih hp₁
      refine ⟨hb, hf, τ', .tail _ hτ', ρ', hcol, fun h' => ?_⟩
      cases h' with
      | cons _ htl' =>
        rcases List.mem_append.mp (hmem htl') with hd | hn
        · exact List.mem_append_left _ (List.mem_append_right _ hd)
        · exact List.mem_append_right _ (List.mem_append_right _ hn)

private theorem ProjOutputNested.pendingProjBorrows_witness_nl {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputNested Ω τ v A_main A_pipe) {ℓ : Loan} {ρ_pipe : RegionVar}
    {τ_in : Ty} {R : List RegionVar}
    (hp : AbsProj.pendingProjBorrows ℓ τ_in R ∈ A_pipe ρ_pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true ∧
    ∃ ρ' ∈ τ.allRegions, Val.loanMut ℓ τ_in ∈ (A_main ρ').1 := by
  induction hproj with
  | base _ => cases hp
  | pair _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨hb, hf, ρ', hρ', hm⟩ := ih₀ hp₀
      exact ⟨hb, hf, ρ', List.mem_append_left _ hρ', List.mem_append_left _ hm⟩
    · obtain ⟨hb, hf, ρ', hρ', hm⟩ := ih₁ hp₁
      exact ⟨hb, hf, ρ', List.mem_append_right _ hρ', List.mem_append_right _ hm⟩
  | @refMutNested ρ' τ₀ ℓ₀ _ hbor hflat _ _ _ _ =>
    dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; cases hp
      exact ⟨hbor, hflat, ρ', by simp [Ty.allRegions], by simp⟩
    · cases hp

private theorem ProjOutputNested.main_no_pending_nl {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω τ v A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ (A_main ρ).2, p.isPending = Bool.false := by
  induction h with
  | base hb => exact ProjOutput.no_pending_nl hb ρ
  | pair _ _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ih₀ p h₀
    · exact ih₁ p h₁
  | refMutNested _ _ _ _ _ _ =>
    intro p hp; dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · cases hp

private theorem ProjOutputNested.pipe_pendingProjBorrows_only_nl {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω τ v A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ A_pipe ρ, p.isPendingProjBorrows = Bool.true := by
  induction h with
  | base _ => simp
  | pair _ _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with h₀ | h₁
    · exact ih₀ p h₀
    · exact ih₁ p h₁
  | refMutNested _ _ _ _ _ _ =>
    intro p hp; dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · cases hp

theorem InstSig.preserves_pendingProjWF_ws2 {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out)
    (hwf : Ω.PendingProjWF)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions)
    (hws2 : wellShapedNested2Sig regions paramTys retTy = Bool.true) :
    (Ω.pushAbsList As).PendingProjWF := by
  have hkeep_lm : ∀ {ℓ}, Ω.containsLoanMut ℓ → (Ω.pushAbsList As).containsLoanMut ℓ := by
    rintro ℓ (⟨id, z, hid, hz⟩ | ⟨B, hB, hz⟩)
    · exact .inl ⟨id, z, hid, hz⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hz⟩
  have hpush_wf : ∀ (A_mem : ∀ A ∈ As, ∀ ℓ τ R,
        (AbsProj.pendingProjLoans ℓ τ R ∈ A.projs →
          (τ.hasBorrows = Bool.true ∧ τ.flatMut = Bool.true) ∧
          ∃ B ∈ As, Val.borrowMut ℓ (.ignored τ) ∈ B.vals ∧ B.absId ∈ A.waitsOn) ∧
        (AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
          (τ.hasBorrows = Bool.true ∧ τ.flatMut = Bool.true) ∧
          ∃ B ∈ As, B.containsLoanMut ℓ = Bool.true)),
      (Ω.pushAbsList As).PendingProjWF := fun hmem => {
    loan_ty := fun A hA ℓ τ R hp => by
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hwf.loan_ty A hΩ ℓ τ R hp
      · let h := ((hmem A hAs ℓ τ R).1 hp).1
        exact ⟨h.1, Ty.flatMut_imp_nestedMutShapeOk h.2⟩
    loan_borrow := fun A hA ℓ τ R hp => by
      rcases List.mem_append.mp hA with hΩ | hAs
      · obtain ⟨B, hB, hv, hw⟩ := hwf.loan_borrow A hΩ ℓ τ R hp
        exact ⟨B, List.mem_append_left _ hB, hv, hw⟩
      · obtain ⟨B, hB, hv, hw⟩ := (hmem A hAs ℓ τ R).1 hp |>.2
        exact ⟨B, List.mem_append_right _ hB, hv, hw⟩
    borrow_ty := fun A hA ℓ τ R hp => by
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hwf.borrow_ty A hΩ ℓ τ R hp
      · let h := ((hmem A hAs ℓ τ R).2 hp).1
        exact ⟨h.1, Ty.flatMut_imp_nestedMutShapeOk h.2⟩
    borrow_loan := fun A hA ℓ τ R hp => by
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hkeep_lm (hwf.borrow_loan A hΩ ℓ τ R hp)
      · obtain ⟨B, hB, hc⟩ := (hmem A hAs ℓ τ R).2 hp |>.2
        exact .inr ⟨B, List.mem_append_right _ hB, hc⟩ }
  cases hinst with
  | @mk A_in A_out absIds _ _ _ _ _ hin hout _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    refine hpush_wf fun A hA ℓ τ R => ?_
    rcases List.mem_append.mp hA with hA | hst
    · obtain ⟨⟨_, ρ⟩, hp_mem, rfl⟩ := List.mem_map.mp hA
      have hρ := (List.of_mem_zip hp_mem).2
      constructor
      · intro hp
        rcases List.mem_append.mp hp with h₁ | h₂
        · exfalso; have hnp := ProjInputs.no_pending_nl (hin ρ hρ) _ h₁
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at hnp
        · have hnp := ProjOutput.no_pending_nl hout ρ _ h₂
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at hnp
      · intro hp
        rcases List.mem_append.mp hp with h₁ | h₂
        · exfalso; have hnp := ProjInputs.no_pending_nl (hin ρ hρ) _ h₁
          simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at hnp
        · have hnp := ProjOutput.no_pending_nl hout ρ _ h₂
          simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at hnp
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst
      exact ⟨(fun hp => by cases hp), (fun hp => by cases hp)⟩
  | @mkNested A_in A_out A_in_dir A_in_nest P_in P_out absIds pipeIds _ _ _ hndReg hlen _ _ _ _ hin hA_in_vals hout _ _ _ _ _ _ pipeChildTys mainChildTys noPureShr _ _ _ _ _ hretShape =>
    let As' := buildNestedAbsList regions (nestedInnerRegionsOf regions paramTys retTy) absIds pipeIds
      (outerRegionsOfInnerTys paramTys retTy) (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
      (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
      pipeChildTys mainChildTys noPureShr
    have hmain_mem : ∀ ρ' ∈ regions,
        ∃ M ∈ As', M.absId = (lookupRegionAbsId? (absIds.zip regions) ρ').getD 0 ∧
          (A_in ρ').1 ++ (A_out ρ').1 = M.vals := by
      intro ρ' hρ'
      by_cases hni : (nestedInnerRegionsOf regions paramTys retTy).contains ρ'
      · exact ⟨_, List.mem_flatMap.mpr ⟨ρ', hρ', by
            dsimp only; simp only [hni, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩,
          rfl, rfl⟩
      · exact ⟨_, List.mem_flatMap.mpr ⟨ρ', hρ', by
            dsimp only; simp only [hni, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self⟩,
          rfl, rfl⟩
    have hcol_outer : ∀ (τ₀ : Ty) (_ : τ₀ ∈ paramTys) {ρ₀ ρ' : RegionVar},
        ρ' ∈ τ₀.collectNestedOuterRegions ρ₀ → ρ' ∈ outerRegionsOfInnerTys paramTys retTy ρ₀ := by
      intro τ₀ hτ₀ ρ₀ ρ' hmem
      simp only [outerRegionsOfInnerTys, outerRegionsOfInner, List.mem_eraseDups, List.mem_append]
      exact .inl (List.mem_flatMap.mpr ⟨("", τ₀), List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩, hmem⟩)
    refine hpush_wf fun A hA ℓ τ R => ?_
    rcases List.mem_append.mp hA with hA | hst
    · dsimp only [buildNestedAbsList] at hA
      rw [List.mem_flatMap] at hA
      obtain ⟨ρ, hρ, hmem⟩ := hA
      split at hmem
      · rename_i hni
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
        rcases hmem with rfl | rfl
        · constructor
          · intro hp
            rcases List.mem_append.mp hp with hp_in | hp_out
            · obtain ⟨hb, hf, τ₀, hτ₀, ρ', hcol, hwit⟩ :=
                ProjInputsNested.pendingProjLoans_outer_nl (hin ρ hρ) hp_in
              have hcol' := hcol_outer τ₀ hτ₀ hcol
              have hρ_ni : ρ ∈ nestedInnerRegionsOf regions paramTys retTy :=
                List.contains_iff_mem.mp hni
              have hne : nestedInnerRegionsOf regions paramTys retTy ≠ [] :=
                fun h => by rw [h] at hρ_ni; cases hρ_ni
              have hρ'_reg : ρ' ∈ regions :=
                List.contains_iff_mem.mp (wellShapedNested2Sig_outer_closed hne hws2 hρ_ni ρ' hcol').1
              obtain ⟨B, hB, hBid, hBvals⟩ := hmain_mem ρ' hρ'_reg
              obtain ⟨id_m, _, hget_m, heq_m⟩ := lookupRegionAbsId?_mem_getD hndReg hlen hρ'_reg
              refine ⟨⟨hb, hf⟩, B, List.mem_append_left _ hB,
                hBvals ▸ List.mem_append_left _ (hA_in_vals ρ' hρ'_reg ▸ hwit (hin ρ' hρ'_reg)), ?_⟩
              dsimp only; rw [List.mem_filterMap]
              exact ⟨ρ', hcol', by rw [hBid, hget_m, heq_m]⟩
            · have hpb := ProjOutputNested.pipe_pendingProjBorrows_only_nl hout ρ _ hp_out
              simp [AbsProj.isPendingProjBorrows] at hpb
          · intro hp
            rcases List.mem_append.mp hp with hp_in | hp_out
            · have hpl := ProjInputsNested.pipe_pendingProjLoans_only_nl (hin ρ hρ) _ hp_in
              simp [AbsProj.isPendingProjLoans] at hpl
            · obtain ⟨hb, hf, ρ', hρ', hm⟩ := ProjOutputNested.pendingProjBorrows_witness_nl hout hp_out
              have hρ'_ne : ρ' ≠ staticRegion := fun heq => by
                subst heq
                have hst_val := (hout.staticRegion_spec hretShape).2.2 (.loanMut ℓ τ) hm
                simp [Val.isStaticAbsVal, hb] at hst_val
              have hρ'_reg := hret_regs ρ' ((Ty.mem_nonStaticRegions_iff ρ' retTy).mpr ⟨hρ', hρ'_ne⟩)
              obtain ⟨B, hB, _, hBvals⟩ := hmain_mem ρ' hρ'_reg
              exact ⟨⟨hb, hf⟩, B, List.mem_append_left _ hB, List.any_eq_true.mpr
                ⟨.loanMut ℓ τ, hBvals ▸ List.mem_append_right _ hm, by simp [Val.containsLoanMut]⟩⟩
        · constructor
          · intro hp
            rcases List.mem_append.mp hp with hp_in | hp_out
            · have hnp := ProjInputsNested.main_no_pending_nl (hin ρ hρ) _ hp_in
              simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at hnp
            · have hnp := ProjOutputNested.main_no_pending_nl hout ρ _ hp_out
              simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at hnp
          · intro hp
            rcases List.mem_append.mp hp with hp_in | hp_out
            · have hnp := ProjInputsNested.main_no_pending_nl (hin ρ hρ) _ hp_in
              simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at hnp
            · have hnp := ProjOutputNested.main_no_pending_nl hout ρ _ hp_out
              simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at hnp
      · simp only [List.mem_singleton] at hmem; subst hmem
        constructor
        · intro hp
          rcases List.mem_append.mp hp with hp_in | hp_out
          · have hnp := ProjInputsNested.main_no_pending_nl (hin ρ hρ) _ hp_in
            simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at hnp
          · have hnp := ProjOutputNested.main_no_pending_nl hout ρ _ hp_out
            simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at hnp
        · intro hp
          rcases List.mem_append.mp hp with hp_in | hp_out
          · have hnp := ProjInputsNested.main_no_pending_nl (hin ρ hρ) _ hp_in
            simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at hnp
          · have hnp := ProjOutputNested.main_no_pending_nl hout ρ _ hp_out
            simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at hnp
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst
      exact ⟨(fun hp => by cases hp), (fun hp => by cases hp)⟩

private theorem val_containsLoanMut_update_of_w_nl {ℓ : Loan} :
    ∀ {vh : ValHole} {v w v' : Val},
      v.update vh w = some v' → w.containsLoanMut ℓ = Bool.true → v'.containsLoanMut ℓ = Bool.true
  | .here, _, _, _, hu, hw => by
    simp only [Val.update, Option.some.injEq] at hu; subst hu; exact hw
  | .step vh δ, v, w, v', hu, hw => by
    cases δ <;> dsimp only [Val.update] at hu <;>
    (cases hvl : v.lookup vh with
     | none => rw [hvl] at hu; cases hu
     | some p =>
       rw [hvl] at hu
       cases p <;> simp only at hu <;> try contradiction
       all_goals exact val_containsLoanMut_update_of_w_nl hu (by simp [Val.containsLoanMut, hw]))

private theorem val_containsLoanMut_update_or_nl {ℓ : Loan} :
    ∀ {vh : ValHole} {v u w v' : Val},
      v.lookup vh = some u → v.update vh w = some v' →
      v.containsLoanMut ℓ = Bool.true →
      v'.containsLoanMut ℓ = Bool.true ∨ u.containsLoanMut ℓ = Bool.true
  | .here, _, _, _, _, hl, hu, hc => by
    simp only [Val.lookup, Option.some.injEq] at hl
    simp only [Val.update, Option.some.injEq] at hu
    subst hl hu; exact .inr hc
  | .step vh δ, v, u, w, v', hl, hu, hc => by
    cases δ with
    | fst =>
      dsimp only [Val.lookup] at hl; dsimp only [Val.update] at hu
      cases hvl : v.lookup vh with
      | none => rw [hvl] at hl; cases hl
      | some p =>
        rw [hvl] at hl hu
        cases p with
        | pair v₀ v₁ =>
          injection hl with hl; subst hl
          rcases val_containsLoanMut_update_or_nl hvl hu hc with hp' | huc
          · exact .inl hp'
          · simp only [Val.containsLoanMut, Bool.or_eq_true] at huc
            rcases huc with h0 | h1
            · exact .inr h0
            · exact .inl (val_containsLoanMut_update_of_w_nl hu (by simp [Val.containsLoanMut, h1]))
        | _ => cases hl
    | snd =>
      dsimp only [Val.lookup] at hl; dsimp only [Val.update] at hu
      cases hvl : v.lookup vh with
      | none => rw [hvl] at hl; cases hl
      | some p =>
        rw [hvl] at hl hu
        cases p with
        | pair v₀ v₁ =>
          injection hl with hl; subst hl
          rcases val_containsLoanMut_update_or_nl hvl hu hc with hp' | huc
          · exact .inl hp'
          · simp only [Val.containsLoanMut, Bool.or_eq_true] at huc
            rcases huc with h0 | h1
            · exact .inl (val_containsLoanMut_update_of_w_nl hu (by simp [Val.containsLoanMut, h0]))
            · exact .inr h1
        | _ => cases hl
    | left =>
      dsimp only [Val.lookup] at hl; dsimp only [Val.update] at hu
      cases hvl : v.lookup vh with
      | none => rw [hvl] at hl; cases hl
      | some p =>
        rw [hvl] at hl hu
        cases p with
        | left a _ =>
          injection hl with hl; subst hl
          simpa [Val.containsLoanMut] using val_containsLoanMut_update_or_nl hvl hu hc
        | _ => cases hl
    | right =>
      dsimp only [Val.lookup] at hl; dsimp only [Val.update] at hu
      cases hvl : v.lookup vh with
      | none => rw [hvl] at hl; cases hl
      | some p =>
        rw [hvl] at hl hu
        cases p with
        | right a _ =>
          injection hl with hl; subst hl
          simpa [Val.containsLoanMut] using val_containsLoanMut_update_or_nl hvl hu hc
        | _ => cases hl
    | borrowMut =>
      dsimp only [Val.lookup] at hl; dsimp only [Val.update] at hu
      cases hvl : v.lookup vh with
      | none => rw [hvl] at hl; cases hl
      | some p =>
        rw [hvl] at hl hu
        cases p with
        | borrowMut _ _ =>
          injection hl with hl; subst hl
          simpa [Val.containsLoanMut] using val_containsLoanMut_update_or_nl hvl hu hc
        | _ => cases hl
    | loanShr =>
      dsimp only [Val.lookup] at hl; dsimp only [Val.update] at hu
      cases hvl : v.lookup vh with
      | none => rw [hvl] at hl; cases hl
      | some p =>
        rw [hvl] at hl hu
        cases p with
        | loanShr _ _ =>
          injection hl with hl; subst hl
          simpa [Val.containsLoanMut] using val_containsLoanMut_update_or_nl hvl hu hc
        | _ => cases hl

private theorem canMove_containsLoanMut_false_nl {v : Val} (h : v.canMove = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => rfl
  | loanMut _ _ | loanShr _ _ => simp [Val.canMove, Val.canTakeMutBor] at h
  | left a _ ih | right a _ ih => exact ih h
  | borrowMut _ a ih => exact ih h
  | pair a b iha ihb =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at h
    simp [Val.containsLoanMut, iha h.1, ihb h.2]

private theorem State.PendingProjWF.of_evalOp_nl {m : SymMode} {Ω Ω' : State}
    {op : Operand} {v : Val} (hpend : Ω.PendingProjWF) (heval : EvalOp m Ω op v Ω') :
    Ω'.PendingProjWF := by
  induction heval with
  | const _ | copy _ _ => exact hpend
  | sumLeft _ ih | sumRight _ ih => exact ih hpend
  | pair _ _ _ ih₀ ih₁ => exact ih₁ (ih₀ hpend)
  | move hr hl hm hu _ =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    obtain ⟨id₀, v_r, v_r', _, hid, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hl hu
    refine ⟨fun A hA => hpend.loan_ty A (by simpa [State.set_abs] using hA),
      fun A hA ℓ τ R hp => by
        obtain ⟨B, hB, hvB, hbw⟩ := hpend.loan_borrow A (by simpa [State.set_abs] using hA) ℓ τ R hp
        exact ⟨B, by simpa [State.set_abs] using hB, hvB, hbw⟩,
      fun A hA => hpend.borrow_ty A (by simpa [State.set_abs] using hA),
      fun A hA ℓ₀ τ₀ R hp => ?_⟩
    rcases hpend.borrow_loan A (by simpa [State.set_abs] using hA) ℓ₀ τ₀ R hp with ⟨id', w', hg', hwc⟩ | ⟨B, hB, hBc⟩
    · by_cases heq : id' = id₀
      · subst heq; rw [hid] at hg'; cases hg'
        rcases val_containsLoanMut_update_or_nl hvl hvu hwc with hvr' | huc
        · exact .inl ⟨id', v_r', State.set_self .., hvr'⟩
        · exfalso; rw [canMove_containsLoanMut_false_nl hm ℓ₀] at huc; cases huc
      · exact .inl ⟨id', w', by simpa [State.set_ne _ _ heq] using hg', hwc⟩
    · exact .inr ⟨B, by simpa [State.set_abs] using hB, hBc⟩

theorem EvalArgs.preserves_pendingProjWF_nl {m : SymMode} :
    ∀ {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val},
      EvalArgs m Ω₀ ops vs Ω₁ → Ω₀.PendingProjWF → Ω₁.PendingProjWF
  | _, _, _, _, .nil _, h => h
  | _, _, _, _, .cons h₀ hrest, h =>
    EvalArgs.preserves_pendingProjWF_nl hrest (State.PendingProjWF.of_evalOp_nl h h₀)

theorem pendingProjWF_of_call_assign_nl {Ω_abs Ω' : State} {h : Hole} {v_out v_p : Val} {u : Unnamed}
    (hpend : Ω_abs.PendingProjWF) (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none) :
    (Ω'.set (.unnamed u) v_p).PendingProjWF := by
  have habs_eq : (Ω'.set (.unnamed u) v_p).abs = Ω_abs.abs := by
    rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd]
  obtain ⟨id₀, v_r, v_r', _, hid, hv_lk, hv_upd, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hnotAbs hlook hupd
  have hne_ur : id₀ ≠ .unnamed u := fun heq => by
    subst heq; have h' := hfresh; rw [State.set_self] at h'; cases h'
  refine ⟨fun A hA => hpend.loan_ty A (habs_eq ▸ hA),
    fun A hA ℓ τ R hp => by
      obtain ⟨B, hB, hvB, hbw⟩ := hpend.loan_borrow A (habs_eq ▸ hA) ℓ τ R hp
      exact ⟨B, habs_eq ▸ hB, hvB, hbw⟩,
    fun A hA => hpend.borrow_ty A (habs_eq ▸ hA),
    fun A hA ℓ₀ τ₀ R hp => ?_⟩
  rcases hpend.borrow_loan A (habs_eq ▸ hA) ℓ₀ τ₀ R hp with ⟨id', w', hg', hwc⟩ | ⟨B, hB, hBc⟩
  · by_cases heq : id' = id₀
    · subst heq; rw [hid] at hg'; cases hg'
      rcases val_containsLoanMut_update_or_nl hv_lk hv_upd hwc with hvr' | hvp
      · exact .inl ⟨id', v_r', by rw [State.set_ne _ _ hne_ur, State.set_self], hvr'⟩
      · exact .inl ⟨.unnamed u, v_p, State.set_self .., hvp⟩
    · have hne_u : id' ≠ .unnamed u := fun hiu => by
        subst hiu; have h' := hfresh
        rw [State.set_ne _ _ heq, hg'] at h'; cases h'
      exact .inl ⟨id', w', by rw [State.set_ne _ _ hne_u, State.set_ne _ _ heq]; exact hg', hwc⟩
  · exact .inr ⟨B, habs_eq ▸ hB, hBc⟩

end CallNestedWaitsPendingWF

/-! ## Section 2: `PartialStateWF`, `UniqueLoanShr`, `LoanShrClean`, and `NestedReorgBaseWF` Base Preservation -/

section CallNestedBaseWF

private theorem treeSum_fBorMut_eq_countBorrowMut_nl (ℓ : Loan) (u : Val) :
    u.treeSum (fBorMut ℓ) = u.countBorrowMut ℓ := by
  induction u <;> simp_all [Val.treeSum, fBorMut, Val.countBorrowMut]

private theorem treeSum_fLoanShr_eq_countLoanShr_nl (ℓ : Loan) (u : Val) :
    u.treeSum (fLoanShr ℓ) = u.countLoanShr ℓ := by
  induction u <;> simp_all [Val.treeSum, fLoanShr, Val.countLoanShr]

private theorem listSumCnt_mem_eq_zero_nl {cnt : Val → Nat} :
    ∀ {vs : List Val}, listSumCnt cnt vs = 0 → ∀ v ∈ vs, cnt v = 0
  | [], _, _, h => by cases h
  | x :: xs, hz, v, hv => by
    simp only [listSumCnt, List.map_cons, List.sum_cons] at hz
    rcases List.mem_cons.mp hv with rfl | htl
    · omega
    · exact listSumCnt_mem_eq_zero_nl (by dsimp only [listSumCnt]; omega) v htl

private theorem absSumCnt_mem_eq_zero_nl {cnt : Val → Nat} :
    ∀ {As : List RegionAbs}, absSumCnt cnt As = 0 → ∀ A ∈ As, ∀ v ∈ A.vals, cnt v = 0
  | [], _, _, h, _, _ => by cases h
  | B :: Bs, hz, A, hA, v, hv => by
    simp only [absSumCnt, List.map_cons, List.sum_cons] at hz
    rcases List.mem_cons.mp hA with rfl | htl
    · exact listSumCnt_mem_eq_zero_nl (by omega) v hv
    · exact absSumCnt_mem_eq_zero_nl (by dsimp only [absSumCnt]; omega) A htl v hv

private theorem PartialStateWF.set_of_zero_loans_nl {Ω : State} (hΩ : PartialStateWF Ω)
    (id : Ident) {v : Val}
    (hz_shr : ∀ ℓ, v.treeSum (fLoanShr ℓ) = 0)
    (hz_mut : ∀ ℓ, v.treeSum (fLoanMut ℓ) = 0)
    (hz_bm : ∀ ℓ, v.treeSum (fBorMut ℓ) = 0)
    (h_sym : (Ω.set id v).UniqueSym)
    (hz_lm : ∀ ℓ, v.countLoanMut ℓ = 0)
    (hz_lbm : ∀ ℓ, v.countBorrowMut ℓ = 0)
    (hv_env : v.isEnvVal = Bool.true := by rfl)
    (h_bsr_ty : ∀ ℓ τ_ref, IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω →
      IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω → v.badBorrowShrResTy ℓ τ_ref = 0 :=
      by intro _ _ _ _; rfl) :
    PartialStateWF (Ω.set id v) := by
  have hvl_zero : ∀ ℓ τ_ref, v.badLoanShrTy ℓ τ_ref = 0 := fun ℓ τ_ref => by
    have hle := Val.badLoanShrTy_le_countLoanShr ℓ τ_ref v
    rw [← treeSum_fLoanShr_eq_countLoanShr_nl ℓ v, hz_shr ℓ] at hle; omega
  refine ⟨hΩ.allUniqueAbs, ?_, h_sym, ?_, ?_,
    hΩ.noStackedLoanShr.set id (Val.noStackedLoanShr_of_treeSum_fLoanShr_zero hz_shr).2,
    hΩ.envIsEnvVal.set id hv_env, fun ℓ => by
      obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
      exact ⟨τ_ref, hzl.of_set_zero_general id (hvl_zero ℓ τ_ref),
        hzb.of_set_zero_general id (h_bsr_ty ℓ τ_ref hzl hzb)⟩⟩
  · intro ℓ' hshr
    have hshr_l : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases hshr with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = id
        · subst heq; rw [State.set_self] at hid'; cases hid'; rw [hz_shr ℓ'] at hpos; omega
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hpos⟩
      · exact Or.inr hA
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = id
        · subst heq; rw [State.set_self] at hid'; cases hid'; rw [hz_mut ℓ'] at hpos; omega
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hpos⟩
      · exact Or.inr hA
    · rw [State.containsBorrowMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = id
        · subst heq; rw [State.set_self] at hid'; cases hid'; rw [hz_bm ℓ'] at hpos; omega
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hpos⟩
      · exact Or.inr hA
  · intro ℓ'; rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_set_zero_general id (hz_lm ℓ')
  · intro ℓ'; rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_set_zero_general id (hz_lbm ℓ')

private theorem CopyVal.preserves_partialWF_nl {m : SymMode} {Ω : State} {v v' : Val}
    (hΩ : PartialStateWF Ω) (hcopy : CopyVal m Ω v v') {id : Ident} (hfresh : Ω id = none)
    (hbad_bsr : ∀ ℓ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω →
      v.badBorrowShrResTy ℓ τ_ref = 0) :
    PartialStateWF (Ω.set id v') :=
  PartialStateWF.set_of_zero_loans_nl hΩ id hcopy.treeSum_fLoanShr_eq_zero hcopy.treeSum_fLoanMut_eq_zero
    hcopy.treeSum_fBorMut_eq_zero
    (fun σ => (atMostOneSym_iff).mpr <| by
      by_cases hpos : 1 ≤ v'.countSym σ
      · exact AtMostOneOf.of_zero_set (isZeroOf_countSym_of_freshSym (hcopy.freshSym_of_countSym_pos σ hpos))
          id (hcopy.countSym_le_one σ)
      · exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_set_zero hfresh (by omega))
    hcopy.countLoanMut_eq_zero hcopy.countBorrowMut_eq_zero
    (Val.isEnvVal_of_canTakeMutBor hcopy.canTakeMutBor_true)
    (fun ℓ τ_ref _ hzb => by
      have h1 := hcopy.badBorrowShrResTy_le ℓ τ_ref
      have h2 := hbad_bsr ℓ τ_ref hzb
      omega)

private theorem PartialStateWF.of_set_eq_val_nl {Ω : State} {id : Ident} {v w : Val}
    (hΩ : PartialStateWF (Ω.set id v))
    (hs1 : ∀ ℓ, w.treeSum (fLoanShr ℓ) = v.treeSum (fLoanShr ℓ))
    (hs2 : ∀ ℓ, w.treeSum (fLoanMut ℓ) = v.treeSum (fLoanMut ℓ))
    (hs3 : ∀ ℓ, w.treeSum (fBorMut ℓ) = v.treeSum (fBorMut ℓ))
    (hs4 : ∀ σ, w.countSym σ = v.countSym σ)
    (hs5 : ∀ ℓ, w.countLoanMut ℓ = v.countLoanMut ℓ)
    (hs6 : ∀ ℓ, w.countBorrowMut ℓ = v.countBorrowMut ℓ)
    (hs7 : w.noStackedLoanShr = v.noStackedLoanShr) (hs8 : w.isEnvVal = v.isEnvVal)
    (hs9 : ∀ ℓ τ_ref, w.badLoanShrTy ℓ τ_ref = v.badLoanShrTy ℓ τ_ref)
    (hs10 : ∀ ℓ τ_ref, w.badBorrowShrResTy ℓ τ_ref = v.badBorrowShrResTy ℓ τ_ref) :
    PartialStateWF (Ω.set id w) := by
  have htree : ∀ {f : Val → Nat}, w.treeSum f = v.treeSum f →
      (State.AnyValTree f (Ω.set id w) ↔ State.AnyValTree f (Ω.set id v)) := fun {f} hfeq => by
    constructor <;> rintro (⟨id', u, hg, hp⟩ | hA)
    · by_cases heq : id' = id
      · subst heq; rw [State.set_self] at hg; cases hg
        exact .inl ⟨id', v, State.set_self .., hfeq ▸ hp⟩
      · rw [State.set_ne _ _ heq] at hg
        exact .inl ⟨id', u, by rwa [State.set_ne _ _ heq], hp⟩
    · exact .inr hA
    · by_cases heq : id' = id
      · subst heq; rw [State.set_self] at hg; cases hg
        exact .inl ⟨id', w, State.set_self .., hfeq.symm ▸ hp⟩
      · rw [State.set_ne _ _ heq] at hg
        exact .inl ⟨id', u, by rwa [State.set_ne _ _ heq], hp⟩
    · exact .inr hA
  refine ⟨hΩ.allUniqueAbs, ?_,
    fun σ => (atMostOneSym_iff).mpr (AtMostOneOf.of_set_eq (hs4 σ) ((atMostOneSym_iff).mp (hΩ.uniqueSym σ))),
    fun ℓ => (atMostOneLoanMut_iff).mpr (AtMostOneOf.of_set_eq (hs5 ℓ) ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ))),
    fun ℓ => (atMostOneBorrowMut_iff).mpr (AtMostOneOf.of_set_eq (hs6 ℓ) ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ))),
    ⟨fun id' w' hg' => by
      by_cases he : id' = id
      · subst he; rw [State.set_self] at hg'; cases hg'; rw [hs7]
        exact hΩ.noStackedLoanShr.1 id' v (State.set_self ..)
      · rw [State.set_ne _ _ he] at hg'; exact hΩ.noStackedLoanShr.1 id' w' (by rwa [State.set_ne _ _ he]),
      hΩ.noStackedLoanShr.2⟩,
    fun id' w' hg' => by
      by_cases he : id' = id
      · subst he; rw [State.set_self] at hg'; cases hg'; rw [hs8]
        exact hΩ.envIsEnvVal id' v (State.set_self ..)
      · rw [State.set_ne _ _ he] at hg'; exact hΩ.envIsEnvVal id' w' (by rwa [State.set_ne _ _ he]),
    fun ℓ => by
      obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
      exact ⟨τ_ref,
        ⟨fun id' w' hg' => by
          by_cases he : id' = id
          · subst he; rw [State.set_self] at hg'; cases hg'; rw [hs9]
            exact hzl.1 id' v (State.set_self ..)
          · rw [State.set_ne _ _ he] at hg'; exact hzl.1 id' w' (by rwa [State.set_ne _ _ he]), hzl.2⟩,
        ⟨fun id' w' hg' => by
          by_cases he : id' = id
          · subst he; rw [State.set_self] at hg'; cases hg'; rw [hs10]
            exact hzb.1 id' v (State.set_self ..)
          · rw [State.set_ne _ _ he] at hg'; exact hzb.1 id' w' (by rwa [State.set_ne _ _ he]), hzb.2⟩⟩⟩
  · intro ℓ hshr
    rw [State.containsLoanShr_iff_anyValTree, htree (hs1 ℓ), ← State.containsLoanShr_iff_anyValTree] at hshr
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr
    exact ⟨fun hm => by rw [State.containsLoanMut_iff_anyValTree, htree (hs2 ℓ),
        ← State.containsLoanMut_iff_anyValTree] at hm; exact hlm hm,
      fun hb => by rw [State.containsBorrowMut_iff_anyValTree, htree (hs3 ℓ),
        ← State.containsBorrowMut_iff_anyValTree] at hb; exact hbm hb⟩

private theorem PartialStateWF.evalOp_move_aux_nl {m : SymMode} {Ω Ω' : State}
    {p : Place} {h : Hole} {v : Val}
    (hΩ : PartialStateWF Ω) (hres : ResolvePlace Ω .mov p h) (hlook : Ω.lookup h = some v)
    (hvalid : v.canMove = Bool.true) (hupd : Ω.update h (.bot p.ty) = some Ω')
    (hsize : v.sizeof = p.ty.sizeof) :
    PartialStateWF Ω' ∧ ∀ id : Ident, Ω' id = none → PartialStateWF (Ω'.set id v) := by
  have huniq : h.UniqueAbsIn Ω := hΩ.allUniqueAbs.uniqueAbsIn h
  have hz_shr := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hvalid
  have hz_mut := Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hvalid
  have hz_cnt_mut := Val.countLoanMut_eq_zero_of_canTakeMutBor hvalid
  have hbad := fun {ℓ τ_ref} hzl hzb =>
    EvalOp.preserves_badShr_zero (EvalOp.move (m := m) hres hlook hvalid hupd hsize)
      hΩ.allUniqueAbs (ℓ := ℓ) (τ_ref := τ_ref) hzl hzb
  have hall' : Ω'.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hΩ.allUniqueAbs
  have hΩ' : PartialStateWF Ω' := by
    refine ⟨hall', ?_, ?_, ?_, ?_,
      hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl),
      hΩ.envIsEnvVal.of_update hupd (fun _ => rfl),
      fun ℓ => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
        let ⟨hzl', hzb', _, _⟩ := hbad hzl hzb; ⟨τ_ref, hzl', hzb'⟩⟩
    · intro ℓ hshr
      have hshr_Ω : Ω.containsLoanShr ℓ := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases State.AnyValTree.of_update hupd hshr with h' | hbot
        · exact h'
        · simp [Val.treeSum, fLoanShr] at hbot
      obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr_Ω
      refine ⟨fun h_lm => hlm ?_, fun h_bm => hbm ?_⟩
      · rw [State.containsLoanMut_iff_anyValTree] at h_lm ⊢
        rcases State.AnyValTree.of_update hupd h_lm with h' | hbot
        · exact h'
        · simp [Val.treeSum, fLoanMut] at hbot
      · rw [State.containsBorrowMut_iff_anyValTree] at h_bm ⊢
        rcases State.AnyValTree.of_update hupd h_bm with h' | hbot
        · exact h'
        · simp [Val.treeSum, fBorMut] at hbot
    · intro σ; rw [atMostOneSym_iff]
      exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_update_le (valStepAdditive_countSym σ)
        hlook hupd huniq (Nat.zero_le _)
    · intro ℓ; rw [atMostOneLoanMut_iff]
      exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ)).of_update_le (valStepAdditive_countLoanMut ℓ)
        hlook hupd huniq (Nat.zero_le _)
    · intro ℓ; rw [atMostOneBorrowMut_iff]
      exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ)).of_update_le (valStepAdditive_countBorrowMut ℓ)
        hlook hupd huniq (Nat.zero_le _)
  refine ⟨hΩ', fun id hnone => ?_⟩
  refine ⟨hall', ?_, ?_, ?_, ?_,
    hΩ'.noStackedLoanShr.set id (hΩ.noStackedLoanShr.of_lookup hlook),
    hΩ'.envIsEnvVal.set id (Val.isEnvVal_of_canTakeMutBor hvalid),
    fun ℓ => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
      let ⟨hzl', hzb', hvl, hvb⟩ := hbad hzl hzb
      ⟨τ_ref, hzl'.of_set_zero_general id hvl, hzb'.of_set_zero_general id hvb⟩⟩
  · intro ℓ hshr
    rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hnone (hz_shr ℓ),
      ← State.containsLoanShr_iff_anyValTree] at hshr
    have hshr_Ω : Ω.containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases State.AnyValTree.of_update hupd hshr with h' | hbot
      · exact h'
      · simp [Val.treeSum, fLoanShr] at hbot
    obtain ⟨_, hbm_orig⟩ := hΩ.noMixedLoans ℓ hshr_Ω
    obtain ⟨hlm', hbm'⟩ := hΩ'.noMixedLoans ℓ hshr
    refine ⟨?_, fun hbm => ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hnone (hz_mut ℓ),
        ← State.containsLoanMut_iff_anyValTree]
      exact hlm'
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm
      rcases hbm with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = id
        · subst heq; rw [State.set_self] at hid'; cases hid'
          exact hbm_orig ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (State.AnyValTree.of_lookup hlook hc))
        · rw [State.set_ne _ _ heq] at hid'
          exact hbm' ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (Or.inl ⟨id', w, hid', hc⟩))
      · exact hbm' ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (Or.inr hA))
  · intro σ; rw [atMostOneSym_iff]
    exact AtMostOneOf.of_move_to_set (valStepAdditive_countSym σ) ((atMostOneSym_iff).mp (hΩ.uniqueSym σ))
      hlook hupd huniq rfl hnone (Nat.le_refl _)
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ'.uniqueLoanMut ℓ)).of_set_zero hnone (hz_cnt_mut ℓ)
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    exact AtMostOneOf.of_move_to_set (valStepAdditive_countBorrowMut ℓ)
      ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ)) hlook hupd huniq rfl hnone (Nat.le_refl _)

private theorem evalOp_env_dom_nl {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val}
    (h : EvalOp m Ω₀ op v Ω₁) (id : Ident) :
    (∃ w₀, Ω₀ id = some w₀) → ∃ w₁, Ω₁ id = some w₁ := by
  induction h with
  | copy | const => exact fun x => x
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact fun x => ih₁ (ih₀ x)
  | move hr hl _ hu _ =>
    intro ⟨w₀, hw₀⟩
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    obtain ⟨id₀, _, v_r', _, _, _, _, rfl⟩ := id_lookup_update_of_insideAbs_false hna hl hu
    by_cases heq : id = id₀
    · subst heq; exact ⟨v_r', State.set_self ..⟩
    · exact ⟨w₀, by rw [State.set_ne _ _ heq]; exact hw₀⟩

private theorem PartialStateWF.evalOp_pair_aux_nl {m : SymMode} {Ω₀ Ω₁ Ω₂ : State}
    {op₀ op₁ : Operand} {v₀ v₁ : Val}
    (hΩ : PartialStateWF Ω₀) (h₀ : EvalOp m Ω₀ op₀ v₀ Ω₁) (h₁ : EvalOp m Ω₁ op₁ v₁ Ω₂)
    (hdisj : ∀ σ : SymId, v₀.containsSym σ = Bool.true →
      (∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false) → v₁.containsSym σ = Bool.false)
    (ih₀ : PartialStateWF Ω₀ → PartialStateWF Ω₁ ∧ ∀ id, Ω₁ id = none → PartialStateWF (Ω₁.set id v₀))
    (ih₁ : PartialStateWF Ω₁ → PartialStateWF Ω₂ ∧ ∀ id, Ω₂ id = none → PartialStateWF (Ω₂.set id v₁)) :
    PartialStateWF Ω₂ ∧ ∀ id, Ω₂ id = none → PartialStateWF (Ω₂.set id (.pair v₀ v₁)) := by
  obtain ⟨hΩ₁, hset₀⟩ := ih₀ hΩ
  obtain ⟨hΩ₂, hset₁⟩ := ih₁ hΩ₁
  refine ⟨hΩ₂, fun id hnone => ?_⟩
  have hnone₁ : Ω₁ id = none := by
    cases h : Ω₁ id with
    | none => rfl
    | some w =>
      exfalso
      obtain ⟨_, hv₂⟩ := evalOp_env_dom_nl h₁ id ⟨w, h⟩
      rw [hnone] at hv₂; cases hv₂
  have hz_shr₀ := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor h₀.canTakeMutBor_true
  have hz_mut₀ := Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor h₀.canTakeMutBor_true
  have hz_cnt_mut₀ := Val.countLoanMut_eq_zero_of_canTakeMutBor h₀.canTakeMutBor_true
  have hz_shr₁ := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor h₁.canTakeMutBor_true
  have hz_mut₁ := Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor h₁.canTakeMutBor_true
  have hz_cnt_mut₁ := Val.countLoanMut_eq_zero_of_canTakeMutBor h₁.canTakeMutBor_true
  have hbad := fun {ℓ τ_ref} hzl hzb => h₁.preserves_badShr_zero hΩ₁.allUniqueAbs (ℓ := ℓ) (τ_ref := τ_ref) hzl hzb
  have hbad₀ := fun {ℓ τ_ref} hzl hzb => h₀.preserves_badShr_zero hΩ.allUniqueAbs (ℓ := ℓ) (τ_ref := τ_ref) hzl hzb
  have hall₁ : Ω₁.AllUniqueAbs := hΩ₁.allUniqueAbs
  have hset₂_v₁ := hset₁ id hnone
  have h_env₂ : (Ω₂.set id (.pair v₀ v₁)).EnvIsEnvVal := hΩ₂.envIsEnvVal.set id (by
    simp [Val.isEnvVal, Val.isEnvVal_of_canTakeMutBor h₀.canTakeMutBor_true,
      Val.isEnvVal_of_canTakeMutBor h₁.canTakeMutBor_true])
  have h_nstk₂ := hΩ₂.noStackedLoanShr.set id (show (Val.pair v₀ v₁).noStackedLoanShr = Bool.true from by
    simp [Val.noStackedLoanShr, (Val.noStackedLoanShr_of_treeSum_fLoanShr_zero hz_shr₀).2,
      (Val.noStackedLoanShr_of_treeSum_fLoanShr_zero hz_shr₁).2])
  have h_shrt₂ : (Ω₂.set id (.pair v₀ v₁)).SharedLoansTyped := fun ℓ => by
    obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
    obtain ⟨hzl₁, hzb₁, hvl₀, hvb₀⟩ := hbad₀ hzl hzb
    obtain ⟨hzl₂, hzb₂, hvl₁, hvb₁⟩ := hbad hzl₁ hzb₁
    exact ⟨τ_ref, hzl₂.of_set_zero_general id (by simp [Val.badLoanShrTy, hvl₀, hvl₁]),
      hzb₂.of_set_zero_general id (by simp [Val.badBorrowShrResTy, hvb₀, hvb₁])⟩
  refine ⟨hΩ₂.allUniqueAbs, ?_, ?_, ?_, ?_, h_nstk₂, h_env₂, h_shrt₂⟩
  · intro ℓ hshr
    rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hnone
      (by simp [Val.treeSum, hz_shr₀ ℓ, hz_shr₁ ℓ]), ← State.containsLoanShr_iff_anyValTree] at hshr
    obtain ⟨hlm, hbm⟩ := hΩ₂.noMixedLoans ℓ hshr
    have hshr₁ : Ω₁.containsLoanShr ℓ := h₁.containsLoanShr_imp hshr
    have h_v₀_bm : v₀.treeSum (fBorMut ℓ) = 0 := by
      cases hz : v₀.treeSum (fBorMut ℓ) with
      | zero => rfl
      | succ _ =>
        exfalso
        exact ((hset₀ id hnone₁).noMixedLoans ℓ (by
          rw [State.containsLoanShr_iff_anyValTree]
          rcases (State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr₁ with ⟨i, z, hg, hp⟩ | hA
          · have hne : i ≠ id := fun e => by subst e; rw [hnone₁] at hg; cases hg
            exact .inl ⟨i, z, by rwa [State.set_ne _ _ hne], hp⟩
          · exact .inr hA)).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (.inl ⟨id, v₀, State.set_self .., by omega⟩))
    have h_v₁_bm : v₁.treeSum (fBorMut ℓ) = 0 := by
      cases hz : v₁.treeSum (fBorMut ℓ) with
      | zero => rfl
      | succ _ =>
        exfalso
        exact (hset₂_v₁.noMixedLoans ℓ (by
          rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hnone (hz_shr₁ ℓ),
            ← State.containsLoanShr_iff_anyValTree]; exact hshr)).2
          ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (.inl ⟨id, v₁, State.set_self .., by omega⟩))
    refine ⟨?_, ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hnone
        (by simp [Val.treeSum, hz_mut₀ ℓ, hz_mut₁ ℓ]), ← State.containsLoanMut_iff_anyValTree]; exact hlm
    · rw [State.containsBorrowMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hnone
        (by rw [show (Val.pair v₀ v₁).treeSum (fBorMut ℓ) = v₀.treeSum (fBorMut ℓ) + v₁.treeSum (fBorMut ℓ) from rfl,
          h_v₀_bm, h_v₁_bm]), ← State.containsBorrowMut_iff_anyValTree]
      exact hbm
  · intro σ; rw [atMostOneSym_iff]
    by_cases hv₀ : 1 ≤ v₀.countSym σ
    · have hamo₀ := (atMostOneSym_iff).mp ((hset₀ id hnone₁).uniqueSym σ)
      have hz₁ := AtMostOneOf.isZeroOf_of_set hnone₁ hamo₀ hv₀
      have hz₂ := h₁.isZeroOf_countSym hall₁ hz₁
      have hnd : v₁.countSym σ = 0 := by
        cases hcv : v₁.countSym σ with
        | zero => rfl
        | succ _ =>
          exfalso
          have hdis := hdisj σ (Val.containsSym_iff_countSym_pos.mpr hv₀)
            (fun i w hg => Bool.eq_false_iff.mpr fun hcs => by
              have hp := Val.containsSym_iff_countSym_pos.mp hcs
              have hz := hz₁.1 i w hg; omega)
          rw [Val.containsSym_iff_countSym_pos.mpr (by omega)] at hdis; cases hdis
      exact AtMostOneOf.of_zero_set hz₂ id (by
        simp [Val.countSym, hnd]
        exact hamo₀.1 id v₀ (State.set_self ..))
    · have hamo₂ := (atMostOneSym_iff).mp (hset₂_v₁.uniqueSym σ)
      exact AtMostOneOf.of_set_eq (by simp [Val.countSym]; omega) hamo₂
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ₂.uniqueLoanMut ℓ)).of_set_zero hnone
      (by simp [Val.countLoanMut, hz_cnt_mut₀ ℓ, hz_cnt_mut₁ ℓ])
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    by_cases hv₀ : 1 ≤ v₀.countBorrowMut ℓ
    · have hamo₀ := (atMostOneBorrowMut_iff).mp ((hset₀ id hnone₁).uniqueBorrowMut ℓ)
      have hz₁ := AtMostOneOf.isZeroOf_of_set hnone₁ hamo₀ hv₀
      obtain ⟨hv₁, hz₂⟩ := h₁.isZeroOf_countBorrowMut hall₁ hz₁
      exact AtMostOneOf.of_zero_set hz₂ id (by
        simp [Val.countBorrowMut, hv₁]; exact hamo₀.1 id v₀ (State.set_self ..))
    · have hamo₂ := (atMostOneBorrowMut_iff).mp (hset₂_v₁.uniqueBorrowMut ℓ)
      exact AtMostOneOf.of_set_eq (by simp [Val.countBorrowMut]; omega) hamo₂

private theorem EvalOp.preserves_partialWF_nl {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : PartialStateWF Ω) (heval : EvalOp m Ω op v Ω') :
    PartialStateWF Ω' ∧ ∀ id : Ident, Ω' id = none → PartialStateWF (Ω'.set id v) := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    exact @PartialStateWF.evalOp_move_aux_nl m _ _ _ _ _ hΩ hres hlook hvalid hupd hsize
  | copy hread hcopy =>
    cases hread with
    | mk hres hlook hsize =>
      exact ⟨hΩ, fun id hnone => CopyVal.preserves_partialWF_nl hΩ hcopy hnone fun ℓ τ_ref hzb =>
        Classical.byContradiction fun hne =>
          IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook
            (hΩ.allUniqueAbs.uniqueAbsIn _) (Nat.pos_of_ne_zero hne) hzb⟩
  | const l =>
    exact ⟨hΩ, fun id _ => PartialStateWF.set_of_zero_loans_nl hΩ id (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun σ => (atMostOneSym_iff).mpr (((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_set_zero_general id rfl))
      (fun _ => rfl) (fun _ => rfl)⟩
  | sumLeft _ ih =>
    obtain ⟨h1, h2⟩ := ih hΩ
    exact ⟨h1, fun id hn => PartialStateWF.of_set_eq_val_nl (h2 id hn) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)⟩
  | sumRight _ ih =>
    obtain ⟨h1, h2⟩ := ih hΩ
    exact ⟨h1, fun id hn => PartialStateWF.of_set_eq_val_nl (h2 id hn) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)⟩
  | pair h₀ h₁ hdisj ih₀ ih₁ => exact PartialStateWF.evalOp_pair_aux_nl hΩ h₀ h₁ hdisj ih₀ ih₁

theorem EvalArgs.preserves_partialWF_nl {m : SymMode} {Ω₀ Ω_n : State} {args : List Operand}
    {argVals : List Val} (hΩ : PartialStateWF Ω₀) (h : EvalArgs m Ω₀ args argVals Ω_n) :
    PartialStateWF Ω_n := by
  induction h with
  | nil _ => exact hΩ
  | cons h₀ _ ih => exact ih (EvalOp.preserves_partialWF_nl hΩ h₀).1

private theorem evalOp_containsBorrowMut_fwd_nl {m : SymMode} {Ω Ω' : State}
    {op : Operand} {v : Val} {ℓ : Loan}
    (h : EvalOp m Ω op v Ω') (hc : Ω'.containsBorrowMut ℓ) : Ω.containsBorrowMut ℓ := by
  induction h with
  | move hr hl hm hu _ =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    rw [State.containsBorrowMut_iff_anyValTree] at hc ⊢
    rcases State.AnyValTree.of_update hu hc with h' | hbot
    · exact h'
    · simp [Val.treeSum, fBorMut] at hbot
  | copy | const => exact hc
  | sumLeft _ ih | sumRight _ ih => exact ih hc
  | pair _ _ _ ih₀ ih₁ => exact ih₀ (ih₁ hc)

private theorem evalOp_borrowMut_inv_nl {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : PartialStateWF Ω) (h : EvalOp m Ω op v Ω') (ℓ : Loan) :
    ((IsZeroOf (Val.countBorrowMut ℓ) Ω' ∧ v.countBorrowMut ℓ ≤ 1) ∨
     (AtMostOneOf (Val.countBorrowMut ℓ) Ω' ∧ v.countBorrowMut ℓ = 0)) ∧
    (1 ≤ v.countBorrowMut ℓ → ¬ Ω'.containsLoanShr ℓ) := by
  have hbm_u := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ)
  have hall := hΩ.allUniqueAbs
  induction h with
  | @move Ω_a Ω_b p h_m u hr hl hm hu _ =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    have huniq := hall.uniqueAbsIn h_m
    have hadd := valStepAdditive_countBorrowMut ℓ
    have hΩ' := (EvalOp.preserves_partialWF_nl hΩ (EvalOp.move (m := m) hr hl hm hu ‹_›)).1
    have hamo' := (atMostOneBorrowMut_iff).mp (hΩ'.uniqueBorrowMut ℓ)
    by_cases hpos : 1 ≤ u.countBorrowMut ℓ
    · have hzero := AtMostOneOf.zero_of_update_pos hadd hbm_u hl hu huniq hpos rfl
      refine ⟨.inl ⟨hzero.2, by omega⟩, fun _ hshr => ?_⟩
      · have hshr_a := EvalOp.containsLoanShr_imp (EvalOp.move (m := m) hr hl hm hu ‹_›) hshr
        exact (hΩ.noMixedLoans ℓ hshr_a).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.of_lookup hl (by rw [treeSum_fBorMut_eq_countBorrowMut_nl]; omega)))
    · have hz0 : u.countBorrowMut ℓ = 0 := by omega
      exact ⟨.inr ⟨hamo', hz0⟩, fun h => by omega⟩
  | copy _ hcopy =>
    have hc := hcopy.countBorrowMut_eq_zero ℓ
    exact ⟨.inr ⟨hbm_u, hc⟩, fun h => by omega⟩
  | const _ => exact ⟨.inr ⟨hbm_u, rfl⟩, fun h => by cases h⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hΩ hbm_u hall
  | @pair Ω_a Ω_b Ω_c op₀ op₁ v₀ v₁ h₀ h₁ hdisj ih₀ ih₁ =>
    have hΩ₁ := (EvalOp.preserves_partialWF_nl hΩ h₀).1
    obtain ⟨hi₀, hs₀⟩ := ih₀ hΩ hbm_u hall
    obtain ⟨hi₁, hs₁⟩ := ih₁ hΩ₁ ((atMostOneBorrowMut_iff).mp (hΩ₁.uniqueBorrowMut ℓ)) hΩ₁.allUniqueAbs
    refine ⟨?_, fun hpos hshr => ?_⟩
    · rcases hi₀ with ⟨hz₁, hle₀⟩ | ⟨hamo₁, hz₀⟩
      · obtain ⟨hv₁, hz₂⟩ := h₁.isZeroOf_countBorrowMut hΩ₁.allUniqueAbs hz₁
        exact .inl ⟨hz₂, by simp [Val.countBorrowMut, hv₁]; exact hle₀⟩
      · rcases hi₁ with ⟨hz₂, hle₁⟩ | ⟨hamo₂, hz₁⟩
        · exact .inl ⟨hz₂, by simp [Val.countBorrowMut, hz₀]; exact hle₁⟩
        · exact .inr ⟨hamo₂, by simp [Val.countBorrowMut, hz₀, hz₁]⟩
    · simp only [Val.countBorrowMut] at hpos
      rcases (show 1 ≤ v₀.countBorrowMut ℓ ∨ 1 ≤ v₁.countBorrowMut ℓ by omega) with h | h
      · exact hs₀ h (h₁.containsLoanShr_imp hshr)
      · exact hs₁ h hshr

private theorem evalArgs_isZeroOf_countBorrowMut_nl {m : SymMode} {Ω₀ Ω_n : State}
    {args : List Operand} {argVals : List Val} {ℓ : Loan}
    (hall : Ω₀.AllUniqueAbs) (hz : IsZeroOf (Val.countBorrowMut ℓ) Ω₀)
    (h : EvalArgs m Ω₀ args argVals Ω_n) :
    (argVals.map (Val.countBorrowMut ℓ)).sum = 0 ∧ IsZeroOf (Val.countBorrowMut ℓ) Ω_n := by
  induction h with
  | nil _ => exact ⟨rfl, hz⟩
  | cons h₀ _ ih =>
    obtain ⟨hv, hz₁⟩ := h₀.isZeroOf_countBorrowMut hall hz
    obtain ⟨hvs, hz₂⟩ := ih (h₀.preserves_allUniqueAbs hall) hz₁
    exact ⟨by simp [hv, hvs], hz₂⟩

private theorem evalArgs_containsLoanShr_imp_nl {m : SymMode} :
    ∀ {Ω₀ Ω_n : State} {args : List Operand} {argVals : List Val} {ℓ : Loan},
      EvalArgs m Ω₀ args argVals Ω_n → Ω_n.containsLoanShr ℓ → Ω₀.containsLoanShr ℓ
  | _, _, _, _, _, .nil _, hc => hc
  | _, _, _, _, _, .cons h₀ hrest, hc =>
    EvalOp.containsLoanShr_imp h₀ (evalArgs_containsLoanShr_imp_nl hrest hc)

theorem EvalArgs.borrowMut_inv_cw_nl {m : SymMode} {Ω₀ Ω_n : State} {args : List Operand}
    {argVals : List Val} (hΩ : PartialStateWF Ω₀) (h : EvalArgs m Ω₀ args argVals Ω_n) (ℓ : Loan) :
    ((IsZeroOf (Val.countBorrowMut ℓ) Ω_n ∧ (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1) ∨
     (AtMostOneOf (Val.countBorrowMut ℓ) Ω_n ∧ (argVals.map (Val.countBorrowMut ℓ)).sum = 0)) ∧
    (1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum → ¬ Ω_n.containsLoanShr ℓ) := by
  induction h with
  | nil _ =>
    exact ⟨.inr ⟨(atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ), rfl⟩, fun h => by simp at h⟩
  | @cons Ω_a Ω_b Ω_c op ops v vs h₀ hrest ih =>
    have hΩ₁ := (EvalOp.preserves_partialWF_nl hΩ h₀).1
    obtain ⟨hi₀, hs₀⟩ := evalOp_borrowMut_inv_nl hΩ h₀ ℓ
    obtain ⟨hi_r, hs_r⟩ := ih hΩ₁
    refine ⟨?_, fun hpos hshr => ?_⟩
    · rcases hi₀ with ⟨hz₁, hle₀⟩ | ⟨hamo₁, hv₀⟩
      · obtain ⟨hvs, hzc⟩ := evalArgs_isZeroOf_countBorrowMut_nl hΩ₁.allUniqueAbs hz₁ hrest
        exact .inl ⟨hzc, by simp [hvs]; exact hle₀⟩
      · rcases hi_r with ⟨hzc, hle_r⟩ | ⟨hamo_r, hvs⟩
        · exact .inl ⟨hzc, by simp [hv₀]; exact hle_r⟩
        · exact .inr ⟨hamo_r, by simp [hv₀, hvs]⟩
    · simp only [List.map_cons, List.sum_cons] at hpos
      rcases (show 1 ≤ v.countBorrowMut ℓ ∨ 1 ≤ (vs.map (Val.countBorrowMut ℓ)).sum by omega) with h | h
      · exact hs₀ h (evalArgs_containsLoanShr_imp_nl hrest hshr)
      · exact hs_r h hshr

private theorem list_sum_ite_eq_le_one_nl {α : Type} [BEq α] [LawfulBEq α] (r₀ : α)
    {xs : List α} (hnd : xs.Nodup) (k : Nat) :
    (xs.map fun r => if r == r₀ then k else 0).sum ≤ k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : x == r₀
    · have hxeq := beq_iff_eq.mp hx; subst hxeq
      have hz : (xs.map fun r => if r == x then k else 0).sum = 0 := by
        have hndxs := hnd.1
        clear hnd ih hx
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          simp only [List.map_cons, List.sum_cons]
          have hne : y ≠ x := fun e => hndxs (e ▸ .head _)
          have ihy' := ihy (fun hmem => hndxs (.tail _ hmem))
          simp [beq_false_of_ne hne, ihy']
      simp [hz]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih hnd.2

private theorem list_map_zero_sum_nl {α : Type} (xs : List α) : (xs.map fun _ => 0).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private def countBorrowMutAt (r : RegionVar) (ℓ : Loan) : Val → Ty → Nat
  | .pair v₀ v₁, .pair τ₀ τ₁ => countBorrowMutAt r ℓ v₀ τ₀ + countBorrowMutAt r ℓ v₁ τ₁
  | .left v₀ _, .sum τ₀ _ => countBorrowMutAt r ℓ v₀ τ₀
  | .right v₁ _, .sum _ τ₁ => countBorrowMutAt r ℓ v₁ τ₁
  | .borrowMut ℓ' v_in, .refMut ρ' τ_in =>
      (if r == ρ' && ℓ == ℓ' then 1 else 0) + countBorrowMutAt r ℓ v_in τ_in
  | _, _ => 0

private theorem list_map_add_sum_nl {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_countBorrowMutAt_le_nl {regions : List RegionVar} (hnd : regions.Nodup) (ℓ : Loan) :
    ∀ (v : Val) (τ : Ty), (regions.map fun r => countBorrowMutAt r ℓ v τ).sum ≤ v.countBorrowMut ℓ := by
  intro v
  induction v with
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ; cases τ with
    | pair τ₀ τ₁ =>
      have h₀ := ih₀ τ₀
      have h₁ := ih₁ τ₁
      have hsplit := list_map_add_sum_nl regions (fun r => countBorrowMutAt r ℓ v₀ τ₀) (fun r => countBorrowMutAt r ℓ v₁ τ₁)
      dsimp only [countBorrowMutAt, Val.countBorrowMut]; rw [hsplit]; omega
    | _ => simp [countBorrowMutAt, list_map_zero_sum_nl]
  | left v₀ _ ih =>
    intro τ; cases τ with
    | sum τ₀ _ => exact ih τ₀
    | _ => simp [countBorrowMutAt, list_map_zero_sum_nl]
  | right v₁ _ ih =>
    intro τ; cases τ with
    | sum _ τ₁ => exact ih τ₁
    | _ => simp [countBorrowMutAt, list_map_zero_sum_nl]
  | borrowMut ℓ' v_in ih =>
    intro τ; cases τ with
    | refMut ρ' τ_in =>
      have ih' := ih τ_in
      have hsplit := list_map_add_sum_nl regions
        (fun r => if r == ρ' && ℓ == ℓ' then 1 else 0) (fun r => countBorrowMutAt r ℓ v_in τ_in)
      have hite : (regions.map fun r => if r == ρ' && ℓ == ℓ' then 1 else 0).sum ≤
          if ℓ == ℓ' then 1 else 0 := by
        cases hℓ : (ℓ == ℓ')
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [list_map_zero_sum_nl]; exact Nat.zero_le _
        · simpa [hℓ] using list_sum_ite_eq_le_one_nl ρ' hnd 1
      dsimp only [countBorrowMutAt, Val.countBorrowMut]; rw [hsplit]; omega
    | _ => simp [countBorrowMutAt, list_map_zero_sum_nl]
  | _ => intro τ; simp [countBorrowMutAt, list_map_zero_sum_nl]

private theorem projInput_listSumCnt_countBorrowMut_zero_of_hasMutBorrows_false_nl
    {Ω : State} {r : RegionVar} (ℓ : Loan) :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      τ.hasMutBorrows = Bool.false → ProjInput Ω r v τ vals projs →
      listSumCnt (Val.countBorrowMut ℓ) vals = 0 := by
  intro v τ vals projs hnm h
  induction h with
  | ignore _ | symProj _ _ _ _ _ => simp [listSumCnt]
  | shared _ => simp [listSumCnt, Val.countBorrowMut]
  | sharedOpaque _ _ _ _ _ => split <;> simp [listSumCnt, Val.countBorrowMut]
  | «mut» _ => simp [Ty.hasMutBorrows] at hnm
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
    have h0 := ih₀ hnm.1
    have h1 := ih₁ hnm.2
    dsimp only [listSumCnt] at h0 h1 ⊢
    rw [List.map_append, List.sum_append, h0, h1]
  | sumLeft _ _ _ ih =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm; exact ih hnm.1
  | sumRight _ _ _ ih =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm; exact ih hnm.2
  | sharedNested _ hunf _ _ _ ih =>
    have h0 := ih (Ty.canUnfoldShared_hasMutBorrows_false hunf)
    dsimp only [listSumCnt] at h0 ⊢
    rw [List.map_append, List.sum_append, h0]
    split <;> simp [Val.countBorrowMut]

private theorem projInput_listSumCnt_countBorrowMut_le_nl {Ω : State} {r : RegionVar}
    (ℓ : Loan) {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω r v τ vals projs) :
    listSumCnt (Val.countBorrowMut ℓ) vals ≤ countBorrowMutAt r ℓ v τ := by
  induction h with
  | ignore _ | symProj _ _ _ _ _ =>
    dsimp only [listSumCnt]; simp [Nat.zero_le]
  | shared _ =>
    simp [listSumCnt, Val.countBorrowMut]
  | sharedOpaque _ _ _ _ _ =>
    split <;> simp [listSumCnt, Val.countBorrowMut]
  | sharedNested _ hunf _ _ hinner _ =>
    have h0 := projInput_listSumCnt_countBorrowMut_zero_of_hasMutBorrows_false_nl ℓ
      (Ty.canUnfoldShared_hasMutBorrows_false hunf) hinner
    dsimp only [listSumCnt] at h0 ⊢
    rw [List.map_append, List.sum_append, h0]
    split <;> simp [Val.countBorrowMut]
  | pair _ _ ih₀ ih₁ =>
    simp only [listSumCnt, List.map_append, List.sum_append] at ih₀ ih₁ ⊢
    dsimp only [countBorrowMutAt]; omega
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | @«mut» ℓ₀ _ _ _ =>
    dsimp only [countBorrowMutAt, listSumCnt]
    by_cases hℓ : ℓ == ℓ₀ <;> simp [hℓ, Val.countBorrowMut]

private theorem projInputNested_listSumCnt_countBorrowMut_le_nl {Ω : State} {r : RegionVar}
    (ℓ : Loan) {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω r allowAny v τ dir nest projs pipe) :
    listSumCnt (Val.countBorrowMut ℓ) (dir ++ nest) ≤ countBorrowMutAt r ℓ v τ := by
  induction h with
  | base hb => simpa using projInput_listSumCnt_countBorrowMut_le_nl ℓ hb
  | symProjInner _ _ _ _ => simp [listSumCnt]
  | pair _ _ ih₀ ih₁ =>
    simp only [listSumCnt, List.map_append, List.sum_append] at ih₀ ih₁ ⊢
    dsimp only [countBorrowMutAt]; omega
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | @mutNested _ ℓ₀ v_in ρ' τ_in _ _ _ _ _ _ _ hinner ih =>
    dsimp only [countBorrowMutAt, listSumCnt]
    by_cases hre : r == ρ'
    · by_cases hℓ : ℓ == ℓ₀ <;> simp [hre, hℓ, Val.countBorrowMut] <;> omega
    · simp only [hre, Bool.false_eq_true, ↓reduceIte, Bool.false_and, List.nil_append, Nat.zero_add]
      simpa [listSumCnt] using ih

private theorem projInputs_listSumCnt_le_nl {Ω : State} {r : RegionVar} (ℓ : Loan)
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs Ω r vs τs vals projs) :
    listSumCnt (Val.countBorrowMut ℓ) vals ≤ (List.zipWith (countBorrowMutAt r ℓ) vs τs).sum := by
  induction h with
  | nil => simp [listSumCnt]
  | cons hh _ ih =>
    simp only [listSumCnt, List.map_append, List.sum_append, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    have hhd := projInput_listSumCnt_countBorrowMut_le_nl ℓ hh
    dsimp only [listSumCnt] at hhd; omega

private theorem projInputsNested_listSumCnt_le_nl {Ω : State} {r : RegionVar} (ℓ : Loan)
    {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsNested Ω r vs τs dir nest projs pipe) :
    listSumCnt (Val.countBorrowMut ℓ) (dir ++ nest) ≤ (List.zipWith (countBorrowMutAt r ℓ) vs τs).sum := by
  induction h with
  | nil => simp [listSumCnt]
  | cons hh _ ih =>
    have hhd := projInputNested_listSumCnt_countBorrowMut_le_nl ℓ hh
    simp only [listSumCnt, List.map_append, List.sum_append, List.zipWith_cons_cons, List.sum_cons] at hhd ih ⊢
    omega

private theorem projInputs_sum_countBorrowMut_le_nl {Ω : State} {regions : List RegionVar} (hnd : regions.Nodup)
    (ℓ : Loan) :
    ∀ {vs : List Val} {τs : List Ty} {A_v : RegionVar → List Val × List AbsProj},
      (∀ r ∈ regions, ProjInputs Ω r vs τs (A_v r).1 (A_v r).2) →
      (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_v r).1).sum ≤
        (vs.map (Val.countBorrowMut ℓ)).sum := by
  intro vs τs A_v hpis
  have h1 : ∀ r ∈ regions, listSumCnt (Val.countBorrowMut ℓ) (A_v r).1 ≤
      (List.zipWith (countBorrowMutAt r ℓ) vs τs).sum :=
    fun r hr => projInputs_listSumCnt_le_nl ℓ (hpis r hr)
  have hsum_le : (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_v r).1).sum ≤
      (regions.map fun r => (List.zipWith (countBorrowMutAt r ℓ) vs τs).sum).sum := by
    clear hnd hpis
    induction regions with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := h1 r (.head _)
      have hb := ih (fun r' hr' => h1 r' (.tail _ hr'))
      omega
  have hswap : (regions.map fun r => (List.zipWith (countBorrowMutAt r ℓ) vs τs).sum).sum ≤
      (vs.map (Val.countBorrowMut ℓ)).sum := by
    clear h1 hpis hsum_le
    induction vs generalizing τs with
    | nil => simp [list_map_zero_sum_nl]
    | cons v vs ih =>
      cases τs with
      | nil => simp [list_map_zero_sum_nl]
      | cons τ τs =>
        have hhd := sum_countBorrowMutAt_le_nl hnd ℓ v τ
        have htl := @ih τs
        have hsplit : (regions.map fun r => countBorrowMutAt r ℓ v τ + (List.zipWith (countBorrowMutAt r ℓ) vs τs).sum).sum =
            (regions.map fun r => countBorrowMutAt r ℓ v τ).sum +
            (regions.map fun r => (List.zipWith (countBorrowMutAt r ℓ) vs τs).sum).sum := by
          clear hnd hhd htl ih; induction regions with
          | nil => rfl
          | cons r rs ihr => simp only [List.map_cons, List.sum_cons]; rw [ihr]; omega
        simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
        rw [hsplit]; omega
  exact Nat.le_trans hsum_le hswap

private theorem projInputsNested_sum_countBorrowMut_le_nl {Ω : State} {regions : List RegionVar} (hnd : regions.Nodup)
    (ℓ : Loan) :
    ∀ {vs : List Val} {τs : List Ty}
      {A_dir A_nest : RegionVar → List Val} {P_m P_p : RegionVar → List AbsProj},
      (∀ r ∈ regions, ProjInputsNested Ω r vs τs (A_dir r) (A_nest r) (P_m r) (P_p r)) →
      (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_dir r ++ A_nest r)).sum ≤
        (vs.map (Val.countBorrowMut ℓ)).sum := by
  intro vs τs A_dir A_nest P_m P_p hpis
  have h1 : ∀ r ∈ regions, listSumCnt (Val.countBorrowMut ℓ) (A_dir r ++ A_nest r) ≤
      (List.zipWith (countBorrowMutAt r ℓ) vs τs).sum :=
    fun r hr => projInputsNested_listSumCnt_le_nl ℓ (hpis r hr)
  have hsum_le : (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_dir r ++ A_nest r)).sum ≤
      (regions.map fun r => (List.zipWith (countBorrowMutAt r ℓ) vs τs).sum).sum := by
    clear hnd hpis
    induction regions with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := h1 r (.head _)
      have hb := ih (fun r' hr' => h1 r' (.tail _ hr'))
      omega
  have hswap : (regions.map fun r => (List.zipWith (countBorrowMutAt r ℓ) vs τs).sum).sum ≤
      (vs.map (Val.countBorrowMut ℓ)).sum := by
    clear h1 hpis hsum_le
    induction vs generalizing τs with
    | nil => simp [list_map_zero_sum_nl]
    | cons v vs ih =>
      cases τs with
      | nil => simp [list_map_zero_sum_nl]
      | cons τ τs =>
        have hhd := sum_countBorrowMutAt_le_nl hnd ℓ v τ
        have htl := @ih τs
        have hsplit : (regions.map fun r => countBorrowMutAt r ℓ v τ + (List.zipWith (countBorrowMutAt r ℓ) vs τs).sum).sum =
            (regions.map fun r => countBorrowMutAt r ℓ v τ).sum +
            (regions.map fun r => (List.zipWith (countBorrowMutAt r ℓ) vs τs).sum).sum := by
          clear hnd hhd htl ih; induction regions with
          | nil => rfl
          | cons r rs ihr => simp only [List.map_cons, List.sum_cons]; rw [ihr]; omega
        simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
        rw [hsplit]; omega
  exact Nat.le_trans hsum_le hswap

private theorem val_badBorrowShrResTy_eq_zero_of_containsLoan_false_nl {ℓ : Loan} (τ_ref : Ty) :
    ∀ {v : Val}, v.containsLoan ℓ = Bool.false → v.badBorrowShrResTy ℓ τ_ref = 0 := by
  intro v; induction v with
  | borrowShr _ _ | borrowRes _ _ =>
    intro h; simp only [Val.containsLoan] at h; simp [Val.badBorrowShrResTy, h]
  | left _ _ ih | right _ _ ih => exact ih
  | borrowMut _ _ ih =>
    intro h; simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    exact ih h.2
  | loanShr _ _ ih =>
    intro h; simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    exact ih h.2
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    simp [Val.badBorrowShrResTy, ih₀ h.1, ih₁ h.2]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro _; rfl

private theorem val_badLoanShrTy_eq_zero_of_containsLoan_false_nl {ℓ : Loan} (τ_ref : Ty) :
    ∀ {v : Val}, v.containsLoan ℓ = Bool.false → v.badLoanShrTy ℓ τ_ref = 0 := by
  intro v; induction v with
  | loanShr _ _ ih =>
    intro h; simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    simp [Val.badLoanShrTy, h.1, ih h.2]
  | left _ _ ih | right _ _ ih => exact ih
  | borrowMut _ _ ih =>
    intro h; simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    exact ih h.2
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    simp [Val.badLoanShrTy, ih₀ h.1, ih₁ h.2]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => intro _; rfl

private theorem val_containsLoan_of_containsBorrowMut_nl {ℓ : Loan} :
    ∀ {v : Val}, v.containsBorrowMut ℓ = Bool.true → v.containsLoan ℓ = Bool.true := by
  intro v; induction v with
  | borrowMut _ _ ih =>
    intro h; simp only [Val.containsBorrowMut, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]; exact h.imp id ih
  | left _ _ ih | right _ _ ih => exact ih
  | loanShr _ _ ih =>
    intro h; simp only [Val.containsLoan, Bool.or_eq_true]; exact .inr (ih h)
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Val.containsBorrowMut, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]; exact h.imp ih₀ ih₁
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => intro h; simp [Val.containsBorrowMut] at h

private theorem val_containsLoan_of_containsLoanShr_nl {ℓ : Loan} :
    ∀ {v : Val}, v.containsLoanShr ℓ = Bool.true → v.containsLoan ℓ = Bool.true := by
  intro v; induction v with
  | loanShr _ _ ih =>
    intro h; simp only [Val.containsLoanShr, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]; exact h.imp id ih
  | left _ _ ih | right _ _ ih => exact ih
  | borrowMut _ _ ih =>
    intro h; simp only [Val.containsLoan, Bool.or_eq_true]; exact .inr (ih h)
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Val.containsLoanShr, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]; exact h.imp ih₀ ih₁
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => intro h; simp [Val.containsLoanShr] at h

private theorem val_containsLoan_of_containsLoanMut_nl {ℓ : Loan} :
    ∀ {v : Val}, v.containsLoanMut ℓ = Bool.true → v.containsLoan ℓ = Bool.true := by
  intro v; induction v with
  | loanMut _ _ => intro h; simp only [Val.containsLoanMut] at h; simpa [Val.containsLoan] using h
  | left _ _ ih | right _ _ ih => exact ih
  | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simp only [Val.containsLoan, Bool.or_eq_true]; exact .inr (ih h)
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [Val.containsLoanMut, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]; exact h.imp ih₀ ih₁
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => intro h; simp [Val.containsLoanMut] at h

private theorem val_containsBorrowMut_iff_countBorrowMut_pos_nl {ℓ : Loan} :
    ∀ {v : Val}, v.containsBorrowMut ℓ = Bool.true ↔ 1 ≤ v.countBorrowMut ℓ := by
  intro v; induction v with
  | borrowMut ℓ' _ ih =>
    simp only [Val.containsBorrowMut, Val.countBorrowMut, Bool.or_eq_true, ih]
    cases (ℓ == ℓ') <;> simp <;> omega
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowMut, Val.countBorrowMut, Bool.or_eq_true, ih₀, ih₁]; omega
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => simp [Val.containsBorrowMut, Val.countBorrowMut]

private theorem val_containsLoanMut_iff_countLoanMut_pos_nl {ℓ : Loan} :
    ∀ {v : Val}, v.containsLoanMut ℓ = Bool.true ↔ 1 ≤ v.countLoanMut ℓ := by
  intro v; induction v with
  | loanMut _ _ =>
    simp only [Val.containsLoanMut, Val.countLoanMut]
    split <;> simp_all
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoanMut, Val.countLoanMut, Bool.or_eq_true, ih₀, ih₁]; omega
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => simp [Val.containsLoanMut, Val.countLoanMut]

private theorem val_containsBorrowShrRes_of_badBorrowShrResTy_pos_nl :
    ∀ {v : Val} {ℓ : Loan} {τ_ref : Ty}, 1 ≤ v.badBorrowShrResTy ℓ τ_ref → v.containsBorrowShrRes ℓ = Bool.true
  | v, ℓ, τ_ref, h => by
    have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_ref v
    exact Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega)

private theorem listSumCnt_append_nl (f : Val → Nat) (xs ys : List Val) :
    listSumCnt f (xs ++ ys) = listSumCnt f xs + listSumCnt f ys := by
  simp [listSumCnt, List.map_append, List.sum_append]

private theorem listSumCnt_eq_zero_of_all_zero_nl {f : Val → Nat} :
    ∀ {xs : List Val}, (∀ w ∈ xs, f w = 0) → listSumCnt f xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [listSumCnt, List.map_cons, List.sum_cons]
    have hx := h x (.head _)
    have htl := listSumCnt_eq_zero_of_all_zero_nl (fun w hw => h w (.tail _ hw))
    dsimp only [listSumCnt] at htl; omega

private theorem regions_sum_listSumCnt_eq_zero_nl (regions : List RegionVar)
    {cnt : Val → Nat} {f : RegionVar → List Val}
    (h : ∀ r ∈ regions, ∀ w ∈ f r, cnt w = 0) :
    (regions.map fun r => listSumCnt cnt (f r)).sum = 0 := by
  induction regions with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons,
      listSumCnt_eq_zero_of_all_zero_nl (h r (.head _)),
      ih (fun r' hr' => h r' (.tail _ hr'))]

private theorem exists_mem_of_sum_map_pos_nl {α : Type} {f : α → Nat} :
    ∀ {xs : List α}, 1 ≤ (xs.map f).sum → ∃ x ∈ xs, 1 ≤ f x
  | [], h => by simp at h
  | x :: xs, h => by
    rw [List.map_cons, List.sum_cons] at h
    by_cases hx : 1 ≤ f x
    · exact ⟨x, .head _, hx⟩
    · have hfx : f x = 0 := Nat.eq_zero_of_not_pos (fun hp => hx hp)
      rw [hfx, Nat.zero_add] at h
      obtain ⟨y, hy, hfy⟩ := exists_mem_of_sum_map_pos_nl (xs := xs) h
      exact ⟨y, .tail _ hy, hfy⟩

private theorem exists_mem_of_listSumCnt_pos_nl {f : Val → Nat} {xs : List Val}
    (h : 1 ≤ listSumCnt f xs) : ∃ x ∈ xs, 1 ≤ f x :=
  exists_mem_of_sum_map_pos_nl (f := f) (xs := xs) h

private theorem not_absMap_containsSym_imp_nl {A : RegionVar → List Val × List AbsProj} {σ : SymId}
    (h : ¬ AbsMap.containsSym A σ) (r : RegionVar) : listSumCnt (Val.countSym σ) (A r).1 = 0 := by
  cases hz : listSumCnt (Val.countSym σ) (A r).1 with
  | zero => rfl
  | succ k =>
    exfalso
    obtain ⟨w, hw, hpos⟩ := exists_mem_of_listSumCnt_pos_nl (xs := (A r).1) (by rw [hz]; exact Nat.succ_le_succ (Nat.zero_le k))
    exact h ⟨r, .inl ⟨w, hw, Val.containsSym_iff_countSym_pos.mpr hpos⟩⟩

private theorem not_absMap_containsLoan_imp_nl {A : RegionVar → List Val × List AbsProj} {ℓ : Loan}
    (h : ¬ AbsMap.containsLoan A ℓ) (r : RegionVar) : ∀ w ∈ (A r).1, w.containsLoan ℓ = Bool.false := by
  intro w hw
  exact Bool.eq_false_iff.mpr fun hc => h ⟨r, .inl ⟨w, hw, hc⟩⟩

private theorem projOutWFInfo_pair_nl {Ω_n : State} {regions : List RegionVar}
    {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val × List AbsProj}
    (h₀ :
      (∀ ℓ, v₀.treeSum (fLoanShr ℓ) = 0) ∧
      (∀ ℓ, v₀.treeSum (fLoanMut ℓ) = 0 ∧ v₀.countLoanMut ℓ = 0) ∧
      (v₀.noStackedLoanShr = Bool.true ∧ v₀.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v₀.badLoanShrTy ℓ τ_ref = 0) ∧
      (∀ σ, v₀.countSym σ ≤ 1 ∧ (1 ≤ v₀.countSym σ → Ω_n.FreshSym σ ∧ ∀ r, listSumCnt (Val.countSym σ) (A₀ r).1 = 0)) ∧
      (∀ ℓ, v₀.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v₀.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ ∀ r, listSumCnt (Val.countBorrowMut ℓ) (A₀ r).1 = 0)) ∧
      (∀ ℓ, 1 ≤ v₀.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ r, ∀ w ∈ (A₀ r).1, w.containsLoanShr ℓ = Bool.false) ∧
      (∀ r, ∀ w ∈ (A₀ r).1,
        (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
        (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
          w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
          (∀ ℓ', v_in.countBorrowMut ℓ' = 0) ∧
          (∀ ℓ', v_in.containsBorrowShrRes ℓ' = Bool.true →
            1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') (A₀ r).1).sum))) ∧
      (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A₀ r).1).sum ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) (A₀ r).1).sum → Ω_n.FreshSym σ ∧ v₀.containsSym σ = Bool.false)) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₀ r).1).sum ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₀ r).1).sum → Ω_n.FreshLoan ℓ)) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₀ r).1).sum ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₀ r).1).sum → Ω_n.FreshLoan ℓ)) ∧
      (∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A₀ r).1).sum = 0 ∧
        v₀.badBorrowShrResTy ℓ τ_c = 0 ∧
        (∀ r, ∀ w ∈ (A₀ r).1, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
      (∀ ℓ r₀ r₁, ∀ w₀ ∈ (A₀ r₀).1, ∀ w₁ ∈ (A₀ r₁).1,
        w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false))
    (h₁ :
      (∀ ℓ, v₁.treeSum (fLoanShr ℓ) = 0) ∧
      (∀ ℓ, v₁.treeSum (fLoanMut ℓ) = 0 ∧ v₁.countLoanMut ℓ = 0) ∧
      (v₁.noStackedLoanShr = Bool.true ∧ v₁.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v₁.badLoanShrTy ℓ τ_ref = 0) ∧
      (∀ σ, v₁.countSym σ ≤ 1 ∧ (1 ≤ v₁.countSym σ → Ω_n.FreshSym σ ∧ ∀ r, listSumCnt (Val.countSym σ) (A₁ r).1 = 0)) ∧
      (∀ ℓ, v₁.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v₁.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ ∀ r, listSumCnt (Val.countBorrowMut ℓ) (A₁ r).1 = 0)) ∧
      (∀ ℓ, 1 ≤ v₁.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ r, ∀ w ∈ (A₁ r).1, w.containsLoanShr ℓ = Bool.false) ∧
      (∀ r, ∀ w ∈ (A₁ r).1,
        (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
        (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
          w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
          (∀ ℓ', v_in.countBorrowMut ℓ' = 0) ∧
          (∀ ℓ', v_in.containsBorrowShrRes ℓ' = Bool.true →
            1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') (A₁ r).1).sum))) ∧
      (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A₁ r).1).sum ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) (A₁ r).1).sum → Ω_n.FreshSym σ ∧ v₁.containsSym σ = Bool.false)) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₁ r).1).sum ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₁ r).1).sum → Ω_n.FreshLoan ℓ)) ∧
      (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₁ r).1).sum ≤ 1 ∧
        (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₁ r).1).sum → Ω_n.FreshLoan ℓ)) ∧
      (∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A₁ r).1).sum = 0 ∧
        v₁.badBorrowShrResTy ℓ τ_c = 0 ∧
        (∀ r, ∀ w ∈ (A₁ r).1, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
      (∀ ℓ r₀ r₁, ∀ w₀ ∈ (A₁ r₀).1, ∀ w₁ ∈ (A₁ r₁).1,
        w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false))
    (hdisj : DisjProjOutput v₀ A₀ v₁ A₁) :
    (∀ ℓ, (Val.pair v₀ v₁).treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, (Val.pair v₀ v₁).treeSum (fLoanMut ℓ) = 0 ∧ (Val.pair v₀ v₁).countLoanMut ℓ = 0) ∧
    ((Val.pair v₀ v₁).noStackedLoanShr = Bool.true ∧ (Val.pair v₀ v₁).isEnvVal = Bool.true ∧
      ∀ ℓ τ_ref, (Val.pair v₀ v₁).badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ, (Val.pair v₀ v₁).countSym σ ≤ 1 ∧
      (1 ≤ (Val.pair v₀ v₁).countSym σ → Ω_n.FreshSym σ ∧ ∀ r, listSumCnt (Val.countSym σ) ((A₀ r).1 ++ (A₁ r).1) = 0)) ∧
    (∀ ℓ, (Val.pair v₀ v₁).countBorrowMut ℓ ≤ 1 ∧
      (1 ≤ (Val.pair v₀ v₁).countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ ∀ r, listSumCnt (Val.countBorrowMut ℓ) ((A₀ r).1 ++ (A₁ r).1) = 0)) ∧
    (∀ ℓ, 1 ≤ (Val.pair v₀ v₁).treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧
      ∀ r, ∀ w ∈ (A₀ r).1 ++ (A₁ r).1, w.containsLoanShr ℓ = Bool.false) ∧
    (∀ r, ∀ w ∈ (A₀ r).1 ++ (A₁ r).1,
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0) ∧
        (∀ ℓ', v_in.containsBorrowShrRes ℓ' = Bool.true →
          1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') ((A₀ r).1 ++ (A₁ r).1)).sum))) ∧
    (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) ((A₀ r).1 ++ (A₁ r).1)).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) ((A₀ r).1 ++ (A₁ r).1)).sum →
        Ω_n.FreshSym σ ∧ (Val.pair v₀ v₁).containsSym σ = Bool.false)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum →
        Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) ((A₀ r).1 ++ (A₁ r).1)).sum →
        Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) ((A₀ r).1 ++ (A₁ r).1)).sum = 0 ∧
      (Val.pair v₀ v₁).badBorrowShrResTy ℓ τ_c = 0 ∧
      (∀ r, ∀ w ∈ (A₀ r).1 ++ (A₁ r).1, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ r₀ r₁, ∀ w₀ ∈ (A₀ r₀).1 ++ (A₁ r₀).1, ∀ w₁ ∈ (A₀ r₁).1 ++ (A₁ r₁).1,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false) := by
  rcases h₀ with ⟨h₀_lshr, h₀_lmut, h₀_env, h₀_sym, h₀_bm, h₀_fbor, h₀_avals, h₀_asym, h₀_alm, h₀_alshr, h₀_canon, h₀_amix⟩
  rcases h₁ with ⟨h₁_lshr, h₁_lmut, h₁_env, h₁_sym, h₁_bm, h₁_fbor, h₁_avals, h₁_asym, h₁_alm, h₁_alshr, h₁_canon, h₁_amix⟩
  have hsum_add : ∀ (cnt : Val → Nat),
      (regions.map fun r => listSumCnt cnt ((A₀ r).1 ++ (A₁ r).1)).sum =
      (regions.map fun r => listSumCnt cnt (A₀ r).1).sum +
      (regions.map fun r => listSumCnt cnt (A₁ r).1).sum := fun cnt => by
    simp only [listSumCnt_append_nl]; exact list_map_add_sum_nl regions _ _
  refine ⟨fun ℓ => by simp [Val.treeSum, h₀_lshr ℓ, h₁_lshr ℓ],
    fun ℓ => ⟨by simp [Val.treeSum, (h₀_lmut ℓ).1, (h₁_lmut ℓ).1],
      by simp [Val.countLoanMut, (h₀_lmut ℓ).2, (h₁_lmut ℓ).2]⟩,
    ⟨by simp [Val.noStackedLoanShr, h₀_env.1, h₁_env.1],
     by simp [Val.isEnvVal, h₀_env.2.1, h₁_env.2.1],
     fun ℓ τ_ref => by simp [Val.badLoanShrTy, h₀_env.2.2, h₁_env.2.2]⟩,
    fun σ => ?_, fun ℓ => ?_, fun ℓ hfb => ?_, fun r w hw => ?_,
    fun σ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ r₀ r₁ w₀ hw₀ w₁ hw₁ hs => ?_⟩
  · obtain ⟨hle₀, hf₀⟩ := h₀_sym σ
    obtain ⟨hle₁, hf₁⟩ := h₁_sym σ
    by_cases hp₀ : 1 ≤ v₀.countSym σ
    · have hnd := hdisj.1 σ (.inl (Val.containsSym_iff_countSym_pos.mpr hp₀))
      have hv₁z : v₁.countSym σ = 0 := by
        cases hc : v₁.countSym σ with
        | zero => rfl
        | succ k =>
          have hc' := (Val.containsSym_iff_countSym_pos (v := v₁)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k))
          rw [hnd.1] at hc'; cases hc'
      obtain ⟨hfr, ha₀⟩ := hf₀ hp₀
      refine ⟨by simp [Val.countSym, hv₁z]; exact hle₀, fun _ => ⟨hfr, fun r => ?_⟩⟩
      rw [listSumCnt_append_nl, ha₀ r, not_absMap_containsSym_imp_nl hnd.2 r]
    · by_cases hp₁ : 1 ≤ v₁.countSym σ
      · have hnot₀ : ¬ AbsMap.containsSym A₀ σ := fun ha => by
          have hnd := hdisj.1 σ (.inr ha)
          have hc' := Val.containsSym_iff_countSym_pos.mpr hp₁
          rw [hnd.1] at hc'; cases hc'
        obtain ⟨hfr, ha₁⟩ := hf₁ hp₁
        refine ⟨by simp [Val.countSym]; omega, fun _ => ⟨hfr, fun r => ?_⟩⟩
        rw [listSumCnt_append_nl, not_absMap_containsSym_imp_nl hnot₀ r, ha₁ r]
      · refine ⟨by simp [Val.countSym]; omega, fun h => by simp [Val.countSym] at h; omega⟩
  · obtain ⟨hle₀, hf₀⟩ := h₀_bm ℓ
    obtain ⟨hle₁, hf₁⟩ := h₁_bm ℓ
    by_cases hp₀ : 1 ≤ v₀.countBorrowMut ℓ
    · have hnd := hdisj.2 ℓ (.inl (val_containsLoan_of_containsBorrowMut_nl
        (val_containsBorrowMut_iff_countBorrowMut_pos_nl.mpr hp₀)))
      have hv₁z : v₁.countBorrowMut ℓ = 0 := by
        cases hc : v₁.countBorrowMut ℓ with
        | zero => rfl
        | succ k =>
          have hlo := val_containsLoan_of_containsBorrowMut_nl
            ((val_containsBorrowMut_iff_countBorrowMut_pos_nl (v := v₁)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k)))
          rw [hnd.1] at hlo; cases hlo
      obtain ⟨hfr, ha₀⟩ := hf₀ hp₀
      refine ⟨by simp [Val.countBorrowMut, hv₁z]; exact hle₀, fun _ => ⟨hfr, fun r => ?_⟩⟩
      rw [listSumCnt_append_nl, ha₀ r,
        listSumCnt_eq_zero_of_all_zero_nl fun w hw => by
          have hnl := not_absMap_containsLoan_imp_nl hnd.2 r w hw
          cases hc : w.countBorrowMut ℓ with
          | zero => rfl
          | succ k =>
            have := val_containsLoan_of_containsBorrowMut_nl
              ((val_containsBorrowMut_iff_countBorrowMut_pos_nl (v := w)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k)))
            rw [hnl] at this; cases this]
    · by_cases hp₁ : 1 ≤ v₁.countBorrowMut ℓ
      · have hlo₁ := val_containsLoan_of_containsBorrowMut_nl
          (val_containsBorrowMut_iff_countBorrowMut_pos_nl.mpr hp₁)
        have hnot₀ : ¬ AbsMap.containsLoan A₀ ℓ := fun ha => by
          have hnd := hdisj.2 ℓ (.inr ha); rw [hnd.1] at hlo₁; cases hlo₁
        obtain ⟨hfr, ha₁⟩ := hf₁ hp₁
        refine ⟨by simp [Val.countBorrowMut]; omega, fun _ => ⟨hfr, fun r => ?_⟩⟩
        rw [listSumCnt_append_nl, ha₁ r,
          listSumCnt_eq_zero_of_all_zero_nl fun w hw => by
            have hnl := not_absMap_containsLoan_imp_nl hnot₀ r w hw
            cases hc : w.countBorrowMut ℓ with
            | zero => rfl
            | succ k =>
              have := val_containsLoan_of_containsBorrowMut_nl
                ((val_containsBorrowMut_iff_countBorrowMut_pos_nl (v := w)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k)))
              rw [hnl] at this; cases this]
      · refine ⟨by simp [Val.countBorrowMut]; omega, fun h => by simp [Val.countBorrowMut] at h; omega⟩
  · simp only [Val.treeSum] at hfb
    rcases (show 1 ≤ v₀.treeSum (fBorMut ℓ) ∨ 1 ≤ v₁.treeSum (fBorMut ℓ) by omega) with hp₀ | hp₁
    · rw [treeSum_fBorMut_eq_countBorrowMut_nl] at hp₀
      have hnd := hdisj.2 ℓ (.inl (val_containsLoan_of_containsBorrowMut_nl
        (val_containsBorrowMut_iff_countBorrowMut_pos_nl.mpr hp₀)))
      obtain ⟨hfr, ha₀⟩ := h₀_fbor ℓ (by rw [treeSum_fBorMut_eq_countBorrowMut_nl]; exact hp₀)
      refine ⟨hfr, fun r w hw => ?_⟩
      rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ha₀ r w hw₀
      · exact Bool.eq_false_iff.mpr fun hs => by
          have hlo := val_containsLoan_of_containsLoanShr_nl hs
          rw [not_absMap_containsLoan_imp_nl hnd.2 r w hw₁] at hlo; cases hlo
    · rw [treeSum_fBorMut_eq_countBorrowMut_nl] at hp₁
      have hlo₁ := val_containsLoan_of_containsBorrowMut_nl
        (val_containsBorrowMut_iff_countBorrowMut_pos_nl.mpr hp₁)
      have hnot₀ : ¬ AbsMap.containsLoan A₀ ℓ := fun ha => by
        have hnd := hdisj.2 ℓ (.inr ha); rw [hnd.1] at hlo₁; cases hlo₁
      obtain ⟨hfr, ha₁⟩ := h₁_fbor ℓ (by rw [treeSum_fBorMut_eq_countBorrowMut_nl]; exact hp₁)
      refine ⟨hfr, fun r w hw => ?_⟩
      rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact Bool.eq_false_iff.mpr fun hs => by
          have hlo := val_containsLoan_of_containsLoanShr_nl hs
          rw [not_absMap_containsLoan_imp_nl hnot₀ r w hw₀] at hlo; cases hlo
      · exact ha₁ r w hw₁
  · rcases List.mem_append.mp hw with hw₀ | hw₁
    · rcases h₀_avals r w hw₀ with hlm | ⟨ℓ', v_in, hw_eq, hfr, hnstk, hcl, hbm, hbsr⟩
      · exact .inl hlm
      · exact .inr ⟨ℓ', v_in, hw_eq, hfr, hnstk, hcl, hbm, fun ℓ₀ hc => by
          have hs := hbsr ℓ₀ hc; rw [hsum_add]; omega⟩
    · rcases h₁_avals r w hw₁ with hlm | ⟨ℓ', v_in, hw_eq, hfr, hnstk, hcl, hbm, hbsr⟩
      · exact .inl hlm
      · exact .inr ⟨ℓ', v_in, hw_eq, hfr, hnstk, hcl, hbm, fun ℓ₀ hc => by
          have hs := hbsr ℓ₀ hc; rw [hsum_add]; omega⟩
  · rw [hsum_add]
    obtain ⟨hle₀, hf₀⟩ := h₀_asym σ
    obtain ⟨hle₁, hf₁⟩ := h₁_asym σ
    by_cases hp₀ : 1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) (A₀ r).1).sum
    · obtain ⟨r, _, hpos⟩ := exists_mem_of_sum_map_pos_nl hp₀
      obtain ⟨w, hw, hwp⟩ := exists_mem_of_listSumCnt_pos_nl hpos
      have hnd := hdisj.1 σ (.inr ⟨r, .inl ⟨w, hw, Val.containsSym_iff_countSym_pos.mpr hwp⟩⟩)
      have hsum₁ : (regions.map fun r => listSumCnt (Val.countSym σ) (A₁ r).1).sum = 0 :=
        regions_sum_listSumCnt_eq_zero_nl regions fun r' _ w' hw' => by
          cases hcs : w'.countSym σ with
          | zero => rfl
          | succ _ =>
            exfalso; exact hnd.2 ⟨r', .inl ⟨w', hw', Val.containsSym_iff_countSym_pos.mpr (by omega)⟩⟩
      obtain ⟨hfr, hv₀f⟩ := hf₀ hp₀
      exact ⟨by omega, fun _ => ⟨hfr, by simp [Val.containsSym, hv₀f, hnd.1]⟩⟩
    · by_cases hp₁ : 1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) (A₁ r).1).sum
      · obtain ⟨r, _, hpos⟩ := exists_mem_of_sum_map_pos_nl hp₁
        obtain ⟨w, hw, hwp⟩ := exists_mem_of_listSumCnt_pos_nl hpos
        have hnot₀ : v₀.containsSym σ = Bool.false := Bool.eq_false_iff.mpr fun hv => by
          have hnd := hdisj.1 σ (.inl hv)
          exact hnd.2 ⟨r, .inl ⟨w, hw, Val.containsSym_iff_countSym_pos.mpr hwp⟩⟩
        obtain ⟨hfr, hv₁f⟩ := hf₁ hp₁
        exact ⟨by omega, fun _ => ⟨hfr, by simp [Val.containsSym, hnot₀, hv₁f]⟩⟩
      · exact ⟨by omega, fun h => by omega⟩
  · rw [hsum_add]
    obtain ⟨hle₀, hf₀⟩ := h₀_alm ℓ
    obtain ⟨hle₁, hf₁⟩ := h₁_alm ℓ
    by_cases hp₀ : 1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₀ r).1).sum
    · obtain ⟨r, _, hpos⟩ := exists_mem_of_sum_map_pos_nl hp₀
      obtain ⟨w, hw, hwp⟩ := exists_mem_of_listSumCnt_pos_nl hpos
      have hlm := val_containsLoanMut_iff_countLoanMut_pos_nl.mpr hwp
      have hnd := hdisj.2 ℓ (.inr ⟨r, .inl ⟨w, hw, val_containsLoan_of_containsLoanMut_nl hlm⟩⟩)
      have hsum₁ : (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₁ r).1).sum = 0 :=
        regions_sum_listSumCnt_eq_zero_nl regions fun r' _ x hx => by
          cases hc : x.countLoanMut ℓ with
          | zero => rfl
          | succ _ =>
            exfalso
            have hc' := val_containsLoan_of_containsLoanMut_nl ((val_containsLoanMut_iff_countLoanMut_pos_nl (v := x)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le _)))
            rw [not_absMap_containsLoan_imp_nl hnd.2 r' x hx] at hc'; cases hc'
      exact ⟨by omega, fun _ => hf₀ hp₀⟩
    · by_cases hp₁ : 1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A₁ r).1).sum
      · exact ⟨by omega, fun _ => hf₁ hp₁⟩
      · exact ⟨by omega, fun h => by omega⟩
  · rw [hsum_add]
    obtain ⟨hle₀, hf₀⟩ := h₀_alshr ℓ
    obtain ⟨hle₁, hf₁⟩ := h₁_alshr ℓ
    by_cases hp₀ : 1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₀ r).1).sum
    · obtain ⟨r, _, hpos⟩ := exists_mem_of_sum_map_pos_nl hp₀
      obtain ⟨w, hw, hwp⟩ := exists_mem_of_listSumCnt_pos_nl hpos
      have hls := Val.containsLoanShr_iff_countLoanShr_pos.mpr hwp
      have hnd := hdisj.2 ℓ (.inr ⟨r, .inl ⟨w, hw, val_containsLoan_of_containsLoanShr_nl hls⟩⟩)
      have hsum₁ : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₁ r).1).sum = 0 :=
        regions_sum_listSumCnt_eq_zero_nl regions fun r' _ x hx => by
          cases hc : x.countLoanShr ℓ with
          | zero => rfl
          | succ _ =>
            exfalso
            have hc' := val_containsLoan_of_containsLoanShr_nl ((Val.containsLoanShr_iff_countLoanShr_pos (v := x)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le _)))
            rw [not_absMap_containsLoan_imp_nl hnd.2 r' x hx] at hc'; cases hc'
      exact ⟨by omega, fun _ => hf₀ hp₀⟩
    · by_cases hp₁ : 1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A₁ r).1).sum
      · exact ⟨by omega, fun _ => hf₁ hp₁⟩
      · exact ⟨by omega, fun h => by omega⟩
  · by_cases hc₀ : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ
    · have hnd := hdisj.2 ℓ hc₀
      obtain ⟨τ_c, ha₀, hv₀, hbsr₀⟩ := h₀_canon ℓ
      refine ⟨τ_c, ?_, ?_, fun r w hw => ?_⟩
      · rw [hsum_add, ha₀, Nat.zero_add]
        exact regions_sum_listSumCnt_eq_zero_nl regions fun r _ w hw =>
          val_badLoanShrTy_eq_zero_of_containsLoan_false_nl τ_c (not_absMap_containsLoan_imp_nl hnd.2 r w hw)
      · simp [Val.badBorrowShrResTy, hv₀, val_badBorrowShrResTy_eq_zero_of_containsLoan_false_nl τ_c hnd.1]
      · rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact hbsr₀ r w hw₀
        · exact val_badBorrowShrResTy_eq_zero_of_containsLoan_false_nl τ_c (not_absMap_containsLoan_imp_nl hnd.2 r w hw₁)
    · have hv₀f : v₀.containsLoan ℓ = Bool.false := Bool.eq_false_iff.mpr fun h => hc₀ (.inl h)
      have ha₀f : ¬ AbsMap.containsLoan A₀ ℓ := fun h => hc₀ (.inr h)
      obtain ⟨τ_c, ha₁, hv₁, hbsr₁⟩ := h₁_canon ℓ
      refine ⟨τ_c, ?_, ?_, fun r w hw => ?_⟩
      · rw [hsum_add, ha₁, Nat.add_zero]
        exact regions_sum_listSumCnt_eq_zero_nl regions fun r _ w hw =>
          val_badLoanShrTy_eq_zero_of_containsLoan_false_nl τ_c (not_absMap_containsLoan_imp_nl ha₀f r w hw)
      · simp [Val.badBorrowShrResTy, hv₁, val_badBorrowShrResTy_eq_zero_of_containsLoan_false_nl τ_c hv₀f]
      · rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact val_badBorrowShrResTy_eq_zero_of_containsLoan_false_nl τ_c (not_absMap_containsLoan_imp_nl ha₀f r w hw₀)
        · exact hbsr₁ r w hw₁
  · rcases List.mem_append.mp hw₀ with h0₀ | h0₁ <;> rcases List.mem_append.mp hw₁ with h1₀ | h1₁
    · exact h₀_amix ℓ r₀ r₁ w₀ h0₀ w₁ h1₀ hs
    · have hnd := hdisj.2 ℓ (.inr ⟨r₀, .inl ⟨w₀, h0₀, val_containsLoan_of_containsLoanShr_nl hs⟩⟩)
      exact Bool.eq_false_iff.mpr fun hcm => by
        have hc := val_containsLoan_of_containsLoanMut_nl hcm
        rw [not_absMap_containsLoan_imp_nl hnd.2 r₁ w₁ h1₁] at hc; cases hc
    · exact Bool.eq_false_iff.mpr fun hcm => by
        have hnd := hdisj.2 ℓ (.inr ⟨r₁, .inl ⟨w₁, h1₀, val_containsLoan_of_containsLoanMut_nl hcm⟩⟩)
        have hc := val_containsLoan_of_containsLoanShr_nl hs
        rw [not_absMap_containsLoan_imp_nl hnd.2 r₀ w₀ h0₁] at hc; cases hc
    · exact h₁_amix ℓ r₀ r₁ w₀ h0₁ w₁ h1₁ hs

private theorem projOutWFInfo_sym_leaf_nl {Ω_n : State} {regions : List RegionVar}
    {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {σ : SymId}
    (hfresh : Ω_n.FreshSym σ) (hlshr : ∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0)
    (hlmut : ∀ ℓ, v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0)
    (henv : v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0)
    (hsym : ∀ σ', v_out.countSym σ' = if σ' == σ then 1 else 0)
    (hbm : ∀ ℓ, v_out.countBorrowMut ℓ = 0) (hfbor : ∀ ℓ, v_out.treeSum (fBorMut ℓ) = 0)
    (hbsr : ∀ ℓ τ_ref, v_out.badBorrowShrResTy ℓ τ_ref = 0)
    (ha_empty : ∀ r, (A_out r).1 = []) :
    (∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0) ∧
    (v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ', v_out.countSym σ' ≤ 1 ∧ (1 ≤ v_out.countSym σ' → Ω_n.FreshSym σ' ∧ ∀ r, listSumCnt (Val.countSym σ') (A_out r).1 = 0)) ∧
    (∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ ∀ r, listSumCnt (Val.countBorrowMut ℓ) (A_out r).1 = 0)) ∧
    (∀ ℓ, 1 ≤ v_out.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ r, ∀ w ∈ (A_out r).1, w.containsLoanShr ℓ = Bool.false) ∧
    (∀ r, ∀ w ∈ (A_out r).1,
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0) ∧
        (∀ ℓ', v_in.containsBorrowShrRes ℓ' = Bool.true →
          1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') (A_out r).1).sum))) ∧
    (∀ σ', (regions.map fun r => listSumCnt (Val.countSym σ') (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ') (A_out r).1).sum → Ω_n.FreshSym σ' ∧ v_out.containsSym σ' = Bool.false)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A_out r).1).sum = 0 ∧
      v_out.badBorrowShrResTy ℓ τ_c = 0 ∧
      (∀ r, ∀ w ∈ (A_out r).1, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ r₀ r₁, ∀ w₀ ∈ (A_out r₀).1, ∀ w₁ ∈ (A_out r₁).1,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false) :=
  ⟨hlshr, hlmut, henv,
   (fun σ' => ⟨by rw [hsym]; split <;> omega, fun hp => by
     rw [hsym] at hp
     by_cases he : σ' = σ
     · subst he; exact ⟨hfresh, fun r => by simp [ha_empty r, listSumCnt]⟩
     · simp [beq_false_of_ne he] at hp⟩),
   (fun ℓ => ⟨by rw [hbm]; exact Nat.zero_le _, fun hp => by rw [hbm] at hp; cases hp⟩),
   (fun ℓ hp => by rw [hfbor] at hp; cases hp),
   (fun r _ hw => by rw [ha_empty r] at hw; cases hw),
   (fun _ => ⟨by rw [regions_sum_listSumCnt_eq_zero_nl regions fun r _ _ hw => by rw [ha_empty r] at hw; cases hw]; exact Nat.zero_le _,
     fun hp => by rw [regions_sum_listSumCnt_eq_zero_nl regions fun r _ _ hw => by rw [ha_empty r] at hw; cases hw] at hp; cases hp⟩),
   (fun _ => ⟨by rw [regions_sum_listSumCnt_eq_zero_nl regions fun r _ _ hw => by rw [ha_empty r] at hw; cases hw]; exact Nat.zero_le _,
     fun hp => by rw [regions_sum_listSumCnt_eq_zero_nl regions fun r _ _ hw => by rw [ha_empty r] at hw; cases hw] at hp; cases hp⟩),
   (fun _ => ⟨by rw [regions_sum_listSumCnt_eq_zero_nl regions fun r _ _ hw => by rw [ha_empty r] at hw; cases hw]; exact Nat.zero_le _,
     fun hp => by rw [regions_sum_listSumCnt_eq_zero_nl regions fun r _ _ hw => by rw [ha_empty r] at hw; cases hw] at hp; cases hp⟩),
   (fun ℓ => ⟨.int, (regions_sum_listSumCnt_eq_zero_nl regions (cnt := Val.badLoanShrTy ℓ .int) (f := fun r => (A_out r).1) fun r _ _ hw => by rw [ha_empty r] at hw; cases hw), hbsr ℓ .int, fun r _ hw => by rw [ha_empty r] at hw; cases hw⟩),
   (fun _ r₀ _ _ hw => by rw [ha_empty r₀] at hw; cases hw)⟩

private theorem projOutWFInfo_mut_leaf_nl {Ω_n : State} {regions : List RegionVar} (hnd : regions.Nodup)
    {ρ : RegionVar} {τ : Ty} {σ : SymId} {ℓ₀ : Loan} {v_inner : Val}
    (hfreshSym : Ω_n.FreshSym σ) (hfreshLoan : Ω_n.FreshLoan ℓ₀)
    (hi_lshr : ∀ ℓ, v_inner.treeSum (fLoanShr ℓ) = 0)
    (hi_lmut : ∀ ℓ, v_inner.treeSum (fLoanMut ℓ) = 0 ∧ v_inner.countLoanMut ℓ = 0)
    (hi_env : v_inner.noStackedLoanShr = Bool.true ∧ v_inner.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_inner.badLoanShrTy ℓ τ_ref = 0)
    (hi_sym : ∀ σ', v_inner.countSym σ' = if σ' == σ then 1 else 0)
    (hi_bm : ∀ ℓ, v_inner.countBorrowMut ℓ = 0) (hi_fbor : ∀ ℓ, v_inner.treeSum (fBorMut ℓ) = 0)
    (hi_bsr : ∀ ℓ τ_ref, v_inner.badBorrowShrResTy ℓ τ_ref = 0) :
    (∀ ℓ, (Val.borrowMut ℓ₀ v_inner).treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, (Val.borrowMut ℓ₀ v_inner).treeSum (fLoanMut ℓ) = 0 ∧ (Val.borrowMut ℓ₀ v_inner).countLoanMut ℓ = 0) ∧
    ((Val.borrowMut ℓ₀ v_inner).noStackedLoanShr = Bool.true ∧ (Val.borrowMut ℓ₀ v_inner).isEnvVal = Bool.true ∧
      ∀ ℓ τ_ref, (Val.borrowMut ℓ₀ v_inner).badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ', (Val.borrowMut ℓ₀ v_inner).countSym σ' ≤ 1 ∧
      (1 ≤ (Val.borrowMut ℓ₀ v_inner).countSym σ' → Ω_n.FreshSym σ' ∧
        ∀ r, listSumCnt (Val.countSym σ') (if r == ρ then ([.loanMut ℓ₀ τ] : List Val) else []) = 0)) ∧
    (∀ ℓ, (Val.borrowMut ℓ₀ v_inner).countBorrowMut ℓ ≤ 1 ∧
      (1 ≤ (Val.borrowMut ℓ₀ v_inner).countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧
        ∀ r, listSumCnt (Val.countBorrowMut ℓ) (if r == ρ then ([.loanMut ℓ₀ τ] : List Val) else []) = 0)) ∧
    (∀ ℓ, 1 ≤ (Val.borrowMut ℓ₀ v_inner).treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧
      ∀ r, ∀ w ∈ (if r == ρ then ([.loanMut ℓ₀ τ] : List Val) else []), w.containsLoanShr ℓ = Bool.false) ∧
    (∀ r, ∀ w ∈ (if r == ρ then ([.loanMut ℓ₀ τ] : List Val) else []),
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0) ∧
        (∀ ℓ', v_in.containsBorrowShrRes ℓ' = Bool.true →
          1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') (if r == ρ then ([.loanMut ℓ₀ τ] : List Val) else [])).sum))) ∧
    (∀ σ', (regions.map fun r => listSumCnt (Val.countSym σ') (if r == ρ then ([.loanMut ℓ₀ τ] : List Val) else [])).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ') (if r == ρ then ([.loanMut ℓ₀ τ] : List Val) else [])).sum →
        Ω_n.FreshSym σ' ∧ (Val.borrowMut ℓ₀ v_inner).containsSym σ' = Bool.false)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (if r == ρ then ([.loanMut ℓ₀ τ] : List Val) else [])).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (if r == ρ then ([.loanMut ℓ₀ τ] : List Val) else [])).sum →
        Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (if r == ρ then ([.loanMut ℓ₀ τ] : List Val) else [])).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (if r == ρ then ([.loanMut ℓ₀ τ] : List Val) else [])).sum →
        Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (if r == ρ then ([.loanMut ℓ₀ τ] : List Val) else [])).sum = 0 ∧
      (Val.borrowMut ℓ₀ v_inner).badBorrowShrResTy ℓ τ_c = 0 ∧
      (∀ r, ∀ w ∈ (if r == ρ then ([.loanMut ℓ₀ τ] : List Val) else []), w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ r₀ r₁, ∀ w₀ ∈ (if r₀ == ρ then ([.loanMut ℓ₀ τ] : List Val) else []),
      ∀ w₁ ∈ (if r₁ == ρ then ([.loanMut ℓ₀ τ] : List Val) else []),
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false) :=
  ⟨(fun ℓ => by simpa [Val.treeSum, fLoanShr] using hi_lshr ℓ),
   (fun ℓ => ⟨by simpa [Val.treeSum, fLoanMut] using (hi_lmut ℓ).1, (hi_lmut ℓ).2⟩),
   ⟨hi_env.1, hi_env.2.1, fun ℓ τ_ref => hi_env.2.2 ℓ τ_ref⟩,
   (fun σ' => ⟨by simp only [Val.countSym, hi_sym]; split <;> omega, fun hp => by
     simp only [Val.countSym, hi_sym] at hp
     by_cases he : σ' = σ
     · subst he; exact ⟨hfreshSym, fun r => by split <;> simp [listSumCnt, Val.countSym]⟩
     · simp [beq_false_of_ne he] at hp⟩),
   (fun ℓ => ⟨by simp only [Val.countBorrowMut, hi_bm]; split <;> omega, fun hp => by
     simp only [Val.countBorrowMut, hi_bm] at hp
     by_cases he : ℓ = ℓ₀
     · subst he; exact ⟨hfreshLoan, fun r => by split <;> simp [listSumCnt, Val.countBorrowMut]⟩
     · simp [beq_false_of_ne he] at hp⟩),
   (fun ℓ hp => by
     simp only [Val.treeSum, fBorMut, hi_fbor, Nat.add_zero] at hp
     by_cases he : ℓ = ℓ₀
     · subst he; refine ⟨hfreshLoan, fun r w hw => ?_⟩
       split at hw
       · simp only [List.mem_singleton] at hw; subst hw; rfl
       · cases hw
     · simp [beq_false_of_ne he] at hp),
   (fun r w hw => by
     split at hw
     · simp only [List.mem_singleton] at hw; subst hw; exact .inl ⟨ℓ₀, τ, rfl, hfreshLoan⟩
     · cases hw),
   (fun _ => ⟨by rw [regions_sum_listSumCnt_eq_zero_nl regions (f := fun r => if r == ρ then [.loanMut ℓ₀ τ] else []) fun r _ w hw => by
     split at hw; simp only [List.mem_singleton] at hw; subst hw; rfl; cases hw]; exact Nat.zero_le _,
     fun hp => by rw [regions_sum_listSumCnt_eq_zero_nl regions (f := fun r => if r == ρ then [.loanMut ℓ₀ τ] else []) fun r _ w hw => by
       split at hw; simp only [List.mem_singleton] at hw; subst hw; rfl; cases hw] at hp; cases hp⟩),
   (fun ℓ => by
     have hfn : (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (if r == ρ then [.loanMut ℓ₀ τ] else [])).sum =
         (regions.map fun r => if r == ρ then (if ℓ == ℓ₀ then 1 else 0) else 0).sum := by
       congr 1; apply List.map_congr_left; intro r _; split <;> simp [listSumCnt, Val.countLoanMut]
     rw [hfn]
     refine ⟨Nat.le_trans (list_sum_ite_eq_le_one_nl ρ hnd _) (by split <;> omega), fun hp => ?_⟩
     rcases exists_mem_of_sum_map_pos_nl hp with ⟨r, _, hrp⟩
     split at hrp
     · by_cases he : ℓ = ℓ₀
       · subst he; exact hfreshLoan
       · simp [beq_false_of_ne he] at hrp
     · omega),
   (fun _ => ⟨by rw [regions_sum_listSumCnt_eq_zero_nl regions (f := fun r => if r == ρ then [.loanMut ℓ₀ τ] else []) fun r _ w hw => by
     split at hw; simp only [List.mem_singleton] at hw; subst hw; rfl; cases hw]; exact Nat.zero_le _,
     fun hp => by rw [regions_sum_listSumCnt_eq_zero_nl regions (f := fun r => if r == ρ then [.loanMut ℓ₀ τ] else []) fun r _ w hw => by
       split at hw; simp only [List.mem_singleton] at hw; subst hw; rfl; cases hw] at hp; cases hp⟩),
   (fun ℓ => ⟨.int, (regions_sum_listSumCnt_eq_zero_nl regions (cnt := Val.badLoanShrTy ℓ .int) (f := fun r => if r == ρ then [.loanMut ℓ₀ τ] else []) fun r _ w hw => by
     split at hw; simp only [List.mem_singleton] at hw; subst hw; rfl; cases hw), hi_bsr ℓ .int, fun r w hw => by
     split at hw
     · simp only [List.mem_singleton] at hw; subst hw; rfl
     · cases hw⟩),
   (fun ℓ r₀ _ w₀ hw₀ _ _ hs => by
     split at hw₀
     · simp only [List.mem_singleton] at hw₀; subst hw₀; simp [Val.containsLoanShr] at hs
     · cases hw₀)⟩

private theorem list_sum_map_pos_of_mem_pos_nl {α : Type} {f : α → Nat} {x : α} :
    ∀ {xs : List α}, x ∈ xs → 1 ≤ f x → 1 ≤ (xs.map f).sum
  | [], hm, _ => by cases hm
  | y :: ys, hm, hp => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · omega
    · have ih := list_sum_map_pos_of_mem_pos_nl htl hp; omega

private theorem projOutput_bsr_imp_lshr_pos_nl {Ω_n : State} {regions : List RegionVar} {ℓ : Loan} :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj},
      ProjOutput Ω_n τ v_out A_out → (∀ ρ ∈ τ.allRegions, ρ ∈ regions) →
      v_out.containsBorrowShrRes ℓ = Bool.true →
      1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum
  | _, _, _, .symbolic _ _, _, hc => by simp [Val.containsBorrowShrRes] at hc
  | _, _, _, .«mut» _ _ _, _, hc => by simp [Val.containsBorrowShrRes] at hc
  | _, _, _, .symProj _ _ _ _ _, _, hc => by simp [Val.containsBorrowShrRes] at hc
  | _, _, _, .pair h₀ h₁ _, hregs, hc => by
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
    dsimp only; simp only [listSumCnt_append_nl, list_map_add_sum_nl]
    rcases hc with hc₀ | hc₁
    · have := projOutput_bsr_imp_lshr_pos_nl h₀ (fun ρ hρ => hregs ρ (by simp [Ty.allRegions, hρ])) hc₀; omega
    · have := projOutput_bsr_imp_lshr_pos_nl h₁ (fun ρ hρ => hregs ρ (by simp [Ty.allRegions, hρ])) hc₁; omega
  | _, _, _, .shared (ρ := ρ) (ℓ := ℓ₀) _ _ _ _ _, hregs, hc => by
    simp only [Val.containsBorrowShrRes] at hc
    have hρ : ρ ∈ regions := hregs ρ (by simp [Ty.allRegions])
    exact list_sum_map_pos_of_mem_pos_nl hρ (by simp [listSumCnt, Val.countLoanShr, hc])
  | _, _, _, .sharedUnfold (ρ := ρ) (ℓ := ℓ₀) _ _ _ _ _, hregs, hc => by
    simp only [Val.containsBorrowShrRes] at hc
    have hρ : ρ ∈ regions := hregs ρ (by simp [Ty.allRegions])
    refine list_sum_map_pos_of_mem_pos_nl hρ ?_
    simp only [listSumCnt, List.map_append, List.sum_append, beq_self_eq_true, ↓reduceIte,
      List.map_cons, List.sum_cons, Val.countLoanShr, hc]
    omega

private theorem projOutput_ty_eqUpToRegions_nl {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → EqUpToRegions v.ty τ
  | _, _, _, .symbolic _ _ => EqUpToRegions.refl _
  | _, _, _, .pair h₀ h₁ _ => EqUpToRegions.pair (projOutput_ty_eqUpToRegions_nl h₀) (projOutput_ty_eqUpToRegions_nl h₁)
  | _, _, _, .shared _ _ _ _ _ => EqUpToRegions.ref _ _ (EqUpToRegions.refl _)
  | _, _, _, .sharedUnfold _ _ _ _ _ => EqUpToRegions.ref _ _ (EqUpToRegions.refl _)
  | _, _, _, .«mut» _ _ _ => EqUpToRegions.refMut _ _ (EqUpToRegions.refl _)
  | _, _, _, .symProj _ _ _ _ _ => EqUpToRegions.refl _

private theorem projOutput_canUnfoldShared_badInShared_nl {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      τ.canUnfoldShared = Bool.true → ProjOutput Ω τ v A →
      v.badInShared = 0 ∧ (∀ ℓ, v.countBorrowMut ℓ = 0)
  | _, _, _, _, .symbolic _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, hc, .pair h₀ h₁ _ => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
    have ⟨a0, b0⟩ := projOutput_canUnfoldShared_badInShared_nl hc.1 h₀
    have ⟨a1, b1⟩ := projOutput_canUnfoldShared_badInShared_nl hc.2 h₁
    exact ⟨by simp [Val.badInShared, a0, a1], fun ℓ => by simp [Val.countBorrowMut, b0 ℓ, b1 ℓ]⟩
  | _, _, _, _, .shared _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, _, .sharedUnfold _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, hc, .«mut» _ _ _ => by simp [Ty.canUnfoldShared] at hc
  | τ, _, _, hc, .symProj _ _ _ hhead _ => by
    cases τ <;> simp [Ty.isSymProjHead] at hhead <;> simp [Ty.canUnfoldShared] at hc

private theorem val_badLoanShrClean_eq_zero_of_lshr_zero_nl :
    ∀ {v : Val}, (∀ ℓ, v.treeSum (fLoanShr ℓ) = 0) → v.badLoanShrClean = 0 := by
  intro v; induction v with
  | loanShr ℓ u _ => intro h; have := h ℓ; simp [Val.treeSum, fLoanShr] at this
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    intro h; exact ih fun ℓ => by simpa [Val.treeSum, fLoanShr] using h ℓ
  | pair _ _ ih₀ ih₁ =>
    intro h
    have h0 := ih₀ fun ℓ => by have := h ℓ; simp only [Val.treeSum] at this; omega
    have h1 := ih₁ fun ℓ => by have := h ℓ; simp only [Val.treeSum] at this; omega
    simp [Val.badLoanShrClean, h0, h1]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => intro _; rfl

private theorem val_countBorrowShrRes_eq_zero_of_false_nl {ℓ : Loan} {v : Val}
    (h : v.containsBorrowShrRes ℓ = Bool.false) : v.countBorrowShrRes ℓ = 0 := by
  induction v with
  | borrowShr _ _ | borrowRes _ _ =>
    simp only [Val.containsBorrowShrRes] at h; simp [Val.countBorrowShrRes, h]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at h
    simp [Val.countBorrowShrRes, ih₀ h.1, ih₁ h.2]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ => rfl

private theorem ProjOutput.wfInfo_nl {Ω_n : State} {regions : List RegionVar} (hnd : regions.Nodup)
    {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω_n τ v_out A_out) (hregs : ∀ ρ ∈ τ.allRegions, ρ ∈ regions) :
    (∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0) ∧
    (v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ, v_out.countSym σ ≤ 1 ∧ (1 ≤ v_out.countSym σ → Ω_n.FreshSym σ ∧ ∀ r, listSumCnt (Val.countSym σ) (A_out r).1 = 0)) ∧
    (∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ ∀ r, listSumCnt (Val.countBorrowMut ℓ) (A_out r).1 = 0)) ∧
    (∀ ℓ, 1 ≤ v_out.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ r, ∀ w ∈ (A_out r).1, w.containsLoanShr ℓ = Bool.false) ∧
    (∀ r, ∀ w ∈ (A_out r).1,
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0) ∧
        (∀ ℓ', v_in.containsBorrowShrRes ℓ' = Bool.true →
          1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') (A_out r).1).sum))) ∧
    (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) (A_out r).1).sum → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A_out r).1).sum = 0 ∧
      v_out.badBorrowShrResTy ℓ τ_c = 0 ∧
      (∀ r, ∀ w ∈ (A_out r).1, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ r₀ r₁, ∀ w₀ ∈ (A_out r₀).1, ∀ w₁ ∈ (A_out r₁).1,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false) := by
  revert hregs
  induction h with
  | @symbolic τ σ _ hfresh =>
    intro _
    exact projOutWFInfo_sym_leaf_nl hfresh (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩)
      ⟨rfl, rfl, fun _ _ => rfl⟩ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  | pair _ _ hdisj ih₀ ih₁ =>
    intro hregs
    exact projOutWFInfo_pair_nl
      (ih₀ (fun ρ hρ => hregs ρ (by simp [Ty.allRegions, hρ])))
      (ih₁ (fun ρ hρ => hregs ρ (by simp [Ty.allRegions, hρ]))) hdisj
  | @shared ρ τ σ ℓ₀ hflat hfreshSym hfreshLoan _ _ =>
    intro _
    have hmk_sym : ∀ σ', (Val.mkSym σ τ).countSym σ' ≤ 1 ∧
        (1 ≤ (Val.mkSym σ τ).countSym σ' → σ' = σ) := fun σ' => by
      unfold Val.mkSym; split
      · simp only [Val.countSym]
        by_cases he : σ' = σ
        · subst he; simp
        · simp [beq_false_of_ne he]
      · simp only [Val.countSym]
        by_cases he : σ' = σ
        · subst he; simp
        · simp [beq_false_of_ne he]
    have hmk_lshr : ∀ ℓ, (Val.mkSym σ τ).countLoanShr ℓ = 0 := fun ℓ => by
      rw [← treeSum_fLoanShr_eq_countLoanShr_nl, Val.mkSym_treeSum_fLoanShr]
    have hmk_lm : ∀ ℓ, (Val.mkSym σ τ).countLoanMut ℓ = 0 := fun ℓ => by
      unfold Val.mkSym; split <;> rfl
    refine ⟨(fun _ => rfl), (fun _ => ⟨rfl, rfl⟩), ⟨rfl, rfl, fun _ _ => rfl⟩,
      (fun _ => ⟨by simp [Val.countSym], fun hp => by simp [Val.countSym] at hp⟩),
      (fun _ => ⟨by simp [Val.countBorrowMut], fun hp => by simp [Val.countBorrowMut] at hp⟩),
      (fun _ hp => by simp [Val.treeSum, fBorMut] at hp),
      (fun r w hw => by
        dsimp only at hw
        split at hw
        · simp only [List.mem_singleton] at hw; subst hw
          refine .inr ⟨ℓ₀, Val.mkSym σ τ, rfl, hfreshLoan, ?_, ?_, ?_, ?_⟩
          · unfold Val.mkSym; split <;> rfl
          · unfold Val.mkSym; split <;> rfl
          · intro _; unfold Val.mkSym; split <;> rfl
          · intro _; unfold Val.mkSym; split <;> simp [Val.containsBorrowShrRes]
        · cases hw),
      (fun σ' => by
        have hfn : (regions.map fun r => listSumCnt (Val.countSym σ') (if r == ρ then [.loanShr ℓ₀ (Val.mkSym σ τ)] else [])).sum =
            (regions.map fun r => if r == ρ then (Val.mkSym σ τ).countSym σ' else 0).sum := by
          congr 1; apply List.map_congr_left; intro r _; split <;> simp [listSumCnt, Val.countSym]
        rw [hfn]
        have hle := Nat.le_trans (list_sum_ite_eq_le_one_nl ρ hnd _) (hmk_sym σ').1
        refine ⟨hle, fun hp => ⟨?_, by simp [Val.containsSym]⟩⟩
        rcases exists_mem_of_sum_map_pos_nl hp with ⟨r, _, hrp⟩
        split at hrp
        · rw [(hmk_sym σ').2 hrp]; exact hfreshSym
        · omega),
      (fun ℓ => by
        have hz : regions.map (fun r => listSumCnt (Val.countLoanMut ℓ)
            (if r == ρ then [.loanShr ℓ₀ (Val.mkSym σ τ)] else [])) = regions.map (fun _ => 0) :=
          List.map_congr_left fun r _ => by split <;> simp [listSumCnt, Val.countLoanMut, hmk_lm]
        rw [hz, list_map_zero_sum_nl]; exact ⟨Nat.zero_le _, fun hp => by omega⟩),
      (fun ℓ => by
        have hfn : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ)
            (if r == ρ then [.loanShr ℓ₀ (Val.mkSym σ τ)] else [])).sum =
            (regions.map fun r => if r == ρ then (if ℓ == ℓ₀ then 1 else 0) else 0).sum := by
          congr 1; apply List.map_congr_left; intro r _; split
          · simp [listSumCnt, Val.countLoanShr, hmk_lshr]
          · rfl
        rw [hfn]
        refine ⟨Nat.le_trans (list_sum_ite_eq_le_one_nl ρ hnd _) (by split <;> omega), fun hp => ?_⟩
        rcases exists_mem_of_sum_map_pos_nl hp with ⟨r, _, hrp⟩
        split at hrp
        · by_cases he : ℓ = ℓ₀
          · subst he; exact hfreshLoan
          · simp [beq_false_of_ne he] at hrp
        · omega),
      (fun ℓ => by
        refine ⟨τ, regions_sum_listSumCnt_eq_zero_nl regions fun r _ w hw => ?_, ?_, fun r w hw => ?_⟩
        · dsimp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw
            simp only [Val.badLoanShrTy, Val.mkSym_ty, Val.mkSym_badLoanShrTy, Nat.add_zero]
            by_cases he : ℓ = ℓ₀
            · subst he; simp [EqUpToRegions.refl]
            · simp [beq_false_of_ne he]
          · cases hw
        · simp only [Val.badBorrowShrResTy]
          by_cases he : ℓ = ℓ₀
          · subst he; simp [EqUpToRegions.refl]
          · simp [beq_false_of_ne he]
        · dsimp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw
            simpa [Val.badBorrowShrResTy] using Val.mkSym_badBorrowShrResTy σ τ τ ℓ
          · cases hw),
      (fun ℓ r₀ r₁ w₀ hw₀ w₁ hw₁ _ => by
        dsimp only at hw₁
        split at hw₁
        · simp only [List.mem_singleton] at hw₁; subst hw₁
          exact Bool.eq_false_iff.mpr fun hm => by
            have h1 := hmk_lm ℓ
            have h2 := (val_containsLoanMut_iff_countLoanMut_pos_nl (v := Val.loanShr ℓ₀ (Val.mkSym σ τ))).mp hm
            simp only [Val.countLoanMut] at h2; omega
        · cases hw₁)⟩
  | @sharedUnfold ρ τ ℓ₀ v_in A_in _ hunf hfreshLoan hinner hdisjLoan ih =>
    intro hregs
    have hregs_in : ∀ ρ' ∈ τ.allRegions, ρ' ∈ regions := fun ρ' hρ' => hregs ρ' (by simp [Ty.allRegions, hρ'])
    obtain ⟨hih_lshr, hih_lmut, hih_env, hih_sym, hih_bm, hih_fbor, hih_avals, hih_asym, hih_alm,
      hih_alshr, hih_canon, hih_amix⟩ := ih hregs_in
    obtain ⟨hbad_in, hbm_in⟩ := projOutput_canUnfoldShared_badInShared_nl hunf hinner
    have hv_clean : v_in.badLoanShrClean = 0 := val_badLoanShrClean_eq_zero_of_lshr_zero_nl hih_lshr
    have hv_outer : v_in.outerLoanShr?.isNone = Bool.true :=
      Val.outerLoanShr?_isNone_iff.mpr fun ℓ' w' h => by
        have ht := hih_lshr ℓ'; rw [h] at ht; simp [Val.treeSum, fLoanShr] at ht
    have hv_lshr_z : ∀ ℓ', v_in.countLoanShr ℓ' = 0 := fun ℓ' => by
      rw [← treeSum_fLoanShr_eq_countLoanShr_nl]; exact hih_lshr ℓ'
    have hsum_add : ∀ (cnt : Val → Nat),
        (regions.map fun r => listSumCnt cnt ((if r == ρ then [.loanShr ℓ₀ v_in] else []) ++ (A_in r).1)).sum =
        (regions.map fun r => if r == ρ then cnt (.loanShr ℓ₀ v_in) else 0).sum +
        (regions.map fun r => listSumCnt cnt (A_in r).1).sum := fun cnt => by
      simp only [listSumCnt_append_nl, list_map_add_sum_nl]
      congr 1; congr 1; apply List.map_congr_left; intro r _
      split <;> simp [listSumCnt]
    refine ⟨(fun _ => rfl), (fun _ => ⟨rfl, rfl⟩), ⟨rfl, rfl, fun _ _ => rfl⟩,
      (fun _ => ⟨by simp [Val.countSym], fun hp => by simp [Val.countSym] at hp⟩),
      (fun _ => ⟨by simp [Val.countBorrowMut], fun hp => by simp [Val.countBorrowMut] at hp⟩),
      (fun _ hp => by simp [Val.treeSum, fBorMut] at hp),
      (fun r w hw => by
        rcases List.mem_append.mp hw with hw_l | hw_in
        · split at hw_l
          · simp only [List.mem_singleton] at hw_l; subst hw_l
            refine .inr ⟨ℓ₀, v_in, rfl, hfreshLoan,
              by simp [Val.noStackedLoanShr, hv_outer, hih_env.1],
              by simp [Val.badLoanShrClean, hbad_in, hv_clean],
              hbm_in, fun ℓ' hc => ?_⟩
            have hs := projOutput_bsr_imp_lshr_pos_nl hinner hregs_in hc
            rw [hsum_add]; omega
          · cases hw_l
        · rcases hih_avals r w hw_in with hlm | ⟨ℓ', v', hw', hfr, hnstk, hcl, hbm, hbsr⟩
          · exact .inl hlm
          · exact .inr ⟨ℓ', v', hw', hfr, hnstk, hcl, hbm, fun ℓ₁ hc => by
              have hs := hbsr ℓ₁ hc; rw [hsum_add]; omega⟩),
      (fun σ' => by
        rw [hsum_add]
        obtain ⟨hle_v, hf_v⟩ := hih_sym σ'
        obtain ⟨hle_a, hf_a⟩ := hih_asym σ'
        by_cases hp_v : 1 ≤ v_in.countSym σ'
        · obtain ⟨hfr, ha0⟩ := hf_v hp_v
          have hsum_in : (regions.map fun r => listSumCnt (Val.countSym σ') (A_in r).1).sum = 0 :=
            regions_sum_listSumCnt_eq_zero_nl regions fun r _ w hw =>
              listSumCnt_mem_eq_zero_nl (ha0 r) w hw
          have hle1 : (regions.map fun r => if r == ρ then (Val.loanShr ℓ₀ v_in).countSym σ' else 0).sum ≤ 1 := by
            have hle_ite := list_sum_ite_eq_le_one_nl ρ hnd (Val.countSym σ' (Val.loanShr ℓ₀ v_in))
            have hcnt : (Val.loanShr ℓ₀ v_in).countSym σ' = v_in.countSym σ' := rfl
            omega
          exact ⟨by omega, fun _ => ⟨hfr, rfl⟩⟩
        · have hz_v : (Val.loanShr ℓ₀ v_in).countSym σ' = 0 := by
            dsimp only [Val.countSym]; omega
          have hz_sum : (regions.map fun r => if r == ρ then (Val.loanShr ℓ₀ v_in).countSym σ' else 0).sum = 0 :=
            regions_sum_listSumCnt_eq_zero_nl regions (cnt := fun _ => 0) (f := fun _ => []) (fun _ _ _ _ => rfl) |> fun _ => by
              have hz' : (regions.map fun r => if r == ρ then (Val.loanShr ℓ₀ v_in).countSym σ' else 0) =
                  regions.map (fun _ => 0) :=
                List.map_congr_left fun r _ => by split <;> simp [hz_v]
              rw [hz', list_map_zero_sum_nl]
          rw [hz_sum, Nat.zero_add]
          exact ⟨hle_a, fun hp => ⟨(hf_a hp).1, rfl⟩⟩),
      (fun ℓ => by
        rw [hsum_add]
        have hz' : (regions.map fun r => if r == ρ then (Val.loanShr ℓ₀ v_in).countLoanMut ℓ else 0) =
            regions.map (fun _ => 0) :=
          List.map_congr_left fun r _ => by
            split
            · exact (hih_lmut ℓ).2
            · rfl
        rw [hz', list_map_zero_sum_nl, Nat.zero_add]
        exact hih_alm ℓ),
      (fun ℓ => by
        rw [hsum_add]
        by_cases he : ℓ = ℓ₀
        · subst he
          have hsum_in : (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_in r).1).sum = 0 :=
            regions_sum_listSumCnt_eq_zero_nl regions fun r _ w hw => by
              have hnl := not_absMap_containsLoan_imp_nl hdisjLoan.2 r w hw
              cases hc : w.countLoanShr ℓ with
              | zero => rfl
              | succ k =>
                have := val_containsLoan_of_containsLoanShr_nl
                  ((Val.containsLoanShr_iff_countLoanShr_pos (v := w)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k)))
                rw [hnl] at this; cases this
          have hle1 : (regions.map fun r => if r == ρ then (Val.loanShr ℓ v_in).countLoanShr ℓ else 0).sum ≤ 1 := by
            have hcnt : (Val.loanShr ℓ v_in).countLoanShr ℓ = 1 := by
              simp [Val.countLoanShr, hv_lshr_z ℓ]
            simpa [hcnt] using list_sum_ite_eq_le_one_nl ρ hnd 1
          exact ⟨by omega, fun _ => hfreshLoan⟩
        · have hz' : (regions.map fun r => if r == ρ then (Val.loanShr ℓ₀ v_in).countLoanShr ℓ else 0) =
              regions.map (fun _ => 0) :=
            List.map_congr_left fun r _ => by
              split
              · simp [Val.countLoanShr, beq_false_of_ne he, hv_lshr_z ℓ]
              · rfl
          rw [hz', list_map_zero_sum_nl, Nat.zero_add]
          exact hih_alshr ℓ),
      (fun ℓ => by
        by_cases he : ℓ = ℓ₀
        · subst he
          refine ⟨τ, ?_, ?_, fun r w hw => ?_⟩
          · rw [hsum_add]
            have hz1 : (regions.map fun r => if r == ρ then (Val.loanShr ℓ v_in).badLoanShrTy ℓ τ else 0) =
                regions.map (fun _ => 0) :=
              List.map_congr_left fun r _ => by
                split
                · simp [Val.badLoanShrTy, decide_eq_true (projOutput_ty_eqUpToRegions_nl hinner),
                    hih_env.2.2 ℓ τ]
                · rfl
            have hz2 : (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ) (A_in r).1).sum = 0 :=
              regions_sum_listSumCnt_eq_zero_nl regions fun r _ w hw =>
                val_badLoanShrTy_eq_zero_of_containsLoan_false_nl τ (not_absMap_containsLoan_imp_nl hdisjLoan.2 r w hw)
            rw [hz1, list_map_zero_sum_nl, hz2]
          · simp [Val.badBorrowShrResTy, EqUpToRegions.refl]
          · rcases List.mem_append.mp hw with hw_l | hw_in
            · split at hw_l
              · simp only [List.mem_singleton] at hw_l; subst hw_l
                change v_in.badBorrowShrResTy ℓ τ = 0
                exact val_badBorrowShrResTy_eq_zero_of_containsLoan_false_nl τ hdisjLoan.1
              · cases hw_l
            · exact val_badBorrowShrResTy_eq_zero_of_containsLoan_false_nl τ
                (not_absMap_containsLoan_imp_nl hdisjLoan.2 r w hw_in)
        · obtain ⟨τ_c, ha_in, hv_in, hbsr_in⟩ := hih_canon ℓ
          refine ⟨τ_c, ?_, ?_, fun r w hw => ?_⟩
          · rw [hsum_add]
            have hz1 : (regions.map fun r => if r == ρ then (Val.loanShr ℓ₀ v_in).badLoanShrTy ℓ τ_c else 0) =
                regions.map (fun _ => 0) :=
              List.map_congr_left fun r _ => by
                split
                · simp [Val.badLoanShrTy, beq_false_of_ne he, hih_env.2.2 ℓ τ_c]
                · rfl
            rw [hz1, list_map_zero_sum_nl, Nat.zero_add, ha_in]
          · simp [Val.badBorrowShrResTy, beq_false_of_ne he]
          · rcases List.mem_append.mp hw with hw_l | hw_in
            · split at hw_l
              · simp only [List.mem_singleton] at hw_l; subst hw_l; exact hv_in
              · cases hw_l
            · exact hbsr_in r w hw_in),
      (fun ℓ r₀ r₁ w₀ hw₀ w₁ hw₁ hs => by
        rcases List.mem_append.mp hw₁ with hw₁_l | hw₁_in
        · split at hw₁_l
          · simp only [List.mem_singleton] at hw₁_l; subst hw₁_l
            exact Bool.eq_false_iff.mpr fun hm => by
              have h1 := (hih_lmut ℓ).2
              have h2 := (val_containsLoanMut_iff_countLoanMut_pos_nl (v := Val.loanShr ℓ₀ v_in)).mp hm
              simp only [Val.countLoanMut] at h2; omega
          · cases hw₁_l
        · rcases List.mem_append.mp hw₀ with hw₀_l | hw₀_in
          · split at hw₀_l
            · simp only [List.mem_singleton] at hw₀_l; subst hw₀_l
              have he : ℓ = ℓ₀ := by
                simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hs
                rcases hs with rfl | h_in
                · rfl
                · exfalso
                  have hp := Val.containsLoanShr_iff_countLoanShr_pos.mp h_in
                  have hz := hv_lshr_z ℓ; omega
              subst he
              exact Bool.eq_false_iff.mpr fun hm => by
                have hc := val_containsLoan_of_containsLoanMut_nl hm
                rw [not_absMap_containsLoan_imp_nl hdisjLoan.2 r₁ w₁ hw₁_in] at hc; cases hc
            · cases hw₀_l
          · exact hih_amix ℓ r₀ r₁ w₀ hw₀_in w₁ hw₁_in hs)⟩
  | @«mut» ρ τ σ ℓ₀ _ hfreshSym hfreshLoan =>
    intro _
    exact projOutWFInfo_mut_leaf_nl hnd hfreshSym hfreshLoan
      (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) ⟨rfl, rfl, fun _ _ => rfl⟩
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  | @symProj τ σ _ _ hfresh _ _ =>
    intro _
    exact projOutWFInfo_sym_leaf_nl hfresh (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩)
      ⟨rfl, rfl, fun _ _ => rfl⟩ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun r => by split <;> rfl)

private theorem ProjOutputNested.wfInfo_nl {Ω_n : State} {regions : List RegionVar} (hnd : regions.Nodup)
    {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω_n τ v_out A_out P_out) (hregs : ∀ ρ ∈ τ.allRegions, ρ ∈ regions) :
    (∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0) ∧
    (v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ, v_out.countSym σ ≤ 1 ∧ (1 ≤ v_out.countSym σ → Ω_n.FreshSym σ ∧ ∀ r, listSumCnt (Val.countSym σ) (A_out r).1 = 0)) ∧
    (∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ ∀ r, listSumCnt (Val.countBorrowMut ℓ) (A_out r).1 = 0)) ∧
    (∀ ℓ, 1 ≤ v_out.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ r, ∀ w ∈ (A_out r).1, w.containsLoanShr ℓ = Bool.false) ∧
    (∀ r, ∀ w ∈ (A_out r).1,
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0) ∧
        (∀ ℓ', v_in.containsBorrowShrRes ℓ' = Bool.true →
          1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') (A_out r).1).sum))) ∧
    (∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) (A_out r).1).sum → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A_out r).1).sum = 0 ∧
      v_out.badBorrowShrResTy ℓ τ_c = 0 ∧
      (∀ r, ∀ w ∈ (A_out r).1, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ r₀ r₁, ∀ w₀ ∈ (A_out r₀).1, ∀ w₁ ∈ (A_out r₁).1,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false) := by
  revert hregs
  induction h with
  | base hb => exact fun hregs => ProjOutput.wfInfo_nl hnd hb hregs
  | pair _ _ hdisj ih₀ ih₁ =>
    intro hregs
    refine projOutWFInfo_pair_nl
      (ih₀ (fun ρ hρ => hregs ρ (by simp [Ty.allRegions, hρ])))
      (ih₁ (fun ρ hρ => hregs ρ (by simp [Ty.allRegions, hρ])))
      ⟨fun σ hc => ?_, fun ℓ hc => ?_⟩
    · have hnd' := hdisj.1 σ (hc.imp id Or.inl)
      exact ⟨hnd'.1, hnd'.2.1⟩
    · have hnd' := hdisj.2 ℓ (hc.imp id Or.inl)
      exact ⟨hnd'.1, hnd'.2.1⟩
  | @refMutNested ρ' τ_in ℓ₀ σ _ _ _ hfreshLoan hfreshSym _ =>
    intro _
    exact projOutWFInfo_mut_leaf_nl hnd hfreshSym hfreshLoan
      (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) ⟨rfl, rfl, fun _ _ => rfl⟩
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

private theorem list_findSome?_eq_some_nl {α β : Type} {f : α → Option β} {b : β} :
    ∀ {xs : List α}, xs.findSome? f = some b → ∃ x ∈ xs, f x = some b
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.findSome?] at h
    cases hx : f x with
    | some y =>
      rw [hx] at h; cases h; exact ⟨x, .head _, hx⟩
    | none =>
      rw [hx] at h
      obtain ⟨y, hy, hfy⟩ := list_findSome?_eq_some_nl h
      exact ⟨y, .tail _ hy, hfy⟩

private theorem val_badBorrowShrResTy_le_of_findSharedLoan?_nl (ℓ : Loan) (τ_ref : Ty) (ℓ' : Loan) :
    ∀ {v w : Val}, v.findSharedLoan? ℓ' = some w →
      w.badBorrowShrResTy ℓ τ_ref ≤ v.badBorrowShrResTy ℓ τ_ref := by
  intro v w h
  induction v generalizing w with
  | loanShr ℓ₀ u ih =>
    dsimp only [Val.findSharedLoan?, Val.badBorrowShrResTy] at h ⊢
    by_cases hb : ℓ₀ == ℓ'
    · simp only [hb, ↓reduceIte] at h; cases h; exact Nat.le_refl _
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h; exact ih h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [Val.findSharedLoan?, Val.badBorrowShrResTy] at h ⊢
    cases h0 : v₀.findSharedLoan? ℓ' with
    | some w₀ =>
      rw [h0] at h; cases h
      have hle := ih₀ h0; omega
    | none =>
      rw [h0] at h
      have hle := ih₁ h; omega
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => simp [Val.findSharedLoan?] at h

private theorem isZeroOf_badBorrowShrResTy_of_findSharedLoanVal?_nl
    {Ω : State} {ℓ ℓ' : Loan} {τ_ref : Ty} {w : Val}
    (hz : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω) (hfind : Ω.findSharedLoanVal? ℓ' = some w) :
    w.badBorrowShrResTy ℓ τ_ref = 0 := by
  dsimp only [State.findSharedLoanVal?] at hfind
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ') with
  | some w' =>
    rw [henv] at hfind; cases hfind
    obtain ⟨⟨id, z⟩, hmem, hfz⟩ := list_findSome?_eq_some_nl henv
    have hget : Ω id = some z :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := z)).mp hmem
    have hzz := hz.1 id z hget
    have hle := val_badBorrowShrResTy_le_of_findSharedLoan?_nl ℓ τ_ref ℓ' hfz
    omega
  | none =>
    rw [henv] at hfind
    obtain ⟨A, hA, hfa⟩ := list_findSome?_eq_some_nl hfind
    obtain ⟨z, hz_m, hfz⟩ := list_findSome?_eq_some_nl hfa
    have hzz := absSumCnt_mem_eq_zero_nl hz.2 A hA z hz_m
    have hle := val_badBorrowShrResTy_le_of_findSharedLoan?_nl ℓ τ_ref ℓ' hfz
    omega

private theorem projInput_vals_kinds_nl {Ω : State} {r : RegionVar}
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω r v τ vals projs) :
    ∀ w ∈ vals, (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) := by
  induction h with
  | ignore _ | symProj _ _ _ _ _ => intro _ hw; cases hw
  | @shared ℓ' τ' hnoBor =>
    intro w hw; simp only [List.mem_singleton] at hw; subst hw
    exact .inr ⟨ℓ', τ', rfl, Ty.flatMut_of_hasBorrows_false hnoBor⟩
  | @sharedOpaque ℓ' ρ_b τ_b τ_in _ hflat _ _ _ =>
    intro w hw; split at hw
    · simp only [List.mem_singleton] at hw; subst hw; exact .inr ⟨ℓ', τ_in, rfl, hflat⟩
    · cases hw
  | @sharedNested ℓ' ρ_b τ_b τ_in _ _ _ _ hunf _ _ _ ih =>
    intro w hw
    rcases List.mem_append.mp hw with hw_l | hw_r
    · split at hw_l
      · simp only [List.mem_singleton] at hw_l; subst hw_l
        exact .inr ⟨ℓ', τ_in, rfl, Ty.canUnfoldShared_flatMut hunf⟩
      · cases hw_l
    · exact ih w hw_r
  | @«mut» ℓ' _ τ' _ =>
    intro w hw; simp only [List.mem_singleton] at hw; subst hw; exact .inl ⟨ℓ', τ', rfl⟩
  | pair _ _ ih₀ ih₁ =>
    intro w hw; rcases List.mem_append.mp hw with h0 | h1
    · exact ih₀ w h0
    · exact ih₁ w h1
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih

private theorem projInput_badBorrowShrResTy_zero_nl {Ω : State} {r : RegionVar}
    {ℓ : Loan} {τ_ref : Ty} (hΩ : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω) :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs →
      v.badBorrowShrResTy ℓ τ_ref = 0 → ∀ w ∈ vals, w.badBorrowShrResTy ℓ τ_ref = 0 := by
  intro v τ vals projs h hv
  induction h with
  | ignore _ | symProj _ _ _ _ _ => intro _ hw; cases hw
  | @shared ℓ' τ' _ =>
    intro w hw; simp only [List.mem_singleton] at hw; subst hw; exact hv
  | @sharedOpaque ℓ' ρ_b τ_b τ_in _ _ _ heq _ =>
    intro w hw; split at hw
    · simp only [List.mem_singleton] at hw; subst hw
      simp only [Val.badBorrowShrResTy] at hv ⊢
      by_cases hℓ : (ℓ == ℓ') = Bool.true
      · simp only [hℓ, Bool.true_and] at hv ⊢
        cases hdec : decide (EqUpToRegions τ_b τ_ref)
        · simp [hdec] at hv
        · simp [decide_eq_true (EqUpToRegions.trans heq.symm (of_decide_eq_true hdec))]
      · simp [Bool.eq_false_iff.mpr hℓ]
    · cases hw
  | @sharedNested ℓ' ρ_b τ_b τ_in v_shr _ _ _ _ heq hfind _ ih =>
    intro w hw
    rcases List.mem_append.mp hw with hw_l | hw_r
    · split at hw_l
      · simp only [List.mem_singleton] at hw_l; subst hw_l
        simp only [Val.badBorrowShrResTy] at hv ⊢
        by_cases hℓ : (ℓ == ℓ') = Bool.true
        · simp only [hℓ, Bool.true_and] at hv ⊢
          cases hdec : decide (EqUpToRegions τ_b τ_ref)
          · simp [hdec] at hv
          · simp [decide_eq_true (EqUpToRegions.trans heq.symm (of_decide_eq_true hdec))]
        · simp [Bool.eq_false_iff.mpr hℓ]
      · cases hw_l
    · exact ih (isZeroOf_badBorrowShrResTy_of_findSharedLoanVal?_nl hΩ hfind) w hw_r
  | @«mut» ℓ' _ τ' _ =>
    intro w hw; simp only [List.mem_singleton] at hw; subst hw; rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.badBorrowShrResTy] at hv
    intro w hw; rcases List.mem_append.mp hw with h0 | h1
    · exact ih₀ (by omega) w h0
    · exact ih₁ (by omega) w h1
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih hv

private theorem projInputNested_vals_kinds_nl {Ω : State} {r : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω r allowAny v τ dir nest projs pipe) :
    ∀ w ∈ dir ++ nest, (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) := by
  induction h with
  | base hb => simpa using projInput_vals_kinds_nl hb
  | symProjInner _ _ _ _ => intro _ hw; cases hw
  | pair _ _ ih₀ ih₁ =>
    intro w hw
    rcases List.mem_append.mp hw with h0 | h0 <;> rcases List.mem_append.mp h0 with ha | hb
    · exact ih₀ w (List.mem_append_left _ ha)
    · exact ih₁ w (List.mem_append_left _ hb)
    · exact ih₀ w (List.mem_append_right _ ha)
    · exact ih₁ w (List.mem_append_right _ hb)
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | @mutNested _ ℓ' v_in ρ' τ_in _ _ _ _ _ _ _ _ ih =>
    intro w hw
    split at hw
    · simp only [List.mem_append, List.mem_singleton, List.mem_nil_iff, _root_.or_false] at hw
      subst hw; exact .inl ⟨ℓ', τ_in, rfl⟩
    · simp only [List.nil_append] at hw; exact ih w hw

private theorem projInputNested_badBorrowShrResTy_zero_nl {Ω : State} {r : RegionVar}
    {ℓ : Loan} {τ_ref : Ty} (hΩ : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω) :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      v.badBorrowShrResTy ℓ τ_ref = 0 → ∀ w ∈ dir ++ nest, w.badBorrowShrResTy ℓ τ_ref = 0 := by
  intro allowAny v τ dir nest projs pipe h hv
  induction h with
  | base hb =>
    simpa using projInput_badBorrowShrResTy_zero_nl hΩ hb hv
  | symProjInner _ _ _ _ => intro _ hw; cases hw
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.badBorrowShrResTy] at hv
    intro w hw
    rcases List.mem_append.mp hw with h0 | h0 <;> rcases List.mem_append.mp h0 with ha | hb
    · exact ih₀ (by omega) w (List.mem_append_left _ ha)
    · exact ih₁ (by omega) w (List.mem_append_left _ hb)
    · exact ih₀ (by omega) w (List.mem_append_right _ ha)
    · exact ih₁ (by omega) w (List.mem_append_right _ hb)
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih hv
  | @mutNested _ ℓ' v_in ρ' τ_in _ _ _ _ _ _ _ _ ih =>
    intro w hw
    split at hw
    · simp only [List.mem_append, List.mem_singleton, List.mem_nil_iff, _root_.or_false] at hw
      subst hw; rfl
    · simp only [List.nil_append] at hw
      exact ih (by simpa [Val.badBorrowShrResTy] using hv) w hw

private theorem projInputs_vals_kinds_nl {Ω : State} {r : RegionVar}
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs Ω r vs τs vals projs) :
    ∀ w ∈ vals, (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) := by
  induction h with
  | nil => intro _ hw; cases hw
  | cons hh _ ih =>
    intro w hw; rcases List.mem_append.mp hw with h0 | h1
    · exact projInput_vals_kinds_nl hh w h0
    · exact ih w h1

private theorem projInputs_badBorrowShrResTy_zero_nl {Ω : State} {r : RegionVar}
    {ℓ : Loan} {τ_ref : Ty} (hΩ : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω) :
    ∀ {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj},
      ProjInputs Ω r vs τs vals projs →
      (∀ v ∈ vs, v.badBorrowShrResTy ℓ τ_ref = 0) → ∀ w ∈ vals, w.badBorrowShrResTy ℓ τ_ref = 0 := by
  intro vs τs vals projs h hvs
  induction h with
  | nil => intro _ hw; cases hw
  | cons hh _ ih =>
    intro w hw; rcases List.mem_append.mp hw with h0 | h1
    · exact projInput_badBorrowShrResTy_zero_nl hΩ hh (hvs _ (.head _)) w h0
    · exact ih (fun v hv => hvs v (.tail _ hv)) w h1

private theorem projInputsNested_vals_kinds_nl {Ω : State} {r : RegionVar}
    {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsNested Ω r vs τs dir nest projs pipe) :
    ∀ w ∈ dir ++ nest, (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) := by
  induction h with
  | nil => intro _ hw; cases hw
  | cons hh _ ih =>
    intro w hw
    rcases List.mem_append.mp hw with h0 | h0 <;> rcases List.mem_append.mp h0 with ha | hb
    · exact projInputNested_vals_kinds_nl hh w (List.mem_append_left _ ha)
    · exact ih w (List.mem_append_left _ hb)
    · exact projInputNested_vals_kinds_nl hh w (List.mem_append_right _ ha)
    · exact ih w (List.mem_append_right _ hb)

private theorem projInputsNested_badBorrowShrResTy_zero_nl {Ω : State} {r : RegionVar}
    {ℓ : Loan} {τ_ref : Ty} (hΩ : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω) :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      (∀ v ∈ vs, v.badBorrowShrResTy ℓ τ_ref = 0) →
      ∀ w ∈ dir ++ nest, w.badBorrowShrResTy ℓ τ_ref = 0 := by
  intro vs τs dir nest projs pipe h hvs
  induction h with
  | nil => intro _ hw; cases hw
  | cons hh _ ih =>
    intro w hw
    rcases List.mem_append.mp hw with h0 | h0 <;> rcases List.mem_append.mp h0 with ha | hb
    · exact projInputNested_badBorrowShrResTy_zero_nl hΩ hh (hvs _ (.head _)) w (List.mem_append_left _ ha)
    · exact ih (fun v hv => hvs v (.tail _ hv)) w (List.mem_append_left _ hb)
    · exact projInputNested_badBorrowShrResTy_zero_nl hΩ hh (hvs _ (.head _)) w (List.mem_append_right _ ha)
    · exact ih (fun v hv => hvs v (.tail _ hv)) w (List.mem_append_right _ hb)

private theorem projOutputNested_bsr_imp_lshr_pos_nl {Ω_n : State} {regions : List RegionVar} {ℓ : Loan} :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj},
      ProjOutputNested Ω_n τ v_out A_out P_out → (∀ ρ ∈ τ.allRegions, ρ ∈ regions) →
      v_out.containsBorrowShrRes ℓ = Bool.true →
      1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum
  | _, _, _, _, .base h, hregs, hc => projOutput_bsr_imp_lshr_pos_nl h hregs hc
  | _, _, _, _, .pair h₀ h₁ _, hregs, hc => by
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
    dsimp only; simp only [listSumCnt_append_nl, list_map_add_sum_nl]
    rcases hc with hc₀ | hc₁
    · have := projOutputNested_bsr_imp_lshr_pos_nl h₀ (fun ρ hρ => hregs ρ (by simp [Ty.allRegions, hρ])) hc₀; omega
    · have := projOutputNested_bsr_imp_lshr_pos_nl h₁ (fun ρ hρ => hregs ρ (by simp [Ty.allRegions, hρ])) hc₁; omega
  | _, _, _, _, .refMutNested _ _ _ _ _ _, _, hc => by simp [Val.containsBorrowShrRes] at hc

private theorem absSumCnt_zip_regions_nl (cnt : Val → Nat) (f : RegionVar → List Val) (g : RegionVar → List AbsProj)
    (noPureShr : Bool := Bool.false) :
    ∀ {absIds : List AbsId} {regions : List RegionVar}, absIds.length = regions.length →
      absSumCnt cnt ((absIds.zip regions).map fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := f ρ, projs := g ρ, noPureShr := noPureShr }) =
      (regions.map fun ρ => listSumCnt cnt (f ρ)).sum
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | _ :: bs, r :: rs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.zip_cons_cons, List.map_cons, absSumCnt, List.sum_cons]
    have ih := absSumCnt_zip_regions_nl cnt f g noPureShr h
    dsimp only [absSumCnt] at ih; omega

private theorem absSumCnt_flatMap_nl (cnt : Val → Nat) (f : RegionVar → List Val)
    (g : RegionVar → List RegionAbs)
    (hg : ∀ r, absSumCnt cnt (g r) = listSumCnt cnt (f r)) :
    ∀ xs : List RegionVar, absSumCnt cnt (xs.flatMap g) = (xs.map fun r => listSumCnt cnt (f r)).sum
  | [] => rfl
  | r :: rs => by
    simp only [List.flatMap_cons, absSumCnt, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have h1 := hg r
    have h2 := absSumCnt_flatMap_nl cnt f g hg rs
    dsimp only [absSumCnt] at h1 h2; omega

private theorem absSumCnt_buildNestedAbsList_nl (cnt : Val → Nat)
    (regions nestedInner : List RegionVar) (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar) (pipeProjs : RegionVar → List AbsProj)
    (f : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy := fun _ => [])
    (mainChildTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
    (noPureShr : Bool := Bool.false) :
    absSumCnt cnt (buildNestedAbsList regions nestedInner absIds pipeIds outerOf (fun _ => []) pipeProjs f mainProjs
      pipeChildTys mainChildTys noPureShr) =
      (regions.map fun ρ => listSumCnt cnt (f ρ)).sum := by
  exact absSumCnt_flatMap_nl cnt f _ (fun r => by split <;> simp [absSumCnt, listSumCnt]) regions

private theorem a_in_kind_zero_counts_nl {w : Val}
    (h : (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨ (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true)) :
    (∀ σ, w.countSym σ = 0) ∧ (∀ ℓ, w.countLoanMut ℓ = 0) ∧
    (∀ ℓ, w.countLoanShr ℓ = 0) ∧ (∀ ℓ τ_ref, w.badLoanShrTy ℓ τ_ref = 0) := by
  rcases h with ⟨ℓ', τ', rfl⟩ | ⟨ℓ', τ', rfl, _⟩ <;>
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem callInstWFInfo_of_projOutWFInfo_nl {Ω_n : State} {regions : List RegionVar}
    {argVals : List Val} {As : List RegionAbs} {v_out : Val}
    {A_in_vals : RegionVar → List Val} {A_out : RegionVar → List Val × List AbsProj}
    (h_v_out_lshr : ∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0)
    (h_v_out_lmut : ∀ ℓ, v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0)
    (h_v_out_env : v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0)
    (h_v_out_sym : ∀ σ, v_out.countSym σ ≤ 1 ∧ (1 ≤ v_out.countSym σ → Ω_n.FreshSym σ ∧ ∀ r, listSumCnt (Val.countSym σ) (A_out r).1 = 0))
    (h_v_out_bm : ∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ ∀ r, listSumCnt (Val.countBorrowMut ℓ) (A_out r).1 = 0))
    (h_v_out_fbor : ∀ ℓ, 1 ≤ v_out.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ r, ∀ w ∈ (A_out r).1, w.containsLoanShr ℓ = Bool.false)
    (h_a_out_vals : ∀ r, ∀ w ∈ (A_out r).1,
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0) ∧
        (∀ ℓ', v_in.containsBorrowShrRes ℓ' = Bool.true →
          1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ') (A_out r).1).sum)))
    (h_a_out_sym : ∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countSym σ) (A_out r).1).sum → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false))
    (h_a_out_lm : ∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum → Ω_n.FreshLoan ℓ))
    (h_a_out_lshr : ∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum ≤ 1 ∧
      (1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum → Ω_n.FreshLoan ℓ))
    (h_canon : ∀ ℓ, ∃ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A_out r).1).sum = 0 ∧
      v_out.badBorrowShrResTy ℓ τ_c = 0 ∧
      (∀ r, ∀ w ∈ (A_out r).1, w.badBorrowShrResTy ℓ τ_c = 0))
    (h_a_out_mix : ∀ ℓ r₀ r₁, ∀ w₀ ∈ (A_out r₀).1, ∀ w₁ ∈ (A_out r₁).1,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false)
    (habs : (As.map RegionAbs.absId).Nodup ∧ ∀ A ∈ As, Ω_n.FreshAbsId A.absId)
    (hAs_mem : ∀ A ∈ As, A.vals = [] ∨ ∃ r ∈ regions, A.vals = A_in_vals r ++ (A_out r).1)
    (hAs_sum : ∀ cnt, absSumCnt cnt As = (regions.map fun r => listSumCnt cnt (A_in_vals r ++ (A_out r).1)).sum)
    (h_in_kind : ∀ r ∈ regions, ∀ w ∈ A_in_vals r,
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨ (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true))
    (h_in_bm : ∀ ℓ, (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_in_vals r)).sum ≤
      (argVals.map (Val.countBorrowMut ℓ)).sum)
    (h_in_bad : ∀ ℓ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_n →
      (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_ref = 0) →
      ∀ r ∈ regions, ∀ w ∈ A_in_vals r, w.badBorrowShrResTy ℓ τ_ref = 0)
    (h_bsr_lshr : ∀ ℓ, v_out.containsBorrowShrRes ℓ = Bool.true →
      1 ≤ (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum)
    (h_bsr_ex : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω_n.containsLoanShr ℓ)
    (h_v_disj : ∀ v ∈ argVals, ∀ ℓ,
      v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ → v.containsLoan ℓ = Bool.false) :
    (∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0) ∧
    (v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ, v_out.countSym σ ≤ 1 ∧ (1 ≤ v_out.countSym σ → Ω_n.FreshSym σ ∧ absSumCnt (Val.countSym σ) As = 0)) ∧
    (∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ absSumCnt (Val.countBorrowMut ℓ) As = 0)) ∧
    (∀ ℓ, 1 ≤ v_out.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ A ∈ As, ∀ w ∈ A.vals, w.containsLoanShr ℓ = Bool.false) ∧
    ((As.map RegionAbs.absId).Nodup ∧ ∀ A ∈ As, Ω_n.FreshAbsId A.absId) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals,
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) ∨
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0))) ∧
    (∀ σ, absSumCnt (Val.countSym σ) As ≤ 1 ∧ (1 ≤ absSumCnt (Val.countSym σ) As → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false)) ∧
    (∀ ℓ, absSumCnt (Val.countLoanMut ℓ) As ≤ 1 ∧ (1 ≤ absSumCnt (Val.countLoanMut ℓ) As → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, absSumCnt (Val.countBorrowMut ℓ) As ≤ (argVals.map (Val.countBorrowMut ℓ)).sum) ∧
    (∀ ℓ, absSumCnt (Val.countLoanShr ℓ) As ≤ 1 ∧
      (1 ≤ absSumCnt (Val.countLoanShr ℓ) As → Ω_n.FreshLoan ℓ ∧ absSumCnt (Val.countBorrowMut ℓ) As = 0)) ∧
    (∀ ℓ, ∃ τ_c, absSumCnt (Val.badLoanShrTy ℓ τ_c) As = 0 ∧ v_out.badBorrowShrResTy ℓ τ_c = 0 ∧
      (IsZeroOf (Val.badBorrowShrResTy ℓ τ_c) Ω_n → (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_c = 0) →
        ∀ A ∈ As, ∀ w ∈ A.vals, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_n →
      (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_ref = 0) →
      (absSumCnt (Val.countLoanShr ℓ) As = 0 → ∀ A ∈ As, ∀ w ∈ A.vals, w.badBorrowShrResTy ℓ τ_ref = 0) ∧
      (absSumCnt (Val.countLoanShr ℓ) As = 0 → v_out.badBorrowShrResTy ℓ τ_ref = 0)) ∧
    (∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω_n.containsLoanShr ℓ) ∧
    (∀ ℓ A₀, A₀ ∈ As → ∀ A₁, A₁ ∈ As → ∀ w₀ ∈ A₀.vals, ∀ w₁ ∈ A₁.vals,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false) := by
  have hin_z : ∀ (cnt : Val → Nat), (∀ r ∈ regions, ∀ w ∈ A_in_vals r, cnt w = 0) →
      ∀ ℓ_as : RegionVar → List Val,
      (regions.map fun r => listSumCnt cnt (A_in_vals r ++ ℓ_as r)).sum =
      (regions.map fun r => listSumCnt cnt (ℓ_as r)).sum := fun cnt hzero ℓ_as => by
    simp only [listSumCnt_append_nl, list_map_add_sum_nl, regions_sum_listSumCnt_eq_zero_nl regions hzero, Nat.zero_add]
  have ha_sym_z : ∀ σ, (regions.map fun r => listSumCnt (Val.countSym σ) (A_in_vals r ++ (A_out r).1)).sum =
      (regions.map fun r => listSumCnt (Val.countSym σ) (A_out r).1).sum := fun σ =>
    hin_z (Val.countSym σ) (fun r hr w hw => (a_in_kind_zero_counts_nl (h_in_kind r hr w hw)).1 σ) _
  have ha_lm_z : ∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_in_vals r ++ (A_out r).1)).sum =
      (regions.map fun r => listSumCnt (Val.countLoanMut ℓ) (A_out r).1).sum := fun ℓ =>
    hin_z (Val.countLoanMut ℓ) (fun r hr w hw => (a_in_kind_zero_counts_nl (h_in_kind r hr w hw)).2.1 ℓ) _
  have ha_lshr_z : ∀ ℓ, (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_in_vals r ++ (A_out r).1)).sum =
      (regions.map fun r => listSumCnt (Val.countLoanShr ℓ) (A_out r).1).sum := fun ℓ =>
    hin_z (Val.countLoanShr ℓ) (fun r hr w hw => (a_in_kind_zero_counts_nl (h_in_kind r hr w hw)).2.2.1 ℓ) _
  have ha_bad_z : ∀ ℓ τ_c, (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A_in_vals r ++ (A_out r).1)).sum =
      (regions.map fun r => listSumCnt (Val.badLoanShrTy ℓ τ_c) (A_out r).1).sum := fun ℓ τ_c =>
    hin_z (Val.badLoanShrTy ℓ τ_c) (fun r hr w hw => (a_in_kind_zero_counts_nl (h_in_kind r hr w hw)).2.2.2 ℓ τ_c) _
  have ha_bm_z : ∀ ℓ, (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_in_vals r ++ (A_out r).1)).sum =
      (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_in_vals r)).sum := fun ℓ => by
    simp only [listSumCnt_append_nl, list_map_add_sum_nl]
    have hz : (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_out r).1).sum = 0 :=
      regions_sum_listSumCnt_eq_zero_nl regions fun r _ w hw => by
        rcases h_a_out_vals r w hw with ⟨_, _, rfl, _⟩ | ⟨_, v_in, rfl, _, _, _, hbm, _⟩
        · rfl
        · exact hbm ℓ
    omega
  refine ⟨h_v_out_lshr, h_v_out_lmut, h_v_out_env,
    (fun σ => ⟨(h_v_out_sym σ).1, fun hp =>
      let ⟨hfr, h0⟩ := (h_v_out_sym σ).2 hp
      ⟨hfr, by rw [hAs_sum, ha_sym_z]; exact regions_sum_listSumCnt_eq_zero_nl regions fun r _ w hw => listSumCnt_mem_eq_zero_nl (h0 r) w hw⟩⟩),
    (fun ℓ => ⟨(h_v_out_bm ℓ).1, fun hp => by
      obtain ⟨hfr, _⟩ := (h_v_out_bm ℓ).2 hp
      refine ⟨hfr, ?_⟩
      rw [hAs_sum, ha_bm_z]
      have hz_args : (argVals.map (Val.countBorrowMut ℓ)).sum = 0 := by
        clear h_v_out_lshr h_v_out_lmut h_v_out_env h_v_out_sym h_v_out_bm h_v_out_fbor
          h_a_out_vals h_a_out_sym h_a_out_lm h_a_out_lshr h_canon h_a_out_mix
          habs hAs_mem hAs_sum h_in_kind h_in_bm h_in_bad h_bsr_lshr h_bsr_ex
        induction argVals with
        | nil => rfl
        | cons v vs ih =>
          have hlo : v_out.containsLoan ℓ = Bool.true :=
            val_containsLoan_of_containsBorrowMut_nl (val_containsBorrowMut_iff_countBorrowMut_pos_nl.mpr hp)
          have hvf := h_v_disj v (.head _) ℓ (.inl hlo)
          have hcz : v.countBorrowMut ℓ = 0 := by
            cases hc : v.countBorrowMut ℓ with
            | zero => rfl
            | succ k =>
              have hcl := val_containsLoan_of_containsBorrowMut_nl ((val_containsBorrowMut_iff_countBorrowMut_pos_nl (v := v)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le _)))
              rw [hvf] at hcl; cases hcl
          simp only [List.map_cons, List.sum_cons, hcz, Nat.zero_add]
          exact ih (fun x hx => h_v_disj x (.tail _ hx))
      have hle := h_in_bm ℓ; omega⟩),
    (fun ℓ hp => by
      obtain ⟨hfr, ha₀⟩ := h_v_out_fbor ℓ hp
      refine ⟨hfr, fun A hA w hw => ?_⟩
      rcases hAs_mem A hA with h0 | ⟨r, hr, hvals⟩
      · rw [h0] at hw; cases hw
      · rw [hvals] at hw
        rcases List.mem_append.mp hw with hin | hout
        · rcases h_in_kind r hr w hin with ⟨_, _, rfl⟩ | ⟨ℓ', τ', rfl, _⟩
          · rfl
          · rfl
        · exact ha₀ r w hout),
    habs,
    (fun A hA w hw => by
      rcases hAs_mem A hA with h0 | ⟨r, hr, hvals⟩
      · rw [h0] at hw; cases hw
      · rw [hvals] at hw
        rcases List.mem_append.mp hw with hin | hout
        · rcases h_in_kind r hr w hin with h1 | h2
          · exact .inl h1
          · exact .inr (.inl h2)
        · rcases h_a_out_vals r w hout with h3 | ⟨ℓ', v_in, hw_eq, hfr, hnstk, hcl, hbm, _⟩
          · exact .inr (.inr (.inl h3))
          · exact .inr (.inr (.inr ⟨ℓ', v_in, hw_eq, hfr, hnstk, hcl, hbm⟩))),
    (fun σ => by rw [hAs_sum, ha_sym_z]; exact h_a_out_sym σ),
    (fun ℓ => by rw [hAs_sum, ha_lm_z]; exact h_a_out_lm ℓ),
    (fun ℓ => by rw [hAs_sum, ha_bm_z]; exact h_in_bm ℓ),
    (fun ℓ => by
      rw [hAs_sum, ha_lshr_z]
      refine ⟨(h_a_out_lshr ℓ).1, fun hp => ⟨(h_a_out_lshr ℓ).2 hp, ?_⟩⟩
      rw [hAs_sum, ha_bm_z]
      obtain ⟨r, _, hrp⟩ := exists_mem_of_sum_map_pos_nl hp
      obtain ⟨w, hw, hwp⟩ := exists_mem_of_listSumCnt_pos_nl hrp
      have ha_lo : AbsMap.containsLoan A_out ℓ :=
        ⟨r, .inl ⟨w, hw, val_containsLoan_of_containsLoanShr_nl (Val.containsLoanShr_iff_countLoanShr_pos.mpr hwp)⟩⟩
      have hz_args : (argVals.map (Val.countBorrowMut ℓ)).sum = 0 := by
        clear h_v_out_lshr h_v_out_lmut h_v_out_env h_v_out_sym h_v_out_bm h_v_out_fbor
          h_a_out_vals h_a_out_sym h_a_out_lm h_a_out_lshr h_canon h_a_out_mix
          habs hAs_mem hAs_sum h_in_kind h_in_bm h_in_bad h_bsr_lshr h_bsr_ex hp hrp w hw hwp
        induction argVals with
        | nil => rfl
        | cons v vs ih =>
          have hvf := h_v_disj v (.head _) ℓ (.inr ha_lo)
          have hcz : v.countBorrowMut ℓ = 0 := by
            cases hc : v.countBorrowMut ℓ with
            | zero => rfl
            | succ k =>
              have hcl := val_containsLoan_of_containsBorrowMut_nl ((val_containsBorrowMut_iff_countBorrowMut_pos_nl (v := v)).mpr (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le _)))
              rw [hvf] at hcl; cases hcl
          simp only [List.map_cons, List.sum_cons, hcz, Nat.zero_add]
          exact ih (fun x hx => h_v_disj x (.tail _ hx))
      have hle := h_in_bm ℓ; omega),
    (fun ℓ => by
      obtain ⟨τ_c, ha, hv, hbsr⟩ := h_canon ℓ
      exact ⟨τ_c, by rw [hAs_sum, ha_bad_z]; exact ha, hv, fun hz_n hvs A hA w hw => by
        rcases hAs_mem A hA with h0 | ⟨r, hr, hvals⟩
        · rw [h0] at hw; cases hw
        · rw [hvals] at hw
          rcases List.mem_append.mp hw with hin | hout
          · exact h_in_bad ℓ τ_c hz_n hvs r hr w hin
          · exact hbsr r w hout⟩),
    (fun ℓ τ_ref hz_n hvs => by
      refine ⟨fun hz_as A hA w hw => ?_, fun hls => ?_⟩
      · rcases hAs_mem A hA with h0 | ⟨r, hr, hvals⟩
        · rw [h0] at hw; cases hw
        · rw [hvals] at hw
          rcases List.mem_append.mp hw with hin | hout
          · exact h_in_bad ℓ τ_ref hz_n hvs r hr w hin
          · rcases h_a_out_vals r w hout with ⟨_, _, rfl, _⟩ | ⟨_, v_in, rfl, _, _, _, _, hbsr⟩
            · rfl
            · cases hcb : v_in.containsBorrowShrRes ℓ
              · have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_ref v_in
                have hzc := val_countBorrowShrRes_eq_zero_of_false_nl hcb
                dsimp only [Val.badBorrowShrResTy]; omega
              · exfalso
                have hp := hbsr ℓ hcb
                rw [hAs_sum, ha_lshr_z] at hz_as; omega
      · apply Classical.byContradiction; intro hne
        have hpos : 1 ≤ v_out.badBorrowShrResTy ℓ τ_ref := Nat.pos_of_ne_zero hne
        have hls_pos := h_bsr_lshr ℓ (val_containsBorrowShrRes_of_badBorrowShrResTy_pos_nl hpos)
        rw [hAs_sum, ha_lshr_z] at hls
        omega),
    h_bsr_ex,
    (fun ℓ A₀ hA₀ A₁ hA₁ w₀ hw₀ w₁ hw₁ hs => by
      rcases hAs_mem A₀ hA₀ with h0 | ⟨r₀, hr₀, hv₀⟩
      · rw [h0] at hw₀; cases hw₀
      · rcases hAs_mem A₁ hA₁ with h1 | ⟨r₁, hr₁, hv₁⟩
        · rw [h1] at hw₁; cases hw₁
        · rw [hv₀] at hw₀; rw [hv₁] at hw₁
          have hw₀_out : w₀ ∈ (A_out r₀).1 := by
            rcases List.mem_append.mp hw₀ with hin | hout
            · rcases h_in_kind r₀ hr₀ w₀ hin with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> simp [Val.containsLoanShr] at hs
            · exact hout
          rcases List.mem_append.mp hw₁ with hin₁ | hout₁
          · rcases h_in_kind r₁ hr₁ w₁ hin₁ with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> rfl
          · exact h_a_out_mix ℓ r₀ r₁ w₀ hw₀_out w₁ hout₁ hs)⟩

private theorem containsLoanShr_of_lookup_loanShr_nl {Ω : State} {h : Hole} {ℓ : Loan} {v_shr : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ v_shr)) : Ω.containsLoanShr ℓ :=
  (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
    (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))

private theorem zip_map_absId_nl (f : AbsId → RegionVar → RegionAbs)
    (hf : ∀ id ρ, (f id ρ).absId = id) :
    ∀ {absIds : List AbsId} {regions : List RegionVar}, absIds.length = regions.length →
      ((absIds.zip regions).map fun (id, ρ) => f id ρ).map RegionAbs.absId = absIds
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | _ :: bs, _ :: rs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [hf, zip_map_absId_nl f hf h]

private theorem InstSig.abs_wf_facts_nl {Ω_n : State} {regions : List RegionVar} (hnd : regions.Nodup)
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω_n regions paramTys argVals retTy As v_out)
    (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions) :
    (∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0) ∧
    (v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ, v_out.countSym σ ≤ 1 ∧ (1 ≤ v_out.countSym σ → Ω_n.FreshSym σ ∧ absSumCnt (Val.countSym σ) As = 0)) ∧
    (∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ absSumCnt (Val.countBorrowMut ℓ) As = 0)) ∧
    (∀ ℓ, 1 ≤ v_out.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ A ∈ As, ∀ w ∈ A.vals, w.containsLoanShr ℓ = Bool.false) ∧
    ((As.map RegionAbs.absId).Nodup ∧ ∀ A ∈ As, Ω_n.FreshAbsId A.absId) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals,
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) ∨
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0))) ∧
    (∀ σ, absSumCnt (Val.countSym σ) As ≤ 1 ∧ (1 ≤ absSumCnt (Val.countSym σ) As → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false)) ∧
    (∀ ℓ, absSumCnt (Val.countLoanMut ℓ) As ≤ 1 ∧ (1 ≤ absSumCnt (Val.countLoanMut ℓ) As → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, absSumCnt (Val.countBorrowMut ℓ) As ≤ (argVals.map (Val.countBorrowMut ℓ)).sum) ∧
    (∀ ℓ, absSumCnt (Val.countLoanShr ℓ) As ≤ 1 ∧
      (1 ≤ absSumCnt (Val.countLoanShr ℓ) As → Ω_n.FreshLoan ℓ ∧ absSumCnt (Val.countBorrowMut ℓ) As = 0)) ∧
    (∀ ℓ, ∃ τ_c, absSumCnt (Val.badLoanShrTy ℓ τ_c) As = 0 ∧ v_out.badBorrowShrResTy ℓ τ_c = 0 ∧
      (IsZeroOf (Val.badBorrowShrResTy ℓ τ_c) Ω_n → (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_c = 0) →
        ∀ A ∈ As, ∀ w ∈ A.vals, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_n →
      (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_ref = 0) →
      (absSumCnt (Val.countLoanShr ℓ) As = 0 → ∀ A ∈ As, ∀ w ∈ A.vals, w.badBorrowShrResTy ℓ τ_ref = 0) ∧
      (absSumCnt (Val.countLoanShr ℓ) As = 0 → v_out.badBorrowShrResTy ℓ τ_ref = 0)) ∧
    (∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω_n.containsLoanShr ℓ) ∧
    (∀ ℓ A₀, A₀ ∈ As → ∀ A₁, A₁ ∈ As → ∀ w₀ ∈ A₀.vals, ∀ w₁ ∈ A₁.vals,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false) := by
  let regions' := regions ++ [staticRegion]
  have hret_regs' := mem_append_staticRegion_of_nonStaticRegions hret_regs
  have habs_nd_fresh : (As.map RegionAbs.absId).Nodup ∧ ∀ A ∈ As, Ω_n.FreshAbsId A.absId :=
    ⟨InstSig.abs_nodup hinst, InstSig.freshAbs hinst⟩
  by_cases hni : nestedInnerRegionsOf regions paramTys retTy = []
  · obtain ⟨absIds, A_in, A_out, noPureShr, staticId, hlen, _, _, _, hin, hout, h_bsr, hv_disj, _, _,
      _, _, hnoStaticReg, _, _, rfl⟩ := InstSig.abs_spec hinst hni
    have hnoStaticMem : staticRegion ∉ regions := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at hnoStaticReg; cases hnoStaticReg
    have hnd' : regions'.Nodup := nodup_append_staticRegion hnd hnoStaticReg
    let A_in_v' : RegionVar → List Val := fun r => if regions.contains r then (A_in r).1 else []
    obtain ⟨h_lshr, h_lmut, h_env, h_sym, h_bm, h_fbor, h_avals, h_asym, h_alm, h_alshr, h_canon, h_mix⟩ :=
      ProjOutput.wfInfo_nl hnd' hout hret_regs'
    refine callInstWFInfo_of_projOutWFInfo_nl (regions := regions') (A_in_vals := A_in_v')
      h_lshr h_lmut h_env h_sym h_bm h_fbor h_avals h_asym h_alm h_alshr h_canon h_mix
      habs_nd_fresh
      (fun A hA => by
        rcases List.mem_append.mp hA with hA | hst
        · obtain ⟨⟨id, ρ⟩, hp_mem, rfl⟩ := List.mem_map.mp hA
          have hρ := (List.of_mem_zip hp_mem).2
          exact .inr ⟨ρ, List.mem_append_left _ hρ, by simp [A_in_v', hρ]⟩
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst
          exact .inr ⟨staticRegion, List.mem_append_right _ List.mem_cons_self, by simp [A_in_v', hnoStaticMem]⟩)
      (fun cnt => by
        simp only [absSumCnt, List.map_append, List.sum_append]
        change absSumCnt cnt ((absIds.zip regions).map _) + absSumCnt cnt (mkStaticOutAbs staticId (A_out staticRegion).1) = _
        rw [absSumCnt_zip_regions_nl cnt (fun ρ => (A_in ρ).1 ++ (A_out ρ).1)
              (fun ρ => (A_in ρ).2 ++ (A_out ρ).2) noPureShr hlen,
            absSumCnt_mkStaticOutAbs_eq]
        simp only [regions', List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero]
        congr 1
        · congr 1; exact List.map_congr_left fun r hr => by simp [A_in_v', hr]
        · simp [A_in_v', hnoStaticMem])
      (fun r hr w hw => by
        rcases List.mem_append.mp hr with hr | hst
        · simp only [A_in_v', List.contains_iff_mem.mpr hr, ↓reduceIte] at hw
          exact projInputs_vals_kinds_nl (hin r hr) w hw
        · rw [List.mem_singleton.mp hst] at hw; simp [A_in_v', hnoStaticMem] at hw)
      (fun ℓ => by
        simp only [regions', List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, A_in_v', hnoStaticReg, Bool.false_eq_true, ↓reduceIte,
          listSumCnt, Nat.add_zero]
        have heq : (regions.map fun r => (List.map (Val.countBorrowMut ℓ)
            (if regions.contains r = Bool.true then (A_in r).1 else [])).sum) =
            (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_in r).1) :=
          List.map_congr_left fun r hr => by simp [listSumCnt, hr]
        rw [heq]; exact projInputs_sum_countBorrowMut_le_nl hnd ℓ hin)
      (fun ℓ τ_ref hz hvs r hr w hw => by
        rcases List.mem_append.mp hr with hr | hst
        · simp only [A_in_v', List.contains_iff_mem.mpr hr, ↓reduceIte] at hw
          exact projInputs_badBorrowShrResTy_zero_nl hz (hin r hr) hvs w hw
        · rw [List.mem_singleton.mp hst] at hw; simp [A_in_v', hnoStaticMem] at hw)
      (fun ℓ hc => projOutput_bsr_imp_lshr_pos_nl hout hret_regs' hc)
      (fun v hv ℓ hc => let ⟨_, _, hl⟩ := h_bsr v hv ℓ hc; containsLoanShr_of_lookup_loanShr_nl hl)
      hv_disj
  · obtain ⟨absIds, pipeIds, A_in, A_out, A_in_dir, A_in_nest, P_in, P_out, pipeChildTys, mainChildTys,
      noPureShr, staticId, _, _, _, _, _, _, _, hin, hA_in_eq, hout, h_bsr, hv_disj, _, _, _, _,
      _, _, hnoStaticReg, _, _, rfl⟩ := InstSig.abs_nested_spec hinst hni
    have hnoStaticMem : staticRegion ∉ regions := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at hnoStaticReg; cases hnoStaticReg
    have hnd' : regions'.Nodup := nodup_append_staticRegion hnd hnoStaticReg
    let A_in_v' : RegionVar → List Val := fun r => if regions.contains r then (A_in r).1 else []
    obtain ⟨h_lshr, h_lmut, h_env, h_sym, h_bm, h_fbor, h_avals, h_asym, h_alm, h_alshr, h_canon, h_mix⟩ :=
      ProjOutputNested.wfInfo_nl hnd' hout hret_regs'
    refine callInstWFInfo_of_projOutWFInfo_nl (regions := regions') (A_in_vals := A_in_v')
      h_lshr h_lmut h_env h_sym h_bm h_fbor h_avals h_asym h_alm h_alshr h_canon h_mix
      habs_nd_fresh
      (fun A hA => by
        rcases List.mem_append.mp hA with hA | hst
        · dsimp only [buildNestedAbsList] at hA
          obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
          split at hmem
          · rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact .inl rfl
            · simp only [List.mem_singleton] at hmem'; subst hmem'
              exact .inr ⟨ρ, List.mem_append_left _ hρ, by simp [A_in_v', hρ]⟩
          · simp only [List.mem_singleton] at hmem; subst hmem
            exact .inr ⟨ρ, List.mem_append_left _ hρ, by simp [A_in_v', hρ]⟩
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst
          exact .inr ⟨staticRegion, List.mem_append_right _ List.mem_cons_self, by simp [A_in_v', hnoStaticMem]⟩)
      (fun cnt => by
        simp only [absSumCnt, List.map_append, List.sum_append]
        change absSumCnt cnt (buildNestedAbsList _ _ _ _ _ _ _ _ _ _ _ _) +
          absSumCnt cnt (mkStaticOutAbs staticId (A_out staticRegion).1) = _
        rw [absSumCnt_buildNestedAbsList_nl cnt regions (nestedInnerRegionsOf regions paramTys retTy)
              absIds pipeIds (outerRegionsOfInnerTys paramTys retTy) (fun ρ => P_in ρ ++ P_out ρ)
              (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
              pipeChildTys mainChildTys noPureShr,
            absSumCnt_mkStaticOutAbs_eq]
        simp only [regions', List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero]
        congr 1
        · congr 1; exact List.map_congr_left fun r hr => by simp [A_in_v', hr]
        · simp [A_in_v', hnoStaticMem])
      (fun r hr w hw => by
        rcases List.mem_append.mp hr with hr | hst
        · simp only [A_in_v', List.contains_iff_mem.mpr hr, ↓reduceIte] at hw
          exact projInputsNested_vals_kinds_nl (hin r hr) w (hA_in_eq r hr ▸ hw)
        · rw [List.mem_singleton.mp hst] at hw; simp [A_in_v', hnoStaticMem] at hw)
      (fun ℓ => by
        have hle := projInputsNested_sum_countBorrowMut_le_nl hnd ℓ hin
        simp only [regions', List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, A_in_v', hnoStaticReg, Bool.false_eq_true, ↓reduceIte,
          listSumCnt, Nat.add_zero]
        have heq : (regions.map fun r => (List.map (Val.countBorrowMut ℓ)
            (if regions.contains r = Bool.true then (A_in r).1 else [])).sum) =
            (regions.map fun r => listSumCnt (Val.countBorrowMut ℓ) (A_in_dir r ++ A_in_nest r)) :=
          List.map_congr_left fun r hr => by simp [listSumCnt, hr, hA_in_eq r hr]
        rw [heq]; exact hle)
      (fun ℓ τ_ref hz hvs r hr w hw => by
        rcases List.mem_append.mp hr with hr | hst
        · simp only [A_in_v', List.contains_iff_mem.mpr hr, ↓reduceIte] at hw
          exact projInputsNested_badBorrowShrResTy_zero_nl hz (hin r hr) hvs w (hA_in_eq r hr ▸ hw)
        · rw [List.mem_singleton.mp hst] at hw; simp [A_in_v', hnoStaticMem] at hw)
      (fun ℓ hc => projOutputNested_bsr_imp_lshr_pos_nl hout hret_regs' hc)
      (fun v hv ℓ hc => let ⟨_, _, hl⟩ := h_bsr v hv ℓ hc; containsLoanShr_of_lookup_loanShr_nl hl)
      hv_disj

private theorem State.WaitsOnWF.of_abs_eq_nl {Ω₁ Ω₂ : State}
    (heq : Ω₂.abs = Ω₁.abs) (h : Ω₁.WaitsOnWF) : Ω₂.WaitsOnWF :=
  ⟨fun C hC w hw => by obtain ⟨B, hB, hBid⟩ := h.targets_exist C (heq ▸ hC) w hw; exact ⟨B, heq ▸ hB, hBid⟩,
   fun C hC => h.irrefl C (heq ▸ hC),
   fun C hC => h.nodup C (heq ▸ hC),
   let ⟨rank, hr⟩ := h.acyclic; ⟨rank, fun C hC w hw => hr C (heq ▸ hC) w hw⟩⟩

private theorem EvalOp.preserves_waitsOnWF_nl {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hwaits : Ω.WaitsOnWF) (heval : EvalOp m Ω op v Ω') : Ω'.WaitsOnWF := by
  induction heval with
  | copy _ _ | const _ => exact hwaits
  | sumLeft _ ih | sumRight _ ih => exact ih hwaits
  | pair _ _ _ ih₀ ih₁ => exact ih₁ (ih₀ hwaits)
  | move hr hl _ hu _ =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := id_lookup_update_of_insideAbs_false hna hl hu
    exact State.WaitsOnWF.of_abs_eq_nl (State.set_abs ..) hwaits

theorem EvalArgs.preserves_waitsOnWF_nl {m : SymMode} :
    ∀ {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val},
      EvalArgs m Ω₀ ops vs Ω₁ → Ω₀.WaitsOnWF → Ω₁.WaitsOnWF
  | _, _, _, _, .nil _, h => h
  | _, _, _, _, .cons h₀ hrest, h =>
    EvalArgs.preserves_waitsOnWF_nl hrest (EvalOp.preserves_waitsOnWF_nl h h₀)

private theorem EvalArgs.preserves_badShr_zero_nl {m : SymMode} {ℓ : Loan} {τ_ref : Ty} :
    ∀ {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val},
      Ω₀.AllUniqueAbs → EvalArgs m Ω₀ ops vs Ω₁ →
      IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω₀ → IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω₀ →
      IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω₁ ∧ IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω₁ ∧
      (∀ v ∈ vs, v.badLoanShrTy ℓ τ_ref = 0 ∧ v.badBorrowShrResTy ℓ τ_ref = 0)
  | _, _, _, _, _, .nil _, hzl, hzb => ⟨hzl, hzb, fun _ hv => by cases hv⟩
  | _, _, _, _, hall, .cons h₀ hrest, hzl, hzb => by
    obtain ⟨hzl₁, hzb₁, hvl, hvb⟩ := h₀.preserves_badShr_zero hall hzl hzb
    obtain ⟨hzl₂, hzb₂, hvs⟩ := EvalArgs.preserves_badShr_zero_nl (h₀.preserves_allUniqueAbs hall) hrest hzl₁ hzb₁
    refine ⟨hzl₂, hzb₂, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | htl
    · exact ⟨hvl, hvb⟩
    · exact hvs v htl

private theorem atMostOneOf_pushAbsList_nl {cnt : Val → Nat} {Ω : State} {As : List RegionAbs}
    (hamo : AtMostOneOf cnt Ω) (hle : absSumCnt cnt As ≤ 1)
    (himp : 1 ≤ absSumCnt cnt As → IsZeroOf cnt Ω) :
    AtMostOneOf cnt (Ω.pushAbsList As) := by
  by_cases hpos : 1 ≤ absSumCnt cnt As
  · have hz := himp hpos
    refine ⟨fun i w hw => by have := hz.1 i w hw; omega,
      fun i₁ _ _ _ _ h1 _ => by have := hz.1 i₁ _ h1; omega, ?_,
      fun ⟨⟨i, w, hw, hposw⟩, _⟩ => by have := hz.1 i w hw; omega⟩
    simp only [State.pushAbsList, absSumCnt, List.map_append, List.sum_append]
    change absSumCnt cnt Ω.abs + absSumCnt cnt As ≤ 1
    rw [hz.2, Nat.zero_add]; exact hle
  · have hz_as : absSumCnt cnt As = 0 := by omega
    rcases hamo with ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, fun ⟨he, ha⟩ => h4 ⟨he, ?_⟩⟩
    · simp only [State.pushAbsList, absSumCnt, List.map_append, List.sum_append]
      change absSumCnt cnt Ω.abs + absSumCnt cnt As ≤ 1; omega
    · simp only [State.pushAbsList, absSumCnt, List.map_append, List.sum_append] at ha
      change absSumCnt cnt Ω.abs + absSumCnt cnt As ≥ 1 at ha; omega

private theorem absSumCnt_eq_zero_of_all_zero_nl {cnt : Val → Nat} :
    ∀ {As : List RegionAbs}, (∀ A ∈ As, ∀ w ∈ A.vals, cnt w = 0) → absSumCnt cnt As = 0
  | [], _ => rfl
  | A :: As, h => by
    simp only [absSumCnt, List.map_cons, List.sum_cons]
    have ha := listSumCnt_eq_zero_of_all_zero_nl (h A (.head _))
    have htl := absSumCnt_eq_zero_of_all_zero_nl (fun B hB w hw => h B (.tail _ hB) w hw)
    dsimp only [absSumCnt] at htl; omega

private theorem val_noStackedLoanShr_of_lookup_nl :
    ∀ {vh : ValHole} {v u : Val}, v.noStackedLoanShr = Bool.true → v.lookup vh = some u →
      u.noStackedLoanShr = Bool.true
  | .here, _, _, hn, hl => by simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact hn
  | .step vh δ, v, u, hn, hl => by
    cases hvl : v.lookup vh with
    | none => cases δ <;> simp [Val.lookup, hvl] at hl
    | some p =>
      have hp := val_noStackedLoanShr_of_lookup_nl hn hvl
      cases δ <;> simp only [Val.lookup, hvl] at hl <;> cases p <;> simp only at hl <;> try contradiction
      · injection hl with hl; subst hl; simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hp; exact hp.1
      · injection hl with hl; subst hl; simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hp; exact hp.2
      · injection hl with hl; subst hl; exact hp
      · injection hl with hl; subst hl; exact hp
      · injection hl with hl; subst hl; exact hp
      · injection hl with hl; subst hl; simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hp; exact hp.2

private theorem val_isEnvVal_of_lookup_nl :
    ∀ {vh : ValHole} {v u : Val}, v.isEnvVal = Bool.true → v.lookup vh = some u →
      u.isEnvVal = Bool.true
  | .here, _, _, hn, hl => by simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact hn
  | .step vh δ, v, u, hn, hl => by
    cases hvl : v.lookup vh with
    | none => cases δ <;> simp [Val.lookup, hvl] at hl
    | some p =>
      have hp := val_isEnvVal_of_lookup_nl hn hvl
      cases δ <;> simp only [Val.lookup, hvl] at hl <;> cases p <;> simp only at hl <;> try contradiction
      · injection hl with hl; subst hl; simp only [Val.isEnvVal, Bool.and_eq_true] at hp; exact hp.1
      · injection hl with hl; subst hl; simp only [Val.isEnvVal, Bool.and_eq_true] at hp; exact hp.2
      · injection hl with hl; subst hl; exact hp
      · injection hl with hl; subst hl; exact hp
      · injection hl with hl; subst hl; exact hp
      · injection hl with hl; subst hl; exact hp

private theorem atMostOneOf_move_to_set_of_zero_nl {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω₁ : State} {h : Hole} {u w_h : Val} {id : Ident}
    (hz : IsZeroOf cnt Ω) (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w_h = some Ω₁)
    (huniq : h.UniqueAbsIn Ω) (hle : cnt w_h ≤ 1) (hnone : Ω₁ id = none) :
    AtMostOneOf cnt (Ω₁.set id u) := by
  have hu : cnt u = 0 := by
    obtain ⟨id₀, v₀, _, hv₀, _, hle_u, _⟩ := (state_update_cnt_balance hadd hlook hupd huniq).1 hnotAbs
    have := hz.1 id₀ v₀ hv₀; omega
  exact (AtMostOneOf.of_zero_update hadd hz hlook hupd huniq hle).of_set_zero hnone (by omega)

private theorem evalArgs_abs_eq_nl {m : SymMode} :
    ∀ {Ω₀ Ω₁ : State} {args : List Operand} {vs : List Val},
      EvalArgs m Ω₀ args vs Ω₁ → Ω₁.abs = Ω₀.abs := by
  have hop : ∀ {Ωa Ωb op v}, EvalOp m Ωa op v Ωb → Ωb.abs = Ωa.abs := fun h => by
    induction h with
    | copy _ _ | const _ => rfl
    | sumLeft _ ih | sumRight _ ih => exact ih
    | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀
    | move hr hl _ hu _ =>
      have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := id_lookup_update_of_insideAbs_false hna hl hu
      exact State.set_abs ..
  intro Ω₀ Ω₁ args vs h
  induction h with
  | nil _ => rfl
  | cons h₀ _ ih => exact ih.trans (hop h₀)

private theorem pendingProjSlotWF_pushAbsList_no_pending_nl {Ω : State} {As : List RegionAbs}
    (hwf : Ω.PendingProjSlotWF) (hno : ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false) :
    (Ω.pushAbsList As).PendingProjSlotWF where
  inSlotNodup := fun A hA => by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.inSlotNodup A hΩ
    · have heq : A.pendingProjLoansData = [] := by
        simp only [RegionAbs.pendingProjLoansData, List.filterMap_eq_nil_iff]
        intro p hp
        have h := hno A hAs p hp
        cases p <;> simp only [AbsProj.isPending] at h <;>
          first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjLoansSlotData?]
      rw [heq]; exact .nil
  outSlotNodup := fun A hA => by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.outSlotNodup A hΩ
    · have heq : A.pendingProjBorrowsData = [] := by
        simp only [RegionAbs.pendingProjBorrowsData, List.filterMap_eq_nil_iff]
        intro p hp
        have h := hno A hAs p hp
        cases p <;> simp only [AbsProj.isPending] at h <;>
          first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjBorrowsSlotData?]
      rw [heq]; exact .nil
  pendRegionsNodup := fun ℓ => by
    simp only [State.pushAbsList, List.flatMap_append]
    have heq : (As.flatMap fun A =>
        (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro A hAs
      rw [List.flatMap_eq_nil_iff]
      intro p hp
      simp only [List.mem_filter, Bool.and_eq_true] at hp
      have := hno A hAs p hp.1
      cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
    rw [heq, List.append_nil]
    exact hwf.pendRegionsNodup ℓ
  loanNoRefInRef := fun A hA ℓ τ R hp => by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.loanNoRefInRef A hΩ ℓ τ R hp
    · have := hno A hAs _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this

theorem callSymbolic_base_wf_nl {m : SymMode} {Ω₀ Ω_n Ω_abs Ω' : State}
    {regions : List RegionVar} {paramTys : List Ty} {args : List Operand} {argVals : List Val}
    {retTy : Ty} {As : List RegionAbs} {v_out v_p : Val}
    {dest : Place} {h : Hole} {u : Unnamed}
    (hΩ₀ : PartialStateWF Ω₀) (hu₀ : Ω₀.UniqueLoanShr) (hclean₀ : Ω₀.LoanShrClean)
    (hebor₀ : Ω₀.EnvBorrowsHaveLoan) (hsbor₀ : Ω₀.SharedLoansBorrowsHaveLoan)
    (hwaits₀ : Ω₀.WaitsOnWF) (hpend₀ : Ω₀.PendingProjWF)
    (hslot₀ : Ω₀.PendingProjSlotWF)
    (habs_nr₀ : ∀ A ∈ Ω₀.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hargs : EvalArgs m Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n regions paramTys argVals retTy As v_out)
    (hndReg : regions.Nodup) (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions)
    (hws2 : wellShapedNested2Sig regions paramTys retTy = Bool.true)
    (hparams_noRef : nestedInnerRegionsOf regions paramTys retTy ≠ [] →
      ∀ τ ∈ paramTys, τ.noRefInRef = Bool.true)
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none) :
    let Ω_fin := Ω'.set (.unnamed u) v_p
    PartialStateWF Ω_fin ∧ Ω_fin.UniqueLoanShr ∧ Ω_fin.LoanShrClean ∧
    Ω_fin.EnvBorrowsHaveLoan ∧ Ω_fin.SharedLoansBorrowsHaveLoan ∧
    Ω_fin.WaitsOnWF ∧ Ω_fin.PendingProjWF ∧
    Ω_fin.PendingProjSlotWF ∧
    (∀ A ∈ Ω_fin.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true) ∧
    ((∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0) ∧
    (v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ, v_out.countSym σ ≤ 1 ∧ (1 ≤ v_out.countSym σ → Ω_n.FreshSym σ ∧ absSumCnt (Val.countSym σ) As = 0)) ∧
    (∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ absSumCnt (Val.countBorrowMut ℓ) As = 0)) ∧
    (∀ ℓ, 1 ≤ v_out.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ A ∈ As, ∀ w ∈ A.vals, w.containsLoanShr ℓ = Bool.false) ∧
    ((As.map RegionAbs.absId).Nodup ∧ ∀ A ∈ As, Ω_n.FreshAbsId A.absId) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals,
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) ∨
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0))) ∧
    (∀ σ, absSumCnt (Val.countSym σ) As ≤ 1 ∧ (1 ≤ absSumCnt (Val.countSym σ) As → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false)) ∧
    (∀ ℓ, absSumCnt (Val.countLoanMut ℓ) As ≤ 1 ∧ (1 ≤ absSumCnt (Val.countLoanMut ℓ) As → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, absSumCnt (Val.countBorrowMut ℓ) As ≤ (argVals.map (Val.countBorrowMut ℓ)).sum) ∧
    (∀ ℓ, absSumCnt (Val.countLoanShr ℓ) As ≤ 1 ∧
      (1 ≤ absSumCnt (Val.countLoanShr ℓ) As → Ω_n.FreshLoan ℓ ∧ absSumCnt (Val.countBorrowMut ℓ) As = 0)) ∧
    (∀ ℓ, ∃ τ_c, absSumCnt (Val.badLoanShrTy ℓ τ_c) As = 0 ∧ v_out.badBorrowShrResTy ℓ τ_c = 0 ∧
      (IsZeroOf (Val.badBorrowShrResTy ℓ τ_c) Ω_n → (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_c = 0) →
        ∀ A ∈ As, ∀ w ∈ A.vals, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_n →
      (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_ref = 0) →
      (absSumCnt (Val.countLoanShr ℓ) As = 0 → ∀ A ∈ As, ∀ w ∈ A.vals, w.badBorrowShrResTy ℓ τ_ref = 0) ∧
      (absSumCnt (Val.countLoanShr ℓ) As = 0 → v_out.badBorrowShrResTy ℓ τ_ref = 0)) ∧
    (∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω_n.containsLoanShr ℓ) ∧
    (∀ ℓ A₀, A₀ ∈ As → ∀ A₁, A₁ ∈ As → ∀ w₀ ∈ A₀.vals, ∀ w₁ ∈ A₁.vals,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false)) := by
  intro Ω_fin
  have hΩ_n := EvalArgs.preserves_partialWF_nl hΩ₀ hargs
  obtain ⟨hall_n, hu_n, hclean_n, _⟩ := hargs.preserves_loanShr hΩ₀.allUniqueAbs hu₀ hclean₀
  obtain ⟨hebor_n, hsbor_n, _, _⟩ := hargs.preserves_borrowsHaveLoan hu₀ hebor₀ hsbor₀
  have hwaits_n := EvalArgs.preserves_waitsOnWF_nl hargs hwaits₀
  have hpend_n := EvalArgs.preserves_pendingProjWF_nl hargs hpend₀
  have hwf := InstSig.abs_wf_facts_nl hndReg hinst hret_regs
  rcases hwf with ⟨hwf_v_out_lshr, hwf_v_out_lmut, hwf_v_out_env, hwf_v_out_sym, hwf_v_out_bm,
    hwf_v_out_fbor, hwf_as_abs, hwf_as_vals, hwf_as_sym, hwf_as_lm, hwf_as_bm, hwf_as_lshr,
    hwf_canon, hwf_a_in_bad_bsr, hwf_arg_bsr_not_fresh, hwf_as_mix⟩
  have hall_abs : Ω_abs.AllUniqueAbs := by
    rw [habs]; unfold State.AllUniqueAbs
    simp only [State.pushAbsList, List.map_append]
    exact List.nodup_append.mpr ⟨hall_n, hwf_as_abs.1, fun id h1 id' h2 heq => by
      subst heq
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp h2
      exact hwf_as_abs.2 A hA (List.mem_map.mp h1)⟩
  have hnoMix_old : ∀ ℓ, Ω_n.containsLoanShr ℓ → ¬ Ω_abs.containsLoanMut ℓ ∧ ¬ Ω_abs.containsBorrowMut ℓ := by
    intro ℓ hshr_n
    obtain ⟨hlm_n, hbm_n⟩ := hΩ_n.noMixedLoans ℓ hshr_n
    have hz_lm : absSumCnt (Val.countLoanMut ℓ) As = 0 := by
      cases hc : absSumCnt (Val.countLoanMut ℓ) As with
      | zero => rfl
      | succ k =>
        exfalso
        exact (hwf_as_lm ℓ).2 (by rw [hc]; exact Nat.succ_le_succ (Nat.zero_le k))
          (State.containsLoan_of_containsLoanShr hshr_n)
    have hz_bm : absSumCnt (Val.countBorrowMut ℓ) As = 0 := by
      have hnot_pos : ¬ 1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum := fun hp =>
        (EvalArgs.borrowMut_inv_cw_nl hΩ₀ hargs ℓ).2 hp hshr_n
      have hle := hwf_as_bm ℓ; omega
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [habs, State.containsLoanMut_iff_anyValTree] at h
      rcases h with ⟨i, z, hg, hp⟩ | ⟨B, hB, z, hz, hp⟩
      · exact hlm_n ((State.containsLoanMut_iff_anyValTree _ _).mpr (.inl ⟨i, z, hg, hp⟩))
      · rcases List.mem_append.mp hB with hΩ | hAs
        · exact hlm_n ((State.containsLoanMut_iff_anyValTree _ _).mpr (.inr ⟨B, hΩ, z, hz, hp⟩))
        · have h1 := absSumCnt_mem_eq_zero_nl hz_lm B hAs z hz
          have h2 := val_containsLoanMut_iff_countLoanMut_pos_nl.mp ((Val.containsLoanMut_iff_treeSum_pos ℓ z).mpr hp)
          omega
    · rw [habs, State.containsBorrowMut_iff_anyValTree] at h
      rcases h with ⟨i, z, hg, hp⟩ | ⟨B, hB, z, hz, hp⟩
      · exact hbm_n ((State.containsBorrowMut_iff_anyValTree _ _).mpr (.inl ⟨i, z, hg, hp⟩))
      · rcases List.mem_append.mp hB with hΩ | hAs
        · exact hbm_n ((State.containsBorrowMut_iff_anyValTree _ _).mpr (.inr ⟨B, hΩ, z, hz, hp⟩))
        · have h1 := absSumCnt_mem_eq_zero_nl hz_bm B hAs z hz
          have h2 : 1 ≤ z.countBorrowMut ℓ := by rw [← treeSum_fBorMut_eq_countBorrowMut_nl]; exact hp
          omega
  have hnoMix_abs : Ω_abs.NoMixedLoans := fun ℓ hshr => by
    rw [habs, State.containsLoanShr_iff_anyValTree] at hshr
    rcases hshr with ⟨id', w, hid', hpos⟩ | ⟨A, hA, w, hw, hpos⟩
    · exact hnoMix_old ℓ ((State.containsLoanShr_iff_anyValTree _ _).mpr (.inl ⟨id', w, hid', hpos⟩))
    · rcases List.mem_append.mp hA with hΩ | hAs
      · exact hnoMix_old ℓ ((State.containsLoanShr_iff_anyValTree _ _).mpr (.inr ⟨A, hΩ, w, hw, hpos⟩))
      · obtain ⟨hfr, hz_bm⟩ := (hwf_as_lshr ℓ).2 (by
          have hp := Val.containsLoanShr_iff_countLoanShr_pos.mp ((Val.containsLoanShr_iff_treeSum_pos ℓ w).mpr hpos)
          exact list_sum_map_pos_of_mem_pos_nl (f := fun B => listSumCnt (Val.countLoanShr ℓ) B.vals) hAs
            (list_sum_map_pos_of_mem_pos_nl hw hp))
        have hzl_n := isZeroOf_countLoanMut_of_freshLoan hfr
        have hzb_n := isZeroOf_countBorrowMut_of_freshLoan hfr
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [habs, State.containsLoanMut_iff_anyValTree] at h
          rcases h with ⟨i, z, hg, hp⟩ | ⟨B, hB, z, hz, hp⟩
          · have := hzl_n.1 i z hg; have := val_containsLoanMut_iff_countLoanMut_pos_nl.mp ((Val.containsLoanMut_iff_treeSum_pos ℓ z).mpr hp); omega
          · rcases List.mem_append.mp hB with hΩ | hAs'
            · have := absSumCnt_mem_eq_zero_nl hzl_n.2 B hΩ z hz
              have := val_containsLoanMut_iff_countLoanMut_pos_nl.mp ((Val.containsLoanMut_iff_treeSum_pos ℓ z).mpr hp); omega
            · have hcw := (Val.containsLoanShr_iff_treeSum_pos ℓ w).mpr hpos
              have hcm := (Val.containsLoanMut_iff_treeSum_pos ℓ z).mpr hp
              rw [hwf_as_mix ℓ A hAs B hAs' w hw z hz hcw] at hcm; cases hcm
        · rw [habs, State.containsBorrowMut_iff_anyValTree] at h
          rcases h with ⟨i, z, hg, hp⟩ | ⟨B, hB, z, hz, hp⟩
          · have := hzb_n.1 i z hg; rw [treeSum_fBorMut_eq_countBorrowMut_nl] at hp; omega
          · rcases List.mem_append.mp hB with hΩ | hAs'
            · have := absSumCnt_mem_eq_zero_nl hzb_n.2 B hΩ z hz
              rw [treeSum_fBorMut_eq_countBorrowMut_nl] at hp; omega
            · have := absSumCnt_mem_eq_zero_nl hz_bm B hAs' z hz
              rw [treeSum_fBorMut_eq_countBorrowMut_nl] at hp; omega
  have hu_abs : Ω_abs.UniqueLoanShr := fun ℓ => by
    rw [habs]
    exact atMostOneOf_pushAbsList_nl (hu_n ℓ) (hwf_as_lshr ℓ).1 fun hp =>
      isZeroOf_countLoanShr_of_freshLoan ((hwf_as_lshr ℓ).2 hp).1
  have hclean_abs : Ω_abs.LoanShrClean := by
    rw [habs]; refine ⟨hclean_n.1, ?_⟩
    change absSumCnt Val.badLoanShrClean (Ω_n.abs ++ As) = 0
    simp only [absSumCnt, List.map_append, List.sum_append]
    have ha : (As.map fun A => listSumCnt Val.badLoanShrClean A.vals).sum = 0 :=
      absSumCnt_eq_zero_of_all_zero_nl fun B hB w hw => by
        rcases hwf_as_vals B hB w hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _, _, hcl, _⟩
        · rfl
        · rfl
        · rfl
        · exact hcl
    change absSumCnt Val.badLoanShrClean Ω_n.abs + (As.map fun A => listSumCnt Val.badLoanShrClean A.vals).sum = 0
    rw [hclean_n.2, ha]
  have hsym_abs : Ω_abs.UniqueSym := fun σ => by
    rw [habs, atMostOneSym_iff]
    exact atMostOneOf_pushAbsList_nl ((atMostOneSym_iff).mp (hΩ_n.uniqueSym σ)) (hwf_as_sym σ).1
      fun hp => isZeroOf_countSym_of_freshSym ((hwf_as_sym σ).2 hp).1
  have hlm_abs : Ω_abs.UniqueLoanMut := fun ℓ => by
    rw [habs, atMostOneLoanMut_iff]
    exact atMostOneOf_pushAbsList_nl ((atMostOneLoanMut_iff).mp (hΩ_n.uniqueLoanMut ℓ)) (hwf_as_lm ℓ).1
      fun hp => isZeroOf_countLoanMut_of_freshLoan ((hwf_as_lm ℓ).2 hp)
  have hbm_abs : Ω_abs.UniqueBorrowMut := fun ℓ => by
    rw [habs, atMostOneBorrowMut_iff]
    rcases (EvalArgs.borrowMut_inv_cw_nl hΩ₀ hargs ℓ).1 with ⟨hz_n, hle⟩ | ⟨hamo_n, hz_args⟩
    · have hle_as : absSumCnt (Val.countBorrowMut ℓ) As ≤ 1 := Nat.le_trans (hwf_as_bm ℓ) hle
      exact atMostOneOf_pushAbsList_nl
        ⟨fun i w h => by have := hz_n.1 i w h; omega, fun i₁ _ _ _ _ h1 _ => by have := hz_n.1 i₁ _ h1; omega,
         by rw [hz_n.2]; exact Nat.zero_le _, fun ⟨⟨i, w, h, hp⟩, _⟩ => by have := hz_n.1 i w h; omega⟩
        hle_as fun _ => hz_n
    · have hz_as : absSumCnt (Val.countBorrowMut ℓ) As = 0 := by have := hwf_as_bm ℓ; omega
      exact atMostOneOf_pushAbsList_nl hamo_n (by omega) fun hp => by omega
  have hnstk_abs : Ω_abs.NoStackedLoanShr := by
    rw [habs]; refine ⟨hΩ_n.noStackedLoanShr.1, fun A hA w hw => ?_⟩
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hΩ_n.noStackedLoanShr.2 A hΩ w hw
    · rcases hwf_as_vals A hAs w hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _, hnstk, _⟩
      · rfl
      · rfl
      · rfl
      · exact hnstk
  have hshrt_abs : ∀ ℓ, ∃ τ_ref, IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω_abs ∧
      IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_abs ∧ v_out.badBorrowShrResTy ℓ τ_ref = 0 := by
    intro ℓ
    by_cases hz : absSumCnt (Val.countLoanShr ℓ) As = 0
    · obtain ⟨τ_ref, hzl₀, hzb₀⟩ := hΩ₀.sharedLoansTyped ℓ
      obtain ⟨hzl_n, hzb_n, hvs⟩ := EvalArgs.preserves_badShr_zero_nl hΩ₀.allUniqueAbs hargs hzl₀ hzb₀
      obtain ⟨has_bsr, hv_bsr⟩ := hwf_a_in_bad_bsr ℓ τ_ref hzb_n (fun v hv => (hvs v hv).2)
      refine ⟨τ_ref, ?_, ?_, hv_bsr hz⟩
      · rw [habs]
        refine ⟨hzl_n.1, ?_⟩
        change absSumCnt (Val.badLoanShrTy ℓ τ_ref) (Ω_n.abs ++ As) = 0
        simp only [absSumCnt, List.map_append, List.sum_append]
        have ha : (As.map fun A => listSumCnt (Val.badLoanShrTy ℓ τ_ref) A.vals).sum = 0 :=
          absSumCnt_eq_zero_of_all_zero_nl fun B hB w hw => by
            have h1 := Val.badLoanShrTy_le_countLoanShr ℓ τ_ref w
            have h2 := absSumCnt_mem_eq_zero_nl hz B hB w hw
            omega
        change absSumCnt (Val.badLoanShrTy ℓ τ_ref) Ω_n.abs + (As.map fun A => listSumCnt (Val.badLoanShrTy ℓ τ_ref) A.vals).sum = 0
        rw [hzl_n.2, ha]
      · rw [habs]
        refine ⟨hzb_n.1, ?_⟩
        change absSumCnt (Val.badBorrowShrResTy ℓ τ_ref) (Ω_n.abs ++ As) = 0
        simp only [absSumCnt, List.map_append, List.sum_append]
        have ha := absSumCnt_eq_zero_of_all_zero_nl (has_bsr hz)
        dsimp only [absSumCnt] at ha
        change absSumCnt (Val.badBorrowShrResTy ℓ τ_ref) Ω_n.abs + (As.map fun A => listSumCnt (Val.badBorrowShrResTy ℓ τ_ref) A.vals).sum = 0
        rw [hzb_n.2, ha]
    · have hp : 1 ≤ absSumCnt (Val.countLoanShr ℓ) As := Nat.pos_of_ne_zero hz
      have hfr := ((hwf_as_lshr ℓ).2 hp).1
      obtain ⟨τ_c, ha_c, hv_c, has_bsr⟩ := hwf_canon ℓ
      obtain ⟨hzl_n, hzb_n⟩ := isZeroOf_badShr_of_freshLoan hfr τ_c
      have hvs : ∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_c = 0 := fun v hv => by
        cases hcb : v.containsBorrowShrRes ℓ
        · have hle := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_c v
          have hz_c := val_countBorrowShrRes_eq_zero_of_false_nl hcb
          omega
        · exfalso; exact hfr (State.containsLoan_of_containsLoanShr (hwf_arg_bsr_not_fresh v hv ℓ hcb))
      refine ⟨τ_c, ?_, ?_, hv_c⟩
      · rw [habs]
        refine ⟨hzl_n.1, ?_⟩
        change absSumCnt (Val.badLoanShrTy ℓ τ_c) (Ω_n.abs ++ As) = 0
        simp only [absSumCnt, List.map_append, List.sum_append]
        change absSumCnt (Val.badLoanShrTy ℓ τ_c) Ω_n.abs + absSumCnt (Val.badLoanShrTy ℓ τ_c) As = 0
        rw [hzl_n.2, ha_c]
      · rw [habs]
        refine ⟨hzb_n.1, ?_⟩
        change absSumCnt (Val.badBorrowShrResTy ℓ τ_c) (Ω_n.abs ++ As) = 0
        simp only [absSumCnt, List.map_append, List.sum_append]
        have ha := absSumCnt_eq_zero_of_all_zero_nl (has_bsr hzb_n hvs)
        dsimp only [absSumCnt] at ha
        change absSumCnt (Val.badBorrowShrResTy ℓ τ_c) Ω_n.abs + (As.map fun A => listSumCnt (Val.badBorrowShrResTy ℓ τ_c) A.vals).sum = 0
        rw [hzb_n.2, ha]
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have hnotShr : h.insideSharedValue = Bool.false := ResolvePlace.insideSharedValue_false_of_ne_imm hres (by decide)
  have huniq_abs := hall_abs.uniqueAbsIn h
  have hv_lshr_cnt : ∀ ℓ, v_out.countLoanShr ℓ = 0 := fun ℓ => by
    rw [← treeSum_fLoanShr_eq_countLoanShr_nl]; exact hwf_v_out_lshr ℓ
  have hv_clean := val_badLoanShrClean_eq_zero_of_lshr_zero_nl hwf_v_out_lshr
  obtain ⟨hu_fin, hclean_fin, _⟩ :=
    assign_write_loanShr hall_abs hu_abs hclean_abs hlook hupd hfresh hnotShr hv_lshr_cnt hv_clean
  obtain ⟨hebor_abs, hsbor_abs, _, hv_bor_out⟩ := InstSig.preserves_borrowsHaveLoan hinst hret_regs hebor_n hsbor_n
  obtain ⟨hebor_fin, hsbor_fin⟩ :=
    assign_write_borrowsHaveLoan hu_abs (habs ▸ hebor_abs) (habs ▸ hsbor_abs) hlook hupd hfresh hnotAbs (habs ▸ hv_bor_out)
  have hwaits_abs : Ω_abs.WaitsOnWF := habs ▸ InstSig.preserves_waitsOnWF_ws2 hinst hwaits_n hws2
  have hwaits_fin : Ω_fin.WaitsOnWF :=
    State.WaitsOnWF.of_abs_eq_nl (by rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd]) hwaits_abs
  have hpend_abs : Ω_abs.PendingProjWF := habs ▸ InstSig.preserves_pendingProjWF_ws2 hinst hpend_n hret_regs hws2
  have hpend_fin : Ω_fin.PendingProjWF := pendingProjWF_of_call_assign_nl hpend_abs hnotAbs hlook hupd hfresh
  obtain ⟨id₀, v_r, v_r', vh, hid₀, hvl, hvu, _⟩ := id_lookup_update_of_insideAbs_false hnotAbs hlook hupd
  have hvp_nstk : v_p.noStackedLoanShr = Bool.true :=
    val_noStackedLoanShr_of_lookup_nl (hnstk_abs.1 id₀ v_r hid₀) hvl
  have hvp_env : v_p.isEnvVal = Bool.true :=
    val_isEnvVal_of_lookup_nl (by rw [habs] at hid₀; exact hΩ_n.envIsEnvVal id₀ v_r hid₀) hvl
  have hall_fin : Ω_fin.AllUniqueAbs := by
    simpa [Ω_fin, State.AllUniqueAbs, State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd] using hall_abs
  have hnoMix_fin : Ω_fin.NoMixedLoans := fun ℓ hshr => by
    have hshr_abs : Ω_abs.containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases hshr with ⟨id', w, hid', hp⟩ | ⟨A, hA, w, hw, hp⟩
      · by_cases he : id' = .unnamed u
        · subst he; rw [State.set_self] at hid'; cases hid'
          exact State.AnyValTree.of_lookup hlook hp
        · rw [State.set_ne _ _ he] at hid'
          rcases State.AnyValTree.of_update hupd (.inl ⟨id', w, hid', hp⟩) with h₀ | hvo
          · exact h₀
          · rw [hwf_v_out_lshr ℓ] at hvo; cases hvo
      · rw [State.set_abs] at hA
        rcases State.AnyValTree.of_update hupd (.inr ⟨A, hA, w, hw, hp⟩) with h₀ | hvo
        · exact h₀
        · rw [hwf_v_out_lshr ℓ] at hvo; cases hvo
    obtain ⟨hlm_abs, hbm_abs⟩ := hnoMix_abs ℓ hshr_abs
    refine ⟨fun h => hlm_abs ?_, fun h => ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hp⟩ | ⟨A, hA, w, hw, hp⟩
      · by_cases he : id' = .unnamed u
        · subst he; rw [State.set_self] at hid'; cases hid'; exact State.AnyValTree.of_lookup hlook hp
        · rw [State.set_ne _ _ he] at hid'
          rcases State.AnyValTree.of_update hupd (.inl ⟨id', w, hid', hp⟩) with h₀ | hvo
          · exact h₀
          · rw [(hwf_v_out_lmut ℓ).1] at hvo; cases hvo
      · rw [State.set_abs] at hA
        rcases State.AnyValTree.of_update hupd (.inr ⟨A, hA, w, hw, hp⟩) with h₀ | hvo
        · exact h₀
        · rw [(hwf_v_out_lmut ℓ).1] at hvo; cases hvo
    · rw [State.containsBorrowMut_iff_anyValTree] at h
      rcases h with ⟨id', w, hid', hp⟩ | ⟨A, hA, w, hw, hp⟩
      · by_cases he : id' = .unnamed u
        · subst he; rw [State.set_self] at hid'; cases hid'
          exact hbm_abs ((State.containsBorrowMut_iff_anyValTree _ _).mpr (State.AnyValTree.of_lookup hlook hp))
        · rw [State.set_ne _ _ he] at hid'
          rcases State.AnyValTree.of_update hupd (.inl ⟨id', w, hid', hp⟩) with h₀ | hvo
          · exact hbm_abs ((State.containsBorrowMut_iff_anyValTree _ _).mpr h₀)
          · obtain ⟨hfr, ha_nl⟩ := hwf_v_out_fbor ℓ hvo
            rw [habs, State.containsLoanShr_iff_anyValTree] at hshr_abs
            rcases hshr_abs with ⟨i, z, hg, hpz⟩ | ⟨B, hB, z, hz, hpz⟩
            · exact hfr (State.containsLoan_of_containsLoanShr ((State.containsLoanShr_iff_anyValTree _ _).mpr (.inl ⟨i, z, hg, hpz⟩)))
            · rcases List.mem_append.mp hB with hΩ | hAs
              · exact hfr (State.containsLoan_of_containsLoanShr ((State.containsLoanShr_iff_anyValTree _ _).mpr (.inr ⟨B, hΩ, z, hz, hpz⟩)))
              · have hc := (Val.containsLoanShr_iff_treeSum_pos ℓ z).mpr hpz
                rw [ha_nl B hAs z hz] at hc; cases hc
      · rw [State.set_abs] at hA
        rcases State.AnyValTree.of_update hupd (.inr ⟨A, hA, w, hw, hp⟩) with h₀ | hvo
        · exact hbm_abs ((State.containsBorrowMut_iff_anyValTree _ _).mpr h₀)
        · obtain ⟨hfr, ha_nl⟩ := hwf_v_out_fbor ℓ hvo
          rw [habs, State.containsLoanShr_iff_anyValTree] at hshr_abs
          rcases hshr_abs with ⟨i, z, hg, hpz⟩ | ⟨B, hB, z, hz, hpz⟩
          · exact hfr (State.containsLoan_of_containsLoanShr ((State.containsLoanShr_iff_anyValTree _ _).mpr (.inl ⟨i, z, hg, hpz⟩)))
          · rcases List.mem_append.mp hB with hΩ | hAs
            · exact hfr (State.containsLoan_of_containsLoanShr ((State.containsLoanShr_iff_anyValTree _ _).mpr (.inr ⟨B, hΩ, z, hz, hpz⟩)))
            · have hc := (Val.containsLoanShr_iff_treeSum_pos ℓ z).mpr hpz
              rw [ha_nl B hAs z hz] at hc; cases hc
  have hsym_fin : Ω_fin.UniqueSym := fun σ => by
    rw [atMostOneSym_iff]
    by_cases hp : 1 ≤ v_out.countSym σ
    · obtain ⟨hfr, hz_as⟩ := (hwf_v_out_sym σ).2 hp
      have hz_n := isZeroOf_countSym_of_freshSym hfr
      have hz_abs : IsZeroOf (Val.countSym σ) Ω_abs := by
        rw [habs]; refine ⟨hz_n.1, ?_⟩
        change absSumCnt (Val.countSym σ) (Ω_n.abs ++ As) = 0
        simp only [absSumCnt, List.map_append, List.sum_append]
        change absSumCnt (Val.countSym σ) Ω_n.abs + absSumCnt (Val.countSym σ) As = 0
        rw [hz_n.2, hz_as]
      exact atMostOneOf_move_to_set_of_zero_nl (valStepAdditive_countSym σ) hz_abs hnotAbs hlook hupd huniq_abs
        (hwf_v_out_sym σ).1 hfresh
    · have hz_vo : v_out.countSym σ = 0 := by omega
      exact ((atMostOneSym_iff).mp (hsym_abs σ)).of_move_to_set (valStepAdditive_countSym σ)
        hlook hupd huniq_abs hz_vo hfresh (Nat.le_refl _)
  have hlm_fin : Ω_fin.UniqueLoanMut := fun ℓ => by
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hlm_abs ℓ)).of_move_to_set (valStepAdditive_countLoanMut ℓ)
      hlook hupd huniq_abs (hwf_v_out_lmut ℓ).2 hfresh (Nat.le_refl _)
  have hbm_fin : Ω_fin.UniqueBorrowMut := fun ℓ => by
    rw [atMostOneBorrowMut_iff]
    by_cases hp : 1 ≤ v_out.countBorrowMut ℓ
    · obtain ⟨hfr, hz_as⟩ := (hwf_v_out_bm ℓ).2 hp
      have hz_n := isZeroOf_countBorrowMut_of_freshLoan hfr
      have hz_abs : IsZeroOf (Val.countBorrowMut ℓ) Ω_abs := by
        rw [habs]; refine ⟨hz_n.1, ?_⟩
        change absSumCnt (Val.countBorrowMut ℓ) (Ω_n.abs ++ As) = 0
        simp only [absSumCnt, List.map_append, List.sum_append]
        change absSumCnt (Val.countBorrowMut ℓ) Ω_n.abs + absSumCnt (Val.countBorrowMut ℓ) As = 0
        rw [hz_n.2, hz_as]
      exact atMostOneOf_move_to_set_of_zero_nl (valStepAdditive_countBorrowMut ℓ) hz_abs hnotAbs hlook hupd huniq_abs
        (hwf_v_out_bm ℓ).1 hfresh
    · have hz_vo : v_out.countBorrowMut ℓ = 0 := by omega
      exact ((atMostOneBorrowMut_iff).mp (hbm_abs ℓ)).of_move_to_set (valStepAdditive_countBorrowMut ℓ)
        hlook hupd huniq_abs hz_vo hfresh (Nat.le_refl _)
  have hnstk_fin : Ω_fin.NoStackedLoanShr := by
    have h1 := State.NoStackedLoanShr.of_update hnstk_abs hupd hwf_v_out_env.1
      (.inr fun h' he => by subst he; simp [Hole.insideSharedValue, ValStep.isShared] at hnotShr)
    exact h1.set (.unnamed u) hvp_nstk
  have henv_fin : Ω_fin.EnvIsEnvVal := by
    have h1 := State.EnvIsEnvVal.of_update (by rw [habs]; exact hΩ_n.envIsEnvVal) hupd
      fun _ => hwf_v_out_env.2.1
    exact h1.set (.unnamed u) hvp_env
  have hshrt_fin : Ω_fin.SharedLoansTyped := fun ℓ => by
    obtain ⟨τ_ref, hzl, hzb, hv_b⟩ := hshrt_abs ℓ
    obtain ⟨hf_l, _⟩ := state_update_badLoanShrTy_balance ℓ τ_ref hlook hupd huniq_abs (.inl hnotShr)
    obtain ⟨id_b, v₀_b, _, hid_b, _, hle_l, _⟩ := hf_l hnotAbs
    have hvr_l : v₀_b.badLoanShrTy ℓ τ_ref = 0 := hzl.1 id_b v₀_b hid_b
    have hvp_l : v_p.badLoanShrTy ℓ τ_ref = 0 := by omega
    have hvp_b : v_p.badBorrowShrResTy ℓ τ_ref = 0 := by
      cases hc : v_p.badBorrowShrResTy ℓ τ_ref with
      | zero => rfl
      | succ k =>
        exfalso
        exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook huniq_abs
          (by rw [hc]; omega) hzb
    exact ⟨τ_ref,
      (isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq_abs (.inl hnotShr)
        (by rw [hwf_v_out_env.2.2]; exact Nat.zero_le _)).of_set_zero_general (.unnamed u) hvp_l,
      (hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq_abs
        (by rw [hv_b]; exact Nat.zero_le _)).of_set_zero_general (.unnamed u) hvp_b⟩
  have habs_n_eq : Ω_n.abs = Ω₀.abs := evalArgs_abs_eq_nl hargs
  have hslot_n : Ω_n.PendingProjSlotWF := hslot₀.of_abs_projs_eq (by rw [habs_n_eq])
  have hslot_abs : Ω_abs.PendingProjSlotWF := by
    rw [habs]
    by_cases hni : nestedInnerRegionsOf regions paramTys retTy = []
    · obtain ⟨absIds, A_in, A_out, _, _, _, _, _, _, hin, hout, _, _, _, _, _, _, _, _, _, rfl⟩ :=
        InstSig.abs_spec hinst hni
      refine pendingProjSlotWF_pushAbsList_no_pending_nl hslot_n fun A hA p hp => ?_
      rcases List.mem_append.mp hA with hA | hst
      · obtain ⟨⟨_, r⟩, hm, rfl⟩ := List.mem_map.mp hA
        have hr := (List.of_mem_zip hm).2
        rcases List.mem_append.mp hp with h₁ | h₂
        · exact ProjInputs.no_pending_nl (hin r hr) p h₁
        · exact ProjOutput.no_pending_nl hout r p h₂
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst; cases hp
    · refine hinst.preserves_pendingProjSlotWF hpend_n hslot_n (hparams_noRef hni) (fun ℓ => ?_)
        (fun ℓ ⟨v, hv, hbm⟩ B hB => ?_)
      · rcases (EvalArgs.borrowMut_inv_cw_nl hΩ₀ hargs ℓ).1 with ⟨_, hle⟩ | ⟨_, hz⟩ <;>
          simpa [listSumCnt] using (by omega : (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1)
      · have hpos : 1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum :=
          list_sum_map_pos_of_mem_pos_nl hv (Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbm)
        rcases (EvalArgs.borrowMut_inv_cw_nl hΩ₀ hargs ℓ).1 with ⟨hz, _⟩ | ⟨_, hz0⟩
        · exact Bool.eq_false_iff.mpr fun htrue => by
            obtain ⟨w, hw, hwb⟩ := List.any_eq_true.mp htrue
            have h1 := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hwb
            have := absSumCnt_mem_eq_zero_nl hz.2 B hB w hw; omega
        · omega
  have hslot_fin : Ω_fin.PendingProjSlotWF := (hslot_abs.of_update hupd).set (.unnamed u) v_p
  have hno_nr_bm : ∀ {v : Val}, (∀ ℓ', v.countBorrowMut ℓ' = 0) → absValNoNestedRef v = Bool.true := by
    intro v
    induction v with
    | borrowMut ℓ' _ => intro h; have := h ℓ'; simp [Val.countBorrowMut] at this
    | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
    | pair _ _ ih₀ ih₁ =>
      intro h
      simp only [absValNoNestedRef, Bool.and_eq_true]
      exact ⟨ih₀ fun ℓ' => by have := h ℓ'; simp [Val.countBorrowMut] at this; omega,
             ih₁ fun ℓ' => by have := h ℓ'; simp [Val.countBorrowMut] at this; omega⟩
    | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | ignored _ | loanMut _ _
    | borrowShr _ _ | borrowRes _ _ | bot _ => intro _; rfl
  have has_nr : ∀ A ∈ As, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true := fun A hA w hw => by
    rcases hwf_as_vals A hA w hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _, _, _, hbm⟩
    · rfl
    · rfl
    · rfl
    · exact hno_nr_bm hbm
  have habs_nr_fin : ∀ A ∈ Ω_fin.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true := fun A hA w hw => by
    have habs_fin_eq : Ω_fin.abs = Ω_n.abs ++ As := by
      rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd, habs]; rfl
    rw [habs_fin_eq] at hA
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact habs_nr₀ A (habs_n_eq ▸ hΩ) w hw
    · exact has_nr A hAs w hw
  exact ⟨⟨hall_fin, hnoMix_fin, hsym_fin, hlm_fin, hbm_fin, hnstk_fin, henv_fin, hshrt_fin⟩,
    hu_fin, hclean_fin, hebor_fin, hsbor_fin, hwaits_fin, hpend_fin, hslot_fin, habs_nr_fin,
    ⟨hwf_v_out_lshr, hwf_v_out_lmut, hwf_v_out_env, hwf_v_out_sym, hwf_v_out_bm,
     hwf_v_out_fbor, hwf_as_abs, hwf_as_vals, hwf_as_sym, hwf_as_lm, hwf_as_bm, hwf_as_lshr,
     hwf_canon, hwf_a_in_bad_bsr, hwf_arg_bsr_not_fresh, hwf_as_mix⟩⟩

end CallNestedBaseWF

/-! ## Section 3: `StateProjWF`, `ExtSymCtxPin`, & Combined Call WF (`callSymbolic_nested_wf`, `callSymbolic_flat_wf`) -/

section CallNestedStateProjWF

private def valCountSymB (σ : SymId) : Val → Nat
  | .symB σ' _ => if σ' == σ then 1 else 0
  | .pair a b => valCountSymB σ a + valCountSymB σ b
  | .left a _ | .right a _ | .borrowMut _ a | .loanShr _ a => valCountSymB σ a
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .ignored _ => 0

private theorem valCountSymB_le_countSym_nl (σ : SymId) (v : Val) :
    valCountSymB σ v ≤ v.countSym σ := by
  induction v with
  | symB σ' _ => by_cases he : σ' = σ <;> simp [valCountSymB, Val.countSym, he]
  | sym _ _ => simp [valCountSymB, Val.countSym]
  | pair _ _ iha ihb => simp only [valCountSymB, Val.countSym]; omega
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [valCountSymB, Val.countSym]; exact ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact Nat.le_refl _

private theorem valCountSymB_pos_iff_mem_valAllSymBs_nl {σ : SymId} {v : Val} :
    0 < valCountSymB σ v ↔ σ ∈ valAllSymBs v := by
  induction v with
  | symB σ' _ =>
    simp only [valCountSymB, valAllSymBs, List.mem_singleton]
    by_cases h : σ' = σ
    · subst h; simp
    · simp [beq_false_of_ne h, Ne.symm h]
  | pair _ _ iha ihb =>
    simp only [valCountSymB, valAllSymBs, List.mem_append, Nat.add_pos_iff_pos_or_pos]
    exact or_congr iha ihb
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [valCountSymB, valAllSymBs] using ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ =>
    simp [valCountSymB, valAllSymBs]

private theorem valHoleAdditive_valCountSymB_nl (σ : SymId) : ValHoleAdditive (valCountSymB σ) where
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := Nat.add_comm _ _
  loanShr_ge _ _ := Nat.le_refl _
  loanShr_diff _ _ _ := Nat.add_comm _ _

private theorem valCountSymB_eq_zero_iff_nl {σ : SymId} {v : Val} :
    valCountSymB σ v = 0 ↔ valContainsSymB σ v = Bool.false := by
  have h1 : (0 < valCountSymB σ v) ↔ valContainsSymB σ v = Bool.true := by
    rw [valCountSymB_pos_iff_mem_valAllSymBs_nl, mem_valAllSymBs_iff]
  cases hc : valContainsSymB σ v
  · simp only [hc, Bool.false_eq_true, iff_false, Nat.not_lt] at h1
    exact ⟨fun _ => rfl, fun _ => Nat.eq_zero_of_le_zero h1⟩
  · simp only [hc, iff_true] at h1
    exact ⟨fun h0 => by omega, fun h => by cases h⟩

private theorem isZeroOf_valCountSymB_iff_not_mem_nl {σ : SymId} {Ω : State} :
    IsZeroOf (valCountSymB σ) Ω ↔ σ ∉ stateValSymBs Ω := by
  rw [mem_stateValSymBs_iff]
  constructor
  · rintro ⟨henv, habs⟩ (⟨id, v, hg, hc⟩ | ⟨A, hA, v, hv, hc⟩)
    · have := valCountSymB_eq_zero_iff_nl.mp (henv id v hg); simp_all
    · have := valCountSymB_eq_zero_iff_nl.mp (absSumCnt_mem_eq_zero_nl habs A hA v hv); simp_all
  · intro hnp
    refine ⟨fun id v hg => valCountSymB_eq_zero_iff_nl.mpr ?_,
        absSumCnt_eq_zero_of_all_zero_nl fun A hA v hv => valCountSymB_eq_zero_iff_nl.mpr ?_⟩
    · cases hc : valContainsSymB σ v with | false => rfl | true => exact False.elim (hnp (.inl ⟨id, v, hg, hc⟩))
    · cases hc : valContainsSymB σ v with | false => rfl | true => exact False.elim (hnp (.inr ⟨A, hA, v, hv, hc⟩))

private theorem val_update_symBWithTy_imp_nl {σ : SymId} {τ : Ty} {w : Val}
    {v : Val} {vh : ValHole} {u v' : Val}
    (hl : v.lookup vh = some u) (hu : v.update vh w = some v')
    (hc : valContainsSymBWithTy v σ τ = Bool.true) :
    valContainsSymBWithTy v' σ τ = Bool.true ∨ valContainsSymBWithTy u σ τ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact .inr hc
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hl hu <;>
        try (cases hu; done) <;> try (cases hl; done)
      · obtain ⟨v₀', hu₀, rfl⟩ := hu
        simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact (ih₀ hl hu₀ h0).imp_left .inl
        · exact .inl (.inr h1)
      · obtain ⟨v₁', hu₁, rfl⟩ := hu
        simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact .inl (.inl h0)
        · exact (ih₁ hl hu₁ h1).imp_left .inr
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact .inr hc
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hl hu <;>
        try (cases hu; done) <;> try (cases hl; done)
      obtain ⟨v₀', hu₀, rfl⟩ := hu
      simpa [valContainsSymBWithTy] using ih (v' := v₀') hl hu₀ hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact .inr hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup, Option.bind] at hl <;> cases hl

private theorem val_update_containsAnySymWithTy_imp_nl {σ : SymId} {τ : Ty} {w : Val}
    (hw : valContainsAnySymWithTy w σ τ = Bool.false) :
    ∀ {vh : ValHole} {v v' : Val},
      v.update vh w = some v' → valContainsAnySymWithTy v' σ τ = Bool.true →
      valContainsAnySymWithTy v σ τ = Bool.true := by
  intro vh v v' hu hc
  rcases valContainsAnySymWithTy_of_update hu hc with h0 | h1
  · exact h0
  · rw [hw] at h1; cases h1

private theorem val_containsSym_of_update_nl {σ : SymId}
    {v : Val} {vh : ValHole} {w v' : Val}
    (hu : v.update vh w = some v') (hc : v'.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true ∨ w.containsSym σ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hu; subst hu; exact .inr hc
    · rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try (cases hu; done)
      · obtain ⟨v₀', hu₀, rfl⟩ := hu
        simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact (ih₀ hu₀ h0).imp_left .inl
        · exact .inl (.inr h1)
      · obtain ⟨v₁', hu₁, rfl⟩ := hu
        simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact .inl (.inl h0)
        · exact (ih₁ hu₁ h1).imp_left .inr
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hu; subst hu; exact .inr hc
    · rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try (cases hu; done)
      obtain ⟨v₀', hu₀, rfl⟩ := hu
      exact ih hu₀ hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hu; subst hu; exact .inr hc
    · rw [Val.update_prepend] at hu; cases δ₀ <;> simp only at hu <;> cases hu

private theorem val_update_containsSym_imp_nl {σ : SymId} {w : Val} (hw : w.containsSym σ = Bool.false) :
    ∀ {vh : ValHole} {v v' : Val},
      v.update vh w = some v' → v'.containsSym σ = Bool.true → v.containsSym σ = Bool.true := by
  intro vh v v' hu hc
  rcases val_containsSym_of_update_nl hu hc with h0 | h1
  · exact h0
  · rw [hw] at h1; cases h1

private theorem copyVal_proj_props_nl {m : SymMode} {Ω : State} {v v' : Val}
    (hc : CopyVal m Ω v v') :
    (∀ σ, valCountSymB σ v' = 0) ∧
    (∀ σ τ, valContainsSymBWithTy v' σ τ = Bool.false) ∧
    (∀ σ, ¬ Ω.FreshSym σ → v'.containsSym σ = Bool.false) := by
  induction hc with
  | scalar _ | rawPtr _ _ _ | sharedBorrow _ _ =>
    exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨fun σ => by simp [valCountSymB, ih₀.1 σ, ih₁.1 σ],
      fun σ τ => by simp [valContainsSymBWithTy, ih₀.2.1 σ τ, ih₁.2.1 σ τ],
      fun σ hnfr => by simp [Val.containsSym, ih₀.2.2 σ hnfr, ih₁.2.2 σ hnfr]⟩
  | @sym σ σ' τ _ hfr _ =>
    refine ⟨fun _ => rfl, fun _ _ => rfl, fun s hnfr => ?_⟩
    simp only [Val.containsSym, beq_eq_false_iff_ne]
    exact fun he => hnfr (he.symm ▸ hfr)

private theorem val_countSym_holeAdditive_nl (σ : SymId) : ValHoleAdditive (Val.countSym σ) where
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := Nat.add_comm _ _
  loanShr_ge _ _ := Nat.le_refl _
  loanShr_diff _ _ _ := Nat.add_comm _ _

private theorem atMostOneSym_isZeroOf_move_nl {σ : SymId} {Ω Ω' : State} {h : Hole} {u : Val} {τ_bot : Ty}
    (hu : Ω.AtMostOneSym σ) (huniq : h.UniqueAbsIn Ω) (hna : h.insideAbs = Bool.false)
    (hl : Ω.lookup h = some u) (hup : Ω.update h (.bot τ_bot) = some Ω')
    (hpos : 1 ≤ valCountSymB σ u) :
    IsZeroOf (valCountSymB σ) Ω' := by
  have ham := (atMostOneSym_iff).mp hu
  obtain ⟨id₀, v₀, v₀', hg₀, rfl, hle, hbal⟩ :=
    (state_update_hole_balance (val_countSym_holeAdditive_nl σ) hl hup huniq).1 hna
  have hle₁ := ham.1 id₀ v₀ hg₀
  have huc := valCountSymB_le_countSym_nl σ u
  have hbot : (Val.bot τ_bot).countSym σ = 0 := rfl
  have hv₀' : v₀'.countSym σ = 0 := by omega
  have hv₀_pos : 1 ≤ v₀.countSym σ := by omega
  refine ⟨fun id' w hg' => ?_, absSumCnt_eq_zero_of_all_zero_nl fun A hA w hw => ?_⟩
  · have hwc : w.countSym σ = 0 := by
      by_cases he : id' = id₀
      · subst he; rw [State.set_self] at hg'; cases hg'; exact hv₀'
      · rw [State.set_ne _ _ he] at hg'; exact ham.2.1 id₀ id' v₀ w (Ne.symm he) hg₀ hg' hv₀_pos
    have := valCountSymB_le_countSym_nl σ w; omega
  · have ha₀ : absSumCnt (Val.countSym σ) Ω.abs = 0 := by
      apply Classical.byContradiction; intro hne
      exact ham.2.2.2 ⟨⟨id₀, v₀, hg₀, hv₀_pos⟩, Nat.pos_of_ne_zero hne⟩
    have := valCountSymB_le_countSym_nl σ w
    have := absSumCnt_mem_eq_zero_nl ha₀ A hA w hw
    omega

private theorem evalOp_preserves_allUnique_uniqueSym_nl {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueSym) (heval : EvalOp m Ω op v Ω') :
    Ω'.AllUniqueAbs ∧ Ω'.UniqueSym := by
  induction heval with
  | copy _ _ | const _ => exact ⟨hall, huniq⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hall huniq
  | pair h₀ h₁ _ ih₀ ih₁ =>
    have ⟨ha₁, hu₁⟩ := ih₀ hall huniq
    exact ih₁ ha₁ hu₁
  | @move Ω_c Ω_c' p h u hr hl _ hu =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    have huniq_abs := hall.uniqueAbsIn h
    have habs : Ω_c'.abs = Ω_c.abs := State.update_abs_eq_of_not_insideAbs hna hu
    refine ⟨by simpa [State.AllUniqueAbs, habs] using hall, fun σ => ?_⟩
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniq σ)).of_hole_update_le (val_countSym_holeAdditive_nl σ) hl hu
      huniq_abs (Nat.zero_le _)

private theorem evalOp_proj_props_nl {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueSym) (heval : EvalOp m Ω op v Ω') :
    Ω'.abs = Ω.abs ∧
    (∀ σ, (σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω) ∧
      (σ ∈ valAllSymBs v → σ ∈ stateValSymBs Ω ∧ σ ∉ stateValSymBs Ω') ∧
      valCountSymB σ v ≤ 1) ∧
    (∀ σ τ, (stateContainsSymBWithTy Ω' σ τ ∨ valContainsSymBWithTy v σ τ = Bool.true) ↔
      stateContainsSymBWithTy Ω σ τ) ∧
    (∀ σ, ¬ Ω.FreshSym σ → ¬ Ω.containsValsSym σ →
      ¬ Ω'.containsValsSym σ ∧ v.containsSym σ = Bool.false) := by
  induction heval with
  | @move Ω_c Ω_c' p h u hr hl _ hu =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    have huniq_abs := hall.uniqueAbsIn h
    have habs : Ω_c'.abs = Ω_c.abs := State.update_abs_eq_of_not_insideAbs hna hu
    obtain ⟨id₀, v₀, v₀', vh, hid₀, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hl hu
    refine ⟨habs, fun σ => ⟨fun hm => ?_, ⟨fun hm => ?_, ?_⟩⟩,
      fun σ τ => ?_, fun σ _ hnv => ?_⟩
    · apply Classical.byContradiction; intro hnp
      have hz := isZeroOf_valCountSymB_iff_not_mem_nl.mpr hnp
      apply (isZeroOf_valCountSymB_iff_not_mem_nl.mp ?_) hm
      obtain ⟨id_b, v_b, v_b', hg_b, hΩ_b, hle, hbal⟩ :=
        (state_update_hole_balance (valHoleAdditive_valCountSymB_nl σ) hl hu huniq_abs).1 hna
      have hbot : valCountSymB σ (.bot p.ty) = 0 := rfl
      have hzb' : valCountSymB σ v_b' = 0 := by have := hz.1 id_b v_b hg_b; omega
      refine ⟨fun id' w hg' => ?_, by simpa [State.set_abs] using hz.2⟩
      rw [hΩ_b] at hg'
      by_cases he : id' = id_b
      · rw [he, State.set_self] at hg'; cases hg'; exact hzb'
      · rw [State.set_ne _ _ he] at hg'; exact hz.1 id' w hg'
    · refine ⟨mem_stateValSymBs_of_lookup hl (mem_valAllSymBs_iff.mp hm), ?_⟩
      rw [← isZeroOf_valCountSymB_iff_not_mem_nl]
      exact atMostOneSym_isZeroOf_move_nl (huniq σ) huniq_abs hna hl hu
        (valCountSymB_pos_iff_mem_valAllSymBs_nl.mpr hm)
    · have := (state_update_hole_balance (val_countSym_holeAdditive_nl σ) hl hu huniq_abs).1 hna
      rcases this with ⟨id_b, v_b, _, hg_b, _, hle, _⟩
      have h1 := ((atMostOneSym_iff).mp (huniq σ)).1 id_b v_b hg_b
      have h2 := valCountSymB_le_countSym_nl σ u
      have hbot : (Val.bot p.ty).countSym σ = 0 := rfl
      omega
    · constructor
      · rintro ((⟨id', w, hg', hct⟩ | ⟨A, hA, w, hw, hct⟩) | hcu)
        · by_cases he : id' = id₀
          · rw [he, State.set_self] at hg'; cases hg'
            rcases valContainsSymBWithTy_of_update hvu hct with h0 | hbot
            · exact .inl ⟨id₀, v₀, hid₀, h0⟩
            · cases hbot
          · rw [State.set_ne _ _ he] at hg'; exact .inl ⟨id', w, hg', hct⟩
        · exact .inr ⟨A, hA, w, hw, hct⟩
        · exact .inl ⟨id₀, v₀, hid₀, valContainsSymBWithTy_of_lookup hvl hcu⟩
      · rintro (⟨id', w, hg', hct⟩ | ⟨A, hA, w, hw, hct⟩)
        · by_cases he : id' = id₀
          · rw [he, hid₀] at hg'; cases hg'
            rcases val_update_symBWithTy_imp_nl hvl hvu hct with hv' | hu'
            · exact .inl (.inl ⟨id₀, v₀', State.set_self .., hv'⟩)
            · exact .inr hu'
          · exact .inl (.inl ⟨id', w, by simpa [State.set_ne _ _ he] using hg', hct⟩)
        · exact .inl (.inr ⟨A, hA, w, hw, hct⟩)
    · refine ⟨fun hc => hnv ?_, ?_⟩
      · rcases hc with ⟨id', w, hg', hcw⟩ | ⟨A, hA, hAc⟩
        · by_cases he : id' = id₀
          · rw [he, State.set_self] at hg'; cases hg'
            exact .inl ⟨id₀, v₀, hid₀, val_update_containsSym_imp_nl (w := .bot p.ty) rfl hvu hcw⟩
          · rw [State.set_ne _ _ he] at hg'; exact .inl ⟨id', w, hg', hcw⟩
        · exact .inr ⟨A, hA, hAc⟩
      · cases hc : u.containsSym σ with
        | false => rfl
        | true =>
          exfalso; apply hnv
          exact .inl ⟨id₀, v₀, hid₀, Val.containsSym_of_lookup hvl hc⟩
  | @copy Ω_c p v₀ v' hr hc =>
    obtain ⟨h1, h2, h4⟩ := copyVal_proj_props_nl hc
    exact ⟨rfl, fun σ => ⟨id, fun hm => absurd (valCountSymB_pos_iff_mem_valAllSymBs_nl.mpr hm) (by simp [h1 σ]),
      by simp [h1 σ]⟩,
      fun σ τ => by simp [h2 σ τ],
      fun σ hnfr hnv => ⟨hnv, h4 σ hnfr⟩⟩
  | const _ =>
    exact ⟨rfl, fun _ => ⟨id, fun hm => by simp [valAllSymBs] at hm, Nat.zero_le _⟩,
      fun _ _ => by simp [valContainsSymBWithTy],
      fun _ _ hnv => ⟨hnv, rfl⟩⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hall huniq
  | @pair _ _ _ _ _ v₀p v₁p h₀ h₁ _ ih₀ ih₁ =>
    have hΩ₁ := evalOp_preserves_allUnique_uniqueSym_nl hall huniq h₀
    rcases ih₀ hall huniq with ⟨habs₀, hsb₀, hiff₀, hnv₀⟩
    rcases ih₁ hΩ₁.1 hΩ₁.2 with ⟨habs₁, hsb₁, hiff₁, hnv₁⟩
    refine ⟨habs₁.trans habs₀, fun σ => ⟨fun hm => (hsb₀ σ).1 ((hsb₁ σ).1 hm), fun hm => ?_, ?_⟩,
      fun σ τ => ?_, fun σ hnfr hnv => ?_⟩
    · simp only [valAllSymBs, List.mem_append] at hm
      rcases hm with hm₀ | hm₁
      · obtain ⟨hm_in, hnot_mid⟩ := (hsb₀ σ).2.1 hm₀
        exact ⟨hm_in, fun hm₂ => hnot_mid ((hsb₁ σ).1 hm₂)⟩
      · obtain ⟨hm_mid, hnot_fin⟩ := (hsb₁ σ).2.1 hm₁
        exact ⟨(hsb₀ σ).1 hm_mid, hnot_fin⟩
    · simp only [valCountSymB]
      have hle₀ := (hsb₀ σ).2.2
      have hle₁ := (hsb₁ σ).2.2
      by_cases hp : 0 < valCountSymB σ v₀p
      · have hnot_mid := ((hsb₀ σ).2.1 (valCountSymB_pos_iff_mem_valAllSymBs_nl.mp hp)).2
        have hz₁ : valCountSymB σ v₁p = 0 :=
          Classical.byContradiction fun hne => hnot_mid ((hsb₁ σ).2.1 (valCountSymB_pos_iff_mem_valAllSymBs_nl.mp (Nat.pos_of_ne_zero hne))).1
        omega
      · omega
    · simp only [valContainsSymBWithTy, Bool.or_eq_true]
      exact ⟨fun h => by
          rcases h with h | h0 | h1
          · exact (hiff₀ σ τ).mp (.inl ((hiff₁ σ τ).mp (.inl h)))
          · exact (hiff₀ σ τ).mp (.inr h0)
          · exact (hiff₀ σ τ).mp (.inl ((hiff₁ σ τ).mp (.inr h1))),
        fun h => by
          rcases (hiff₀ σ τ).mpr h with h' | h0
          · rcases (hiff₁ σ τ).mpr h' with h'' | h1
            · exact .inl h''
            · exact .inr (.inr h1)
          · exact .inr (.inl h0)⟩
    · obtain ⟨hnv_mid, hc₀⟩ := hnv₀ σ hnfr hnv
      obtain ⟨hnv_fin, hc₁⟩ := hnv₁ σ (fun hfr => hnfr (fun hc => hfr (by
        rcases hc with hvals | ⟨A, hA, hp⟩
        · exact absurd (.inl hvals) hnv
        · simp only [RegionAbs.containsSym, Bool.or_eq_true] at hp
          rcases hp with hv | hp
          · exact absurd (.inr ⟨A, hA, hv⟩) hnv
          · exact .inr ⟨A, habs₀ ▸ hA, by simp [RegionAbs.containsSym, hp]⟩))) hnv_mid
      exact ⟨hnv_fin, by simp [Val.containsSym, hc₀, hc₁]⟩

private theorem evalArgs_proj_props_nl {m : SymMode} :
    ∀ {Ω₀ Ω_n : State} {args : List Operand} {argVals : List Val},
      Ω₀.AllUniqueAbs → Ω₀.UniqueSym → EvalArgs m Ω₀ args argVals Ω_n →
      Ω_n.abs = Ω₀.abs ∧ Ω_n.AllUniqueAbs ∧ Ω_n.UniqueSym ∧
      (∀ σ, (σ ∈ stateValSymBs Ω_n → σ ∈ stateValSymBs Ω₀) ∧
        (∀ v ∈ argVals, σ ∈ valAllSymBs v → σ ∈ stateValSymBs Ω₀ ∧ σ ∉ stateValSymBs Ω_n) ∧
        (argVals.map (valCountSymB σ)).sum ≤ 1) ∧
      (∀ σ τ, Iff (stateContainsSymBWithTy Ω_n σ τ ∨ ∃ v ∈ argVals, valContainsSymBWithTy v σ τ = Bool.true)
        (stateContainsSymBWithTy Ω₀ σ τ)) ∧
      (∀ σ, ¬ Ω₀.FreshSym σ → ¬ Ω₀.containsValsSym σ →
        ¬ Ω_n.containsValsSym σ ∧ ∀ v ∈ argVals, v.containsSym σ = Bool.false)
  | _, _, _, _, hall, huniq, .nil _ =>
    ⟨rfl, hall, huniq, fun _ => ⟨id, ⟨(fun _ hv => by cases hv), by simp⟩⟩,
     fun _ _ => ⟨(by rintro (h | ⟨_, hv, _⟩); exact h; cases hv), .inl⟩,
     fun _ _ hnv => ⟨hnv, (fun _ hv => by cases hv)⟩⟩
  | _, _, _, _, hall, huniq, .cons (Ω₁ := Ω_mid) (v := v₀_a) h₀ hrest => by
    have ⟨hall₁, huniq₁⟩ := evalOp_preserves_allUnique_uniqueSym_nl hall huniq h₀
    obtain ⟨habs₀, hsb₀, hiff₀, hnv₀⟩ := evalOp_proj_props_nl hall huniq h₀
    obtain ⟨habs₁, hall_n, huniq_n, hsb₁, hiff₁, hnv₁⟩ := evalArgs_proj_props_nl hall₁ huniq₁ hrest
    refine ⟨habs₁.trans habs₀, hall_n, huniq_n, fun σ => ?_, fun σ τ => ?_, fun σ hnfr hnv => ?_⟩
    · refine ⟨fun hm => (hsb₀ σ).1 ((hsb₁ σ).1 hm), fun w hw hm => ?_, ?_⟩
      · rcases List.mem_cons.mp hw with rfl | htl
        · obtain ⟨h0, hn1⟩ := (hsb₀ σ).2.1 hm
          exact ⟨h0, fun hn => hn1 ((hsb₁ σ).1 hn)⟩
        · obtain ⟨h1, hn⟩ := (hsb₁ σ).2.1 w htl hm
          exact ⟨(hsb₀ σ).1 h1, hn⟩
      · simp only [List.map_cons, List.sum_cons]
        have hle₀ := (hsb₀ σ).2.2
        have hle_tl := (hsb₁ σ).2.2
        by_cases hp : 0 < valCountSymB σ v₀_a
        · have hnot₁ := ((hsb₀ σ).2.1 (valCountSymB_pos_iff_mem_valAllSymBs_nl.mp hp)).2
          have hz_tl : ∀ vs : List Val, (∀ x ∈ vs, σ ∉ valAllSymBs x) → (vs.map (valCountSymB σ)).sum = 0 := by
            intro vs hvs
            induction vs with
            | nil => rfl
            | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons]
              have hx : valCountSymB σ x = 0 :=
                Nat.eq_zero_of_not_pos fun h => hvs x (.head _) (valCountSymB_pos_iff_mem_valAllSymBs_nl.mp h)
              have htl := ih fun y hy => hvs y (.tail _ hy)
              omega
          have hzero := hz_tl _ fun x hx hm_x => hnot₁ ((hsb₁ σ).2.1 x hx hm_x).1
          omega
        · omega
    · constructor
      · rintro (hn | ⟨w, hw, hcw⟩)
        · exact (hiff₀ σ τ).mp (.inl ((hiff₁ σ τ).mp (.inl hn)))
        · rcases List.mem_cons.mp hw with rfl | htl
          · exact (hiff₀ σ τ).mp (.inr hcw)
          · exact (hiff₀ σ τ).mp (.inl ((hiff₁ σ τ).mp (.inr ⟨w, htl, hcw⟩)))
      · intro h0
        rcases (hiff₀ σ τ).mpr h0 with h₁ | hcw₀
        · rcases (hiff₁ σ τ).mpr h₁ with hn | ⟨w, hw, hcw⟩
          · exact .inl hn
          · exact .inr ⟨w, .tail _ hw, hcw⟩
        · exact .inr ⟨_, .head _, hcw₀⟩
    · have hnfr₁ : ¬ Ω_mid.FreshSym σ := fun hfr => hnfr (fun hc => hfr (by
        rcases hc with hvals | ⟨A, hA, hAc⟩
        · exact absurd (.inl hvals) hnv
        · simp only [RegionAbs.containsSym, Bool.or_eq_true] at hAc
          rcases hAc with hv | hp
          · exact absurd (.inr ⟨A, hA, hv⟩) hnv
          · exact .inr ⟨A, habs₀ ▸ hA, by simp [RegionAbs.containsSym, hp]⟩))
      obtain ⟨hnv₁_val, hc₀⟩ := hnv₀ σ hnfr hnv
      obtain ⟨hnv_n, hc_tl⟩ := hnv₁ σ hnfr₁ hnv₁_val
      refine ⟨hnv_n, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | htl
      · exact hc₀
      · exact hc_tl w htl

private theorem projInput_vals_noSym_nl {vals : List Val}
    (h : ∀ w ∈ vals, (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true)) :
    ∀ w ∈ vals, ∀ σ τ,
      valContainsSymBWithTy w σ τ = Bool.false ∧
      valContainsAnySymWithTy w σ τ = Bool.false ∧
      w.containsSym σ = Bool.false ∧ σ ∉ valAllSymBs w := by
  intro w hw σ τ
  rcases h w hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;>
    exact ⟨rfl, rfl, rfl, fun hm => by simp [valAllSymBs] at hm⟩

private theorem list_sum_valCountSymB_pos_of_mem_nl {σ : SymId} {v : Val} {vs : List Val}
    (hv : v ∈ vs) (hp : 1 ≤ valCountSymB σ v) : 1 ≤ (vs.map (valCountSymB σ)).sum :=
  list_sum_map_pos_of_mem_pos_nl hv hp

private theorem llbcTyList_hasMutBorrowsIn_false_of_hasBorrows_false_nl (R : List RegionVar) :
    (∀ τs : LLBC.TyList, (∀ ρ ∈ τs.allRegions, ρ ∈ R) → τs.hasBorrows = Bool.false → τs.hasMutBorrowsIn R = Bool.false) ∧
    (∀ s : LLBC.AdtSpec, (∀ ρ ∈ s.allRegions, ρ ∈ R) → s.hasBorrows = Bool.false → s.hasMutBorrowsIn R = Bool.false) ∧
    (∀ t : LLBC.Ty, (∀ ρ ∈ t.allRegions, ρ ∈ R) → t.hasBorrows = Bool.false → t.hasMutBorrowsIn R = Bool.false) := by
  let P1 : LLBC.TyList → Prop := fun τs =>
    (∀ ρ ∈ τs.allRegions, ρ ∈ R) → τs.hasBorrows = Bool.false → τs.hasMutBorrowsIn R = Bool.false
  let P2 : LLBC.AdtSpec → Prop := fun s =>
    (∀ ρ ∈ s.allRegions, ρ ∈ R) → s.hasBorrows = Bool.false → s.hasMutBorrowsIn R = Bool.false
  let P3 : LLBC.Ty → Prop := fun t =>
    (∀ ρ ∈ t.allRegions, ρ ∈ R) → t.hasBorrows = Bool.false → t.hasMutBorrowsIn R = Bool.false
  have c_nil : P1 .nil := fun _ _ => rfl
  have c_cons : ∀ (hd : LLBC.Ty) (tl : LLBC.TyList), P3 hd → P1 tl → P1 (.cons hd tl) :=
    fun _ _ ih_hd ih_tl hsub hnb => by
      simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff]
      exact ⟨ih_hd (fun ρ hρ => hsub ρ (List.mem_append_left _ hρ)) hnb.1,
        ih_tl (fun ρ hρ => hsub ρ (List.mem_append_right _ hρ)) hnb.2⟩
  have c_adtMk : ∀ (n : LLBC.AdtName) (args : LLBC.TyList) (sz : Nat) (m : LLBC.ModelTy)
      (f : LLBC.AdtFlags) (rs : List LLBC.RegionVar) (bms : List (Option LLBC.ModelTy)),
      P1 args → P2 (.mk n args sz m f rs bms) :=
    fun n args sz m f rs bms ih_args hsub hnb => by
      change (LLBC.AdtSpec.mk n args sz m f rs bms).hasBorrows = Bool.false at hnb
      rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hnb
      dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs] at hnb
      rcases hnb with ⟨rfl, hargs⟩
      simp only [LLBC.AdtSpec.hasMutBorrowsIn, List.zip_nil_left, List.any_nil, Bool.false_or]
      exact ih_args (fun ρ hρ => hsub ρ (by simpa [LLBC.AdtSpec.allRegions] using hρ)) hargs
  exact ⟨@LLBC.TyList.rec P1 P2 P3 c_nil c_cons c_adtMk (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ ih₀ ih₁ hsub hnb => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff]
        exact ⟨ih₀ (fun ρ hρ => hsub ρ (List.mem_append_left _ hρ)) hnb.1,
          ih₁ (fun ρ hρ => hsub ρ (List.mem_append_right _ hρ)) hnb.2⟩)
      (fun _ _ ih₀ ih₁ hsub hnb => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff]
        exact ⟨ih₀ (fun ρ hρ => hsub ρ (List.mem_append_left _ hρ)) hnb.1,
          ih₁ (fun ρ hρ => hsub ρ (List.mem_append_right _ hρ)) hnb.2⟩)
      (fun _ _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ _ => rfl) (fun _ ih hsub hnb => ih hsub hnb) (fun _ ih hsub hnb => ih hsub hnb),
    @LLBC.AdtSpec.rec P1 P2 P3 c_nil c_cons c_adtMk (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ ih₀ ih₁ hsub hnb => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff]
        exact ⟨ih₀ (fun ρ hρ => hsub ρ (List.mem_append_left _ hρ)) hnb.1,
          ih₁ (fun ρ hρ => hsub ρ (List.mem_append_right _ hρ)) hnb.2⟩)
      (fun _ _ ih₀ ih₁ hsub hnb => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff]
        exact ⟨ih₀ (fun ρ hρ => hsub ρ (List.mem_append_left _ hρ)) hnb.1,
          ih₁ (fun ρ hρ => hsub ρ (List.mem_append_right _ hρ)) hnb.2⟩)
      (fun _ _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ _ => rfl) (fun _ ih hsub hnb => ih hsub hnb) (fun _ ih hsub hnb => ih hsub hnb),
    @LLBC.Ty.rec P1 P2 P3 c_nil c_cons c_adtMk (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ ih₀ ih₁ hsub hnb => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff]
        exact ⟨ih₀ (fun ρ hρ => hsub ρ (List.mem_append_left _ hρ)) hnb.1,
          ih₁ (fun ρ hρ => hsub ρ (List.mem_append_right _ hρ)) hnb.2⟩)
      (fun _ _ ih₀ ih₁ hsub hnb => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff]
        exact ⟨ih₀ (fun ρ hρ => hsub ρ (List.mem_append_left _ hρ)) hnb.1,
          ih₁ (fun ρ hρ => hsub ρ (List.mem_append_right _ hρ)) hnb.2⟩)
      (fun _ _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ _ => rfl) (fun _ ih hsub hnb => ih hsub hnb) (fun _ ih hsub hnb => ih hsub hnb)⟩

private theorem ty_hasBorrows_false_imp_hasMutBorrows_false_nl :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.hasMutBorrows = Bool.false
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.hasMutBorrows, ty_hasBorrows_false_imp_hasMutBorrows_false_nl h.1,
      ty_hasBorrows_false_imp_hasMutBorrows_false_nl h.2]
  | .unsafeCell _, h => by
    simp only [Ty.hasBorrows] at h
    simp [Ty.hasMutBorrows, ty_hasBorrows_false_imp_hasMutBorrows_false_nl h]
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .adt (.mk _ args _ _ _ rs _), h => by
    simp only [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false',
      List.isEmpty_iff] at h
    rcases h with ⟨rfl, hargs⟩
    simp only [Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn, List.zip_nil_left, List.any_nil, Bool.false_or]
    exact (llbcTyList_hasMutBorrowsIn_false_of_hasBorrows_false_nl _).1 args
      (fun _ hρ => by simpa [LLBC.AdtSpec.allRegions] using hρ) hargs
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl

private theorem projInput_projs_eq_nil_of_canUnfoldShared_nl {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      τ.canUnfoldShared = Bool.true → ProjInput Ω r v τ vals projs → projs = [] := by
  intro v τ vals projs hc h
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
    simp [ih₀ hc.1, ih₁ hc.2]
  | sumLeft _ _ _ | sumRight _ _ _ | «mut» _ => simp [Ty.canUnfoldShared] at hc
  | sharedNested _ hunf _ _ _ ih => exact ih hunf
  | @symProj _ _ τ_s _ _ _ hhead _ =>
    cases τ_s <;> simp [Ty.isSymProjHead] at hhead <;> simp [Ty.canUnfoldShared] at hc

private theorem projInput_noMut_info_nl {Ω : State} {r : RegionVar}
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (hcond : τ.hasMutBorrows = Bool.false)
    (h : ProjInput Ω r v τ vals projs) :
    (∀ p ∈ projs, ∃ σ τ', p = .projBorrows σ τ' [r] ∧ 1 ≤ valCountSymB σ v) ∧
    (∀ σ, (projs.countP fun p => p.isProjBorrows && (p.symId == σ)) ≤ valCountSymB σ v) := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ =>
    exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
  | sharedNested _ hunf _ _ hinner _ =>
    rw [projInput_projs_eq_nil_of_canUnfoldShared_nl hunf hinner]
    exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
  | pair _ _ ih₀ ih₁ =>
    have h01 := ih₀ (by simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hcond; exact hcond.1)
    have h23 := ih₁ (by simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hcond; exact hcond.2)
    refine ⟨fun p hp => ?_, fun σ => ?_⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · obtain ⟨σ, τ', rfl, hc⟩ := h01.1 p hp₀
        exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
      · obtain ⟨σ, τ', rfl, hc⟩ := h23.1 p hp₁
        exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
    · simp only [List.countP_append, valCountSymB]; have := h01.2 σ; have := h23.2 σ; omega
  | sumLeft _ _ _ ih =>
    exact ih (by simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hcond; exact hcond.1)
  | sumRight _ _ _ ih =>
    exact ih (by simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hcond; exact hcond.2)
  | @symProj σ τ_sv τ _ _ _ =>
    refine ⟨fun p hp => ?_, fun σ' => ?_⟩
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨σ, τ, rfl, by simp [valCountSymB]⟩
    · simp only [List.countP_cons, List.countP_nil, AbsProj.isProjBorrows, AbsProj.symId,
        Bool.true_and, valCountSymB]
      by_cases he : σ = σ' <;> simp [he]

private theorem projInputNested_noMut_info_nl {Ω : State} {r : RegionVar} {allowAny : Bool}
    {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hcond : τ.hasMutBorrows = Bool.false)
    (h : ProjInputNested Ω r allowAny v τ dir nest projs pipe) :
    (∀ p ∈ projs, ∃ σ τ', p = .projBorrows σ τ' [r] ∧ 1 ≤ valCountSymB σ v) ∧
    (∀ σ, (projs.countP fun p => p.isProjBorrows && (p.symId == σ)) ≤ valCountSymB σ v) := by
  induction h with
  | base hb => exact projInput_noMut_info_nl hcond hb
  | pair _ _ ih₀ ih₁ =>
    have h01 := ih₀ (by simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hcond; exact hcond.1)
    have h23 := ih₁ (by simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hcond; exact hcond.2)
    refine ⟨fun p hp => ?_, fun σ => ?_⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · obtain ⟨σ, τ', rfl, hc⟩ := h01.1 p hp₀
        exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
      · obtain ⟨σ, τ', rfl, hc⟩ := h23.1 p hp₁
        exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
    · simp only [List.countP_append, valCountSymB]; have := h01.2 σ; have := h23.2 σ; omega
  | sumLeft _ _ _ ih =>
    exact ih (by simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hcond; exact hcond.1)
  | sumRight _ _ _ ih =>
    exact ih (by simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hcond; exact hcond.2)
  | @mutNested _ _ _ ρ' _ _ _ _ _ _ _ _ _ _ => cases hcond
  | @symProjInner σ τ_sv τ _ _ _ =>
    refine ⟨fun p hp => ?_, fun σ' => ?_⟩
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨σ, τ, rfl, by simp [valCountSymB]⟩
    · simp only [List.countP_cons, List.countP_nil, AbsProj.isProjBorrows, AbsProj.symId,
        Bool.true_and, valCountSymB]
      by_cases he : σ = σ' <;> simp [he]

private theorem projInputs_symWFInfo_nl {Ω : State} {regions : List RegionVar}
    {argVals : List Val} {paramTys : List Ty}
    {A_in : RegionVar → List Val × List AbsProj}
    (hwt : WellTypedArgs Ω regions argVals paramTys)
    (hin : ∀ r ∈ regions, ProjInputs Ω r argVals paramTys (A_in r).1 (A_in r).2) :
    (∀ r ∈ regions, ∀ w ∈ (A_in r).1, ∀ σ τ,
      valContainsSymBWithTy w σ τ = Bool.false ∧
      valContainsAnySymWithTy w σ τ = Bool.false ∧
      w.containsSym σ = Bool.false ∧ σ ∉ valAllSymBs w) ∧
    (∀ r ∈ regions, ∀ p ∈ (A_in r).2,
      ∃ σ τ, p = .projBorrows σ τ [r] ∧ 1 ≤ (argVals.map (valCountSymB σ)).sum) ∧
    (∀ r ∈ regions, ∀ σ,
      (((A_in r).2).countP fun p => p.isProjBorrows && (p.symId == σ)) ≤ (argVals.map (valCountSymB σ)).sum) := by
  have aux : ∀ r vs τs vals projs,
      WellTypedArgs Ω regions vs τs →
      ProjInputs Ω r vs τs vals projs →
      (∀ (p : AbsProj), p ∈ projs →
        ∃ σ τ', p = AbsProj.projBorrows σ τ' [r] ∧ 1 ≤ (vs.map (valCountSymB σ)).sum) ∧
      (∀ σ, (projs.countP fun (p : AbsProj) => p.isProjBorrows && (p.symId == σ)) ≤ (vs.map (valCountSymB σ)).sum) := by
    intro r vs τs vals projs hwt' h
    induction h with
    | nil => exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
    | cons hh _ ih =>
      cases hwt' with
      | cons hw_hd hw_tl =>
        have aux1 : ∀ {v τ vals' projs'}, WellTypedArg Ω regions v τ →
            ProjInput Ω r v τ vals' projs' →
            (∀ (p : AbsProj), p ∈ projs' →
              ∃ σ τ', p = AbsProj.projBorrows σ τ' [r] ∧ 1 ≤ valCountSymB σ v) ∧
            (∀ σ, (projs'.countP fun (p : AbsProj) => p.isProjBorrows && (p.symId == σ)) ≤ valCountSymB σ v) := by
          intro v τ vals' projs' hw hpi
          induction hpi with
          | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ =>
            exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
          | sharedNested _ hunf _ _ hinner _ =>
            rw [projInput_projs_eq_nil_of_canUnfoldShared_nl hunf hinner]
            exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
          | pair h₀ h₁ ih₀ ih₁ =>
            cases hw with
            | symbolic hnb _ _ _ =>
              have hnm := ty_hasBorrows_false_imp_hasMutBorrows_false_nl hnb
              simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
              have ⟨h0, h1⟩ := projInput_noMut_info_nl hnm.1 h₀
              have ⟨h2, h3⟩ := projInput_noMut_info_nl hnm.2 h₁
              refine ⟨fun p hp => ?_, fun σ => ?_⟩
              · rcases List.mem_append.mp hp with hp₀ | hp₁
                · obtain ⟨σ, τ', rfl, hc⟩ := h0 p hp₀
                  exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
                · obtain ⟨σ, τ', rfl, hc⟩ := h2 p hp₁
                  exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
              · simp only [List.countP_append, valCountSymB]; have := h1 σ; have := h3 σ; omega
            | pair hw₀ hw₁ =>
              have ⟨h0, h1⟩ := ih₀ hw₀; have ⟨h2, h3⟩ := ih₁ hw₁
              refine ⟨fun p hp => ?_, fun σ => ?_⟩
              · rcases List.mem_append.mp hp with hp₀ | hp₁
                · obtain ⟨σ, τ', rfl, hc⟩ := h0 p hp₀
                  exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
                · obtain ⟨σ, τ', rfl, hc⟩ := h2 p hp₁
                  exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
              · simp only [List.countP_append, valCountSymB]; have := h1 σ; have := h3 σ; omega
          | sumLeft h₀ _ _ ih_s =>
            cases hw with
            | symbolic hnb _ _ _ =>
              have hnm := ty_hasBorrows_false_imp_hasMutBorrows_false_nl hnb
              simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
              have ⟨h0, h1⟩ := projInput_noMut_info_nl hnm.1 h₀
              exact ⟨h0, h1⟩
            | sumLeft hw₀ _ => exact ih_s hw₀
          | sumRight h₁ _ _ ih_s =>
            cases hw with
            | symbolic hnb _ _ _ =>
              have hnm := ty_hasBorrows_false_imp_hasMutBorrows_false_nl hnb
              simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
              have ⟨h0, h1⟩ := projInput_noMut_info_nl hnm.2 h₁
              exact ⟨h0, h1⟩
            | sumRight hw₁ _ => exact ih_s hw₁
          | @symProj σ τ_sv τ _ _ _ =>
            refine ⟨fun p hp => ?_, fun σ' => ?_⟩
            · simp only [List.mem_singleton] at hp; subst hp
              exact ⟨σ, τ, rfl, by simp [valCountSymB]⟩
            · simp only [List.countP_cons, List.countP_nil, AbsProj.isProjBorrows, AbsProj.symId,
                Bool.true_and, valCountSymB]
              by_cases he : σ = σ' <;> simp [he]
        obtain ⟨h2, h3⟩ := aux1 hw_hd hh
        refine ⟨fun p hp => ?_, fun σ => ?_⟩
        · rcases List.mem_append.mp hp with hp1 | hp2
          · obtain ⟨σ, τ', rfl, hc⟩ := h2 p hp1
            exact ⟨σ, τ', rfl, by simp only [List.map_cons, List.sum_cons]; omega⟩
          · obtain ⟨σ, τ', rfl, hc⟩ := (ih hw_tl).1 p hp2
            exact ⟨σ, τ', rfl, by simp only [List.map_cons, List.sum_cons]; omega⟩
        · simp only [List.countP_append, List.map_cons, List.sum_cons]
          have := h3 σ; have := (ih hw_tl).2 σ; omega
  exact ⟨fun r hr => projInput_vals_noSym_nl (projInputs_vals_kinds_nl (hin r hr)),
    fun r hr => (aux r argVals paramTys _ _ hwt (hin r hr)).1,
    fun r hr => (aux r argVals paramTys _ _ hwt (hin r hr)).2⟩

private theorem projInput_projs_info_nl {Ω : State} {regions : List RegionVar} {r : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (hnsum : τ.noNestedMutInSum = Bool.true)
    (hwt : WellTypedArgNested Ω regions allowAny v τ) (h : ProjInput Ω r v τ vals projs) :
    (∀ (p : AbsProj), p ∈ projs →
      ∃ σ τ', p = AbsProj.projBorrows σ τ' [r] ∧ 1 ≤ valCountSymB σ v) ∧
    (∀ σ, (projs.countP fun (p : AbsProj) => p.isProjBorrows && (p.symId == σ)) ≤ valCountSymB σ v) := by
  revert hnsum hwt
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ =>
    intro _ _; exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
  | sharedNested _ hunf _ _ hinner _ =>
    intro _ _
    rw [projInput_projs_eq_nil_of_canUnfoldShared_nl hunf hinner]
    exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
  | pair h₀ h₁ ih₀ ih₁ =>
    intro hnsum hwt
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hnsum
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have hnm := ty_hasBorrows_false_imp_hasMutBorrows_false_nl hnb
        simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
        have ⟨h0, h1⟩ := projInput_noMut_info_nl hnm.1 h₀
        have ⟨h2, h3⟩ := projInput_noMut_info_nl hnm.2 h₁
        refine ⟨fun p hp => ?_, fun σ => ?_⟩
        · rcases List.mem_append.mp hp with hp₀ | hp₁
          · obtain ⟨σ, τ', rfl, hc⟩ := h0 p hp₀
            exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
          · obtain ⟨σ, τ', rfl, hc⟩ := h2 p hp₁
            exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
        · simp only [List.countP_append, valCountSymB]; have := h1 σ; have := h3 σ; omega
      | pair hw₀ hw₁ =>
        have ⟨h0, h1⟩ := ih₀ hnsum.1 (.base hw₀)
        have ⟨h2, h3⟩ := ih₁ hnsum.2 (.base hw₁)
        refine ⟨fun p hp => ?_, fun σ => ?_⟩
        · rcases List.mem_append.mp hp with hp₀ | hp₁
          · obtain ⟨σ, τ', rfl, hc⟩ := h0 p hp₀
            exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
          · obtain ⟨σ, τ', rfl, hc⟩ := h2 p hp₁
            exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
        · simp only [List.countP_append, valCountSymB]; have := h1 σ; have := h3 σ; omega
    | pair hw₀ hw₁ =>
      have ⟨h0, h1⟩ := ih₀ hnsum.1 hw₀
      have ⟨h2, h3⟩ := ih₁ hnsum.2 hw₁
      refine ⟨fun p hp => ?_, fun σ => ?_⟩
      · rcases List.mem_append.mp hp with hp₀ | hp₁
        · obtain ⟨σ, τ', rfl, hc⟩ := h0 p hp₀
          exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
        · obtain ⟨σ, τ', rfl, hc⟩ := h2 p hp₁
          exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
      · simp only [List.countP_append, valCountSymB]; have := h1 σ; have := h3 σ; omega
  | sumLeft h₀ _ _ _ =>
    intro hnsum _
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have ⟨h0, h1⟩ := projInput_noMut_info_nl hnsum.1.2 h₀
    exact ⟨h0, h1⟩
  | sumRight h₁ _ _ _ =>
    intro hnsum _
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have ⟨h0, h1⟩ := projInput_noMut_info_nl hnsum.2 h₁
    exact ⟨h0, h1⟩
  | @symProj σ τ_sv τ _ _ _ =>
    intro _ _
    refine ⟨fun p hp => ?_, fun σ' => ?_⟩
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨σ, τ, rfl, by simp [valCountSymB]⟩
    · simp only [List.countP_cons, List.countP_nil, AbsProj.isProjBorrows, AbsProj.symId,
        Bool.true_and, valCountSymB]
      by_cases he : σ = σ' <;> simp [he]

private theorem projInputNested_projs_info_nl {Ω : State} {regions : List RegionVar} {r : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty}
    {dir nest : List Val} {projs pipe : List AbsProj}
    (hnsum : τ.noNestedMutInSum = Bool.true)
    (hwt : WellTypedArgNested Ω regions allowAny v τ)
    (h : ProjInputNested Ω r allowAny v τ dir nest projs pipe) :
    (∀ (p : AbsProj), p ∈ projs →
      ∃ σ τ', p = AbsProj.projBorrows σ τ' [r] ∧ 1 ≤ valCountSymB σ v) ∧
    (∀ σ, (projs.countP fun (p : AbsProj) => p.isProjBorrows && (p.symId == σ)) ≤ valCountSymB σ v) := by
  revert hnsum hwt
  induction h with
  | base hb => intro hnsum hwt; exact projInput_projs_info_nl hnsum hwt hb
  | pair h₀ h₁ ih₀ ih₁ =>
    intro hnsum hwt
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hnsum
    cases hwt with
    | base hb =>
      cases hb with
      | symbolic hnb _ _ _ =>
        have hnm := ty_hasBorrows_false_imp_hasMutBorrows_false_nl hnb
        simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
        have ⟨h0, h1⟩ := projInputNested_noMut_info_nl hnm.1 h₀
        have ⟨h2, h3⟩ := projInputNested_noMut_info_nl hnm.2 h₁
        refine ⟨fun p hp => ?_, fun σ => ?_⟩
        · rcases List.mem_append.mp hp with hp₀ | hp₁
          · obtain ⟨σ, τ', rfl, hc⟩ := h0 p hp₀
            exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
          · obtain ⟨σ, τ', rfl, hc⟩ := h2 p hp₁
            exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
        · simp only [List.countP_append, valCountSymB]; have := h1 σ; have := h3 σ; omega
      | pair hw₀ hw₁ =>
        have ⟨h0, h1⟩ := ih₀ hnsum.1 (.base hw₀)
        have ⟨h2, h3⟩ := ih₁ hnsum.2 (.base hw₁)
        refine ⟨fun p hp => ?_, fun σ => ?_⟩
        · rcases List.mem_append.mp hp with hp₀ | hp₁
          · obtain ⟨σ, τ', rfl, hc⟩ := h0 p hp₀
            exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
          · obtain ⟨σ, τ', rfl, hc⟩ := h2 p hp₁
            exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
        · simp only [List.countP_append, valCountSymB]; have := h1 σ; have := h3 σ; omega
    | pair hw₀ hw₁ =>
      have ⟨h0, h1⟩ := ih₀ hnsum.1 hw₀
      have ⟨h2, h3⟩ := ih₁ hnsum.2 hw₁
      refine ⟨fun p hp => ?_, fun σ => ?_⟩
      · rcases List.mem_append.mp hp with hp₀ | hp₁
        · obtain ⟨σ, τ', rfl, hc⟩ := h0 p hp₀
          exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
        · obtain ⟨σ, τ', rfl, hc⟩ := h2 p hp₁
          exact ⟨σ, τ', rfl, by simp [valCountSymB]; omega⟩
      · simp only [List.countP_append, valCountSymB]; have := h1 σ; have := h3 σ; omega
  | sumLeft h₀ _ _ _ =>
    intro hnsum _
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have ⟨h0, h1⟩ := projInputNested_noMut_info_nl hnsum.1.2 h₀
    exact ⟨h0, h1⟩
  | sumRight h₁ _ _ _ =>
    intro hnsum _
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hnsum
    have ⟨h0, h1⟩ := projInputNested_noMut_info_nl hnsum.2 h₁
    exact ⟨h0, h1⟩
  | @mutNested allowAny' _ v_in ρ' τ_in _ _ _ _ hbor hflat _ _ ih =>
    intro hnsum hwt
    have hns_in : τ_in.noNestedMutInSum = Bool.true := by
      simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hnsum; exact hnsum.2
    have hwt_in : WellTypedArgNested Ω regions Bool.true v_in τ_in := by
      cases hwt with
      | base hwb =>
        cases hwb with
        | symbolic hnb _ _ _ => simp [Ty.hasBorrows] at hnb
        | «mut» _ hnb _ _ _ => simp [hbor] at hnb
        | staticMut hnb _ _ _ _ _ _ _ => simp [hbor] at hnb
      | mutNested _ _ _ _ hw_in => exact hw_in
    have ⟨h0, h1⟩ := ih hns_in hwt_in
    by_cases he : (r == ρ') = Bool.true
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun p hp => ?_, fun σ => ?_⟩
      · obtain ⟨σ, τ', rfl, hc⟩ := h0 p hp
        exact ⟨σ, τ', rfl, by simpa [valCountSymB] using hc⟩
      · simpa [valCountSymB] using h1 σ
  | @symProjInner σ τ_sv τ _ _ _ =>
    intro _ _
    refine ⟨fun p hp => ?_, fun σ' => ?_⟩
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨σ, τ, rfl, by simp [valCountSymB]⟩
    · simp only [List.countP_cons, List.countP_nil, AbsProj.isProjBorrows, AbsProj.symId,
        Bool.true_and, valCountSymB]
      by_cases he : σ = σ' <;> simp [he]

private theorem projInputsNested_symWFInfo_nl {Ω : State} {regions : List RegionVar}
    {argVals : List Val} {paramTys : List Ty}
    {A_in_dir A_in_nest : RegionVar → List Val} {A_in_projs P_in : RegionVar → List AbsProj}
    (hnsum : paramTys.all Ty.noNestedMutInSum = Bool.true)
    (hwt : WellTypedArgsNested Ω regions argVals paramTys)
    (hin : ∀ r ∈ regions,
      ProjInputsNested Ω r argVals paramTys (A_in_dir r) (A_in_nest r) (A_in_projs r) (P_in r)) :
    (∀ r ∈ regions, ∀ w ∈ A_in_dir r ++ A_in_nest r, ∀ σ τ,
      valContainsSymBWithTy w σ τ = Bool.false ∧
      valContainsAnySymWithTy w σ τ = Bool.false ∧
      w.containsSym σ = Bool.false ∧ σ ∉ valAllSymBs w) ∧
    (∀ r ∈ regions, ∀ p ∈ A_in_projs r,
      ∃ σ τ, p = .projBorrows σ τ [r] ∧ 1 ≤ (argVals.map (valCountSymB σ)).sum) ∧
    (∀ r ∈ regions, ∀ σ,
      ((A_in_projs r).countP fun p => p.isProjBorrows && (p.symId == σ)) ≤ (argVals.map (valCountSymB σ)).sum) := by
  have aux : ∀ r vs τs dir nest projs pipe,
      τs.all Ty.noNestedMutInSum = Bool.true →
      WellTypedArgsNested Ω regions vs τs →
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      (∀ (p : AbsProj), p ∈ projs →
        ∃ σ τ', p = AbsProj.projBorrows σ τ' [r] ∧ 1 ≤ (vs.map (valCountSymB σ)).sum) ∧
      (∀ σ, (projs.countP fun (p : AbsProj) => p.isProjBorrows && (p.symId == σ)) ≤ (vs.map (valCountSymB σ)).sum) := by
    intro r vs τs dir nest projs pipe hns' hwt' h
    induction h with
    | nil => exact ⟨(fun _ hp => by cases hp), fun _ => Nat.zero_le _⟩
    | cons hh _ ih =>
      cases hwt' with
      | cons hw_hd hw_tl =>
        simp only [List.all_cons, Bool.and_eq_true] at hns'
        obtain ⟨h2, h3⟩ := projInputNested_projs_info_nl hns'.1 hw_hd hh
        obtain ⟨h4, h5⟩ := ih hns'.2 hw_tl
        refine ⟨fun p hp => ?_, fun σ => ?_⟩
        · rcases List.mem_append.mp hp with hp1 | hp2
          · obtain ⟨σ, τ', rfl, hc⟩ := h2 p hp1
            exact ⟨σ, τ', rfl, by simp only [List.map_cons, List.sum_cons]; omega⟩
          · obtain ⟨σ, τ', rfl, hc⟩ := h4 p hp2
            exact ⟨σ, τ', rfl, by simp only [List.map_cons, List.sum_cons]; omega⟩
        · simp only [List.countP_append, List.map_cons, List.sum_cons]
          have := h3 σ; have := h5 σ; omega
  exact ⟨fun r hr => projInput_vals_noSym_nl (projInputsNested_vals_kinds_nl (hin r hr)),
    fun r hr => (aux r argVals paramTys _ _ _ _ hnsum hwt (hin r hr)).1,
    fun r hr => (aux r argVals paramTys _ _ _ _ hnsum hwt (hin r hr)).2⟩

private theorem tyRefRegionsMatch_refl_nl (R : List RegionVar) (τ : Ty) : tyRefRegionsMatch R τ τ := by
  induction τ <;> simp [tyRefRegionsMatch, *]

private theorem valContainsSymBWithTy_imp_containsSym_nl {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsSymBWithTy v σ τ = Bool.true) : v.containsSym σ = Bool.true := by
  induction v with
  | symB σ' τ' =>
    simp only [valContainsSymBWithTy, Val.containsSym, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact h.1.symm
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [valContainsSymBWithTy, Val.containsSym, Bool.or_eq_true] at h ⊢
    exact h.imp ih₀ ih₁
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    simp only [valContainsSymBWithTy, Val.containsSym] at h ⊢
    exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ =>
    simp [valContainsSymBWithTy] at h

private theorem val_mkSym_containsSymBWithTy_nl {σ₀ σ : SymId} {τ₀ τ : Ty}
    (h : valContainsSymBWithTy (Val.mkSym σ₀ τ₀) σ τ = Bool.true) :
    σ = σ₀ ∧ τ = τ₀ ∧ τ₀.hasBorrows = Bool.true := by
  unfold Val.mkSym at h
  cases hb : τ₀.hasBorrows
  · simp [hb, valContainsSymBWithTy] at h
  · simp only [hb, ↓reduceIte, valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.symm, h.2.symm, rfl⟩

private theorem projOutSymWFInfo_pair_of_disj_nl {Ω : State}
    {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val × List AbsProj}
    (hdisj : ∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ) →
      v₁.containsSym σ = Bool.false ∧ ¬ AbsMap.containsSym A₁ σ)
    (h₀ :
      (∀ σ τ, valContainsSymBWithTy v₀ σ τ = Bool.true → Ω.FreshSym σ) ∧
      (∀ σ τ₁ τ₂, valContainsSymBWithTy v₀ σ τ₁ = Bool.true →
        valContainsSymBWithTy v₀ σ τ₂ = Bool.true → τ₁ = τ₂) ∧
      (∀ σ τ, valContainsSymBWithTy v₀ σ τ = Bool.true → tyNoRefInRef τ = Bool.true) ∧
      (∀ r w σ τ, w ∈ (A₀ r).1 → valContainsSymBWithTy w σ τ = Bool.true →
        Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
        ∀ τ', valContainsSymBWithTy v₀ σ τ' = Bool.false ∧
          ∀ r' (p : AbsProj), p ∈ (A₀ r').2 → p.symId ≠ σ) ∧
      (∀ r₁ w₁ σ τ₁, w₁ ∈ (A₀ r₁).1 → valContainsSymBWithTy w₁ σ τ₁ = Bool.true →
        ∀ r₂ w₂ τ₂, w₂ ∈ (A₀ r₂).1 → valContainsSymBWithTy w₂ σ τ₂ = Bool.true → τ₁ = τ₂) ∧
      (∀ r (p : AbsProj), p ∈ (A₀ r).2 →
        ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∧ Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
          (∀ τ_sv, valContainsSymBWithTy v₀ σ τ_sv = Bool.true → EqUpToRegions τ τ_sv ∧ tyRefRegionsMatch [r] τ τ_sv)) ∧
      (∀ r σ, ((A₀ r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) ≤ 1))
    (h₁ :
      (∀ σ τ, valContainsSymBWithTy v₁ σ τ = Bool.true → Ω.FreshSym σ) ∧
      (∀ σ τ₁ τ₂, valContainsSymBWithTy v₁ σ τ₁ = Bool.true →
        valContainsSymBWithTy v₁ σ τ₂ = Bool.true → τ₁ = τ₂) ∧
      (∀ σ τ, valContainsSymBWithTy v₁ σ τ = Bool.true → tyNoRefInRef τ = Bool.true) ∧
      (∀ r w σ τ, w ∈ (A₁ r).1 → valContainsSymBWithTy w σ τ = Bool.true →
        Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
        ∀ τ', valContainsSymBWithTy v₁ σ τ' = Bool.false ∧
          ∀ r' (p : AbsProj), p ∈ (A₁ r').2 → p.symId ≠ σ) ∧
      (∀ r₁ w₁ σ τ₁, w₁ ∈ (A₁ r₁).1 → valContainsSymBWithTy w₁ σ τ₁ = Bool.true →
        ∀ r₂ w₂ τ₂, w₂ ∈ (A₁ r₂).1 → valContainsSymBWithTy w₂ σ τ₂ = Bool.true → τ₁ = τ₂) ∧
      (∀ r (p : AbsProj), p ∈ (A₁ r).2 →
        ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∧ Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
          (∀ τ_sv, valContainsSymBWithTy v₁ σ τ_sv = Bool.true → EqUpToRegions τ τ_sv ∧ tyRefRegionsMatch [r] τ τ_sv)) ∧
      (∀ r σ, ((A₁ r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) ≤ 1)) :
    (∀ σ τ, valContainsSymBWithTy (.pair v₀ v₁) σ τ = Bool.true → Ω.FreshSym σ) ∧
    (∀ σ τ₁ τ₂, valContainsSymBWithTy (.pair v₀ v₁) σ τ₁ = Bool.true →
      valContainsSymBWithTy (.pair v₀ v₁) σ τ₂ = Bool.true → τ₁ = τ₂) ∧
    (∀ σ τ, valContainsSymBWithTy (.pair v₀ v₁) σ τ = Bool.true → tyNoRefInRef τ = Bool.true) ∧
    (∀ r w σ τ, w ∈ (A₀ r).1 ++ (A₁ r).1 → valContainsSymBWithTy w σ τ = Bool.true →
      Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
      ∀ τ', valContainsSymBWithTy (.pair v₀ v₁) σ τ' = Bool.false ∧
        ∀ r' (p : AbsProj), p ∈ (A₀ r').2 ++ (A₁ r').2 → p.symId ≠ σ) ∧
    (∀ r₁ w₁ σ τ₁, w₁ ∈ (A₀ r₁).1 ++ (A₁ r₁).1 → valContainsSymBWithTy w₁ σ τ₁ = Bool.true →
      ∀ r₂ w₂ τ₂, w₂ ∈ (A₀ r₂).1 ++ (A₁ r₂).1 → valContainsSymBWithTy w₂ σ τ₂ = Bool.true → τ₁ = τ₂) ∧
    (∀ r (p : AbsProj), p ∈ (A₀ r).2 ++ (A₁ r).2 →
      ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∧ Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
        (∀ τ_sv, valContainsSymBWithTy (.pair v₀ v₁) σ τ_sv = Bool.true → EqUpToRegions τ τ_sv ∧ tyRefRegionsMatch [r] τ τ_sv)) ∧
    (∀ r σ, (((A₀ r).2 ++ (A₁ r).2).countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) ≤ 1) := by
  rcases h₀ with ⟨h₀_inValFresh, h₀_inValUnique, h₀_inValNoRef, h₀_absValFresh,
    h₀_absValUnique, h₀_projsSpec, h₀_projsAtMostOne⟩
  rcases h₁ with ⟨h₁_inValFresh, h₁_inValUnique, h₁_inValNoRef, h₁_absValFresh,
    h₁_absValUnique, h₁_projsSpec, h₁_projsAtMostOne⟩
  have hv₀_no_v₁ : ∀ σ τ_sv τ₁, valContainsSymBWithTy v₀ σ τ_sv = Bool.true →
      valContainsSymBWithTy v₁ σ τ₁ = Bool.true → False := fun σ τ_sv τ₁ h0 h1 => by
    have := (hdisj σ (.inl (valContainsSymBWithTy_imp_containsSym_nl h0))).1
    rw [valContainsSymBWithTy_imp_containsSym_nl h1] at this; cases this
  have hA₀w_no_v₁ : ∀ r w σ τ τ', w ∈ (A₀ r).1 → valContainsSymBWithTy w σ τ = Bool.true →
      valContainsSymBWithTy v₁ σ τ' = Bool.true → False := fun r w σ τ τ' hw hcw hcv => by
    have := (hdisj σ (.inr ⟨r, .inl ⟨w, hw, valContainsSymBWithTy_imp_containsSym_nl hcw⟩⟩)).1
    rw [valContainsSymBWithTy_imp_containsSym_nl hcv] at this; cases this
  have hA₀w_no_A₁w : ∀ r₁ w₁ r₂ w₂ σ τ₁ τ₂, w₁ ∈ (A₀ r₁).1 → valContainsSymBWithTy w₁ σ τ₁ = Bool.true →
      w₂ ∈ (A₁ r₂).1 → valContainsSymBWithTy w₂ σ τ₂ = Bool.true → False := fun r₁ w₁ r₂ w₂ σ τ₁ τ₂ hw₁ hcw₁ hw₂ hcw₂ =>
    (hdisj σ (.inr ⟨r₁, .inl ⟨w₁, hw₁, valContainsSymBWithTy_imp_containsSym_nl hcw₁⟩⟩)).2
      ⟨r₂, .inl ⟨w₂, hw₂, valContainsSymBWithTy_imp_containsSym_nl hcw₂⟩⟩
  have hA₀p_no_A₁ : ∀ r₁ σ τ (p : AbsProj), p ∈ (A₀ r₁).2 → p = .projLoans σ τ [r₁] →
      ¬ AbsMap.containsSym A₁ σ := fun r₁ σ τ p hp hpeq =>
    (hdisj σ (.inr ⟨r₁, .inr ⟨_, hp, by simp [hpeq, AbsProj.containsSym]⟩⟩)).2
  have hA₀p_no_v₁ : ∀ r₁ σ τ τ_sv (p : AbsProj), p ∈ (A₀ r₁).2 → p = .projLoans σ τ [r₁] →
      valContainsSymBWithTy v₁ σ τ_sv = Bool.true → False := fun r₁ σ τ τ_sv p hp hpeq hcv => by
    have := (hdisj σ (.inr ⟨r₁, .inr ⟨_, hp, by simp [hpeq, AbsProj.containsSym]⟩⟩)).1
    rw [valContainsSymBWithTy_imp_containsSym_nl hcv] at this; cases this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ τ hc; simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc
    rcases hc with hc0 | hc1
    · exact h₀_inValFresh σ τ hc0
    · exact h₁_inValFresh σ τ hc1
  · intro σ τ₁ τ₂ hc1 hc2; simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc1 hc2
    rcases hc1 with hc1 | hc1 <;> rcases hc2 with hc2 | hc2
    · exact h₀_inValUnique σ τ₁ τ₂ hc1 hc2
    · exact False.elim (hv₀_no_v₁ σ τ₁ τ₂ hc1 hc2)
    · exact False.elim (hv₀_no_v₁ σ τ₂ τ₁ hc2 hc1)
    · exact h₁_inValUnique σ τ₁ τ₂ hc1 hc2
  · intro σ τ hc; simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc
    rcases hc with hc0 | hc1
    · exact h₀_inValNoRef σ τ hc0
    · exact h₁_inValNoRef σ τ hc1
  · intro r w σ τ hw hcw
    rcases List.mem_append.mp hw with hw0 | hw1
    · obtain ⟨hf, hnr, hrest⟩ := h₀_absValFresh r w σ τ hw0 hcw
      refine ⟨hf, hnr, fun τ' => ⟨?_, fun r' p hp => ?_⟩⟩
      · simp only [valContainsSymBWithTy, Bool.or_eq_false_iff, (hrest τ').1, true_and]
        cases hc1 : valContainsSymBWithTy v₁ σ τ'
        · rfl
        · exact False.elim (hA₀w_no_v₁ r w σ τ τ' hw0 hcw hc1)
      · rcases List.mem_append.mp hp with hp0 | hp1
        · exact (hrest τ').2 r' p hp0
        · intro heq; obtain ⟨σ', τ'', rfl, _⟩ := h₁_projsSpec r' p hp1
          simp only [AbsProj.symId] at heq; subst heq
          exact (hdisj σ' (.inr ⟨r, .inl ⟨w, hw0, valContainsSymBWithTy_imp_containsSym_nl hcw⟩⟩)).2
            ⟨r', .inr ⟨_, hp1, by simp [AbsProj.containsSym]⟩⟩
    · obtain ⟨hf, hnr, hrest⟩ := h₁_absValFresh r w σ τ hw1 hcw
      refine ⟨hf, hnr, fun τ' => ⟨?_, fun r' p hp => ?_⟩⟩
      · simp only [valContainsSymBWithTy, Bool.or_eq_false_iff, (hrest τ').1, and_true]
        cases hc0 : valContainsSymBWithTy v₀ σ τ'
        · rfl
        · have := (hdisj σ (.inl (valContainsSymBWithTy_imp_containsSym_nl hc0))).2
          exact False.elim (this ⟨r, .inl ⟨w, hw1, valContainsSymBWithTy_imp_containsSym_nl hcw⟩⟩)
      · rcases List.mem_append.mp hp with hp0 | hp1
        · intro heq; obtain ⟨σ', τ'', rfl, _⟩ := h₀_projsSpec r' p hp0
          simp only [AbsProj.symId] at heq; subst heq
          exact (hdisj σ' (.inr ⟨r', .inr ⟨_, hp0, by simp [AbsProj.containsSym]⟩⟩)).2
            ⟨r, .inl ⟨w, hw1, valContainsSymBWithTy_imp_containsSym_nl hcw⟩⟩
        · exact (hrest τ').2 r' p hp1
  · intro r₁ w₁ σ τ₁ hw₁ hcw₁ r₂ w₂ τ₂ hw₂ hcw₂
    rcases List.mem_append.mp hw₁ with hw10 | hw11 <;> rcases List.mem_append.mp hw₂ with hw20 | hw21
    · exact h₀_absValUnique r₁ w₁ σ τ₁ hw10 hcw₁ r₂ w₂ τ₂ hw20 hcw₂
    · exact False.elim (hA₀w_no_A₁w r₁ w₁ r₂ w₂ σ τ₁ τ₂ hw10 hcw₁ hw21 hcw₂)
    · exact False.elim (hA₀w_no_A₁w r₂ w₂ r₁ w₁ σ τ₂ τ₁ hw20 hcw₂ hw11 hcw₁)
    · exact h₁_absValUnique r₁ w₁ σ τ₁ hw11 hcw₁ r₂ w₂ τ₂ hw21 hcw₂
  · intro r p hp
    rcases List.mem_append.mp hp with hp0 | hp1
    · obtain ⟨σ, τ, rfl, hf, hnr, hmatch⟩ := h₀_projsSpec r p hp0
      refine ⟨σ, τ, rfl, hf, hnr, fun τ_sv hcv => ?_⟩
      simp only [valContainsSymBWithTy, Bool.or_eq_true] at hcv
      rcases hcv with hc0 | hc1
      · exact hmatch τ_sv hc0
      · exact False.elim (hA₀p_no_v₁ r σ τ τ_sv _ hp0 rfl hc1)
    · obtain ⟨σ, τ, rfl, hf, hnr, hmatch⟩ := h₁_projsSpec r p hp1
      refine ⟨σ, τ, rfl, hf, hnr, fun τ_sv hcv => ?_⟩
      simp only [valContainsSymBWithTy, Bool.or_eq_true] at hcv
      rcases hcv with hc0 | hc1
      · exact False.elim ((hdisj σ (.inl (valContainsSymBWithTy_imp_containsSym_nl hc0))).2
          ⟨r, .inr ⟨_, hp1, by simp [AbsProj.containsSym]⟩⟩)
      · exact hmatch τ_sv hc1
  · intro r σ
    simp only [List.countP_append]
    by_cases h0 : ((A₀ r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) = 0
    · rw [h0, Nat.zero_add]; exact h₁_projsAtMostOne r σ
    · have hpos : 0 < (A₀ r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ) := Nat.pos_of_ne_zero h0
      rw [List.countP_pos_iff] at hpos
      obtain ⟨p, hp, hpred⟩ := hpos
      obtain ⟨σ', τ', rfl, _⟩ := h₀_projsSpec r p hp
      simp only [AbsProj.isProjLoans, AbsProj.symId, Bool.true_and, beq_iff_eq] at hpred
      rw [hpred] at hp
      have hno1 : ((A₁ r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) = 0 := by
        rw [List.countP_eq_zero]
        intro p' hp' hpred'
        obtain ⟨σ'', τ'', rfl, _⟩ := h₁_projsSpec r p' hp'
        simp only [AbsProj.isProjLoans, AbsProj.symId, Bool.true_and, beq_iff_eq] at hpred'
        rw [hpred'] at hp'
        exact hA₀p_no_A₁ r σ τ' _ hp rfl ⟨r, .inr ⟨_, hp', by simp [AbsProj.containsSym]⟩⟩
      rw [hno1, Nat.add_zero]; exact h₀_projsAtMostOne r σ

private theorem projOutput_canUnfoldShared_noSymB_noProjs_nl {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      τ.canUnfoldShared = Bool.true → ProjOutput Ω τ v A →
      (∀ σ τ', valContainsSymBWithTy v σ τ' = Bool.false) ∧
      (∀ r w σ τ', w ∈ (A r).1 → valContainsSymBWithTy w σ τ' = Bool.false) ∧
      (∀ r, (A r).2 = []) := by
  intro τ v A hc h
  induction h with
  | symbolic _ _ =>
    exact ⟨(fun _ _ => rfl), (fun _ _ _ _ hw => by cases hw), (fun _ => rfl)⟩
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hc
    obtain ⟨v0, a0, p0⟩ := ih₀ hc.1
    obtain ⟨v1, a1, p1⟩ := ih₁ hc.2
    refine ⟨fun σ τ' => by simp [valContainsSymBWithTy, v0 σ τ', v1 σ τ'],
      fun r w σ τ' hw => ?_, fun r => by simp [p0 r, p1 r]⟩
    rcases List.mem_append.mp hw with hw0 | hw1
    · exact a0 r w σ τ' hw0
    · exact a1 r w σ τ' hw1
  | @shared ρ τ_sub σ₀ _ _ _ _ _ hnoTopRef =>
    dsimp only [Ty.canUnfoldShared] at hc
    have hnb : τ_sub.hasBorrows = Bool.false := by
      rw [Ty.canUnfoldShared_hasBorrows_eq_hasTopRef hc, hnoTopRef]
    refine ⟨fun _ _ => rfl, fun r w σ τ' hw => ?_, fun _ => rfl⟩
    dsimp only at hw; split at hw
    · simp only [List.mem_singleton] at hw; subst hw
      simp [valContainsSymBWithTy, Val.mkSym, hnb]
    · cases hw
  | @sharedUnfold ρ _ _ v_in A_in _ hunf _ hinner _ ih =>
    obtain ⟨v0, a0, p0⟩ := ih hunf
    refine ⟨fun _ _ => rfl, fun r w σ τ' hw => ?_, p0⟩
    rcases List.mem_append.mp hw with hw_l | hw_in
    · split at hw_l
      · simp only [List.mem_singleton] at hw_l; subst hw_l; exact v0 σ τ'
      · cases hw_l
    · exact a0 r w σ τ' hw_in
  | «mut» _ _ _ => simp [Ty.canUnfoldShared] at hc
  | @symProj τ_s _ _ _ _ hhead _ =>
    cases τ_s <;> simp [Ty.isSymProjHead] at hhead <;> simp [Ty.canUnfoldShared] at hc

private theorem projOutput_symWFInfo_nl {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω τ v_out A_out) :
    (∀ σ τ, valContainsSymBWithTy v_out σ τ = Bool.true → Ω.FreshSym σ) ∧
    (∀ σ τ₁ τ₂, valContainsSymBWithTy v_out σ τ₁ = Bool.true →
      valContainsSymBWithTy v_out σ τ₂ = Bool.true → τ₁ = τ₂) ∧
    (∀ σ τ, valContainsSymBWithTy v_out σ τ = Bool.true → tyNoRefInRef τ = Bool.true) ∧
    (∀ r w σ τ, w ∈ (A_out r).1 → valContainsSymBWithTy w σ τ = Bool.true →
      Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
      ∀ τ', valContainsSymBWithTy v_out σ τ' = Bool.false ∧
        ∀ r' (p : AbsProj), p ∈ (A_out r').2 → p.symId ≠ σ) ∧
    (∀ r₁ w₁ σ τ₁, w₁ ∈ (A_out r₁).1 → valContainsSymBWithTy w₁ σ τ₁ = Bool.true →
      ∀ r₂ w₂ τ₂, w₂ ∈ (A_out r₂).1 → valContainsSymBWithTy w₂ σ τ₂ = Bool.true → τ₁ = τ₂) ∧
    (∀ r (p : AbsProj), p ∈ (A_out r).2 →
      ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∧ Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
        (∀ τ_sv, valContainsSymBWithTy v_out σ τ_sv = Bool.true → EqUpToRegions τ τ_sv ∧ tyRefRegionsMatch [r] τ τ_sv)) ∧
    (∀ r σ, ((A_out r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) ≤ 1) := by
  induction h with
  | symbolic _ _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [valContainsSymBWithTy]
  | pair _ _ hdisj ih₀ ih₁ =>
    exact projOutSymWFInfo_pair_of_disj_nl hdisj.1 ih₀ ih₁
  | @shared ρ τ σ ℓ _ hfresh _ hnr _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [valContainsSymBWithTy]
    · simp [valContainsSymBWithTy]
    · simp [valContainsSymBWithTy]
    · intro r w σ' τ' hw hcw
      by_cases hc : (r == ρ) = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw
      · subst hw; simp only [valContainsSymBWithTy] at hcw
        obtain ⟨rfl, rfl, _⟩ := val_mkSym_containsSymBWithTy_nl hcw
        exact ⟨hfresh, by rw [tyNoRefInRef_eq]; exact hnr,
          fun τ'' => ⟨by simp [valContainsSymBWithTy], fun r' p hp => by cases hp⟩⟩
      · cases hw
    · intro r₁ w₁ σ' τ₁ hw₁ hcw₁ r₂ w₂ τ₂ hw₂ hcw₂
      by_cases hc₁ : (r₁ == ρ) = Bool.true <;> simp only [hc₁, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw₁
      · by_cases hc₂ : (r₂ == ρ) = Bool.true <;> simp only [hc₂, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw₂
        · rw [hw₁] at hcw₁; rw [hw₂] at hcw₂
          simp only [valContainsSymBWithTy] at hcw₁ hcw₂
          exact (val_mkSym_containsSymBWithTy_nl hcw₁).2.1.trans (val_mkSym_containsSymBWithTy_nl hcw₂).2.1.symm
        · cases hw₂
      · cases hw₁
    · intro r p hp; cases hp
    · intro r σ'; simp
  | @sharedUnfold ρ τ ℓ v_in A_in _ hunf _ hinner _ =>
    obtain ⟨hv_no, ha_no, hp_nil⟩ := projOutput_canUnfoldShared_noSymB_noProjs_nl hunf hinner
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [valContainsSymBWithTy]
    · simp [valContainsSymBWithTy]
    · simp [valContainsSymBWithTy]
    · intro r w σ' τ' hw hcw
      rcases List.mem_append.mp hw with hw_l | hw_in
      · split at hw_l
        · simp only [List.mem_singleton] at hw_l; subst hw_l
          simp only [valContainsSymBWithTy] at hcw
          rw [hv_no σ' τ'] at hcw; cases hcw
        · cases hw_l
      · rw [ha_no r w σ' τ' hw_in] at hcw; cases hcw
    · intro r₁ w₁ σ' τ₁ hw₁ hcw₁
      rcases List.mem_append.mp hw₁ with hw_l | hw_in
      · split at hw_l
        · simp only [List.mem_singleton] at hw_l; subst hw_l
          simp only [valContainsSymBWithTy] at hcw₁
          rw [hv_no σ' τ₁] at hcw₁; cases hcw₁
        · cases hw_l
      · rw [ha_no r₁ w₁ σ' τ₁ hw_in] at hcw₁; cases hcw₁
    · intro r p hp; rw [hp_nil r] at hp; cases hp
    · intro r σ'; simp [hp_nil r]
  | @«mut» ρ τ σ ℓ _ _ _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [valContainsSymBWithTy]
    · simp [valContainsSymBWithTy]
    · simp [valContainsSymBWithTy]
    · intro r w _ _ hw hcw
      by_cases hc : (r == ρ) = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw
      · subst hw; simp [valContainsSymBWithTy] at hcw
      · cases hw
    · intro r₁ w₁ _ _ hw₁ hcw₁ r₂ w₂ τ₂ _ _
      by_cases hc : (r₁ == ρ) = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw₁
      · subst hw₁; simp [valContainsSymBWithTy] at hcw₁
      · cases hw₁
    · intro r p hp; cases hp
    · intro r σ'; simp
  | @symProj τ σ _ _ hfresh _ hnr =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ' τ' hc
      simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, _⟩; exact hfresh
    · intro σ' τ₁ τ₂ hc1 hc2
      simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc1 hc2
      exact hc1.2.symm.trans hc2.2
    · intro σ' τ' hc
      simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rw [← hc.2, tyNoRefInRef_eq]; exact hnr
    · intro r w _ _ hw
      by_cases hc : Ty.containsRegion r τ = Bool.true <;> simp [hc] at hw
    · intro r₁ w₁ _ _ hw₁
      by_cases hc : Ty.containsRegion r₁ τ = Bool.true <;> simp [hc] at hw₁
    · intro r p hp
      by_cases hc : Ty.containsRegion r τ = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hp
      · subst hp
        refine ⟨σ, τ, rfl, hfresh, by rw [tyNoRefInRef_eq]; exact hnr, fun τ_sv hcv => ?_⟩
        simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
        rw [hcv.2]; exact ⟨EqUpToRegions.refl _, tyRefRegionsMatch_refl_nl [r] _⟩
      · cases hp
    · intro r σ'
      by_cases hc : Ty.containsRegion r τ = Bool.true <;> simp [hc, AbsProj.isProjLoans, AbsProj.symId]
      by_cases he : σ = σ' <;> simp [he]

private theorem projOutputNested_symWFInfo_nl {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω τ v_out A_out P_out) :
    (∀ σ τ, valContainsSymBWithTy v_out σ τ = Bool.true → Ω.FreshSym σ) ∧
    (∀ σ τ₁ τ₂, valContainsSymBWithTy v_out σ τ₁ = Bool.true →
      valContainsSymBWithTy v_out σ τ₂ = Bool.true → τ₁ = τ₂) ∧
    (∀ σ τ, valContainsSymBWithTy v_out σ τ = Bool.true → tyNoRefInRef τ = Bool.true) ∧
    (∀ r w σ τ, w ∈ (A_out r).1 → valContainsSymBWithTy w σ τ = Bool.true →
      Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
      ∀ τ', valContainsSymBWithTy v_out σ τ' = Bool.false ∧
        ∀ r' (p : AbsProj), p ∈ (A_out r').2 → p.symId ≠ σ) ∧
    (∀ r₁ w₁ σ τ₁, w₁ ∈ (A_out r₁).1 → valContainsSymBWithTy w₁ σ τ₁ = Bool.true →
      ∀ r₂ w₂ τ₂, w₂ ∈ (A_out r₂).1 → valContainsSymBWithTy w₂ σ τ₂ = Bool.true → τ₁ = τ₂) ∧
    (∀ r (p : AbsProj), p ∈ (A_out r).2 →
      ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∧ Ω.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
        (∀ τ_sv, valContainsSymBWithTy v_out σ τ_sv = Bool.true → EqUpToRegions τ τ_sv ∧ tyRefRegionsMatch [r] τ τ_sv)) ∧
    (∀ r σ, ((A_out r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) ≤ 1) := by
  induction h with
  | base hb => exact projOutput_symWFInfo_nl hb
  | pair _ _ hdisj ih₀ ih₁ =>
    exact projOutSymWFInfo_pair_of_disj_nl
      (fun σ h => ⟨(hdisj.1 σ (h.imp id .inl)).1, (hdisj.1 σ (h.imp id .inl)).2.1⟩) ih₀ ih₁
  | @refMutNested ρ' τ_in ℓ σ _ _ _ _ hfresh hnr =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ' τ' hc
      simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, _⟩; exact hfresh
    · intro σ' τ₁ τ₂ hc1 hc2
      simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc1 hc2
      exact hc1.2.symm.trans hc2.2
    · intro σ' τ' hc
      simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rw [← hc.2, tyNoRefInRef_eq]; exact hnr
    · intro r w _ _ hw hcw
      by_cases hc : (r == ρ') = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw
      · subst hw; simp [valContainsSymBWithTy] at hcw
      · cases hw
    · intro r₁ w₁ _ _ hw₁ hcw₁ r₂ w₂ τ₂ _ _
      by_cases hc : (r₁ == ρ') = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw₁
      · subst hw₁; simp [valContainsSymBWithTy] at hcw₁
      · cases hw₁
    · intro r p hp
      by_cases hc : Ty.containsRegion r τ_in = Bool.true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hp
      · subst hp
        refine ⟨σ, τ_in, rfl, hfresh, by rw [tyNoRefInRef_eq]; exact hnr, fun τ_sv hcv => ?_⟩
        simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
        rw [hcv.2]; exact ⟨EqUpToRegions.refl _, tyRefRegionsMatch_refl_nl [r] _⟩
      · cases hp
    · intro r σ'
      by_cases hc : Ty.containsRegion r τ_in = Bool.true <;> simp [hc, AbsProj.isProjLoans, AbsProj.symId]
      by_cases he : σ = σ' <;> simp [he]

private theorem val_activeLoansMutData_countP_le_nl (ℓ : Loan) (v : Val) :
    (v.activeLoansMutData.countP fun p => p.1 == ℓ) ≤ v.countLoanMut ℓ := by
  induction v with
  | loanMut ℓ' τ =>
    simp only [Val.activeLoansMutData, List.countP_cons, List.countP_nil, Val.countLoanMut]
    by_cases he : ℓ' = ℓ <;> simp [he]
  | pair _ _ ih₀ ih₁ => simp only [Val.activeLoansMutData, List.countP_append, Val.countLoanMut]; omega
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.activeLoansMutData, Val.countLoanMut] using ih
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => exact Nat.zero_le _

private theorem val_activeBorrowsMutData_countP_le_nl (ℓ : Loan) (v : Val) :
    (v.activeBorrowsMutData.countP fun p => p.1 == ℓ) ≤ v.countBorrowMut ℓ := by
  induction v with
  | borrowMut ℓ' v' =>
    simp only [Val.activeBorrowsMutData, List.countP_cons, List.countP_nil, Val.countBorrowMut]
    by_cases he : ℓ' = ℓ <;> simp [he]
  | pair _ _ ih₀ ih₁ => simp only [Val.activeBorrowsMutData, List.countP_append, Val.countBorrowMut]; omega
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.activeBorrowsMutData, Val.countBorrowMut] using ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => exact Nat.zero_le _

private theorem list_countP_flatMap_le_nl {α β : Type _} (f : α → List β) (p : β → Bool) (cnt : α → Nat)
    (hle : ∀ a, (f a).countP p ≤ cnt a) :
    ∀ xs : List α, ((xs.flatMap f).countP p) ≤ (xs.map cnt).sum
  | [] => Nat.zero_le _
  | x :: xs => by
    simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons]
    have hx := hle x; have hxs := list_countP_flatMap_le_nl f p cnt hle xs; omega

private theorem list_nodup_of_key_countP_le_one_nl {α κ β : Type _} [BEq κ] [LawfulBEq κ]
    (f : α → κ × β) :
    ∀ {xs : List α}, (∀ k, (xs.countP fun x => (f x).1 == k) ≤ 1) →
      (xs.map f).Nodup
  | [], _ => .nil
  | x :: xs, hle => by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, list_nodup_of_key_countP_le_one_nl f fun k => by
      have := hle k; simp only [List.countP_cons] at this; omega⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    have hx := hle (f x).1
    simp only [List.countP_cons, beq_self_eq_true, ↓reduceIte] at hx
    have hpos : 0 < xs.countP fun z => (f z).1 == (f x).1 :=
      List.countP_pos_iff.mpr ⟨y, hy, by rw [hfy]; simp⟩
    omega

private theorem val_containsAnySymWithTy_imp_containsSym_nl {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsAnySymWithTy v σ τ = Bool.true) : v.containsSym σ = Bool.true := by
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [valContainsAnySymWithTy, Val.containsSym, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact h.1.symm
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsAnySymWithTy, Val.containsSym, Bool.or_eq_true] at h ⊢
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [valContainsAnySymWithTy, Val.containsSym] at h ⊢; exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [valContainsAnySymWithTy] at h

private theorem valContainsSymB_imp_containsSym_nl {v : Val} {σ : SymId}
    (h : valContainsSymB σ v = Bool.true) : v.containsSym σ = Bool.true := by
  induction v with
  | symB σ' _ =>
    simp only [valContainsSymB, Val.containsSym, beq_iff_eq] at h ⊢; exact h
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsSymB, Val.containsSym, Bool.or_eq_true] at h ⊢; exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [valContainsSymB, Val.containsSym] at h ⊢; exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [valContainsSymB] at h

private theorem list_sum_pos_mem_nl : ∀ {xs : List Nat}, 0 < xs.sum → ∃ n ∈ xs, 0 < n
  | [], h => by cases h
  | x :: xs, h => by
    simp only [List.sum_cons] at h
    by_cases hx : 0 < x
    · exact ⟨x, .head _, hx⟩
    · have hxs : 0 < xs.sum := by omega
      obtain ⟨n, hn, hpos⟩ := list_sum_pos_mem_nl hxs
      exact ⟨n, .tail _ hn, hpos⟩

private theorem tyHasTopRef_of_eqUpToRegions_nl {τ₁ τ₂ : Ty}
    (h : EqUpToRegions τ₁ τ₂) : tyHasTopRef τ₁ = tyHasTopRef τ₂ := by
  induction h with
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ => simp [tyHasTopRef, ih₀, ih₁]
  | _ => rfl

private theorem tyNoRefInRef_of_eqUpToRegions_nl {τ₁ τ₂ : Ty}
    (h : EqUpToRegions τ₁ τ₂) : tyNoRefInRef τ₁ = tyNoRefInRef τ₂ := by
  induction h with
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ => simp [tyNoRefInRef, ih₀, ih₁]
  | ref _ _ h ih => simp [tyNoRefInRef, tyHasTopRef_of_eqUpToRegions_nl h, ih]
  | refMut _ _ _ ih | unsafeCell _ ih => simp [tyNoRefInRef, ih]
  | _ => rfl

private theorem val_mkSym_containsSym_nl {σ₀ σ : SymId} {τ₀ : Ty}
    (h : (Val.mkSym σ₀ τ₀).containsSym σ = Bool.true) : σ = σ₀ := by
  unfold Val.mkSym at h
  cases hb : τ₀.hasBorrows
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Val.containsSym, beq_iff_eq] at h; exact h
  · simp only [hb, ↓reduceIte, Val.containsSym, beq_iff_eq] at h; exact h

private theorem projOutput_containsSym_fresh_nl {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω τ v_out A_out) :
    (∀ σ, v_out.containsSym σ = Bool.true → Ω.FreshSym σ) ∧
    (∀ r w σ, w ∈ (A_out r).1 → w.containsSym σ = Bool.true → Ω.FreshSym σ) := by
  induction h with
  | @symbolic _ σ _ hf =>
    refine ⟨fun σ' hc => ?_, fun _ _ _ hw => by cases hw⟩
    simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hf
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨fun σ hc => ?_, fun r w σ hw hcw => ?_⟩
    · simp only [Val.containsSym, Bool.or_eq_true] at hc
      rcases hc with h0 | h1
      · exact ih₀.1 σ h0
      · exact ih₁.1 σ h1
    · rcases List.mem_append.mp hw with hw0 | hw1
      · exact ih₀.2 r w σ hw0 hcw
      · exact ih₁.2 r w σ hw1 hcw
  | @shared ρ τ σ _ _ hf _ =>
    refine ⟨fun _ hc => by simp [Val.containsSym] at hc, fun r w σ' hw hcw => ?_⟩
    by_cases hcond : (r == ρ) = Bool.true <;> simp only [hcond, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw
    · subst hw; simp only [Val.containsSym] at hcw
      rw [val_mkSym_containsSym_nl hcw]; exact hf
    · cases hw
  | @sharedUnfold ρ _ _ v_in A_in _ _ _ _ _ ih =>
    refine ⟨fun _ hc => by simp [Val.containsSym] at hc, fun r w σ' hw hcw => ?_⟩
    rcases List.mem_append.mp hw with hw_l | hw_in
    · split at hw_l
      · simp only [List.mem_singleton] at hw_l; subst hw_l
        exact ih.1 σ' hcw
      · cases hw_l
    · exact ih.2 r w σ' hw_in hcw
  | @«mut» ρ _ σ _ _ hf _ =>
    refine ⟨fun σ' hc => ?_, fun r w _ hw hcw => ?_⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hf
    · by_cases hcond : (r == ρ) = Bool.true <;> simp only [hcond, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw
      · subst hw; simp [Val.containsSym] at hcw
      · cases hw
  | @symProj τ_sp σ _ _ hf =>
    refine ⟨fun σ' hc => ?_, fun r _ _ hw => ?_⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hf
    · by_cases hcond : Ty.containsRegion r τ_sp = Bool.true <;> simp [hcond] at hw

private theorem projOutputNested_containsSym_fresh_nl {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω τ v_out A_out P_out) :
    (∀ σ, v_out.containsSym σ = Bool.true → Ω.FreshSym σ) ∧
    (∀ r w σ, w ∈ (A_out r).1 → w.containsSym σ = Bool.true → Ω.FreshSym σ) := by
  induction h with
  | base hb => exact projOutput_containsSym_fresh_nl hb
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨fun σ hc => ?_, fun r w σ hw hcw => ?_⟩
    · simp only [Val.containsSym, Bool.or_eq_true] at hc
      rcases hc with h0 | h1
      · exact ih₀.1 σ h0
      · exact ih₁.1 σ h1
    · rcases List.mem_append.mp hw with hw0 | hw1
      · exact ih₀.2 r w σ hw0 hcw
      · exact ih₁.2 r w σ hw1 hcw
  | @refMutNested ρ' _ _ σ _ _ _ _ hf =>
    refine ⟨fun σ' hc => ?_, fun r w _ hw hcw => ?_⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hf
    · by_cases hcond : (r == ρ') = Bool.true <;> simp only [hcond, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hw
      · rw [hw] at hcw; simp [Val.containsSym] at hcw
      · cases hw

private theorem projInputNested_pending_only_nl {Ω : State} {r : RegionVar} {allowAny : Bool}
    {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω r allowAny v τ dir nest projs pipe) :
    ∀ p ∈ pipe, p.isPendingProjLoans = Bool.true := by
  induction h with
  | base _ | symProjInner _ _ => intro _ hp; cases hp
  | pair _ _ ih₀ ih₁ =>
    intro p hp; rcases List.mem_append.mp hp with hp0 | hp1
    · exact ih₀ p hp0
    · exact ih₁ p hp1
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | @mutNested _ _ _ ρ' τ_in _ _ _ _ _ _ _ _ ih =>
    intro p hp
    by_cases hc : (r != ρ' && Ty.containsRegion r τ_in) = Bool.true <;>
      simp only [hc, ↓reduceIte, Bool.false_eq_true, List.singleton_append, List.mem_cons] at hp
    · rcases hp with rfl | htl
      · rfl
      · exact ih p htl
    · cases hp

private theorem projInputsNested_pending_only_nl {Ω : State} {r : RegionVar}
    {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsNested Ω r vs τs dir nest projs pipe) :
    ∀ p ∈ pipe, p.isPendingProjLoans = Bool.true := by
  induction h with
  | nil => intro _ hp; cases hp
  | cons hh _ ih =>
    intro p hp; rcases List.mem_append.mp hp with hp0 | hp1
    · exact projInputNested_pending_only_nl hh p hp0
    · exact ih p hp1

private theorem projOutputNested_pending_only_nl {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω τ v_out A_out P_out) :
    ∀ r p, p ∈ P_out r → p.isPendingProjBorrows = Bool.true := by
  induction h with
  | base _ => intro _ _ hp; cases hp
  | pair _ _ _ ih₀ ih₁ =>
    intro r p hp; rcases List.mem_append.mp hp with hp0 | hp1
    · exact ih₀ r p hp0
    · exact ih₁ r p hp1
  | @refMutNested _ τ_in _ _ _ _ _ _ _ =>
    intro r p hp
    by_cases hc : Ty.containsRegion r τ_in = Bool.true <;>
      simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hp
    · subst hp; rfl
    · cases hp

private theorem evalArgs_preserves_stateProjWF_nl {m : SymMode} {Ω₀ Ω_n : State}
    {args : List Operand} {argVals : List Val}
    (hΩ₀ : PartialStateWF Ω₀) (hproj₀ : StateProjWF Ω₀)
    (hargs : EvalArgs m Ω₀ args argVals Ω_n) : StateProjWF Ω_n := by
  have hp := evalArgs_proj_props_nl hΩ₀.allUniqueAbs hΩ₀.uniqueSym hargs
  have habs := hp.1
  have hsym_st : ∀ σ τ, StateSymBType Ω_n σ τ → StateSymBType Ω₀ σ τ := fun σ τ hst =>
    (hp.2.2.2.2.1 σ τ).mp (.inl hst)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA; rw [habs] at hA; exact hproj₀.inSlotNodup A hA
  · intro A hA; rw [habs] at hA; exact hproj₀.outSlotNodup A hA
  · intro A hA σ τ R hpb hmem
    rw [habs] at hA
    exact hproj₀.noProjBorrowsInValSymBs A hA σ τ R hpb ((hp.2.2.2.1 σ).1 hmem)
  · intro A hA σ τ hst τ' R hpl
    rw [habs] at hA
    exact hproj₀.projLoansEqUpToRegions A hA σ τ (hsym_st σ τ hst) τ' R hpl
  · intro A hA σ τ hst τ' R hpl
    rw [habs] at hA
    exact hproj₀.projLoansRefRegionMatch A hA σ τ (hsym_st σ τ hst) τ' R hpl
  · intro σ τ hst; exact hproj₀.noRefInRef σ τ (hsym_st σ τ hst)
  · intro σ; rw [habs]; exact hproj₀.projLoanRegionsNodup σ

private theorem projPartitionOk_not_fresh_nl {Ω : State} {inProjs : List AbsProj}
    (hpart : InstSig.projPartitionOk Ω inProjs = Bool.true)
    {σ : SymId} {τ' : Ty} {R' : List RegionVar} (hm : AbsProj.projBorrows σ τ' R' ∈ inProjs) :
    ¬ Ω.FreshSym σ :=
  InstSig.projPartitionOk_not_fresh hpart hm

private theorem state_set_update_sym_props_nl {Ω_n Ω_abs Ω' : State}
    {As : List RegionAbs} {h : Hole} {v_p v_out : Val} {u : Unnamed}
    (hall_fin : (Ω'.set (.unnamed u) v_p).AllUniqueAbs)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω') :
    let Ω_fin := Ω'.set (.unnamed u) v_p
    Ω_fin.abs = Ω_n.abs ++ As ∧
    (∀ σ, σ ∈ stateValSymBs Ω_fin → σ ∈ stateValSymBs Ω_n ∨ σ ∈ valAllSymBs v_out ∨
      ∃ A ∈ As, ∃ w ∈ A.vals, valContainsSymB σ w = Bool.true) ∧
    (∀ σ τ, stateContainsAnySymWithTy Ω_fin σ τ → stateContainsAnySymWithTy Ω_n σ τ ∨
      valContainsAnySymWithTy v_out σ τ = Bool.true ∨
      ∃ A ∈ As, ∃ w ∈ A.vals, valContainsAnySymWithTy w σ τ = Bool.true) ∧
    (∀ σ τ, stateContainsSymBWithTy Ω_fin σ τ → stateContainsSymBWithTy Ω_n σ τ ∨
      valContainsSymBWithTy v_out σ τ = Bool.true ∨
      ∃ A ∈ As, ∃ w ∈ A.vals, valContainsSymBWithTy w σ τ = Bool.true) ∧
    (∀ σ, Ω_fin.containsValsSym σ → Ω_n.containsValsSym σ ∨ v_out.containsSym σ = Bool.true ∨
      ∃ A ∈ As, ∃ w ∈ A.vals, w.containsSym σ = Bool.true) := by
  intro Ω_fin
  have habs' : Ω'.abs = Ω_abs.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd
  have habs_fin : Ω_fin.abs = Ω_n.abs ++ As := by
    change Ω'.abs = _; rw [habs', habs]; rfl
  have hall_abs : Ω_abs.AllUniqueAbs := by
    change (Ω_abs.abs.map RegionAbs.absId).Nodup
    rw [← habs']; exact hall_fin
  have hmem_abs_split : ∀ {σ}, σ ∈ stateValSymBs Ω_abs →
      σ ∈ stateValSymBs Ω_n ∨ ∃ A ∈ As, ∃ w ∈ A.vals, valContainsSymB σ w = Bool.true := fun hm => by
    rw [mem_stateValSymBs_iff] at hm
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · left; rw [mem_stateValSymBs_iff]; left; refine ⟨id, v, ?_, hc⟩; rw [habs] at hg; exact hg
    · rw [habs] at hA; change A ∈ Ω_n.abs ++ As at hA
      rcases List.mem_append.mp hA with hΩ | hAs
      · left; rw [mem_stateValSymBs_iff]; right; exact ⟨A, hΩ, w, hw, hc⟩
      · right; exact ⟨A, hAs, w, hw, hc⟩
  have hany_abs_split : ∀ {σ τ}, stateContainsAnySymWithTy Ω_abs σ τ →
      stateContainsAnySymWithTy Ω_n σ τ ∨ ∃ A ∈ As, ∃ w ∈ A.vals, valContainsAnySymWithTy w σ τ = Bool.true := fun hm => by
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · left; refine .inl ⟨id, v, ?_, hc⟩; rw [habs] at hg; exact hg
    · rw [habs] at hA; change A ∈ Ω_n.abs ++ As at hA
      rcases List.mem_append.mp hA with hΩ | hAs
      · left; exact .inr ⟨A, hΩ, w, hw, hc⟩
      · right; exact ⟨A, hAs, w, hw, hc⟩
  have hsymB_abs_split : ∀ {σ τ}, stateContainsSymBWithTy Ω_abs σ τ →
      stateContainsSymBWithTy Ω_n σ τ ∨ ∃ A ∈ As, ∃ w ∈ A.vals, valContainsSymBWithTy w σ τ = Bool.true := fun hm => by
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · left; refine .inl ⟨id, v, ?_, hc⟩; rw [habs] at hg; exact hg
    · rw [habs] at hA; change A ∈ Ω_n.abs ++ As at hA
      rcases List.mem_append.mp hA with hΩ | hAs
      · left; exact .inr ⟨A, hΩ, w, hw, hc⟩
      · right; exact ⟨A, hAs, w, hw, hc⟩
  have hval_abs_split : ∀ {σ}, Ω_abs.containsValsSym σ →
      Ω_n.containsValsSym σ ∨ ∃ A ∈ As, ∃ w ∈ A.vals, w.containsSym σ = Bool.true := fun hm => by
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, hcs⟩
    · left; refine .inl ⟨id, v, ?_, hc⟩; rw [habs] at hg; exact hg
    · rw [habs] at hA; change A ∈ Ω_n.abs ++ As at hA
      obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcs
      rcases List.mem_append.mp hA with hΩ | hAs
      · left; exact .inr ⟨A, hΩ, List.any_eq_true.mpr ⟨w, hw, hcw⟩⟩
      · right; exact ⟨A, hAs, w, hw, hcw⟩
  refine ⟨habs_fin, fun σ hm => ?_, fun σ τ hm => ?_, fun σ τ hm => ?_, fun σ hm => ?_⟩
  · rw [mem_stateValSymBs_iff] at hm
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg
        exact (hmem_abs_split (mem_stateValSymBs_of_lookup hlook hc)).imp_right .inr
      · rw [State.set_ne _ _ he] at hg
        rcases mem_stateValSymBs_of_update hall_abs hupd ((mem_stateValSymBs_iff).mpr (.inl ⟨id, v, hg, hc⟩)) with h0 | h1
        · exact (hmem_abs_split h0).imp_right .inr
        · exact .inr (.inl h1)
    · rw [State.set_abs] at hA
      rcases mem_stateValSymBs_of_update hall_abs hupd ((mem_stateValSymBs_iff).mpr (.inr ⟨A, hA, w, hw, hc⟩)) with h0 | h1
      · exact (hmem_abs_split h0).imp_right .inr
      · exact .inr (.inl h1)
  · rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg
        exact (hany_abs_split (stateContainsAnySymWithTy_of_lookup hlook hc)).imp_right .inr
      · rw [State.set_ne _ _ he] at hg
        rcases stateContainsAnySymWithTy_of_update hall_abs hupd (.inl ⟨id, v, hg, hc⟩) with h0 | h1
        · exact (hany_abs_split h0).imp_right .inr
        · exact .inr (.inl h1)
    · rw [State.set_abs] at hA
      rcases stateContainsAnySymWithTy_of_update hall_abs hupd (.inr ⟨A, hA, w, hw, hc⟩) with h0 | h1
      · exact (hany_abs_split h0).imp_right .inr
      · exact .inr (.inl h1)
  · rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg
        exact (hsymB_abs_split (stateContainsSymBWithTy_of_lookup hlook hc)).imp_right .inr
      · rw [State.set_ne _ _ he] at hg
        rcases stateContainsSymBWithTy_of_update hall_abs hupd (.inl ⟨id, v, hg, hc⟩) with h0 | h1
        · exact (hsymB_abs_split h0).imp_right .inr
        · exact .inr (.inl h1)
    · rw [State.set_abs] at hA
      rcases stateContainsSymBWithTy_of_update hall_abs hupd (.inr ⟨A, hA, w, hw, hc⟩) with h0 | h1
      · exact (hsymB_abs_split h0).imp_right .inr
      · exact .inr (.inl h1)
  · rcases hm with ⟨id, v, hg, hc⟩ | ⟨A, hA, hcs⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg
        exact (hval_abs_split (EnvStateITree.containsValsSym_of_lookup hlook hc)).imp_right .inr
      · rw [State.set_ne _ _ he] at hg
        rcases EnvStateITree.containsValsSym_of_update hupd (.inl ⟨id, v, hg, hc⟩) with h0 | h1
        · exact .inr (.inl h0)
        · exact (hval_abs_split h1).imp_right .inr
    · rw [State.set_abs] at hA
      rcases EnvStateITree.containsValsSym_of_update hupd (.inr ⟨A, hA, hcs⟩) with h0 | h1
      · exact .inr (.inl h0)
      · exact (hval_abs_split h1).imp_right .inr

private theorem list_countP_le_one_eq_nl {α : Type _} (p : α → Bool) :
    ∀ {xs : List α}, xs.countP p ≤ 1 →
      ∀ {a b}, a ∈ xs → b ∈ xs → p a = Bool.true → p b = Bool.true → a = b := by
  intro xs; induction xs with
  | nil => intro _ _ _ ha; cases ha
  | cons x xs ih =>
    intro hc a b ha hb hpa hpb
    simp only [List.countP_cons] at hc
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · simp only [hpa, ↓reduceIte] at hc
      have hpos : 0 < xs.countP p := List.countP_pos_iff.mpr ⟨b, hb', hpb⟩
      omega
    · simp only [hpb, ↓reduceIte] at hc
      have hpos : 0 < xs.countP p := List.countP_pos_iff.mpr ⟨a, ha', hpa⟩
      omega
    · exact ih (by omega) ha' hb' hpa hpb

private theorem absList_countP_sum_le_one_eq_nl (p : AbsProj → Bool) :
    ∀ {xs : List RegionAbs}, (xs.map RegionAbs.absId).Nodup →
      (xs.map fun A => A.projs.countP p).sum ≤ 1 →
      ∀ {A₁ A₂ : RegionAbs} {q₁ q₂ : AbsProj},
        A₁ ∈ xs → A₂ ∈ xs → q₁ ∈ A₁.projs → q₂ ∈ A₂.projs →
        p q₁ = Bool.true → p q₂ = Bool.true →
        A₁.absId = A₂.absId ∧ q₁ = q₂ := by
  intro xs; induction xs with
  | nil => intro _ _ _ _ _ _ ha; cases ha
  | cons A xs ih =>
    intro hnd hsum A₁ A₂ q₁ q₂ hA₁ hA₂ hq₁ hq₂ hp₁ hp₂
    simp only [List.map_cons, List.nodup_cons, List.sum_cons] at hnd hsum
    rcases List.mem_cons.mp hA₁ with rfl | hA₁' <;> rcases List.mem_cons.mp hA₂ with rfl | hA₂'
    · exact ⟨rfl, list_countP_le_one_eq_nl p (by omega) hq₁ hq₂ hp₁ hp₂⟩
    · have h1 : 0 < A₁.projs.countP p := List.countP_pos_iff.mpr ⟨q₁, hq₁, hp₁⟩
      have h2 : 0 < (xs.map fun B => B.projs.countP p).sum :=
        list_sum_map_pos_of_mem_pos_nl hA₂' (List.countP_pos_iff.mpr ⟨q₂, hq₂, hp₂⟩)
      omega
    · have h1 : 0 < (xs.map fun B => B.projs.countP p).sum :=
        list_sum_map_pos_of_mem_pos_nl hA₁' (List.countP_pos_iff.mpr ⟨q₁, hq₁, hp₁⟩)
      have h2 : 0 < A₂.projs.countP p := List.countP_pos_iff.mpr ⟨q₂, hq₂, hp₂⟩
      omega
    · exact ih hnd.2 (by omega) hA₁' hA₂' hq₁ hq₂ hp₁ hp₂

private theorem list_sum_map_countP_eq_countP_flatMap_nl {α β : Type _} (g : α → List β) (p : β → Bool) :
    ∀ xs : List α, (xs.map fun x => (g x).countP p).sum = (xs.flatMap g).countP p
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.countP_append,
      list_sum_map_countP_eq_countP_flatMap_nl g p xs]

private theorem state_not_freshSym_of_proj_nl {Ω : State} {A : RegionAbs} {p : AbsProj} {σ : SymId}
    (hA : A ∈ Ω.abs) (hp : p ∈ A.projs) (hs : p.containsSym σ = Bool.true) :
    ¬ Ω.FreshSym σ := fun hfr =>
  hfr (.inr ⟨A, hA, by simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨p, hp, hs⟩⟩)

private theorem state_not_freshSym_of_symB_nl {Ω : State} {σ : SymId} {τ : Ty}
    (h : stateContainsSymBWithTy Ω σ τ) : ¬ Ω.FreshSym σ := fun hfr => by
  rcases h with ⟨id, v, hg, hc⟩ | ⟨A, hA, v, hv, hc⟩
  · exact hfr (.inl ⟨id, v, hg, valContainsSymBWithTy_imp_containsSym_nl hc⟩)
  · exact hfr (.inr ⟨A, hA, by simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]; exact .inl ⟨v, hv, valContainsSymBWithTy_imp_containsSym_nl hc⟩⟩)

private theorem state_not_freshSym_of_stateValSymBs_nl {Ω : State} {σ : SymId}
    (h : σ ∈ stateValSymBs Ω) : ¬ Ω.FreshSym σ := fun hfr => by
  rw [mem_stateValSymBs_iff] at h
  rcases h with ⟨id, v, hg, hc⟩ | ⟨A, hA, v, hv, hc⟩
  · exact hfr (.inl ⟨id, v, hg, valContainsSymB_imp_containsSym_nl hc⟩)
  · exact hfr (.inr ⟨A, hA, by simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]; exact .inl ⟨v, hv, valContainsSymB_imp_containsSym_nl hc⟩⟩)

private theorem stateProjWF_of_symWFInfo_nl {Ω₀ Ω_n Ω_abs Ω' : State}
    {regions : List RegionVar} {argVals : List Val} {As : List RegionAbs}
    {A_in_vals : RegionVar → List Val} {A_in_projs : RegionVar → List AbsProj}
    {A_out : RegionVar → List Val × List AbsProj} {v_out v_p : Val} {h : Hole} {u : Unnamed}
    (hproj_n : StateProjWF Ω_n)
    (heval_sb : ∀ σ, (σ ∈ stateValSymBs Ω_n → σ ∈ stateValSymBs Ω₀) ∧
      (∀ v ∈ argVals, σ ∈ valAllSymBs v → σ ∈ stateValSymBs Ω₀ ∧ σ ∉ stateValSymBs Ω_n) ∧
      (argVals.map (valCountSymB σ)).sum ≤ 1)
    (hndReg : regions.Nodup)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω')
    (hall_fin : (Ω'.set (.unnamed u) v_p).AllUniqueAbs)
    (hlm_fin : (Ω'.set (.unnamed u) v_p).UniqueLoanMut)
    (hbm_fin : (Ω'.set (.unnamed u) v_p).UniqueBorrowMut)
    (hin_vals_noSym : ∀ r ∈ regions, ∀ w ∈ A_in_vals r, ∀ σ τ,
      valContainsSymBWithTy w σ τ = Bool.false ∧
      valContainsAnySymWithTy w σ τ = Bool.false ∧
      w.containsSym σ = Bool.false ∧ σ ∉ valAllSymBs w)
    (hin_projs_cases : ∀ r ∈ regions, ∀ p ∈ A_in_projs r,
      ∃ σ τ, p = .projBorrows σ τ [r] ∧ 1 ≤ (argVals.map (valCountSymB σ)).sum)
    (hin_pb_cnt_le : ∀ r ∈ regions, ∀ σ,
      ((A_in_projs r).countP fun p => p.isProjBorrows && (p.symId == σ)) ≤ (argVals.map (valCountSymB σ)).sum)
    (hout_inValNoRefInRef : ∀ σ τ, valContainsSymBWithTy v_out σ τ = Bool.true → tyNoRefInRef τ = Bool.true)
    (hout_absValFresh : ∀ r w σ τ, w ∈ (A_out r).1 → valContainsSymBWithTy w σ τ = Bool.true →
      Ω_n.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
      ∀ τ', valContainsSymBWithTy v_out σ τ' = Bool.false ∧
        ∀ r' (p : AbsProj), p ∈ (A_out r').2 → p.symId ≠ σ)
    (hout_projsSpec : ∀ r (p : AbsProj), p ∈ (A_out r).2 →
      ∃ σ τ, p = AbsProj.projLoans σ τ [r] ∧ Ω_n.FreshSym σ ∧ tyNoRefInRef τ = Bool.true ∧
        (∀ τ_sv, valContainsSymBWithTy v_out σ τ_sv = Bool.true → EqUpToRegions τ τ_sv ∧ tyRefRegionsMatch [r] τ τ_sv))
    (hout_projsAtMostOne : ∀ r σ, ((A_out r).2.countP fun (p : AbsProj) => p.isProjLoans && (p.symId == σ)) ≤ 1)
    (hout_sym : (∀ σ, v_out.containsSym σ = Bool.true → Ω_n.FreshSym σ) ∧
      (∀ r w σ, w ∈ (A_out r).1 → w.containsSym σ = Bool.true → Ω_n.FreshSym σ))
    (hpart : InstSig.projPartitionOk Ω_n (regions.flatMap A_in_projs) = Bool.true)
    (hAs_shape : ∀ A ∈ As,
      (A.vals = [] ∧ ∀ p ∈ A.projs, p.isProjLoans = Bool.false ∧ p.isProjBorrows = Bool.false) ∨
      (∃ r ∈ regions, A.vals = A_in_vals r ++ (A_out r).1 ∧ A.projs = A_in_projs r ++ (A_out r).2 ∧
        A.regions = [r]))
    (hAs_count : ∀ (p : AbsProj → Bool),
      (∀ q, q.isProjLoans = Bool.false ∧ q.isProjBorrows = Bool.false → p q = Bool.false) →
      (As.map fun A => A.projs.countP p).sum =
        (regions.map fun r => (A_in_projs r ++ (A_out r).2).countP p).sum)
    (hAs_projLoans_regions : ∀ σ,
      List.Sublist
        (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions)
        (regions.flatMap fun r => (((A_out r).2).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions)) :
    StateProjWF (Ω'.set (.unnamed u) v_p) := by
  let Ω_fin := Ω'.set (.unnamed u) v_p
  obtain ⟨habs_fin, hfin_sb, _, hfin_symB, _⟩ :=
    state_set_update_sym_props_nl hall_fin habs hnotAbs hlook hupd
  have has_val_noSym : ∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ τ,
      (valContainsSymBWithTy w σ τ = Bool.true → Ω_n.FreshSym σ) ∧
      (valContainsAnySymWithTy w σ τ = Bool.true → Ω_n.FreshSym σ) ∧
      (valContainsSymB σ w = Bool.true → Ω_n.FreshSym σ) ∧
      (w.containsSym σ = Bool.true → Ω_n.FreshSym σ) := by
    intro A hA w hw σ τ
    rcases hAs_shape A hA with ⟨hvnil, _⟩ | ⟨r, hr, hvals, _⟩
    · rw [hvnil] at hw; cases hw
    · rw [hvals] at hw
      rcases List.mem_append.mp hw with hw_in | hw_out
      · have hno := hin_vals_noSym r hr w hw_in σ τ
        exact ⟨(fun h => by rw [hno.1] at h; cases h), (fun h => by rw [hno.2.1] at h; cases h),
          fun h => False.elim (hno.2.2.2 ((mem_valAllSymBs_iff).mpr h)),
          fun h => by rw [hno.2.2.1] at h; cases h⟩
      · exact ⟨fun h => hout_sym.2 r w σ hw_out (valContainsSymBWithTy_imp_containsSym_nl h),
          fun h => hout_sym.2 r w σ hw_out (val_containsAnySymWithTy_imp_containsSym_nl h),
          fun h => hout_sym.2 r w σ hw_out (valContainsSymB_imp_containsSym_nl h),
          fun h => hout_sym.2 r w σ hw_out h⟩
  have hmem_inProjs : ∀ {A : RegionAbs} {p : AbsProj}, A ∈ As → p ∈ A.projs →
      p.isProjBorrows = Bool.true →
      ∃ r ∈ regions, p ∈ A_in_projs r ∧ p ∈ regions.flatMap A_in_projs := by
    intro A p hA hp hpb
    rcases hAs_shape A hA with ⟨_, hp_no⟩ | ⟨r, hr, _, hprojs, _⟩
    · rw [(hp_no p hp).2] at hpb; cases hpb
    · rw [hprojs] at hp
      rcases List.mem_append.mp hp with hp_in | hp_out
      · exact ⟨r, hr, hp_in, List.mem_flatMap.mpr ⟨r, hr, hp_in⟩⟩
      · obtain ⟨σ', τ', rfl, _⟩ := hout_projsSpec r p hp_out
        cases hpb
  have hpb_sum_As : ∀ σ, (As.map fun A => A.projs.countP fun q => q.isProjBorrows && (q.symId == σ)).sum =
      (regions.flatMap A_in_projs).countP fun q => q.isProjBorrows && (q.symId == σ) := by
    intro σ
    let p : AbsProj → Bool := fun q => q.isProjBorrows && (q.symId == σ)
    have heq1 := hAs_count p fun q ⟨_, hnB⟩ => by simp [p, hnB]
    rw [heq1]
    have h_out0 : ∀ r, ((A_out r).2.countP p) = 0 := fun r => by
      rw [List.countP_eq_zero]
      intro q hq hq_p
      obtain ⟨_, _, rfl, _⟩ := hout_projsSpec r q hq
      simp [p, AbsProj.isProjBorrows] at hq_p
    rw [← list_sum_map_countP_eq_countP_flatMap_nl A_in_projs p regions]
    congr 1; apply List.map_congr_left
    intro r _; simp only [List.countP_append, h_out0 r, Nat.add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. inSlotNodup
    intro A hA
    rw [habs_fin] at hA
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hproj_n.inSlotNodup A hΩ
    · have hnd_lm : (A.loansMutData.map fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)).Nodup := by
        apply list_nodup_of_key_countP_le_one_nl (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))
        intro k
        cases k with
        | loan ℓ =>
          have h1 : (A.loansMutData.countP fun x => (SlotKey.loan x.1 == SlotKey.loan ℓ)) =
              A.loansMutData.countP fun x => x.1 == ℓ := by
            congr 1; funext x; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, SlotKey.loan.injEq]
          rw [h1]
          have h2 : A.loansMutData.countP (fun x => x.1 == ℓ) ≤ listSumCnt (Val.countLoanMut ℓ) A.vals :=
            list_countP_flatMap_le_nl Val.activeLoansMutData _ (Val.countLoanMut ℓ)
              (val_activeLoansMutData_countP_le_nl ℓ) A.vals
          have h3 := (atMostOneLoanMut_iff.mp (hlm_fin ℓ)).2.2.1
          unfold absSumCnt at h3
          have hA_fin : A ∈ Ω_fin.abs := by rw [habs_fin]; exact List.mem_append.mpr (.inr hAs)
          have h4 := list_le_sum_of_mem (ns := Ω_fin.abs.map fun B => listSumCnt (Val.countLoanMut ℓ) B.vals)
            (List.mem_map.mpr ⟨A, hA_fin, rfl⟩)
          dsimp only [Ω_fin] at h4
          omega
        | symProj _ _ | pending _ _ | childOut _ _ _ =>
          refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun x _ => ?_)) (Nat.zero_le _)
          simp [beq_iff_eq]
      have hnd_pl : A.projLoansData.Nodup := by
        rcases hAs_shape A hAs with ⟨_, hp_no⟩ | ⟨r, _, _, hprojs, _⟩
        · have hnil : A.projLoansData = [] := by
            unfold RegionAbs.projLoansData; rw [List.filterMap_eq_nil_iff]
            intro q hq; obtain ⟨hnL, _⟩ := hp_no q hq
            cases q <;> simp [AbsProj.isProjLoans] at hnL <;> simp [AbsProj.projLoansSlotData?]
          rw [hnil]; exact .nil
        · have hle1 : ∀ σ, (A.projs.countP fun q => q.isProjLoans && (q.symId == σ)) ≤ 1 := fun σ => by
            rw [hprojs, List.countP_append]
            have h0 : ((A_in_projs r).countP fun q => q.isProjLoans && (q.symId == σ)) = 0 := by
              rw [List.countP_eq_zero]; intro q hq hqp
              obtain ⟨_, _, rfl, _⟩ := hin_projs_cases r ‹_› q hq
              simp [AbsProj.isProjLoans] at hqp
            rw [h0, Nat.zero_add]; exact hout_projsAtMostOne r σ
          unfold RegionAbs.projLoansData
          let xs : List AbsProj := A.projs.filter fun q => q.projLoansSlotData?.isSome
          have heq_map : A.projs.filterMap AbsProj.projLoansSlotData? =
              xs.map (fun q => match q.projLoansSlotData? with | some x => x | none => (.loan 0, .bool)) := by
            dsimp [xs]
            induction A.projs with
            | nil => rfl
            | cons q qs ih =>
              simp only [List.filterMap_cons, List.filter_cons]
              cases hq : q.projLoansSlotData? <;> simp [hq, ih]
          have hcnt : ∀ k, (xs.countP fun q => match q.projLoansSlotData? with | some x => x.1 == k | none => false) ≤ 1 := fun k => by
            cases k with
            | loan _ | pending _ _ | childOut _ _ _ =>
              refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun q _ => ?_)) (Nat.zero_le _)
              cases q with
              | projLoans σ τ R =>
                simp only [AbsProj.projLoansSlotData?]
                cases giveBackDataTy? R τ <;> simp [beq_iff_eq]
              | _ => simp [AbsProj.projLoansSlotData?]
            | symProj σ R =>
              have hle_q : xs.countP
                  (fun q => match q.projLoansSlotData? with | some x => x.1 == .symProj σ R | none => false) ≤
                  A.projs.countP (fun q => q.isProjLoans && (q.symId == σ)) := by
                dsimp [xs]
                induction A.projs with
                | nil => exact Nat.le_refl _
                | cons q qs ih =>
                  simp only [List.filter_cons]
                  cases hq : q.projLoansSlotData? with
                  | none =>
                    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
                    omega
                  | some x =>
                    simp only [Option.isSome_some, ↓reduceIte, List.countP_cons, hq]
                    have himp : (x.1 == .symProj σ R) = Bool.true →
                        (q.isProjLoans && (q.symId == σ)) = Bool.true := fun hx => by
                      cases q with
                      | projLoans σ' τ' R' =>
                        simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hq
                        obtain ⟨dty, _, rfl⟩ := hq; simp only [beq_iff_eq] at hx; cases hx
                        simp [AbsProj.isProjLoans, AbsProj.symId]
                      | _ => simp [AbsProj.projLoansSlotData?] at hq
                    split <;> split <;> try omega
                    next h1 h2 => exfalso; exact h2 (himp h1)
              exact Nat.le_trans hle_q (hle1 σ)
          rw [heq_map]
          exact list_nodup_of_key_countP_le_one_nl _ fun k => by
            have hle := hcnt k
            have hcongr :
                (xs.countP fun x => (match x.projLoansSlotData? with | some x => x | none => (.loan 0, .bool)).1 == k) =
                (xs.countP fun q => match q.projLoansSlotData? with | some x => x.1 == k | none => false) :=
              List.countP_congr fun q hq => by
                have hsome : q.projLoansSlotData?.isSome = true := (List.mem_filter.mp hq).2
                cases hqo : q.projLoansSlotData? with
                | none => simp [hqo] at hsome
                | some x => simp
            rw [hcongr]; exact hle
      exact List.nodup_append.mpr ⟨hnd_lm, hnd_pl, fun x hx₁ x' hx₂ heq => by
        subst heq
        obtain ⟨⟨ℓ, τ⟩, _, h1⟩ := List.mem_map.mp hx₁
        obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp hx₂
        cases q <;> simp [AbsProj.projLoansSlotData?] at hq
        obtain ⟨_, _, h2⟩ := hq; rw [← h1] at h2; cases h2⟩
  · -- 2. outSlotNodup
    intro A hA
    rw [habs_fin] at hA
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hproj_n.outSlotNodup A hΩ
    · have hnd_bm : (A.borrowsMutData.map fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)).Nodup := by
        apply list_nodup_of_key_countP_le_one_nl (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))
        intro k
        cases k with
        | loan ℓ =>
          have h1 : (A.borrowsMutData.countP fun x => (SlotKey.loan x.1 == SlotKey.loan ℓ)) =
              A.borrowsMutData.countP fun x => x.1 == ℓ := by
            congr 1; funext x; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, SlotKey.loan.injEq]
          rw [h1]
          have h2 : A.borrowsMutData.countP (fun x => x.1 == ℓ) ≤ listSumCnt (Val.countBorrowMut ℓ) A.vals :=
            list_countP_flatMap_le_nl Val.activeBorrowsMutData _ (Val.countBorrowMut ℓ)
              (val_activeBorrowsMutData_countP_le_nl ℓ) A.vals
          have h3 := (atMostOneBorrowMut_iff.mp (hbm_fin ℓ)).2.2.1
          unfold absSumCnt at h3
          have hA_fin : A ∈ Ω_fin.abs := by rw [habs_fin]; exact List.mem_append.mpr (.inr hAs)
          have h4 := list_le_sum_of_mem (ns := Ω_fin.abs.map fun B => listSumCnt (Val.countBorrowMut ℓ) B.vals)
            (List.mem_map.mpr ⟨A, hA_fin, rfl⟩)
          dsimp only [Ω_fin] at h4
          omega
        | symProj _ _ | pending _ _ | childOut _ _ _ =>
          refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun x _ => ?_)) (Nat.zero_le _)
          simp [beq_iff_eq]
      have hnd_pb : A.projBorrowsData.Nodup := by
        rcases hAs_shape A hAs with ⟨_, hp_no⟩ | ⟨r, hr, _, hprojs, _⟩
        · have hnil : A.projBorrowsData = [] := by
            unfold RegionAbs.projBorrowsData; rw [List.filterMap_eq_nil_iff]
            intro q hq; obtain ⟨_, hnB⟩ := hp_no q hq
            cases q <;> simp [AbsProj.isProjBorrows] at hnB <;> simp [AbsProj.projBorrowsSlotData?]
          rw [hnil]; exact .nil
        · have hle1 : ∀ σ, (A.projs.countP fun q => q.isProjBorrows && (q.symId == σ)) ≤ 1 := fun σ => by
            rw [hprojs, List.countP_append]
            have h0 : ((A_out r).2.countP fun q => q.isProjBorrows && (q.symId == σ)) = 0 := by
              rw [List.countP_eq_zero]; intro q hq hqp
              obtain ⟨_, _, rfl, _⟩ := hout_projsSpec r q hq
              simp [AbsProj.isProjBorrows] at hqp
            rw [h0, Nat.add_zero]
            exact Nat.le_trans (hin_pb_cnt_le r hr σ) (heval_sb σ).2.2
          unfold RegionAbs.projBorrowsData
          let xs : List AbsProj := A.projs.filter fun q => q.projBorrowsSlotData?.isSome
          have heq_map : A.projs.filterMap AbsProj.projBorrowsSlotData? =
              xs.map (fun q => match q.projBorrowsSlotData? with | some x => x | none => (.loan 0, .bool)) := by
            dsimp [xs]
            induction A.projs with
            | nil => rfl
            | cons q qs ih =>
              simp only [List.filterMap_cons, List.filter_cons]
              cases hq : q.projBorrowsSlotData? <;> simp [hq, ih]
          have hcnt : ∀ k, (xs.countP fun q => match q.projBorrowsSlotData? with | some x => x.1 == k | none => false) ≤ 1 := fun k => by
            cases k with
            | loan _ | pending _ _ | childOut _ _ _ =>
              refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun q _ => ?_)) (Nat.zero_le _)
              cases q with
              | projBorrows σ τ R =>
                simp only [AbsProj.projBorrowsSlotData?]
                cases giveBackDataTy? R τ <;> simp [beq_iff_eq]
              | _ => simp [AbsProj.projBorrowsSlotData?]
            | symProj σ R =>
              have hle_q : xs.countP
                  (fun q => match q.projBorrowsSlotData? with | some x => x.1 == .symProj σ R | none => false) ≤
                  A.projs.countP (fun q => q.isProjBorrows && (q.symId == σ)) := by
                dsimp [xs]
                induction A.projs with
                | nil => exact Nat.le_refl _
                | cons q qs ih =>
                  simp only [List.filter_cons]
                  cases hq : q.projBorrowsSlotData? with
                  | none =>
                    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
                    omega
                  | some x =>
                    simp only [Option.isSome_some, ↓reduceIte, List.countP_cons, hq]
                    have himp : (x.1 == .symProj σ R) = Bool.true →
                        (q.isProjBorrows && (q.symId == σ)) = Bool.true := fun hx => by
                      cases q with
                      | projBorrows σ' τ' R' =>
                        simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hq
                        obtain ⟨dty, _, rfl⟩ := hq; simp only [beq_iff_eq] at hx; cases hx
                        simp [AbsProj.isProjBorrows, AbsProj.symId]
                      | _ => simp [AbsProj.projBorrowsSlotData?] at hq
                    split <;> split <;> try omega
                    next h1 h2 => exfalso; exact h2 (himp h1)
              exact Nat.le_trans hle_q (hle1 σ)
          rw [heq_map]
          exact list_nodup_of_key_countP_le_one_nl _ fun k => by
            have hle := hcnt k
            have hcongr :
                (xs.countP fun x => (match x.projBorrowsSlotData? with | some x => x | none => (.loan 0, .bool)).1 == k) =
                (xs.countP fun q => match q.projBorrowsSlotData? with | some x => x.1 == k | none => false) :=
              List.countP_congr fun q hq => by
                have hsome : q.projBorrowsSlotData?.isSome = true := (List.mem_filter.mp hq).2
                cases hqo : q.projBorrowsSlotData? with
                | none => simp [hqo] at hsome
                | some x => simp
            rw [hcongr]; exact hle
      exact List.nodup_append.mpr ⟨hnd_bm, hnd_pb, fun x hx₁ x' hx₂ heq => by
        subst heq
        obtain ⟨⟨ℓ, τ⟩, _, h1⟩ := List.mem_map.mp hx₁
        obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp hx₂
        cases q <;> simp [AbsProj.projBorrowsSlotData?] at hq
        obtain ⟨_, _, h2⟩ := hq; rw [← h1] at h2; cases h2⟩
  · -- 3. noProjBorrowsInValSymBs
    intro A hA σ τ R hpb hm_sb
    rw [habs_fin] at hA
    rcases List.mem_append.mp hA with hΩ | hAs
    · have hnfr : ¬ Ω_n.FreshSym σ := state_not_freshSym_of_proj_nl hΩ hpb (by simp [AbsProj.containsSym])
      rcases hfin_sb σ hm_sb with h_n | h_vo | ⟨B, hB, w, hw, hcw⟩
      · exact hproj_n.noProjBorrowsInValSymBs A hΩ σ τ R hpb h_n
      · exact hnfr (hout_sym.1 σ (valContainsSymB_imp_containsSym_nl (mem_valAllSymBs_iff.mp h_vo)))
      · exact hnfr ((has_val_noSym B hB w hw σ .bool).2.2.1 hcw)
    · obtain ⟨r, hr, hpb_in, hinP⟩ := hmem_inProjs hAs hpb rfl
      have hnfr : ¬ Ω_n.FreshSym σ := projPartitionOk_not_fresh_nl hpart hinP
      have hnsb_n : σ ∉ stateValSymBs Ω_n := by
        obtain ⟨σ', τ', heq, hpos⟩ := hin_projs_cases r hr (.projBorrows σ τ R) hpb_in
        cases heq
        obtain ⟨v, hv, hpos_v⟩ := list_sum_pos_mem_nl hpos
        obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
        exact ((heval_sb σ).2.1 v' hv' (valCountSymB_pos_iff_mem_valAllSymBs_nl.mp hpos_v)).2
      rcases hfin_sb σ hm_sb with h_n | h_vo | ⟨B, hB, w, hw, hcw⟩
      · exact hnsb_n h_n
      · exact hnfr (hout_sym.1 σ (valContainsSymB_imp_containsSym_nl (mem_valAllSymBs_iff.mp h_vo)))
      · exact hnfr ((has_val_noSym B hB w hw σ .bool).2.2.1 hcw)
  · -- 4. projLoansEqUpToRegions
    intro A hA σ τ hst τ' R hpl
    rw [habs_fin] at hA
    have hst_cases : stateContainsSymBWithTy Ω_n σ τ ∨
        valContainsSymBWithTy v_out σ τ = Bool.true ∨
        (∃ B ∈ As, ∃ w ∈ B.vals, valContainsSymBWithTy w σ τ = Bool.true) :=
      hfin_symB σ τ hst
    have hpl_cases : (A ∈ Ω_n.abs) ∨ (∃ r ∈ regions, .projLoans σ τ' R ∈ (A_out r).2) := by
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact .inl hΩ
      · rcases hAs_shape A hAs with ⟨_, hp_no⟩ | ⟨r, hr, _, hprojs, _⟩
        · exact False.elim (by have := (hp_no _ hpl).1; simp [AbsProj.isProjLoans] at this)
        · rw [hprojs] at hpl
          rcases List.mem_append.mp hpl with h_in | h_out
          · exfalso
            obtain ⟨_, _, hc, _⟩ := hin_projs_cases r hr _ h_in; cases hc
          · exact .inr ⟨r, hr, h_out⟩
    rcases hpl_cases with hA_n | ⟨r, _, hpl_out⟩
    · have hnfr : ¬ Ω_n.FreshSym σ := state_not_freshSym_of_proj_nl hA_n hpl (by simp [AbsProj.containsSym])
      rcases hst_cases with hsb_n | hvo | ⟨B, hB, w, hw, hcw⟩
      · exact hproj_n.projLoansEqUpToRegions A hA_n σ τ hsb_n τ' R hpl
      · exact False.elim (hnfr (hout_sym.1 σ (valContainsSymBWithTy_imp_containsSym_nl hvo)))
      · exact False.elim (hnfr ((has_val_noSym B hB w hw σ τ).1 hcw))
    · obtain ⟨σ', τ'', heq_pl, hfr, _, hmatch⟩ := hout_projsSpec r (.projLoans σ τ' R) hpl_out
      cases heq_pl
      rcases hst_cases with hsb_n | hvo | ⟨B, hB, w, hw, hcw⟩
      · exact False.elim (state_not_freshSym_of_symB_nl hsb_n hfr)
      · exact (hmatch τ hvo).1
      · rcases hAs_shape B hB with ⟨hvnil, _⟩ | ⟨r_b, hr_b, hvals_b, _⟩
        · rw [hvnil] at hw; cases hw
        · rw [hvals_b] at hw
          rcases List.mem_append.mp hw with hw_in | hw_out
          · have := (hin_vals_noSym r_b hr_b w hw_in σ τ).1; rw [this] at hcw; cases hcw
          · exact False.elim ((hout_absValFresh r_b w σ τ hw_out hcw).2.2 τ |>.2 r _ hpl_out rfl)
  · -- 5. projLoansRefRegionMatch
    intro A hA σ τ hst τ' R hpl
    rw [habs_fin] at hA
    have hst_cases : stateContainsSymBWithTy Ω_n σ τ ∨
        valContainsSymBWithTy v_out σ τ = Bool.true ∨
        (∃ B ∈ As, ∃ w ∈ B.vals, valContainsSymBWithTy w σ τ = Bool.true) :=
      hfin_symB σ τ hst
    have hpl_cases : (A ∈ Ω_n.abs) ∨ (∃ r ∈ regions, .projLoans σ τ' R ∈ (A_out r).2) := by
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact .inl hΩ
      · rcases hAs_shape A hAs with ⟨_, hp_no⟩ | ⟨r, hr, _, hprojs, _⟩
        · exact False.elim (by have := (hp_no _ hpl).1; simp [AbsProj.isProjLoans] at this)
        · rw [hprojs] at hpl
          rcases List.mem_append.mp hpl with h_in | h_out
          · exfalso
            obtain ⟨_, _, hc, _⟩ := hin_projs_cases r hr _ h_in; cases hc
          · exact .inr ⟨r, hr, h_out⟩
    rcases hpl_cases with hA_n | ⟨r, _, hpl_out⟩
    · have hnfr : ¬ Ω_n.FreshSym σ := state_not_freshSym_of_proj_nl hA_n hpl (by simp [AbsProj.containsSym])
      rcases hst_cases with hsb_n | hvo | ⟨B, hB, w, hw, hcw⟩
      · exact hproj_n.projLoansRefRegionMatch A hA_n σ τ hsb_n τ' R hpl
      · exact False.elim (hnfr (hout_sym.1 σ (valContainsSymBWithTy_imp_containsSym_nl hvo)))
      · exact False.elim (hnfr ((has_val_noSym B hB w hw σ τ).1 hcw))
    · obtain ⟨σ', τ'', heq_pl, hfr, _, hmatch⟩ := hout_projsSpec r (.projLoans σ τ' R) hpl_out
      cases heq_pl
      rcases hst_cases with hsb_n | hvo | ⟨B, hB, w, hw, hcw⟩
      · exact False.elim (state_not_freshSym_of_symB_nl hsb_n hfr)
      · exact (hmatch τ hvo).2
      · rcases hAs_shape B hB with ⟨hvnil, _⟩ | ⟨r_b, hr_b, hvals_b, _⟩
        · rw [hvnil] at hw; cases hw
        · rw [hvals_b] at hw
          rcases List.mem_append.mp hw with hw_in | hw_out
          · have := (hin_vals_noSym r_b hr_b w hw_in σ τ).1; rw [this] at hcw; cases hcw
          · exact False.elim ((hout_absValFresh r_b w σ τ hw_out hcw).2.2 τ |>.2 r _ hpl_out rfl)
  · -- 6. noRefInRef
    intro σ τ hst
    rcases hfin_symB σ τ hst with h_n | h_vo | ⟨B, hB, w, hw, hcw⟩
    · exact hproj_n.noRefInRef σ τ h_n
    · exact hout_inValNoRefInRef σ τ h_vo
    · rcases hAs_shape B hB with ⟨hvnil, _⟩ | ⟨r, hr, hvals, _⟩
      · rw [hvnil] at hw; cases hw
      · rw [hvals] at hw
        rcases List.mem_append.mp hw with hw_in | hw_out
        · have := (hin_vals_noSym r hr w hw_in σ τ).1; rw [this] at hcw; cases hcw
        · exact (hout_absValFresh r w σ τ hw_out hcw).2.1
  · -- 7. projLoanRegionsNodup
    intro σ
    rw [habs_fin, List.flatMap_append]
    refine List.nodup_append.mpr ⟨hproj_n.projLoanRegionsNodup σ, ?_, ?_⟩
    · refine (hAs_projLoans_regions σ).nodup ?_
      clear hin_vals_noSym hin_projs_cases hin_pb_cnt_le hAs_shape hAs_count hAs_projLoans_regions hpart hmem_inProjs hpb_sum_As
      induction regions with
      | nil => exact .nil
      | cons r rs ih =>
        simp only [List.flatMap_cons]
        obtain ⟨hr_nin, hrs_nd⟩ := List.nodup_cons.mp hndReg
        have hnd_r : ((((A_out r).2).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Nodup := by
          have hle1 := hout_projsAtMostOne r σ
          cases hfil : (((A_out r).2).filter fun p => p.isProjLoans && (p.symId == σ)) with
          | nil => exact .nil
          | cons q qs =>
            have hcnt : ((A_out r).2.filter fun p => p.isProjLoans && (p.symId == σ)).length ≤ 1 := by
              rw [← List.countP_eq_length_filter]; exact hle1
            rw [hfil, List.length_cons] at hcnt
            have hqs : qs = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hqs
            have hq_mem : q ∈ (A_out r).2 := (List.mem_filter.mp (hfil ▸ List.mem_cons_self)).1
            obtain ⟨_, _, rfl, _⟩ := hout_projsSpec r q hq_mem
            simp [AbsProj.regions]
        refine List.nodup_append.mpr ⟨hnd_r, ih hrs_nd, fun x hx₁ y hx₂ heq => ?_⟩
        subst heq
        obtain ⟨q₁, hq₁, hxq₁⟩ := List.mem_flatMap.mp hx₁
        have hq₁_m := List.mem_filter.mp hq₁
        obtain ⟨_, _, rfl, _⟩ := hout_projsSpec r q₁ hq₁_m.1
        simp only [AbsProj.regions, List.mem_singleton] at hxq₁; subst hxq₁
        obtain ⟨r', hr', hxr'⟩ := List.mem_flatMap.mp hx₂
        obtain ⟨q₂, hq₂, hxq₂⟩ := List.mem_flatMap.mp hxr'
        have hq₂_m := List.mem_filter.mp hq₂
        obtain ⟨_, _, rfl, _⟩ := hout_projsSpec r' q₂ hq₂_m.1
        simp only [AbsProj.regions, List.mem_singleton] at hxq₂; subst hxq₂
        exact hr_nin hr'
    · intro r hr₁ y hr₂ heq
      subst heq
      have hr₂' := (hAs_projLoans_regions σ).subset hr₂
      obtain ⟨r_out, _, hr_in⟩ := List.mem_flatMap.mp hr₂'
      obtain ⟨q₂, hq₂, _⟩ := List.mem_flatMap.mp hr_in
      have hq₂_m := List.mem_filter.mp hq₂
      obtain ⟨σ₂, τ₂, rfl, hfr, _⟩ := hout_projsSpec r_out q₂ hq₂_m.1
      have hpred := hq₂_m.2
      simp only [AbsProj.isProjLoans, AbsProj.symId, Bool.true_and, beq_iff_eq] at hpred
      rw [hpred] at hfr
      obtain ⟨A₁, hA₁, hA₁_r⟩ := List.mem_flatMap.mp hr₁
      obtain ⟨q₁, hq₁, _⟩ := List.mem_flatMap.mp hA₁_r
      have hq₁_m := List.mem_filter.mp hq₁
      cases q₁ <;> simp [AbsProj.isProjLoans, AbsProj.symId] at hq₁_m
      rename_i σ₁ τ₁ R₁
      rcases hq₁_m with ⟨hq₁_mem, hσ₁⟩
      rw [hσ₁] at hq₁_mem
      exact state_not_freshSym_of_proj_nl hA₁ hq₁_mem (by simp [AbsProj.containsSym]) hfr

private theorem flatZip_countP_sum_nl {A_in A_out : RegionVar → List Val × List AbsProj}
    (noPureShr : Bool) (p : AbsProj → Bool) :
    ∀ {rs : List RegionVar} {absIds : List AbsId}, absIds.length = rs.length →
      ((absIds.zip rs).map fun (id, r) =>
        ({ absId := id, regions := [r], vals := (A_in r).1 ++ (A_out r).1,
           projs := (A_in r).2 ++ (A_out r).2, noPureShr := noPureShr : RegionAbs }).projs.countP p).sum =
      (rs.map fun r => ((A_in r).2 ++ (A_out r).2).countP p).sum
  | [], _, _ => by simp
  | _ :: rs, [], hlen => by simp at hlen
  | _ :: rs, _ :: ids, hlen => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [flatZip_countP_sum_nl noPureShr p (rs := rs) (absIds := ids) (by simpa using hlen)]

private theorem flatZip_projLoans_sublist_nl {A_in A_out : RegionVar → List Val × List AbsProj}
    (noPureShr : Bool) (σ : SymId) (f_l : AbsProj → Bool := fun p => p.isProjLoans && (p.symId == σ)) :
    ∀ {rs : List RegionVar} {absIds : List AbsId}, absIds.length = rs.length →
      (∀ r ∈ rs, ((A_in r).2.filter f_l).flatMap AbsProj.regions = []) →
      List.Sublist
        (((absIds.zip rs).map fun (id, r) =>
          ({ absId := id, regions := [r], vals := (A_in r).1 ++ (A_out r).1,
             projs := (A_in r).2 ++ (A_out r).2, noPureShr := noPureShr : RegionAbs })).flatMap
          fun A => (A.projs.filter f_l).flatMap AbsProj.regions)
        (rs.flatMap fun r => (((A_out r).2).filter f_l).flatMap AbsProj.regions)
  | [], _, _, _ => by simp
  | _ :: rs, [], hlen, _ => by simp at hlen
  | r :: rs, _ :: ids, hlen, h_in0 => by
    have h1 := h_in0 r (.head _)
    have ih := flatZip_projLoans_sublist_nl (A_out := A_out) noPureShr σ f_l (rs := rs) (absIds := ids)
      (by simpa using hlen) (fun r' hr' => h_in0 r' (.tail _ hr'))
    simp only [List.zip_cons_cons, List.map_cons, List.flatMap_cons, List.filter_append,
      List.flatMap_append, h1, List.nil_append]
    exact List.Sublist.append (.refl _) ih

private theorem buildNestedAbsList_countP_sum_nl
    (nestedInner : List RegionVar) (outerOf : RegionVar → List RegionVar)
    (mainPairs : List (AbsId × RegionVar)) (pipePairs : List (AbsId × RegionVar))
    (P_in P_out : RegionVar → List AbsProj) (A_in A_out : RegionVar → List Val × List AbsProj)
    (pipeChildTys : RegionVar → List DataTy) (mainChildTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool)
    (p : AbsProj → Bool) :
    ∀ {rs : List RegionVar},
      (∀ r ∈ rs, ((P_in r ++ P_out r).countP p) = 0) →
      ((rs.flatMap fun ρ =>
          let id_main := (lookupRegionAbsId? mainPairs ρ).getD 0
          if nestedInner.contains ρ then
            let id_pipe := (lookupRegionAbsId? pipePairs ρ).getD 0
            let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? mainPairs)
            [({ absId := id_pipe, regions := [ρ], vals := [], projs := P_in ρ ++ P_out ρ, waitsOn := pipeWaits,
                edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr } : RegionAbs),
             ({ absId := id_main, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1,
                projs := (A_in ρ).2 ++ (A_out ρ).2, waitsOn := [id_pipe], edgeOutTys := [],
                noPureShr := noPureShr } : RegionAbs)]
          else
            let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
              (lookupRegionAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, mainChildTys ρ r_in)
            [({ absId := id_main, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1,
                projs := (A_in ρ).2 ++ (A_out ρ).2, waitsOn := [], edgeOutTys := outEdges,
                noPureShr := noPureShr } : RegionAbs)]).map
          fun (A : RegionAbs) => A.projs.countP p).sum =
        (rs.map fun r => ((A_in r).2 ++ (A_out r).2).countP p).sum
  | [], _ => rfl
  | r :: rs, hp => by
    have hpend := hp r (.head _)
    have ih := buildNestedAbsList_countP_sum_nl nestedInner outerOf mainPairs pipePairs P_in P_out A_in A_out
      pipeChildTys mainChildTys noPureShr p (rs := rs) (fun r' hr' => hp r' (.tail _ hr'))
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [ih]; by_cases hc : nestedInner.contains r <;>
      simp only [hc, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, Nat.add_zero, hpend, Nat.zero_add]

private theorem buildNestedAbsList_projLoans_sublist_nl
    (nestedInner : List RegionVar) (outerOf : RegionVar → List RegionVar)
    (mainPairs pipePairs : List (AbsId × RegionVar))
    (P_in P_out : RegionVar → List AbsProj) (A_in A_out : RegionVar → List Val × List AbsProj)
    (pipeChildTys : RegionVar → List DataTy) (mainChildTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool)
    (f_l : AbsProj → Bool) :
    ∀ {rs : List RegionVar},
      (∀ r ∈ rs, ((A_in r).2.filter f_l).flatMap AbsProj.regions = []) →
      (∀ r ∈ rs, ((P_in r ++ P_out r).filter f_l).flatMap AbsProj.regions = []) →
      List.Sublist
        ((rs.flatMap fun ρ =>
            let id_main := (lookupRegionAbsId? mainPairs ρ).getD 0
            if nestedInner.contains ρ then
              let id_pipe := (lookupRegionAbsId? pipePairs ρ).getD 0
              let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? mainPairs)
              [({ absId := id_pipe, regions := [ρ], vals := [], projs := P_in ρ ++ P_out ρ, waitsOn := pipeWaits,
                  edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr } : RegionAbs),
               ({ absId := id_main, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1,
                  projs := (A_in ρ).2 ++ (A_out ρ).2, waitsOn := [id_pipe], edgeOutTys := [],
                  noPureShr := noPureShr } : RegionAbs)]
            else
              let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
                (lookupRegionAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, mainChildTys ρ r_in)
              [({ absId := id_main, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1,
                  projs := (A_in ρ).2 ++ (A_out ρ).2, waitsOn := [], edgeOutTys := outEdges,
                  noPureShr := noPureShr } : RegionAbs)]).flatMap
            fun (A : RegionAbs) => (A.projs.filter f_l).flatMap AbsProj.regions)
        (rs.flatMap fun r => (((A_out r).2).filter f_l).flatMap AbsProj.regions)
  | [], _, _ => .slnil
  | r :: rs, h_in, h_pipe => by
    have h1 := h_in r (.head _)
    have h2 := h_pipe r (.head _)
    simp only [List.filter_append, List.flatMap_append] at h2
    have ih := buildNestedAbsList_projLoans_sublist_nl nestedInner outerOf mainPairs pipePairs P_in P_out A_in A_out
      pipeChildTys mainChildTys noPureShr f_l (rs := rs) (fun r' hr' => h_in r' (.tail _ hr'))
      (fun r' hr' => h_pipe r' (.tail _ hr'))
    simp only [List.flatMap_cons]
    by_cases hc : nestedInner.contains r <;> simp only [hc, ↓reduceIte, Bool.false_eq_true,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append, List.filter_append]
    · rw [h2, h1, List.nil_append, List.nil_append]
      exact List.Sublist.append (.refl _) ih
    · rw [h1, List.nil_append]
      exact List.Sublist.append (.refl _) ih

theorem callSymbolic_stateProjWF_nl {m : SymMode} {Ω₀ Ω_n Ω_abs Ω' : State}
    {regions : List RegionVar} {paramTys : List Ty} {args : List Operand} {argVals : List Val}
    {retTy : Ty} {As : List RegionAbs} {v_out v_p : Val}
    {dest : Place} {h : Hole} {u : Unnamed}
    (hΩ₀ : PartialStateWF Ω₀) (hproj₀ : StateProjWF Ω₀)
    (hargs : EvalArgs m Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n regions paramTys argVals retTy As v_out)
    (hndReg : regions.Nodup)
    (hnsum : nestedInnerRegionsOf regions paramTys retTy ≠ [] →
      paramTys.all Ty.noNestedMutInSum = Bool.true)
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω')
    (hall_fin : (Ω'.set (.unnamed u) v_p).AllUniqueAbs)
    (hlm_fin : (Ω'.set (.unnamed u) v_p).UniqueLoanMut)
    (hbm_fin : (Ω'.set (.unnamed u) v_p).UniqueBorrowMut) :
    StateProjWF (Ω'.set (.unnamed u) v_p) := by
  have hproj_n := evalArgs_preserves_stateProjWF_nl hΩ₀ hproj₀ hargs
  have hp := evalArgs_proj_props_nl hΩ₀.allUniqueAbs hΩ₀.uniqueSym hargs
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have hfm_congr : ∀ {α β : Type} (xs : List α) (f g : α → List β),
      (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g := by
    intro α β xs f g
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro h
      simp only [List.flatMap_cons, h x List.mem_cons_self,
        ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
  cases hinst with
  | @mk A_in A_out absIds _ hlen hnd hf hwt hin hout hshr hdisj hpart hopq hnest hself noPureShr staticId _ _ hnoStaticReg _ hretShape =>
    have hnoStaticMem : staticRegion ∉ regions := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at hnoStaticReg; cases hnoStaticReg
    obtain ⟨hin_vals_noSym, hin_projs_cases, hin_pb_cnt_le⟩ := projInputs_symWFInfo_nl hwt hin
    obtain ⟨_, _, hout_inValNoRef, hout_absValFresh,
      _, hout_projsSpec, hout_projsAtMostOne⟩ := projOutput_symWFInfo_nl hout
    let regions' := regions ++ [staticRegion]
    have hndReg' : regions'.Nodup := nodup_append_staticRegion hndReg hnoStaticReg
    let A_in_v' : RegionVar → List Val := fun r => if regions.contains r then (A_in r).1 else []
    let A_in_p' : RegionVar → List AbsProj := fun r => if regions.contains r then (A_in r).2 else []
    have hout_st_p : (A_out staticRegion).2 = [] := (hout.staticRegion_spec hretShape).1
    have hpart' : InstSig.projPartitionOk Ω_n (regions'.flatMap A_in_p') = Bool.true := by
      have heq_fm : regions'.flatMap A_in_p' = regions.flatMap (fun ρ => (A_in ρ).2) := by
        simp only [regions', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          A_in_p', hnoStaticReg, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact hfm_congr regions _ _ fun r hr => by simp [hr]
      rwa [heq_fm]
    refine stateProjWF_of_symWFInfo_nl (regions := regions') (A_in_vals := A_in_v') (A_in_projs := A_in_p')
      hproj_n hp.2.2.2.1 hndReg' habs hnotAbs
      hlook hupd hall_fin hlm_fin hbm_fin
      (fun r hr w hw => by
        rcases List.mem_append.mp hr with hr | hst
        · simp only [A_in_v', List.contains_iff_mem.mpr hr, ↓reduceIte] at hw
          exact hin_vals_noSym r hr w hw
        · rw [List.mem_singleton.mp hst] at hw; simp [A_in_v', hnoStaticMem] at hw)
      (fun r hr p hp => by
        rcases List.mem_append.mp hr with hr | hst
        · simp only [A_in_p', List.contains_iff_mem.mpr hr, ↓reduceIte] at hp
          exact hin_projs_cases r hr p hp
        · rw [List.mem_singleton.mp hst] at hp; simp [A_in_p', hnoStaticMem] at hp)
      (fun r hr σ => by
        rcases List.mem_append.mp hr with hr | hst
        · simp only [A_in_p', List.contains_iff_mem.mpr hr, ↓reduceIte]
          exact hin_pb_cnt_le r hr σ
        · rw [List.mem_singleton.mp hst]; simp [A_in_p', hnoStaticMem])
      hout_inValNoRef hout_absValFresh
      hout_projsSpec hout_projsAtMostOne
      (projOutput_containsSym_fresh_nl hout) hpart'
      ?_ ?_ ?_
    · intro A hA
      rcases List.mem_append.mp hA with hA | hst
      · obtain ⟨⟨id, r⟩, hmem, rfl⟩ := List.mem_map.mp hA
        have hr := (List.of_mem_zip hmem).2
        exact .inr ⟨r, List.mem_append_left _ hr, by simp [A_in_v', hr], by simp [A_in_p', hr], rfl⟩
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst
        exact .inr ⟨staticRegion, List.mem_append_right _ List.mem_cons_self,
          by simp [A_in_v', hnoStaticMem], by simp [A_in_p', hnoStaticMem, hout_st_p], rfl⟩
    · intro p _
      have hst_cnt : ((mkStaticOutAbs staticId (A_out staticRegion).1).map fun A => A.projs.countP p).sum = 0 := by
        cases (A_out staticRegion).1 <;> simp [mkStaticOutAbs]
      rw [List.map_append, List.sum_append, hst_cnt, Nat.add_zero, List.map_map]
      have hfz : ((absIds.zip regions).map
          ((fun A : RegionAbs => List.countP p A.projs) ∘ fun (id, ρ) =>
            { absId := id, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1,
              projs := (A_in ρ).2 ++ (A_out ρ).2, noPureShr := noPureShr })).sum =
          (regions.map fun r => ((A_in r).2 ++ (A_out r).2).countP p).sum :=
        flatZip_countP_sum_nl (A_in := A_in) (A_out := A_out) noPureShr p hlen
      rw [hfz]
      simp only [regions', List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, A_in_p', hnoStaticReg, Bool.false_eq_true, ↓reduceIte,
        hout_st_p, List.nil_append, List.countP_nil, Nat.add_zero]
      congr 1; exact List.map_congr_left fun r hr => by simp [hr]
    · intro σ
      let f_l : AbsProj → Bool := fun p => p.isProjLoans && (p.symId == σ)
      have h_in0 : ∀ r ∈ regions, ((A_in r).2.filter f_l).flatMap AbsProj.regions = [] := fun r hr => by
        rw [List.flatMap_eq_nil_iff]; intro q hq
        have hqm := List.mem_filter.mp hq
        obtain ⟨_, _, rfl, _⟩ := hin_projs_cases r hr q hqm.1
        simp [f_l, AbsProj.isProjLoans] at hqm
      have hst_fm : ((mkStaticOutAbs staticId (A_out staticRegion).1).flatMap
          fun A => (A.projs.filter f_l).flatMap AbsProj.regions) = [] := by
        cases (A_out staticRegion).1 <;> simp [mkStaticOutAbs]
      rw [List.flatMap_append, hst_fm, List.append_nil]
      simp only [regions', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        hout_st_p, List.filter_nil, List.append_nil]
      exact flatZip_projLoans_sublist_nl noPureShr σ f_l hlen h_in0
  | @mkNested A_in A_out A_in_dir A_in_nest P_in P_out absIds pipeIds _
      hnested hself hndR hlen hlenPipe hndAbs hf hwt hin hA_in hout hshr hdisj hpart hopq _ _ pipeChildTys mainChildTys noPureShr staticId _ _ hnoStaticReg _ hretShape =>
    have hnoStaticMem : staticRegion ∉ regions := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at hnoStaticReg; cases hnoStaticReg
    obtain ⟨hin_vals_noSym, hin_projs_cases, hin_pb_cnt_le⟩ :=
      projInputsNested_symWFInfo_nl (hnsum hnested) hwt hin
    have hin_vals_noSym' : ∀ r ∈ regions, ∀ w ∈ (A_in r).1, ∀ σ τ,
        valContainsSymBWithTy w σ τ = Bool.false ∧
        valContainsAnySymWithTy w σ τ = Bool.false ∧
        w.containsSym σ = Bool.false ∧ σ ∉ valAllSymBs w := fun r hr => by
      rw [hA_in r hr]; exact hin_vals_noSym r hr
    obtain ⟨_, _, hout_inValNoRef, hout_absValFresh,
      _, hout_projsSpec, hout_projsAtMostOne⟩ := projOutputNested_symWFInfo_nl hout
    have hpipe_in : ∀ r ∈ regions, ∀ p ∈ P_in r, p.isPendingProjLoans = Bool.true :=
      fun r hr => projInputsNested_pending_only_nl (hin r hr)
    have hpipe_out : ∀ r p, p ∈ P_out r → p.isPendingProjBorrows = Bool.true :=
      projOutputNested_pending_only_nl hout
    let regions' := regions ++ [staticRegion]
    have hndReg' : regions'.Nodup := nodup_append_staticRegion hndReg hnoStaticReg
    let A_in_v' : RegionVar → List Val := fun r => if regions.contains r then (A_in r).1 else []
    let A_in_p' : RegionVar → List AbsProj := fun r => if regions.contains r then (A_in r).2 else []
    have hout_st_p : (A_out staticRegion).2 = [] := (hout.staticRegion_spec hretShape).1
    have hpart' : InstSig.projPartitionOk Ω_n (regions'.flatMap A_in_p') = Bool.true := by
      have heq_fm : regions'.flatMap A_in_p' = regions.flatMap (fun ρ => (A_in ρ).2) := by
        simp only [regions', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          A_in_p', hnoStaticReg, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact hfm_congr regions _ _ fun r hr => by simp [hr]
      rwa [heq_fm]
    refine stateProjWF_of_symWFInfo_nl (regions := regions') (A_in_vals := A_in_v') (A_in_projs := A_in_p')
      hproj_n hp.2.2.2.1 hndReg' habs hnotAbs
      hlook hupd hall_fin hlm_fin hbm_fin
      (fun r hr w hw => by
        rcases List.mem_append.mp hr with hr | hst
        · simp only [A_in_v', List.contains_iff_mem.mpr hr, ↓reduceIte] at hw
          exact hin_vals_noSym' r hr w hw
        · rw [List.mem_singleton.mp hst] at hw; simp [A_in_v', hnoStaticMem] at hw)
      (fun r hr p hp => by
        rcases List.mem_append.mp hr with hr | hst
        · simp only [A_in_p', List.contains_iff_mem.mpr hr, ↓reduceIte] at hp
          exact hin_projs_cases r hr p hp
        · rw [List.mem_singleton.mp hst] at hp; simp [A_in_p', hnoStaticMem] at hp)
      (fun r hr σ => by
        rcases List.mem_append.mp hr with hr | hst
        · simp only [A_in_p', List.contains_iff_mem.mpr hr, ↓reduceIte]
          exact hin_pb_cnt_le r hr σ
        · rw [List.mem_singleton.mp hst]; simp [A_in_p', hnoStaticMem])
      hout_inValNoRef hout_absValFresh
      hout_projsSpec hout_projsAtMostOne
      (projOutputNested_containsSym_fresh_nl hout) hpart'
      ?_ ?_ ?_
    · intro A hA
      rcases List.mem_append.mp hA with hA | hst
      · unfold buildNestedAbsList at hA
        obtain ⟨r, hr, hAr⟩ := List.mem_flatMap.mp hA
        by_cases hc : (nestedInnerRegionsOf regions paramTys retTy).contains r
        · simp only [hc, ↓reduceIte] at hAr
          rcases List.mem_cons.mp hAr with rfl | hAr'
          · left; refine ⟨rfl, fun p hp => ?_⟩
            rcases List.mem_append.mp hp with hp_in | hp_out
            · have hpl := hpipe_in r hr p hp_in
              cases p <;> simp [AbsProj.isPendingProjLoans] at hpl <;> simp [AbsProj.isProjLoans, AbsProj.isProjBorrows]
            · have hpb := hpipe_out r p hp_out
              cases p <;> simp [AbsProj.isPendingProjBorrows] at hpb <;> simp [AbsProj.isProjLoans, AbsProj.isProjBorrows]
          · rw [List.mem_singleton] at hAr'; subst hAr'
            right; exact ⟨r, List.mem_append_left _ hr, by simp [A_in_v', hr], by simp [A_in_p', hr], rfl⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hAr
          subst hAr; right; exact ⟨r, List.mem_append_left _ hr, by simp [A_in_v', hr], by simp [A_in_p', hr], rfl⟩
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst
        right; exact ⟨staticRegion, List.mem_append_right _ List.mem_cons_self,
          by simp [A_in_v', hnoStaticMem], by simp [A_in_p', hnoStaticMem, hout_st_p], rfl⟩
    · intro p hp_pend
      have hst_cnt : ((mkStaticOutAbs staticId (A_out staticRegion).1).map fun A => A.projs.countP p).sum = 0 := by
        cases (A_out staticRegion).1 <;> simp [mkStaticOutAbs]
      rw [List.map_append, List.sum_append, hst_cnt, Nat.add_zero]
      unfold buildNestedAbsList
      rw [buildNestedAbsList_countP_sum_nl _ _ _ _ P_in P_out A_in A_out pipeChildTys mainChildTys noPureShr p (fun r hr => by
        rw [List.countP_eq_zero]; intro q hq hqp
        rcases List.mem_append.mp hq with h1 | h2
        · have hpl := hpipe_in r hr q h1
          have h0 : q.isProjLoans = Bool.false ∧ q.isProjBorrows = Bool.false := by
            cases q <;> simp [AbsProj.isPendingProjLoans] at hpl <;> simp [AbsProj.isProjLoans, AbsProj.isProjBorrows]
          rw [hp_pend q h0] at hqp; cases hqp
        · have hpb := hpipe_out r q h2
          have h0 : q.isProjLoans = Bool.false ∧ q.isProjBorrows = Bool.false := by
            cases q <;> simp [AbsProj.isPendingProjBorrows] at hpb <;> simp [AbsProj.isProjLoans, AbsProj.isProjBorrows]
          rw [hp_pend q h0] at hqp; cases hqp)]
      simp only [regions', List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, A_in_p', hnoStaticReg, Bool.false_eq_true, ↓reduceIte,
        hout_st_p, List.nil_append, List.countP_nil, Nat.add_zero]
      congr 1; exact List.map_congr_left fun r hr => by simp [hr]
    · intro σ
      let f_l : AbsProj → Bool := fun p => p.isProjLoans && (p.symId == σ)
      have hst_fm : ((mkStaticOutAbs staticId (A_out staticRegion).1).flatMap
          fun A => (A.projs.filter f_l).flatMap AbsProj.regions) = [] := by
        cases (A_out staticRegion).1 <;> simp [mkStaticOutAbs]
      rw [List.flatMap_append, hst_fm, List.append_nil]
      simp only [regions', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        hout_st_p, List.filter_nil, List.append_nil]
      unfold buildNestedAbsList
      refine buildNestedAbsList_projLoans_sublist_nl _ _ _ _ P_in P_out A_in A_out pipeChildTys mainChildTys noPureShr f_l
        (fun r hr => by
          rw [List.flatMap_eq_nil_iff]; intro q hq
          have hqm := List.mem_filter.mp hq
          obtain ⟨_, _, rfl, _⟩ := hin_projs_cases r hr q hqm.1
          simp [f_l, AbsProj.isProjLoans] at hqm)
        (fun r hr => by
          rw [List.flatMap_eq_nil_iff]; intro q hq
          have hqm := List.mem_filter.mp hq
          rcases List.mem_append.mp hqm.1 with h1 | h2
          · have hpl := hpipe_in r hr q h1
            cases q <;> simp [AbsProj.isPendingProjLoans] at hpl <;> simp [f_l, AbsProj.isProjLoans] at hqm
          · have hpb := hpipe_out r q h2
            cases q <;> simp [AbsProj.isPendingProjBorrows] at hpb <;> simp [f_l, AbsProj.isProjLoans] at hqm)

theorem extSymCtxPin_of_callSymbolic_nl {m : SymMode} {Ω₀ Ω_n Ω_abs Ω' : State}
    {regions : List RegionVar} {paramTys : List Ty} {args : List Operand} {argVals : List Val}
    {retTy : Ty} {As : List RegionAbs} {v_out v_p : Val}
    {dest : Place} {h : Hole} {u : Unnamed} {S_sym_ext S_sym S_sym' : SymCtx}
    (hΩ₀ : PartialStateWF Ω₀)
    (hargs : EvalArgs m Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n regions paramTys argVals retTy As v_out)
    (hnsum : nestedInnerRegionsOf regions paramTys retTy ≠ [] →
      paramTys.all Ty.noNestedMutInSum = Bool.true)
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω')
    (hall_fin : (Ω'.set (.unnamed u) v_p).AllUniqueAbs)
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω₀)
    (hS_sym' : ∀ σ, ¬ Ω_n.FreshSym σ → S_sym' σ = S_sym σ) :
    ExtSymCtxPin S_sym_ext S_sym' (Ω'.set (.unnamed u) v_p) := by
  have hp := evalArgs_proj_props_nl hΩ₀.allUniqueAbs hΩ₀.uniqueSym hargs
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  obtain ⟨habs_fin, _, _, _, hfin_vals⟩ := state_set_update_sym_props_nl hall_fin habs hnotAbs hlook hupd
  intro σ sr hσ_ext
  obtain ⟨⟨A_pb, hA_pb, τ_pb, R_pb, hmem_pb⟩, hno_pl₀, hno_vals₀, hS_σ⟩ := hpin σ sr hσ_ext
  have hnfr₀ : ¬ Ω₀.FreshSym σ := state_not_freshSym_of_proj_nl hA_pb hmem_pb (by simp [AbsProj.containsSym])
  have hnfr_n : ¬ Ω_n.FreshSym σ :=
    state_not_freshSym_of_proj_nl (hp.1 ▸ hA_pb) hmem_pb (by simp [AbsProj.containsSym])
  have hno_vals_n : ¬ Ω_n.containsValsSym σ := (hp.2.2.2.2.2 σ hnfr₀ hno_vals₀).1
  cases hinst with
  | @mk A_in A_out absIds _ hlen _ _ hwt hin hout _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨hin_vals_noSym, hin_projs_cases, _⟩ := projInputs_symWFInfo_nl hwt hin
    have hout_sym := projOutput_containsSym_fresh_nl hout
    obtain ⟨_, _, _, _, _, hout_projsSpec, _⟩ := projOutput_symWFInfo_nl hout
    refine ⟨⟨A_pb, ?_, τ_pb, R_pb, hmem_pb⟩, ?_, ?_, (hS_sym' σ hnfr_n).trans hS_σ⟩
    · rw [habs_fin]; exact List.mem_append.mpr (.inl (hp.1 ▸ hA_pb))
    · intro A hA q hq hpl heq
      rw [habs_fin] at hA
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hno_pl₀ A (hp.1 ▸ hΩ) q hq hpl heq
      · rcases List.mem_append.mp hAs with hAs | hst
        · obtain ⟨⟨id, r⟩, hm_z, rfl⟩ := List.mem_map.mp hAs
          have hr := (List.of_mem_zip hm_z).2
          rcases List.mem_append.mp hq with hq_in | hq_out
          · obtain ⟨_, _, rfl, _⟩ := hin_projs_cases r hr q hq_in
            simp [AbsProj.isProjLoans] at hpl
          · obtain ⟨σ', τ', rfl, hfr, _⟩ := hout_projsSpec r q hq_out
            simp only [AbsProj.symId] at heq; subst heq
            exact hnfr_n hfr
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst; cases hq
    · intro hcv
      rcases hfin_vals σ hcv with h_n | h_vo | ⟨B, hB, w, hw, hcw⟩
      · exact hno_vals_n h_n
      · exact hnfr_n (hout_sym.1 σ h_vo)
      · rcases List.mem_append.mp hB with hB | hst
        · obtain ⟨⟨id, r⟩, hm_z, rfl⟩ := List.mem_map.mp hB
          have hr := (List.of_mem_zip hm_z).2
          rcases List.mem_append.mp hw with hw_in | hw_out
          · have := (hin_vals_noSym r hr w hw_in σ .bool).2.2.1; rw [this] at hcw; cases hcw
          · exact hnfr_n (hout_sym.2 r w σ hw_out hcw)
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst
          exact hnfr_n (hout_sym.2 staticRegion w σ hw hcw)
  | @mkNested A_in A_out A_in_dir A_in_nest P_in P_out absIds pipeIds _
      hnested _ _ _ _ _ _ hwt hin hA_in hout _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨hin_vals_noSym, hin_projs_cases, _⟩ := projInputsNested_symWFInfo_nl (hnsum hnested) hwt hin
    have hout_sym := projOutputNested_containsSym_fresh_nl hout
    obtain ⟨_, _, _, _, _, hout_projsSpec, _⟩ := projOutputNested_symWFInfo_nl hout
    have hpipe_in := fun r hr => projInputsNested_pending_only_nl (hin r hr)
    have hpipe_out := projOutputNested_pending_only_nl hout
    refine ⟨⟨A_pb, ?_, τ_pb, R_pb, hmem_pb⟩, ?_, ?_, (hS_sym' σ hnfr_n).trans hS_σ⟩
    · rw [habs_fin]; exact List.mem_append.mpr (.inl (hp.1 ▸ hA_pb))
    · intro A hA q hq hpl heq
      rw [habs_fin] at hA
      rcases List.mem_append.mp hA with hΩ | hAs
      · exact hno_pl₀ A (hp.1 ▸ hΩ) q hq hpl heq
      · rcases List.mem_append.mp hAs with hAs | hst
        · unfold buildNestedAbsList at hAs
          obtain ⟨r, hr, hAr⟩ := List.mem_flatMap.mp hAs
          by_cases hc : (nestedInnerRegionsOf regions paramTys retTy).contains r <;>
            simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hAr
          · rcases hAr with rfl | rfl
            · rcases List.mem_append.mp hq with h1 | h2
              · have := hpipe_in r hr q h1
                cases q <;> simp [AbsProj.isPendingProjLoans] at this <;> simp [AbsProj.isProjLoans] at hpl
              · have := hpipe_out r q h2
                cases q <;> simp [AbsProj.isPendingProjBorrows] at this <;> simp [AbsProj.isProjLoans] at hpl
            · rcases List.mem_append.mp hq with hq_in | hq_out
              · obtain ⟨_, _, rfl, _⟩ := hin_projs_cases r hr q hq_in
                simp [AbsProj.isProjLoans] at hpl
              · obtain ⟨σ', τ', rfl, hfr, _⟩ := hout_projsSpec r q hq_out
                simp only [AbsProj.symId] at heq; subst heq
                exact hnfr_n hfr
          · subst hAr
            rcases List.mem_append.mp hq with hq_in | hq_out
            · obtain ⟨_, _, rfl, _⟩ := hin_projs_cases r hr q hq_in
              simp [AbsProj.isProjLoans] at hpl
            · obtain ⟨σ', τ', rfl, hfr, _⟩ := hout_projsSpec r q hq_out
              simp only [AbsProj.symId] at heq; subst heq
              exact hnfr_n hfr
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst; cases hq
    · intro hcv
      rcases hfin_vals σ hcv with h_n | h_vo | ⟨B, hB, w, hw, hcw⟩
      · exact hno_vals_n h_n
      · exact hnfr_n (hout_sym.1 σ h_vo)
      · rcases List.mem_append.mp hB with hB | hst
        · unfold buildNestedAbsList at hB
          obtain ⟨r, hr, hBr⟩ := List.mem_flatMap.mp hB
          by_cases hc : (nestedInnerRegionsOf regions paramTys retTy).contains r <;>
            simp only [hc, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, _root_.or_false] at hBr
          · rcases hBr with rfl | rfl
            · cases hw
            · rw [hA_in r hr] at hw
              rcases List.mem_append.mp hw with hw_in | hw_out
              · have := (hin_vals_noSym r hr w hw_in σ .bool).2.2.1; rw [this] at hcw; cases hcw
              · exact hnfr_n (hout_sym.2 r w σ hw_out hcw)
          · subst hBr; rw [hA_in r hr] at hw
            rcases List.mem_append.mp hw with hw_in | hw_out
            · have := (hin_vals_noSym r hr w hw_in σ .bool).2.2.1; rw [this] at hcw; cases hcw
            · exact hnfr_n (hout_sym.2 r w σ hw_out hcw)
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst
          exact hnfr_n (hout_sym.2 staticRegion w σ hw hcw)

theorem callSymbolic_full_wf_nl {m : SymMode} {Ω₀ Ω_n Ω_abs Ω' : State}
    {regions : List RegionVar} {paramTys : List Ty} {args : List Operand} {argVals : List Val}
    {retTy : Ty} {As : List RegionAbs} {v_out v_p : Val}
    {dest : Place} {h : Hole} {u : Unnamed}
    (hΩ₀ : PartialStateWF Ω₀) (hu₀ : Ω₀.UniqueLoanShr) (hclean₀ : Ω₀.LoanShrClean)
    (hebor₀ : Ω₀.EnvBorrowsHaveLoan) (hsbor₀ : Ω₀.SharedLoansBorrowsHaveLoan)
    (hproj₀ : StateProjWF Ω₀) (hwaits₀ : Ω₀.WaitsOnWF) (hpend₀ : Ω₀.PendingProjWF)
    (hslot₀ : Ω₀.PendingProjSlotWF)
    (habs_nr₀ : ∀ A ∈ Ω₀.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hargs : EvalArgs m Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n regions paramTys argVals retTy As v_out)
    (hndReg : regions.Nodup) (hret_regs : ∀ ρ ∈ retTy.nonStaticRegions, ρ ∈ regions)
    (hws2 : wellShapedNested2Sig regions paramTys retTy = Bool.true)
    (hparams_noRef : nestedInnerRegionsOf regions paramTys retTy ≠ [] →
      ∀ τ ∈ paramTys, τ.noRefInRef = Bool.true)
    (hnsum : nestedInnerRegionsOf regions paramTys retTy ≠ [] →
      paramTys.all Ty.noNestedMutInSum = Bool.true)
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none) :
    let Ω_fin := Ω'.set (.unnamed u) v_p
    PartialStateWF Ω_fin ∧ Ω_fin.UniqueLoanShr ∧ Ω_fin.LoanShrClean ∧
    Ω_fin.EnvBorrowsHaveLoan ∧ Ω_fin.SharedLoansBorrowsHaveLoan ∧
    StateProjWF Ω_fin ∧ Ω_fin.WaitsOnWF ∧ Ω_fin.PendingProjWF ∧
    Ω_fin.PendingProjSlotWF ∧
    (∀ A ∈ Ω_fin.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true) ∧
    ((∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0) ∧
    (∀ ℓ, v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0) ∧
    (v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧ ∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0) ∧
    (∀ σ, v_out.countSym σ ≤ 1 ∧ (1 ≤ v_out.countSym σ → Ω_n.FreshSym σ ∧ absSumCnt (Val.countSym σ) As = 0)) ∧
    (∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω_n.FreshLoan ℓ ∧ absSumCnt (Val.countBorrowMut ℓ) As = 0)) ∧
    (∀ ℓ, 1 ≤ v_out.treeSum (fBorMut ℓ) → Ω_n.FreshLoan ℓ ∧ ∀ A ∈ As, ∀ w ∈ A.vals, w.containsLoanShr ℓ = Bool.false) ∧
    ((As.map RegionAbs.absId).Nodup ∧ ∀ A ∈ As, Ω_n.FreshAbsId A.absId) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals,
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) ∨
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ v_in, w = .loanShr ℓ v_in ∧ Ω_n.FreshLoan ℓ ∧
        w.noStackedLoanShr = Bool.true ∧ w.badLoanShrClean = 0 ∧
        (∀ ℓ', v_in.countBorrowMut ℓ' = 0))) ∧
    (∀ σ, absSumCnt (Val.countSym σ) As ≤ 1 ∧ (1 ≤ absSumCnt (Val.countSym σ) As → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false)) ∧
    (∀ ℓ, absSumCnt (Val.countLoanMut ℓ) As ≤ 1 ∧ (1 ≤ absSumCnt (Val.countLoanMut ℓ) As → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, absSumCnt (Val.countBorrowMut ℓ) As ≤ (argVals.map (Val.countBorrowMut ℓ)).sum) ∧
    (∀ ℓ, absSumCnt (Val.countLoanShr ℓ) As ≤ 1 ∧
      (1 ≤ absSumCnt (Val.countLoanShr ℓ) As → Ω_n.FreshLoan ℓ ∧ absSumCnt (Val.countBorrowMut ℓ) As = 0)) ∧
    (∀ ℓ, ∃ τ_c, absSumCnt (Val.badLoanShrTy ℓ τ_c) As = 0 ∧ v_out.badBorrowShrResTy ℓ τ_c = 0 ∧
      (IsZeroOf (Val.badBorrowShrResTy ℓ τ_c) Ω_n → (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_c = 0) →
        ∀ A ∈ As, ∀ w ∈ A.vals, w.badBorrowShrResTy ℓ τ_c = 0)) ∧
    (∀ ℓ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_n →
      (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_ref = 0) →
      (absSumCnt (Val.countLoanShr ℓ) As = 0 → ∀ A ∈ As, ∀ w ∈ A.vals, w.badBorrowShrResTy ℓ τ_ref = 0) ∧
      (absSumCnt (Val.countLoanShr ℓ) As = 0 → v_out.badBorrowShrResTy ℓ τ_ref = 0)) ∧
    (∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω_n.containsLoanShr ℓ) ∧
    (∀ ℓ A₀, A₀ ∈ As → ∀ A₁, A₁ ∈ As → ∀ w₀ ∈ A₀.vals, ∀ w₁ ∈ A₁.vals,
      w₀.containsLoanShr ℓ = Bool.true → w₁.containsLoanMut ℓ = Bool.false)) := by
  intro Ω_fin
  obtain ⟨hΩ_fin, hu_fin, hclean_fin, hebor_fin, hsbor_fin, hwaits_fin, hpend_fin, hslot_fin, habs_nr_fin, hinfo⟩ :=
    callSymbolic_base_wf_nl hΩ₀ hu₀ hclean₀ hebor₀ hsbor₀ hwaits₀ hpend₀ hslot₀ habs_nr₀ hargs hinst hndReg hret_regs
      hws2 hparams_noRef habs hres hlook hupd hfresh
  have hproj_fin := callSymbolic_stateProjWF_nl hΩ₀ hproj₀ hargs hinst hndReg hnsum habs hres
    hlook hupd hΩ_fin.allUniqueAbs hΩ_fin.uniqueLoanMut hΩ_fin.uniqueBorrowMut
  exact ⟨hΩ_fin, hu_fin, hclean_fin, hebor_fin, hsbor_fin, hproj_fin, hwaits_fin, hpend_fin, hslot_fin, habs_nr_fin, hinfo⟩

end CallNestedStateProjWF

end LeanDev.LLBCSharp.IrisWP
