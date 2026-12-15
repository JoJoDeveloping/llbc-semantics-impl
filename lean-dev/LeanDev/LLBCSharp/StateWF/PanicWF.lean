import LeanDev.LLBCSharp.StateWF.NestedWF

/-!
# Stage 1a/1b Panic-Edge Well-Formedness (`InstSigPanic`, `FinalSymPanic`)

Standalone `< 600`-line companion module to `StateWF.NestedWF` proving:
1. `WaitsOnWF` for `InstSigPanic` and `FinalSymPanic`;
2. `PendingProjWF` for `InstSigPanic`;
3. `PendingProjSlotWF` for `InstSigPanic`.
-/

namespace LeanDev.LLBCSharp

/-! ## 1. `State.WaitsOnWF` for `InstSigPanic` & `FinalSymPanic` -/

theorem InstSigPanic.preserves_waitsOnWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs}
    (hinst : InstSigPanic Ω regions paramTys argVals retTy As) (hwf : Ω.WaitsOnWF)
    (hacycReg : ∃ rRank : RegionVar → Nat,
      ∀ ρ ∈ nestedInnerRegionsOf regions paramTys retTy,
        ∀ ρ' ∈ outerRegionsOfInnerTys paramTys retTy ρ, ρ' ∈ regions → rRank ρ' < rRank ρ) :
    (Ω.pushAbsList As).WaitsOnWF := by
  cases hinst with
  | mk _ _ hfreshAbs _ _ _ _ _ _ _ _ _ _ =>
    refine hwf.pushAbsList_fresh (State.WaitsOnWF.of_all_nil fun C hC => ?_) (fun A hA => ?_)
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hC; rfl
    · obtain ⟨⟨aid, _⟩, hp, rfl⟩ := List.mem_map.mp hA
      exact hfreshAbs aid (List.of_mem_zip hp).1
  | mkNested _ _ hndReg hlen hlenPipe hndAll hfreshAbs _ _ _ _ _ _ _ pipeChildTys noPureShr _ _ _ =>
    have hnd_ni : (nestedInnerRegionsOf regions paramTys retTy).Nodup := hndReg.filter _
    have hsub : ∀ ρ ∈ nestedInnerRegionsOf regions paramTys retTy, ρ ∈ regions :=
      fun _ h => (List.mem_filter.mp h).1
    refine hwf.pushAbsList_fresh ?_ (fun A hA => ?_)
    · exact buildNestedAbsList_waitsOnWF regions (nestedInnerRegionsOf regions paramTys retTy)
        _ _ (outerRegionsOfInnerTys paramTys retTy) (fun _ => []) _ _ _
        hndReg hsub hnd_ni hlen hlenPipe hndAll
        (fun ρ _ => outerRegionsOfInner_nodup (paramTys.map (fun τ => ("", τ))) retTy ρ) hacycReg
        pipeChildTys (fun _ _ => []) noPureShr
    · exact hfreshAbs A.absId ((buildNestedAbsList_nodup_absId regions
        (nestedInnerRegionsOf regions paramTys retTy) _ _ (outerRegionsOfInnerTys paramTys retTy)
        (fun _ => []) _ _ _ hndReg hsub hnd_ni hlen hlenPipe hndAll pipeChildTys
        (fun _ _ => []) noPureShr).2 A hA)

theorem FinalSymPanic.waitsOnWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω₁ : State}
    (hfin : FinalSymPanic fd absIds A_ext Ω₀ Ω' Ω₁)
    (hlenAbs : absIds.length = fd.regions.length) (hndReg : fd.regions.Nodup)
    (hacycReg : ∃ rRank : RegionVar → Nat,
      ∀ ρ ∈ fd.nestedInnerRegions, ∀ ρ' ∈ fd.outerRegionsOfInner ρ, ρ' ∈ fd.regions → rRank ρ' < rRank ρ) :
    Ω₁.WaitsOnWF := by
  cases hfin with
  | mk hA_sig _ _ _ _ =>
    refine State.WaitsOnWF.of_all_nil fun C hC => ?_
    simp only [FunDecl.finalSymState, State.pushAbsList, State.set, State.empty, State.abs_bindBotVars,
      List.nil_append, hA_sig] at hC
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hC; rfl
  | @mkNested pipeIds A_ext_pipe links _ _ _ hlenPipe hndAll _ _ _ _ _ hA_sig _ _ =>
    have hnd_ni : fd.nestedInnerRegions.Nodup := hndReg.filter _
    have hsub : ∀ ρ ∈ fd.nestedInnerRegions, ρ ∈ fd.regions := fun _ h => (List.mem_filter.mp h).1
    have hwf_As := buildNestedAbsList_waitsOnWF fd.regions fd.nestedInnerRegions absIds pipeIds
      fd.outerRegionsOfInner (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
      (fun ρ => (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
      hndReg hsub hnd_ni hlenAbs hlenPipe hndAll
      (fun ρ _ => outerRegionsOfInner_nodup fd.params fd.retTy ρ) hacycReg
      (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
    refine hwf_As.of_abs_waitsOn_preserved (fun C hC => ?_) (fun C hC => ⟨C, ?_, rfl⟩)
    · simp only [FunDecl.finalSymState, State.pushAbsList, State.set, State.empty,
        State.abs_bindBotVars, List.nil_append, hA_sig] at hC
      exact ⟨C, hC, rfl, rfl⟩
    · simp only [FunDecl.finalSymState, State.pushAbsList, State.set, State.empty,
        State.abs_bindBotVars, List.nil_append, hA_sig]
      exact hC

/-! ## 2. `ProjInput*` Pending-Projector Helpers & `State.PendingProjWF` for `InstSigPanic` -/

private theorem ProjInput.no_pending_panic {Ω : State} {ρ : RegionVar}
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω ρ v τ vals projs) : ∀ p ∈ projs, p.isPending = Bool.false := by
  induction h with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ _ | «mut» _ => simp
  | sharedNested _ _ _ _ _ ih | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | symProj _ _ _ _ => simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]
  | pair _ _ ih₀ ih₁ => intro p hp; exact (List.mem_append.mp hp).elim (ih₀ p) (ih₁ p)

private theorem ProjInputs.no_pending_panic {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs Ω ρ vs τs vals projs) : ∀ p ∈ projs, p.isPending = Bool.false := by
  induction h with
  | nil => simp
  | cons hhd _ ih => intro p hp; exact (List.mem_append.mp hp).elim (hhd.no_pending_panic p) (ih p)

private theorem ProjInputNested.no_pending_panic {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω ρ allowAny v τ dirVals nestVals projs pipe) :
    ∀ p ∈ projs, p.isPending = Bool.false := by
  induction h with
  | base hb => exact hb.no_pending_panic
  | symProjInner _ _ _ _ => simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]
  | pair _ _ ih₀ ih₁ => intro p hp; exact (List.mem_append.mp hp).elim (ih₀ p) (ih₁ p)
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | mutNested _ _ _ _ ih =>
    intro p hp; split at hp
    · nomatch hp
    · exact ih p hp

private theorem ProjInputsNested.main_no_pending_panic {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsNested Ω ρ vs τs dirVals nestVals projs pipe) :
    ∀ p ∈ projs, p.isPending = Bool.false := by
  induction h with
  | nil => simp
  | cons hh _ ih => intro p hp; exact (List.mem_append.mp hp).elim (hh.no_pending_panic p) (ih p)

private theorem ProjInputNested.pipe_pendingProjLoans_only_panic {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω ρ allowAny v τ dirVals nestVals projs pipe) :
    ∀ p ∈ pipe, p.isPendingProjLoans = Bool.true := by
  induction h with
  | base _ | symProjInner _ _ _ _ => simp
  | pair _ _ ih₀ ih₁ => intro p hp; exact (List.mem_append.mp hp).elim (ih₀ p) (ih₁ p)
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | mutNested _ _ _ _ ih =>
    intro p hp; split at hp
    · exact (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (ih p)
    · nomatch hp

private theorem ProjInputsNested.pipe_pendingProjLoans_only_panic {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsNested Ω ρ vs τs dirVals nestVals projs pipe) :
    ∀ p ∈ pipe, p.isPendingProjLoans = Bool.true := by
  induction h with
  | nil => simp
  | cons hh _ ih => intro p hp; exact (List.mem_append.mp hp).elim (hh.pipe_pendingProjLoans_only_panic p) (ih p)

private theorem ProjInput.vals_borrowMut_of_ignore_false_panic {Ω : State} {ρ' : RegionVar}
    {ℓ : Loan} {v_in : Val} {τ_in : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω ρ' (.borrowMut ℓ v_in) (.refMut ρ' τ_in) vals projs) :
    Val.borrowMut ℓ (.ignored τ_in) ∈ vals := by
  cases h with | ignore hno => simp [Ty.containsRegion] at hno | «mut» => exact List.mem_cons_self

private theorem ProjInputNested.pipe_empty_of_hasNoBorrows_panic {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω ρ allowAny v τ dirVals nestVals projs pipe)
    (hnb : v.hasNoBorrows = Bool.true) : ∀ p ∈ pipe, False := by
  induction h with
  | base _ | symProjInner _ _ _ _ => intro _ hp; cases hp
  | pair _ _ ihl ihr =>
    simp only [Val.hasNoBorrows, Bool.and_eq_true] at hnb
    intro p hp; exact (List.mem_append.mp hp).elim (ihl hnb.1 p) (ihr hnb.2 p)
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih hnb
  | mutNested => simp [Val.hasNoBorrows] at hnb

private theorem ProjInputNested.pendingProjLoans_witness_panic {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω ρ allowAny v τ dirVals nestVals projs pipe) {ℓ : Loan} {τ_in : Ty}
    {R : List RegionVar} (hp : AbsProj.pendingProjLoans ℓ τ_in R ∈ pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true ∧
    ∃ ρ' ∈ τ.allRegions, τ.containsRegion ρ' = Bool.true ∧ ρ' ∈ τ.collectNestedOuterRegions ρ ∧
      ∀ {allowAny' dirVals' nestVals' projs' pipe'},
        ProjInputNested Ω ρ' allowAny' v τ dirVals' nestVals' projs' pipe' →
        Val.borrowMut ℓ (.ignored τ_in) ∈ dirVals' ++ nestVals' := by
  induction h with
  | base _ | symProjInner _ _ _ _ => cases hp
  | pair _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨hb, hf, ρ', hρ', hcr, hcol, hmem⟩ := ih₀ hp₀
      refine ⟨hb, hf, ρ', List.mem_append_left _ hρ', by simp [Ty.containsRegion, hcr],
        by simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol], fun hp' => ?_⟩
      cases hp' with
      | base hb' =>
        cases hb' with
        | ignore hno => simp [Ty.containsRegion, hcr] at hno
        | pair h₀' _ =>
          simpa only [List.append_nil] using List.mem_append_left _ (by
            simpa only [List.append_nil] using hmem (allowAny' := Bool.false) (.base h₀'))
      | pair h₀' _ =>
        exact (List.mem_append.mp (hmem h₀')).elim
          (fun hd => List.mem_append_left _ (List.mem_append_left _ hd))
          (fun hn => List.mem_append_right _ (List.mem_append_left _ hn))
    · obtain ⟨hb, hf, ρ', hρ', hcr, hcol, hmem⟩ := ih₁ hp₁
      refine ⟨hb, hf, ρ', List.mem_append_right _ hρ', by simp [Ty.containsRegion, hcr],
        by simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol], fun hp' => ?_⟩
      cases hp' with
      | base hb' =>
        cases hb' with
        | ignore hno => simp [Ty.containsRegion, hcr] at hno
        | pair _ h₁' =>
          simpa only [List.append_nil] using List.mem_append_right _ (by
            simpa only [List.append_nil] using hmem (allowAny' := Bool.false) (.base h₁'))
      | pair _ h₁' =>
        exact (List.mem_append.mp (hmem h₁')).elim
          (fun hd => List.mem_append_left _ (List.mem_append_right _ hd))
          (fun hn => List.mem_append_right _ (List.mem_append_right _ hn))
  | sumLeft _ _ _ ih =>
    obtain ⟨hb, hf, ρ', hρ', hcr, hcol, hmem⟩ := ih hp
    refine ⟨hb, hf, ρ', List.mem_append_left _ hρ', by simp [Ty.containsRegion, hcr],
      by simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol], fun hp' => ?_⟩
    cases hp' with
    | base hb' => cases hb' with
      | ignore hno => simp [Ty.containsRegion, hcr] at hno
      | sumLeft hinner' => exact hmem (allowAny' := Bool.false) (.base hinner')
    | sumLeft hinner' => exact hmem hinner'
  | sumRight _ _ _ ih =>
    obtain ⟨hb, hf, ρ', hρ', hcr, hcol, hmem⟩ := ih hp
    refine ⟨hb, hf, ρ', List.mem_append_right _ hρ', by simp [Ty.containsRegion, hcr],
      by simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append, hcol], fun hp' => ?_⟩
    cases hp' with
    | base hb' => cases hb' with
      | ignore hno => simp [Ty.containsRegion, hcr] at hno
      | sumRight hinner' => exact hmem (allowAny' := Bool.false) (.base hinner')
    | sumRight hinner' => exact hmem hinner'
  | @mutNested _ ℓ₀ v_in ρ'₀ τ₀ _ _ _ _ hbor hflat hnoSelf hinner ih =>
    split at hp
    · rename_i hcond; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      rcases List.mem_cons.mp hp with heq | htl
      · cases heq
        refine ⟨hbor, hflat, ρ'₀, by simp [Ty.allRegions], by simp [Ty.containsRegion],
          by simp [Ty.collectNestedOuterRegions, Ne.symm hcond.1, hbor, hflat, hcond.2], fun hp' => ?_⟩
        cases hp' with
        | base hb' => exact List.mem_append_left _ hb'.vals_borrowMut_of_ignore_false_panic
        | mutNested => simp
      · obtain ⟨hb, hf, r', hr', hcr, hcol, hmem⟩ := ih htl
        have hr_ne : r' ≠ ρ'₀ := fun he => by subst he; rw [hcr] at hnoSelf; cases hnoSelf
        refine ⟨hb, hf, r', List.mem_cons_of_mem _ hr', by simp [Ty.containsRegion, hcr], ?_, fun hp' => ?_⟩
        · simp only [Ty.collectNestedOuterRegions]; split
          · exact List.mem_eraseDups.mpr (List.mem_cons_of_mem _ hcol)
          · exact hcol
        · cases hp' with
          | base hb' => cases hb' with
            | ignore hno => simp [Ty.containsRegion, hcr] at hno
            | «mut» hnb => exact False.elim (hinner.pipe_empty_of_hasNoBorrows_panic hnb _ htl)
          | mutNested _ _ _ hinner' =>
            simp only [beq_false_of_ne hr_ne, Bool.false_eq_true, ↓reduceIte, List.nil_append]; exact hmem hinner'
    · cases hp

private theorem ProjInputsNested.pendingProjLoans_witness_panic {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsNested Ω ρ vs τs dirVals nestVals projs pipe) {ℓ : Loan} {τ_in : Ty}
    {R : List RegionVar} (hp : AbsProj.pendingProjLoans ℓ τ_in R ∈ pipe) :
    τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true ∧
    ∃ τ ∈ τs, ∃ ρ' ∈ τ.allRegions, ρ' ∈ τ.collectNestedOuterRegions ρ ∧
      ∀ {dirVals' nestVals' projs' pipe'},
        ProjInputsNested Ω ρ' vs τs dirVals' nestVals' projs' pipe' →
        Val.borrowMut ℓ (.ignored τ_in) ∈ dirVals' ++ nestVals' := by
  induction h with
  | nil => cases hp
  | @cons _ _ τ₀ _ _ _ _ _ _ _ _ _ hhd _ ih =>
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · obtain ⟨hb, hf, ρ', hρ', _, hcol, hmem⟩ := hhd.pendingProjLoans_witness_panic hp₀
      refine ⟨hb, hf, τ₀, .head _, ρ', hρ', hcol, fun h' => ?_⟩
      cases h' with
      | cons hhd' _ =>
        exact (List.mem_append.mp (hmem hhd')).elim
          (fun hd => List.mem_append_left _ (List.mem_append_left _ hd))
          (fun hn => List.mem_append_right _ (List.mem_append_left _ hn))
    · obtain ⟨hb, hf, τ', hτ', ρ', hρ', hcol, hmem⟩ := ih hp₁
      refine ⟨hb, hf, τ', .tail _ hτ', ρ', hρ', hcol, fun h' => ?_⟩
      cases h' with
      | cons _ htl' =>
        exact (List.mem_append.mp (hmem htl')).elim
          (fun hd => List.mem_append_left _ (List.mem_append_right _ hd))
          (fun hn => List.mem_append_right _ (List.mem_append_right _ hn))

private theorem lookupRegionAbsId?_of_mem_panic :
    ∀ {xs : List AbsId} {ys : List RegionVar},
      xs.length = ys.length → ys.Nodup → ∀ {ρ : RegionVar}, ρ ∈ ys →
        ∃ id ∈ xs, lookupRegionAbsId? (xs.zip ys) ρ = some id
  | [], [], _, _, _, hρ => nomatch hρ
  | x :: xs, y :: ys, hlen, hnd, ρ, hρ => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hρ with rfl | htl
    · exact ⟨x, .head _, by simp [lookupRegionAbsId?]⟩
    · have hne : (y == ρ) = Bool.false := beq_false_of_ne (fun h => hnd.1 (h ▸ htl))
      obtain ⟨id, hid, hlk⟩ := lookupRegionAbsId?_of_mem_panic (Nat.succ.inj hlen) hnd.2 htl
      refine ⟨id, .tail _ hid, ?_⟩
      dsimp only [lookupRegionAbsId?] at hlk ⊢
      rw [List.zip_cons_cons, List.findSome?_cons]; simpa [hne] using hlk

theorem InstSigPanic.preserves_pendingProjWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs}
    (hinst : InstSigPanic Ω regions paramTys argVals retTy As) (hwf : Ω.PendingProjWF)
    (hparams_regs : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ regions) :
    (Ω.pushAbsList As).PendingProjWF := by
  have hkeep_lm : ∀ {ℓ}, Ω.containsLoanMut ℓ → (Ω.pushAbsList As).containsLoanMut ℓ := by
    rintro ℓ (⟨id, z, hid, hz⟩ | ⟨B, hB, hz⟩)
    · exact .inl ⟨id, z, hid, hz⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hz⟩
  have hpush_wf : ∀ (A_mem : ∀ A ∈ As, ∀ ℓ τ R,
        (AbsProj.pendingProjLoans ℓ τ R ∈ A.projs →
          (τ.hasBorrows = Bool.true ∧ τ.flatMut = Bool.true) ∧
          ∃ B ∈ As, Val.borrowMut ℓ (.ignored τ) ∈ B.vals ∧ B.absId ∈ A.waitsOn) ∧
        (AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs → False)),
      (Ω.pushAbsList As).PendingProjWF := fun hmem => {
    loan_ty := fun A hA ℓ τ R hp => (List.mem_append.mp hA).elim (fun hΩ => hwf.loan_ty A hΩ ℓ τ R hp)
      fun hAs => let hty := (hmem A hAs ℓ τ R).1 hp |>.1; ⟨hty.1, Ty.flatMut_imp_nestedMutShapeOk hty.2⟩
    loan_borrow := fun A hA ℓ τ R hp => (List.mem_append.mp hA).elim
      (fun hΩ => let ⟨B, hB, hv, hw⟩ := hwf.loan_borrow A hΩ ℓ τ R hp; ⟨B, List.mem_append_left _ hB, hv, hw⟩)
      (fun hAs => let ⟨B, hB, hv, hw⟩ := (hmem A hAs ℓ τ R).1 hp |>.2; ⟨B, List.mem_append_right _ hB, hv, hw⟩)
    borrow_ty := fun A hA ℓ τ R hp => (List.mem_append.mp hA).elim
      (fun hΩ => hwf.borrow_ty A hΩ ℓ τ R hp) (fun hAs => False.elim ((hmem A hAs ℓ τ R).2 hp))
    borrow_loan := fun A hA ℓ τ R hp => (List.mem_append.mp hA).elim
      (fun hΩ => hkeep_lm (hwf.borrow_loan A hΩ ℓ τ R hp)) (fun hAs => False.elim ((hmem A hAs ℓ τ R).2 hp))
  }
  have hno_pend : ∀ {ps : List AbsProj} {Q : Prop} {ℓ τ R}, (∀ p ∈ ps, p.isPending = Bool.false) →
      (AbsProj.pendingProjLoans ℓ τ R ∈ ps → Q) ∧ (AbsProj.pendingProjBorrows ℓ τ R ∈ ps → False) :=
    fun hnp => ⟨fun hp => by have := hnp _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this,
      fun hp => by have := hnp _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this⟩
  cases hinst with
  | mk _ _ _ _ hin _ _ _ _ _ _ _ _ =>
    refine hpush_wf fun A hA ℓ τ R => ?_
    obtain ⟨⟨_, ρ⟩, hp_mem, rfl⟩ := List.mem_map.mp hA
    exact hno_pend (hin ρ (List.of_mem_zip hp_mem).2).no_pending_panic
  | @mkNested A_in _ _ P_in absIds pipeIds _ _ hndReg hlen _ _ _ _
      hin hA_in_vals _ _ _ _ pipeChildTys noPureShr _ hparamShape _ =>
    let As' := buildNestedAbsList regions (nestedInnerRegionsOf regions paramTys retTy) absIds pipeIds
      (outerRegionsOfInnerTys paramTys retTy) (fun _ => []) P_in
      (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2) pipeChildTys (fun _ _ => []) noPureShr
    have hmain_mem : ∀ ρ' ∈ regions, ∃ M ∈ As',
        M.absId = (lookupRegionAbsId? (absIds.zip regions) ρ').getD 0 ∧ (A_in ρ').1 = M.vals := by
      intro ρ' hρ'
      by_cases hni : (nestedInnerRegionsOf regions paramTys retTy).contains ρ'
      · exact ⟨_, List.mem_flatMap.mpr ⟨ρ', hρ', by
          dsimp only; simp only [hni, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩, rfl, rfl⟩
      · exact ⟨_, List.mem_flatMap.mpr ⟨ρ', hρ', by
          dsimp only; simp only [hni, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self⟩, rfl, rfl⟩
    have hcol_outer : ∀ (τ₀ : Ty) (_ : τ₀ ∈ paramTys) {ρ₀ ρ' : RegionVar},
        ρ' ∈ τ₀.collectNestedOuterRegions ρ₀ → ρ' ∈ outerRegionsOfInnerTys paramTys retTy ρ₀ := fun τ₀ hτ₀ _ _ hmem => by
      simp only [outerRegionsOfInnerTys, outerRegionsOfInner, List.mem_eraseDups, List.mem_append]
      exact .inl (List.mem_flatMap.mpr ⟨("", τ₀), List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩, hmem⟩)
    refine hpush_wf fun A hA ℓ τ R => ?_
    dsimp only [buildNestedAbsList] at hA; obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
    split at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨fun hp_in => ?_, fun hp_in => ?_⟩
        · obtain ⟨hb, hf, τ₀, hτ₀, ρ', hρ', hcol, hwit⟩ := (hin ρ hρ).pendingProjLoans_witness_panic hp_in
          have hne_st : ρ' ≠ staticRegion := fun he =>
            Ty.staticRegion_not_mem_collectNestedOuterRegions ρ (List.all_eq_true.mp hparamShape τ₀ hτ₀) (he ▸ hcol)
          have hρ'_reg := hparams_regs τ₀ hτ₀ ρ' ((Ty.mem_nonStaticRegions_iff ρ' τ₀).mpr ⟨hρ', hne_st⟩)
          obtain ⟨B, hB, hBid, hBvals⟩ := hmain_mem ρ' hρ'_reg
          obtain ⟨_, _, heq_m⟩ := lookupRegionAbsId?_of_mem_panic hlen hndReg hρ'_reg
          refine ⟨⟨hb, hf⟩, B, hB, hBvals ▸ (hA_in_vals ρ' hρ'_reg ▸ hwit (hin ρ' hρ'_reg)), ?_⟩
          dsimp only; rw [List.mem_filterMap]; exact ⟨ρ', hcol_outer τ₀ hτ₀ hcol, by rw [hBid, heq_m]; rfl⟩
        · have := (hin ρ hρ).pipe_pendingProjLoans_only_panic _ hp_in; simp [AbsProj.isPendingProjLoans] at this
      · exact hno_pend (hin ρ hρ).main_no_pending_panic
    · simp only [List.mem_singleton] at hmem; subst hmem; exact hno_pend (hin ρ hρ).main_no_pending_panic

/-! ## 3. `State.PendingProjSlotWF` for `InstSigPanic` -/

private def AbsProj.pipeLoanDisjPanic (p q : AbsProj) : Prop :=
  ∀ ℓ : Loan, p.containsLoan ℓ = Bool.true → q.containsLoan ℓ = Bool.false

private theorem pendingProjLoansSlotData?_nodup_of_pairwisePanic :
    ∀ {ps : List AbsProj}, ps.Pairwise AbsProj.pipeLoanDisjPanic →
      (ps.filterMap AbsProj.pendingProjLoansSlotData?).Nodup
  | [], _ => List.nodup_nil
  | p :: ps, hpw => by
    rw [List.pairwise_cons] at hpw; simp only [List.filterMap_cons]
    cases hfp : AbsProj.pendingProjLoansSlotData? p with
    | none => exact pendingProjLoansSlotData?_nodup_of_pairwisePanic hpw.2
    | some a =>
      refine List.nodup_cons.mpr ⟨fun ha => ?_, pendingProjLoansSlotData?_nodup_of_pairwisePanic hpw.2⟩
      obtain ⟨q, hq, hfq⟩ := List.mem_filterMap.mp ha
      cases p <;> simp only [AbsProj.pendingProjLoansSlotData?] at hfp <;> try cases hfp
      cases q <;> simp only [AbsProj.pendingProjLoansSlotData?] at hfq <;> try cases hfq
      rename_i ℓ₁ τ₁ R₁ ℓ₂ τ₂ R₂
      cases h₁ : giveBackDataTy? R₁ τ₁ <;> simp [h₁] at hfp
      cases h₂ : giveBackDataTy? R₂ τ₂ <;> simp [h₂] at hfq
      cases hfp; cases hfq
      have hfalse := hpw.1 _ hq ℓ₁ (by simp [AbsProj.containsLoan])
      simp [AbsProj.containsLoan] at hfalse

private theorem pendingProjLoans_regions_sublist_of_pairwisePanic {ρ : RegionVar} :
    ∀ {ps : List AbsProj}, ps.Pairwise AbsProj.pipeLoanDisjPanic →
      (∀ p ∈ ps, ∀ ℓ τ R, p = AbsProj.pendingProjLoans ℓ τ R → R = [ρ]) →
      ∀ ℓ : Loan,
        ((ps.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Sublist [ρ]
  | [], _, _, _ => by simp
  | p :: ps, hpw, hreg, ℓ => by
    rw [List.pairwise_cons] at hpw; simp only [List.filter_cons]
    cases hcond : (p.isPendingProjLoans && p.containsLoan ℓ)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact pendingProjLoans_regions_sublist_of_pairwisePanic hpw.2
        (fun q hq => hreg q (List.mem_cons_of_mem _ hq)) ℓ
    · simp only [↓reduceIte, Bool.and_eq_true] at hcond ⊢
      have hnil : ps.filter (fun q => q.isPendingProjLoans && q.containsLoan ℓ) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq; simp [hpw.1 q hq ℓ hcond.2]
      rw [List.flatMap_cons, hnil, List.flatMap_nil, List.append_nil]
      cases hp : p with
      | pendingProjLoans ℓ₀ τ₀ R₀ =>
        have hR := hreg p List.mem_cons_self ℓ₀ τ₀ R₀ hp; subst hR; simp [AbsProj.regions]
      | _ => simp [hp, AbsProj.isPendingProjLoans] at hcond

private theorem ProjInputNested.pipe_slot_spec_panic {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputNested Ω ρ allowAny v τ dirVals nestVals projs pipe)
    (huniq : ∀ ℓ, v.countBorrowMut ℓ ≤ 1) (hnoRef : τ.noRefInRef = Bool.true) :
    (∀ p ∈ pipe, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [ρ] ∧
      τ_in.noRefInRef = Bool.true ∧ v.containsBorrowMut ℓ = Bool.true) ∧
    pipe.Pairwise AbsProj.pipeLoanDisjPanic := by
  induction h with
  | base _ | symProjInner _ _ _ _ => simp
  | @pair _ v₀ v₁ _ _ _ _ _ _ _ _ _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef
    have h0 := ih₀ (fun ℓ => by have := huniq ℓ; simp only [Val.countBorrowMut] at this; omega) hnoRef.1
    have h1 := ih₁ (fun ℓ => by have := huniq ℓ; simp only [Val.countBorrowMut] at this; omega) hnoRef.2
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨h0.2, h1.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · obtain ⟨ℓ, τ_in, rfl, hnr, hbm⟩ := h0.1 p hp₀
        exact ⟨ℓ, τ_in, rfl, hnr, by simp [Val.containsBorrowMut, hbm]⟩
      · obtain ⟨ℓ, τ_in, rfl, hnr, hbm⟩ := h1.1 p hp₁
        exact ⟨ℓ, τ_in, rfl, hnr, by simp [Val.containsBorrowMut, hbm]⟩
    · obtain ⟨ℓp, _, rfl, _, hbm0⟩ := h0.1 p hp
      obtain ⟨ℓq, _, rfl, _, hbm1⟩ := h1.1 q hq
      simp only [AbsProj.containsLoan, beq_iff_eq] at hpl ⊢
      exact beq_false_of_ne fun heq => by
        rw [heq.symm.trans hpl] at hbm1
        have := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbm0
        have := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbm1
        have htot := huniq ℓp; simp only [Val.countBorrowMut] at htot; omega
  | sumLeft _ _ _ ih => simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef; simpa [Val.countBorrowMut, Val.containsBorrowMut] using ih huniq hnoRef.1
  | sumRight _ _ _ ih => simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef; simpa [Val.countBorrowMut, Val.containsBorrowMut] using ih huniq hnoRef.2
  | @mutNested _ ℓ v_in _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [Ty.noRefInRef] at hnoRef
    have hin := ih (fun ℓ' => by have := huniq ℓ'; simp only [Val.countBorrowMut] at this; omega) hnoRef
    split
    · refine ⟨fun p hp => ?_, List.pairwise_cons.mpr ⟨fun q hq ℓ' hpl => ?_, hin.2⟩⟩
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨ℓ, _, rfl, hnoRef, by simp [Val.containsBorrowMut]⟩
        · obtain ⟨ℓ', τ', rfl, hnr, hbm⟩ := hin.1 p htl; exact ⟨ℓ', τ', rfl, hnr, by simp [Val.containsBorrowMut, hbm]⟩
      · obtain ⟨ℓq, _, rfl, _, hbmq⟩ := hin.1 q hq
        simp only [AbsProj.containsLoan, beq_iff_eq] at hpl ⊢
        exact beq_false_of_ne fun heq => by
          rw [heq.symm.trans hpl] at hbmq; have htot := huniq ℓ
          simp only [Val.countBorrowMut, beq_self_eq_true, ↓reduceIte] at htot
          have := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbmq; omega
    · simp

private theorem listSumCnt_elem_le_panic (f : Val → Nat) (w : Val) (vs : List Val) (hw : w ∈ vs) :
    f w ≤ listSumCnt f vs := by
  induction vs with
  | nil => cases hw
  | cons _ _ ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hw with rfl | hxs
    · omega
    · have := ih hxs; simp only [listSumCnt] at this; omega

private theorem ProjInputsNested.pipe_slot_spec_panic {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {dirVals nestVals : List Val} {projs pipe : List AbsProj}
    (h : ProjInputsNested Ω ρ vs τs dirVals nestVals projs pipe)
    (huniq : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) vs ≤ 1) (hnoRef : ∀ τ ∈ τs, τ.noRefInRef = Bool.true) :
    (∀ p ∈ pipe, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [ρ] ∧
      τ_in.noRefInRef = Bool.true ∧ ∃ v ∈ vs, v.containsBorrowMut ℓ = Bool.true) ∧
    pipe.Pairwise AbsProj.pipeLoanDisjPanic := by
  induction h with
  | nil => simp
  | @cons v vs τ _ _ _ _ _ _ _ _ _ hhd _ ih =>
    have h0 := hhd.pipe_slot_spec_panic
      (fun ℓ => by have := huniq ℓ; simp only [listSumCnt, List.map_cons, List.sum_cons] at this; omega) (hnoRef τ List.mem_cons_self)
    have h1 := ih
      (fun ℓ => by have := huniq ℓ; simp only [listSumCnt, List.map_cons, List.sum_cons] at this ⊢; omega) (fun τ' hτ' => hnoRef τ' (List.mem_cons_of_mem _ hτ'))
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨h0.2, h1.2, fun p hp q hq ℓ hpl => ?_⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · obtain ⟨ℓ, τ_in, rfl, hnr, hbm⟩ := h0.1 p hp₀; exact ⟨ℓ, τ_in, rfl, hnr, v, List.mem_cons_self, hbm⟩
      · obtain ⟨ℓ, τ_in, rfl, hnr, w, hw, hbm⟩ := h1.1 p hp₁; exact ⟨ℓ, τ_in, rfl, hnr, w, List.mem_cons_of_mem _ hw, hbm⟩
    · obtain ⟨ℓp, _, rfl, _, hbm0⟩ := h0.1 p hp; obtain ⟨ℓq, _, rfl, _, w, hw, hbm1⟩ := h1.1 q hq
      simp only [AbsProj.containsLoan, beq_iff_eq] at hpl ⊢
      exact beq_false_of_ne fun heq => by
        rw [heq.symm.trans hpl] at hbm1
        have := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbm0
        have := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hbm1
        have hws := listSumCnt_elem_le_panic (Val.countBorrowMut ℓp) w vs hw; have htot := huniq ℓp
        simp only [listSumCnt, List.map_cons, List.sum_cons] at hws htot; omega

theorem InstSigPanic.preserves_pendingProjSlotWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs}
    (hinst : InstSigPanic Ω regions paramTys argVals retTy As)
    (hwf_pp : Ω.PendingProjWF) (hwf : Ω.PendingProjSlotWF)
    (hparams_noRef : ∀ τ ∈ paramTys, τ.noRefInRef = Bool.true)
    (harg_uniqBor : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) argVals ≤ 1)
    (harg_notInAbs : ∀ ℓ, (∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true) →
      ∀ B ∈ Ω.abs, B.containsBorrowMut ℓ = Bool.false) :
    (Ω.pushAbsList As).PendingProjSlotWF := by
  have aux_np_loans : ∀ ps : List AbsProj, (∀ p ∈ ps, p.isPending = Bool.false) →
      ps.filterMap AbsProj.pendingProjLoansSlotData? = [] := fun ps hnp => by
    rw [List.filterMap_eq_nil_iff]; intro p hp; have h := hnp p hp
    cases p <;> simp only [AbsProj.isPending] at h <;>
      first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjLoansSlotData?]
  have aux_np_borrows : ∀ ps : List AbsProj, (∀ p ∈ ps, p.isPending = Bool.false) →
      ps.filterMap AbsProj.pendingProjBorrowsSlotData? = [] := fun ps hnp => by
    rw [List.filterMap_eq_nil_iff]; intro p hp; have h := hnp p hp
    cases p <;> simp only [AbsProj.isPending] at h <;>
      first | exact False.elim (Bool.false_ne_true h.symm) | simp [AbsProj.pendingProjBorrowsSlotData?]
  have aux_np_filter : ∀ (ps : List AbsProj) (ℓ : Loan), (∀ p ∈ ps, p.isPending = Bool.false) →
      (ps.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ) = [] := fun ps ℓ hnp => by
    rw [List.filter_eq_nil_iff]; intro p hp; have h := hnp p hp
    cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
  cases hinst with
  | @mk A_in absIds _ _ _ _ hin _ _ _ _ noPureShr _ _ _ =>
    refine {
      inSlotNodup := fun A hA => (List.mem_append.mp hA).elim (hwf.inSlotNodup A) fun hAs => by
        obtain ⟨⟨_, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hAs
        rw [RegionAbs.pendingProjLoansData, aux_np_loans _ (hin ρ (List.of_mem_zip hmem).2).no_pending_panic]; exact List.nodup_nil
      outSlotNodup := fun A hA => (List.mem_append.mp hA).elim (hwf.outSlotNodup A) fun hAs => by
        obtain ⟨⟨_, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hAs
        rw [RegionAbs.pendingProjBorrowsData, aux_np_borrows _ (hin ρ (List.of_mem_zip hmem).2).no_pending_panic]; exact List.nodup_nil
      pendRegionsNodup := fun ℓ => by
        simp only [State.pushAbsList, List.flatMap_append]
        have hnil : (((absIds.zip regions).map fun (id, ρ) =>
            ({ absId := id, regions := [ρ], vals := (A_in ρ).1, projs := (A_in ρ).2, noPureShr := noPureShr } : RegionAbs)).flatMap
            fun A => (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro A hA; obtain ⟨⟨_, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hA
          rw [aux_np_filter _ _ (hin ρ (List.of_mem_zip hmem).2).no_pending_panic, List.flatMap_nil]
        rw [hnil, List.append_nil]; exact hwf.pendRegionsNodup ℓ
      loanNoRefInRef := fun A hA ℓ τ R hp => (List.mem_append.mp hA).elim (fun hΩ => hwf.loanNoRefInRef A hΩ ℓ τ R hp) fun hAs => by
        obtain ⟨⟨_, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hAs
        have h := (hin ρ (List.of_mem_zip hmem).2).no_pending_panic _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at h
    }
  | @mkNested A_in _ _ P_in absIds pipeIds _ _ hndReg _ _ _ _ _ hin _ _ _ _ _ pipeChildTys noPureShr _ _ _ =>
    let As' := buildNestedAbsList regions (nestedInnerRegionsOf regions paramTys retTy) absIds pipeIds
      (outerRegionsOfInnerTys paramTys retTy) (fun _ => []) P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
      pipeChildTys (fun _ _ => []) noPureShr
    have hAs_projs : ∀ A ∈ As', (∃ ρ ∈ regions, A.projs = P_in ρ) ∨ (∃ ρ ∈ regions, A.projs = (A_in ρ).2) := by
      intro A hA; dsimp only [As', buildNestedAbsList] at hA; obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
      split at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        exact hmem.elim (fun h => .inl ⟨ρ, hρ, h ▸ rfl⟩) (fun h => .inr ⟨ρ, hρ, h ▸ rfl⟩)
      · simp only [List.mem_singleton] at hmem; exact .inr ⟨ρ, hρ, hmem ▸ rfl⟩
    refine {
      inSlotNodup := fun A hA => (List.mem_append.mp hA).elim (hwf.inSlotNodup A) fun hAs => by
        rw [RegionAbs.pendingProjLoansData]; rcases hAs_projs A hAs with ⟨ρ, hρ, heq⟩ | ⟨ρ, hρ, heq⟩
        · rw [heq]; exact pendingProjLoansSlotData?_nodup_of_pairwisePanic ((hin ρ hρ).pipe_slot_spec_panic harg_uniqBor hparams_noRef).2
        · rw [heq, aux_np_loans _ (hin ρ hρ).main_no_pending_panic]; exact List.nodup_nil
      outSlotNodup := fun A hA => (List.mem_append.mp hA).elim (hwf.outSlotNodup A) fun hAs => by
        rw [RegionAbs.pendingProjBorrowsData]; rcases hAs_projs A hAs with ⟨ρ, hρ, heq⟩ | ⟨ρ, hρ, heq⟩
        · rw [heq]
          have hnil : (P_in ρ).filterMap AbsProj.pendingProjBorrowsSlotData? = [] := by
            rw [List.filterMap_eq_nil_iff]; intro p hp
            obtain ⟨_, _, rfl, _, _⟩ := ((hin ρ hρ).pipe_slot_spec_panic harg_uniqBor hparams_noRef).1 p hp; rfl
          rw [hnil]; exact List.nodup_nil
        · rw [heq, aux_np_borrows _ (hin ρ hρ).main_no_pending_panic]; exact List.nodup_nil
      pendRegionsNodup := fun ℓ => by
        simp only [State.pushAbsList, List.flatMap_append]
        by_cases harg : ∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true
        · have hnoΩ : (Ω.abs.flatMap fun A =>
              (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
            rw [List.flatMap_eq_nil_iff]; intro A hA; rw [List.flatMap_eq_nil_iff]; intro p hp
            simp only [List.mem_filter, Bool.and_eq_true] at hp
            cases hp0 : p with
            | pendingProjLoans ℓ₀ τ₀ R₀ =>
              simp only [hp0, AbsProj.containsLoan, beq_iff_eq] at hp; subst hp0; cases hp.2.2
              obtain ⟨B, hB, hbm, _⟩ := hwf_pp.loan_borrow A hA ℓ τ₀ R₀ hp.1
              have hnot := harg_notInAbs ℓ harg B hB
              have htrue : B.containsBorrowMut ℓ = Bool.true := List.any_eq_true.mpr ⟨_, hbm, by simp [Val.containsBorrowMut]⟩
              rw [htrue] at hnot; cases hnot
            | _ => simp [hp0, AbsProj.isPendingProjLoans] at hp
          rw [hnoΩ, List.nil_append]
          have hsub : (As'.flatMap fun A =>
              (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Sublist
              (regions.flatMap fun ρ => [ρ]) := by
            dsimp only [As', buildNestedAbsList]; rw [List.flatMap_assoc]
            have hsub_fm : ∀ {α β : Type} (f g : α → List β) (l : List α),
                (∀ x ∈ l, (f x).Sublist (g x)) → (l.flatMap f).Sublist (l.flatMap g) := fun f g l hf => by
              induction l with
              | nil => exact .slnil
              | cons x xs ih => exact (hf x List.mem_cons_self).append (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))
            refine hsub_fm _ _ regions fun ρ hρ => ?_
            have hnil_main := aux_np_filter ((A_in ρ).2) ℓ (hin ρ hρ).main_no_pending_panic
            split
            · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hnil_main]
              have hsp := (hin ρ hρ).pipe_slot_spec_panic harg_uniqBor hparams_noRef
              exact pendingProjLoans_regions_sublist_of_pairwisePanic hsp.2
                (fun p hp _ _ _ hpe => by obtain ⟨_, _, rfl, _, _⟩ := hsp.1 p hp; cases hpe; rfl) ℓ
            · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hnil_main]; exact List.nil_sublist _
          exact ((by simpa [List.flatMap_singleton'] using hsub :
            (As'.flatMap fun A => (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Sublist
            regions)).nodup hndReg
        · have hnoAs : (As'.flatMap fun A =>
              (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
            rw [List.flatMap_eq_nil_iff]; intro A hA; rcases hAs_projs A hA with ⟨ρ, hρ, heq⟩ | ⟨ρ, hρ, heq⟩
            · rw [heq, List.flatMap_eq_nil_iff]; intro p hp; simp only [List.mem_filter, Bool.and_eq_true] at hp
              obtain ⟨_, _, rfl, _, w, hw, hbm⟩ := ((hin ρ hρ).pipe_slot_spec_panic harg_uniqBor hparams_noRef).1 p hp.1
              simp only [AbsProj.containsLoan, beq_iff_eq] at hp; exact False.elim (harg ⟨w, hw, hp.2.2 ▸ hbm⟩)
            · rw [heq, aux_np_filter _ _ (hin ρ hρ).main_no_pending_panic, List.flatMap_nil]
          rw [hnoAs, List.append_nil]; exact hwf.pendRegionsNodup ℓ
      loanNoRefInRef := fun A hA ℓ τ R hp => (List.mem_append.mp hA).elim (fun hΩ => hwf.loanNoRefInRef A hΩ ℓ τ R hp) fun hAs => by
        rcases hAs_projs A hAs with ⟨ρ, hρ, heq⟩ | ⟨ρ, hρ, heq⟩
        · rw [heq] at hp; obtain ⟨_, _, hpeq, hnr, _⟩ := ((hin ρ hρ).pipe_slot_spec_panic harg_uniqBor hparams_noRef).1 _ hp
          cases hpeq; exact hnr
        · rw [heq] at hp; have h := (hin ρ hρ).main_no_pending_panic _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at h
    }

end LeanDev.LLBCSharp
