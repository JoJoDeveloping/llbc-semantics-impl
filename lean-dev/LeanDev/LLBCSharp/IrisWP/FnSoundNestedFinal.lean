import LeanDev.LLBCSharp.IrisWP.FnSoundNestedExit

/-!
# Stage 1b `InitSym.mkNested` Entry, Exit Extraction, & Top-Level Nested Soundness (`FnSoundNestedFinal`)

Companion to `FnSoundNested` and `FnSoundNestedExit` completing:
1. Remaining `InitSym.mkNested` WF lemmas (`stateProjWF_of_mkNested`, `extSymCtxPin_of_mkNested`,
   `waitsOnWF_of_mkNested`).
2. `InitSym.mkNested` entry soundness (`initNestedAbsList_own`, `initSym_mkNested_entry_sound`).
3. Stage 1a `FinalSym.mk` and Stage 1b `FinalSym.mkNested` exit extraction to `funSpecPostNested`.
4. Top-level parameterized soundness (`fn_body_sound_sym_nested_gen`,
   `fn_body_sound_sym_flat_in_nested_gen`) and Stage 1a compatibility lemmas.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Remaining `InitSym.mkNested` Well-Formedness -/

section InitNestedWFFinal

private theorem sublist_filter_and_left {α : Type _} (p q : α → Bool) :
    ∀ xs : List α, (xs.filter fun x => p x && q x).Sublist (xs.filter p)
  | [] => .slnil
  | x :: xs => by
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    · exact sublist_filter_and_left p q xs
    · exact sublist_filter_and_left p q xs
    · exact .cons x (sublist_filter_and_left p q xs)
    · exact .cons_cons x (sublist_filter_and_left p q xs)

private theorem valContainsSymBWithTy_implies_any_ns {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsSymBWithTy v σ τ = Bool.true) : valContainsAnySymWithTy v σ τ = Bool.true := by
  induction v with
  | symB _ _ => exact h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [valContainsSymBWithTy] at h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsSymBWithTy, valContainsAnySymWithTy, Bool.or_eq_true] at h ⊢
    exact h.imp ih₀ ih₁
  | loanShr _ u ih => exact ih h

private theorem valContainsSym_of_mem_valAllSymBs_ns {v : Val} {σ : SymId}
    (h : σ ∈ valAllSymBs v) : v.containsSym σ = Bool.true := by
  induction v with
  | symB σ' _ =>
    simp only [valAllSymBs, List.mem_singleton] at h; subst h; simp [Val.containsSym]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [valAllSymBs] at h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsSym] using ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [valAllSymBs, List.mem_append, Val.containsSym, Bool.or_eq_true] at h ⊢
    exact h.imp ih₀ ih₁

private theorem valContainsSymBWithTy_unique_of_count_le_one_ns {v : Val} {σ : SymId} {τ₁ τ₂ : Ty}
    (hc : v.countSym σ ≤ 1)
    (h₁ : valContainsSymBWithTy v σ τ₁ = Bool.true)
    (h₂ : valContainsSymBWithTy v σ τ₂ = Bool.true) : τ₁ = τ₂ := by
  induction v with
  | symB σ' τ' =>
    simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
    exact h₁.2.symm.trans h₂.2
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [valContainsSymBWithTy] at h₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih hc h₁ h₂
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [valContainsSymBWithTy, Bool.or_eq_true] at h₁ h₂
    simp only [Val.countSym] at hc
    rcases h₁ with h1a | h1b <;> rcases h₂ with h2a | h2b
    · exact ih₀ (by omega) h1a h2a
    · have hc0 : 1 ≤ v₀.countSym σ := Val.containsSym_iff_countSym_pos.mp
        (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_ns h1a))
      have hc1 : 1 ≤ v₁.countSym σ := Val.containsSym_iff_countSym_pos.mp
        (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_ns h2b))
      omega
    · have hc0 : 1 ≤ v₀.countSym σ := Val.containsSym_iff_countSym_pos.mp
        (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_ns h2a))
      have hc1 : 1 ≤ v₁.countSym σ := Val.containsSym_iff_countSym_pos.mp
        (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_ns h1b))
      omega
    · exact ih₁ (by omega) h1b h2b

private theorem unfoldedValMatch_final_props {syms : List InitSymLeaf} {shrs : List InitShrLeaf}
    {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal}
    (h : UnfoldedValMatch syms shrs τ v u_pl hv) :
    v.activeLoansMutI = [] ∧
    v.activeBorrowsMutI = [] ∧
    activeBorrowMutTys v = [] ∧
    (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
    (∀ ℓ, v.findSharedLoan? ℓ = none) ∧
    (∀ ℓ p, ¬ valShrNodes v ℓ p) ∧
    (∀ ℓ_s p ℓ, ¬ valShrTriples v ℓ_s p ℓ) ∧
    absValNoNestedRef v = Bool.true ∧
    (∀ σ τ', valContainsSymWithTy v σ τ' = Bool.true →
      ∃ s ∈ syms, s.σ = σ ∧ s.τ = τ' ∧ DataValHasTy s.hv (eraseTyData s.τ)) := by
  induction h with
  | sym _ _ hm hp _ =>
    refine ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ h => by simp [valShrNodes] at h,
      fun _ _ _ h => by simp [valShrTriples] at h,
      rfl, fun σ τ' hc => ?_⟩
    simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2, h3⟩ := heq
    exact ⟨s, hs, h1, h2, h2 ▸ h3 ▸ hp.valHasType⟩
  | pair _ _ ih₀ ih₁ =>
    exact ⟨by simp [Val.activeLoansMutI, ih₀.1, ih₁.1],
      by simp [Val.activeBorrowsMutI, ih₀.2.1, ih₁.2.1],
      by simp [activeBorrowMutTys, ih₀.2.2.1, ih₁.2.2.1],
      fun ℓ => by simp [Val.containsLoanMut, ih₀.2.2.2.1 ℓ, ih₁.2.2.2.1 ℓ],
      fun ℓ => by simp [Val.findSharedLoan?, ih₀.2.2.2.2.1 ℓ, ih₁.2.2.2.2.1 ℓ],
      fun ℓ p hc => by
        simp only [valShrNodes] at hc
        rcases hc with ⟨_, _, h0⟩ | ⟨_, _, h1⟩
        · exact ih₀.2.2.2.2.2.1 _ _ h0
        · exact ih₁.2.2.2.2.2.1 _ _ h1,
      fun ℓ_s p ℓ hc => by
        simp only [valShrTriples] at hc
        rcases hc with h0 | h1
        · exact ih₀.2.2.2.2.2.2.1 _ _ _ h0
        · exact ih₁.2.2.2.2.2.2.1 _ _ _ h1,
      by simp [absValNoNestedRef, ih₀.2.2.2.2.2.2.2.1, ih₁.2.2.2.2.2.2.2.1],
      fun σ τ' hc => by
        simp only [valContainsSymWithTy, Bool.or_eq_true] at hc
        exact hc.elim (ih₀.2.2.2.2.2.2.2.2 σ τ') (ih₁.2.2.2.2.2.2.2.2 σ τ')⟩
  | borrowShr _ =>
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ h => by simp [valShrNodes] at h,
      fun _ _ _ h => by simp [valShrTriples] at h,
      rfl, fun _ _ h => by simp [valContainsSymWithTy] at h⟩

theorem InitSym.stateProjWF_of_mkNested {fd : FunDecl} {absIds pipeIds : List AbsId}
    {staticId : AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs}
    (hne : fd.nestedInnerRegions ≠ []) (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false)
    (hlenAbs : absIds.length = fd.regions.length) (hlenPipe : pipeIds.length = fd.nestedInnerRegions.length)
    (hnodupAbs : (absIds ++ pipeIds).Nodup)
    (hext : InitExternNestedList State.empty (fd.params.map Prod.snd) A_ext P_ext)
    (hparams : ProjOutputNestedList State.empty (fd.params.map Prod.snd) paramVals A_out_params P_out_params)
    (hdisjExtParams : ∀ ℓ, (AbsMap.containsLoan A_ext ℓ ∨ PipeProjMap.containsLoan P_ext ℓ) →
      (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧
        ¬ AbsMap.containsLoan A_out_params ℓ ∧ ¬ PipeProjMap.containsLoan P_out_params ℓ)
    (hdisjExtParamsSym : ∀ σ, (AbsMap.containsSym A_ext σ ∨ PipeProjMap.containsSym P_ext σ) →
      (paramVals.any (fun v => v.containsSym σ)) = Bool.false ∧
        ¬ AbsMap.containsSym A_out_params σ ∧ ¬ PipeProjMap.containsSym P_out_params σ)
    (hA_in : A_in = buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds
      fd.outerRegionsOfInner (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1)
    (hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)
    (hnodupRegions : fd.regions.Nodup)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (houtlives : fd.outlives = [])
    (hstaticDisj : staticId ∉ absIds ++ pipeIds)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hparamShape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundleNested fd.params A_ext P_ext paramVals A_out_params P_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs) :
    StateProjWF (fd.initSymState paramVals A_in) := by
  have h_init : InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in) :=
    .mkNested hne hself hlenAbs hlenPipe hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym
      hA_in hnodupVars hnodupRegions hws2 houtlives hstaticDisj hnoStaticReg hparamShape
  obtain ⟨hpwf, _, _⟩ := InitSym.partialWF_and_loanShr_of_mkNested hne hself hlenAbs hlenPipe hnodupAbs
    hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupRegions hws2 hstaticDisj hnoStaticReg
  have hsbf := projOutputNestedList_symB_facts hparams
  have hno_sym_ext : ∀ r w, w ∈ (A_ext r).1 → ∀ σ, w.containsSym σ = Bool.false := fun r w hw σ => by
    rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hsym_count_le1 : ∀ σ, (fd.initSymState paramVals A_in).AtMostOneSym σ := hpwf.uniqueSym
  have hloan_ty_eq : ∀ (A : RegionAbs) (σ : SymId) (τ τ' : Ty) (R : List RegionVar),
      A ∈ (fd.initSymState paramVals A_in).abs →
      StateSymBType (fd.initSymState paramVals A_in) σ τ →
      AbsProj.projLoans σ τ' R ∈ A.projs → τ' = τ := by
    intro A σ τ τ' R hA hsb hpl
    have hr_o : ∃ r, AbsProj.projLoans σ τ' R ∈ (A_out_params r).2 := by
      rw [FunDecl.initSymState_abs, hA_in] at hA
      rcases List.mem_append.mp hA with hAm | hAs
      · rcases buildNestedAbsList_mem_cases hAm with ⟨r, _, _, _, _, hp⟩ | ⟨r, _, _, _, hp⟩
        · rw [hp] at hpl; rcases List.mem_append.mp hpl with h1 | h2
          · rw [hb.pipe_ext_eq r] at h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
          · rw [hb.pipe_out_eq r] at h2; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2; cases heq
        · rw [hp] at hpl; rcases List.mem_append.mp hpl with h1 | h2
          · rw [hb.ext_projs_eq r] at h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
          · exact ⟨r, h2⟩
      · rw [(mem_mkStaticOutAbs_absId hAs).2.2.2] at hpl; cases hpl
    obtain ⟨r, hpl_o⟩ := hr_o
    obtain ⟨v_p, hv_p, hcb_p⟩ := hsbf.2.2 r σ τ' R hpl_o
    have hlen_p2 : fd.params.length = paramVals.length := (InitSym.params_length h_init).symm
    have hlen_p : (fd.params.map Prod.fst).length = paramVals.length := by rw [List.length_map, hlen_p2]
    obtain ⟨idx, hidx, hv_idx⟩ := List.getElem_of_mem hv_p
    have hidx' : idx < (fd.params.map Prod.fst).length := hlen_p ▸ hidx
    have hzm : ((fd.params.map Prod.fst)[idx], paramVals[idx]) ∈ (fd.params.map Prod.fst).zip paramVals := by
      have := List.getElem_mem (l := (fd.params.map Prod.fst).zip paramVals) (n := idx)
        (by simp [List.length_zip, hlen_p2]; exact hidx)
      simpa [List.getElem_zip] using this
    have hlook_p : (fd.initSymState paramVals A_in) (.var (fd.params.map Prod.fst)[idx]) = some v_p := by
      rw [← hv_idx]; exact InitSym.bindVars_lookup? h_init hzm
    have hcs_p : 1 ≤ v_p.countSym σ := Val.containsSym_iff_countSym_pos.mp
      (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_ns hcb_p))
    have hamo := atMostOneSym_iff.mp (hsym_count_le1 σ)
    rcases hsb with ⟨id', v', hg', hcb'⟩ | ⟨B', hB', w', hw', hcb'⟩
    · have hcs' : 1 ≤ v'.countSym σ := Val.containsSym_iff_countSym_pos.mp
        (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_ns hcb'))
      have hid_eq : id' = .var (fd.params.map Prod.fst)[idx] :=
        Classical.byContradiction fun hne' => by have := hamo.2.1 _ _ _ _ hne' hg' hlook_p hcs'; omega
      subst hid_eq; rw [hlook_p] at hg'; cases hg'
      exact valContainsSymBWithTy_unique_of_count_le_one_ns (hamo.1 _ _ hlook_p) hcb_p hcb'
    · exfalso; apply hamo.2.2.2
      have hpos := Val.containsSym_iff_countSym_pos.mp
        (valContainsSym_of_valContainsAnySymWithTy (valContainsSymBWithTy_implies_any_ns hcb'))
      exact ⟨⟨_, _, hlook_p, hcs_p⟩,
        Nat.le_trans hpos (Nat.le_trans (listSumCnt_mem_le_ns hw') (absSumCnt_mem_le_ns hB'))⟩
  refine ⟨?_, ?_, ?_,
    fun A hA σ τ hsb τ' R hpl => (hloan_ty_eq A σ τ τ' R hA hsb hpl) ▸ EqUpToRegions.refl _,
    fun A hA σ τ hsb τ' R hpl => (hloan_ty_eq A σ τ τ' R hA hsb hpl) ▸ tyRefRegionsMatch_refl R _,
    ?_, ?_⟩
  · -- inSlotNodup
    have hout_lm_nodup : ∀ (r : RegionVar),
        (∀ ℓ, listSumCnt (Val.countLoanMut ℓ) (A_out_params r).1 ≤ 1) →
        (((A_out_params r).1.flatMap Val.activeLoansMutData).map fun (ℓ, τ) => (SlotKey.loan ℓ, τ)).Nodup := by
      intro r hlm_le
      have hout_vals : ∀ w ∈ (A_out_params r).1,
          (w.activeLoansMutData = [] ∧ ∀ ℓ', w.countLoanMut ℓ' = 0) ∨ (∃ ℓ τ', w = .loanMut ℓ τ') := fun w hw => by
        rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
        · refine .inl ?_
          have hm := hb.shr_match e he
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
          · rw [hm.1]; cases htb : e.τ.hasBorrows <;>
              exact ⟨by simp [Val.mkSym, htb, Val.activeLoansMutData], fun _ => by simp [Val.mkSym, htb, Val.countLoanMut]⟩
          · exact ⟨by simp [Val.activeLoansMutData, hm.2.2.2.2.valProps.2.2.1],
              fun ℓ' => by simp [Val.countLoanMut, hm.2.2.2.2.valProps.2.1 ℓ']⟩
        · exact .inr ⟨_, _, rfl⟩
      generalize (A_out_params r).1 = out_ws at hlm_le hout_vals
      induction out_ws with
      | nil => simp
      | cons w ws ih =>
        have hih := ih (fun ℓ => Nat.le_trans (Nat.le_add_left _ _) (by simpa [listSumCnt] using hlm_le ℓ))
          (fun u hu => hout_vals u (.tail _ hu))
        rcases hout_vals w (.head _) with ⟨hw_emp, _⟩ | ⟨ℓ₀, τ₀, rfl⟩
        · simp [List.flatMap_cons, hw_emp, hih]
        · simp only [List.flatMap_cons, Val.activeLoansMutData, List.singleton_append, List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, hih⟩
          obtain ⟨⟨ℓ', τ''⟩, hm', heq⟩ := List.mem_map.mp hm
          simp only [Prod.mk.injEq, SlotKey.loan.injEq] at heq; obtain ⟨rfl, _⟩ := heq
          obtain ⟨u, hu, hum⟩ := List.mem_flatMap.mp hm'
          have huc : 1 ≤ u.countLoanMut ℓ' := by
            rcases hout_vals u (.tail _ hu) with ⟨hu_emp, _⟩ | ⟨_, _, rfl⟩
            · simp [hu_emp] at hum
            · simp only [Val.activeLoansMutData, List.mem_singleton] at hum; cases hum; simp [Val.countLoanMut]
          have hle := hlm_le ℓ'; have hus := Nat.le_trans huc (listSumCnt_mem_le_ns hu)
          dsimp only [listSumCnt] at hle hus
          simp only [List.map_cons, List.sum_cons, Val.countLoanMut, beq_self_eq_true, ↓reduceIte] at hle; omega
    intro A hA
    rw [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildNestedAbsList_mem_cases hAm with ⟨r, _, _, _, hv, hp⟩ | ⟨r, hr, _, hv, hp⟩
      · have hp_nil : A.projs.filterMap AbsProj.projLoansSlotData? = [] := by
          rw [hp]; exact List.filterMap_eq_nil_iff.mpr fun p hp_m => by
            rcases List.mem_append.mp hp_m with h1 | h2
            · rw [hb.pipe_ext_eq r] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
            · rw [hb.pipe_out_eq r] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
        simp [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData, hv, hp_nil]
      · dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData]
        rw [hv, hp]
        have hlm_e : (A_ext r).1.flatMap Val.activeLoansMutData = [] :=
          List.flatMap_eq_nil_iff.mpr fun w hw => by
            rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
        have hpl_e : (A_ext r).2.filterMap AbsProj.projLoansSlotData? = [] :=
          List.filterMap_eq_nil_iff.mpr fun p hp_m => by
            rw [hb.ext_projs_eq r] at hp_m; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp_m; rfl
        rw [List.flatMap_append, hlm_e, List.nil_append, List.filterMap_append, hpl_e, List.nil_append, List.nodup_append]
        refine ⟨hout_lm_nodup r fun ℓ => ?_, ?_, ?_⟩
        · obtain ⟨id_m, wa, edges, hmemA⟩ := buildNestedAbsList_mem_main (absIds := absIds) (pipeIds := pipeIds)
            (outerOf := fd.outerRegionsOfInner) (pProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
            (mVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
            (mProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
            (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) hr
          have hmemA' : RegionAbs.mk id_m [r] ((A_ext r).1 ++ (A_out_params r).1)
              ((A_ext r).2 ++ (A_out_params r).2) wa edges (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ∈ (fd.initSymState paramVals A_in).abs := by
            rw [FunDecl.initSymState_abs, hA_in]; exact List.mem_append_left _ hmemA
          have hamo := (atMostOneLoanMut_iff.mp (hpwf.uniqueLoanMut ℓ)).2.2.1
          have hleA := absSumCnt_mem_le_ns (f := Val.countLoanMut ℓ) hmemA'
          change listSumCnt (Val.countLoanMut ℓ) ((A_ext r).1 ++ (A_out_params r).1) ≤ _ at hleA
          rw [listSumCnt_append] at hleA; omega
        · rw [hb.out_projs_eq r]
          have hnd_filt : ((symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map InitSymBLeaf.σ).Nodup :=
            (List.Sublist.map InitSymBLeaf.σ List.filter_sublist).nodup hb.symBs_nodup
          clear hlm_e hpl_e hno_sym_ext hsbf
          generalize symBs.filter (fun b => b.isOwned && b.τ.containsRegion r) = bs at hnd_filt
          induction bs with
          | nil => simp
          | cons b bs ih =>
            rw [List.map_cons, List.nodup_cons] at hnd_filt
            simp only [List.map_cons, List.filterMap_cons, AbsProj.projLoansSlotData?]
            cases giveBackDataTy? [r] b.τ with
            | none => exact ih hnd_filt.2
            | some _ =>
              simp only [Option.map_some, List.nodup_cons]
              refine ⟨fun hm => ?_, ih hnd_filt.2⟩
              obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hm
              obtain ⟨b', hb'_m, rfl⟩ := List.mem_map.mp hp_m
              simp only [AbsProj.projLoansSlotData?] at hp_d
              obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hp_d
              simp only [Prod.mk.injEq, SlotKey.symProj.injEq] at heq
              exact hnd_filt.1 (heq.1.1 ▸ List.mem_map_of_mem hb'_m)
        · intro x hx y hy heq
          obtain ⟨⟨ℓ, τ_l⟩, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hy
          rw [hb.out_projs_eq r] at hp_m; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp_m
          simp only [AbsProj.projLoansSlotData?] at hp_d
          obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp hp_d; cases heq
    · obtain ⟨_, _, hvals_s, hprojs_s⟩ := mem_mkStaticOutAbs_absId hAs
      dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData]
      rw [hvals_s, hprojs_s, List.filterMap_nil, List.append_nil]
      refine hout_lm_nodup staticRegion fun ℓ => ?_
      have hamo := (atMostOneLoanMut_iff.mp (hpwf.uniqueLoanMut ℓ)).2.2.1
      have hleA := absSumCnt_mem_le_ns (f := Val.countLoanMut ℓ)
        (show A ∈ (fd.initSymState paramVals A_in).abs by
          rw [FunDecl.initSymState_abs, hA_in]; exact List.mem_append_right _ hAs)
      rw [hvals_s] at hleA
      exact Nat.le_trans hleA hamo
  · -- outSlotNodup
    have hbm_out_nil : ∀ r, (A_out_params r).1.flatMap Val.activeBorrowsMutData = [] :=
      fun r => List.flatMap_eq_nil_iff.mpr fun w hw => by
        rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · have hm := hb.shr_match e he
          cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
          · rw [hm.1]; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.activeBorrowsMutData]
          · simp [Val.activeBorrowsMutData, hm.2.2.2.2.valProps.2.2.2.1]
        · rfl
    intro A hA
    rw [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildNestedAbsList_mem_cases hAm with ⟨r, _, _, _, hv, hp⟩ | ⟨r, hr, _, hv, hp⟩
      · have hp_nil : A.projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
          rw [hp]; exact List.filterMap_eq_nil_iff.mpr fun p hp_m => by
            rcases List.mem_append.mp hp_m with h1 | h2
            · rw [hb.pipe_ext_eq r] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
            · rw [hb.pipe_out_eq r] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
        simp [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData, hv, hp_nil]
      · dsimp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData]
        rw [hv, hp]
        have hbm_o : (A_out_params r).1.flatMap Val.activeBorrowsMutData = [] := hbm_out_nil r
        have hpb_o : (A_out_params r).2.filterMap AbsProj.projBorrowsSlotData? = [] :=
          List.filterMap_eq_nil_iff.mpr fun p hp_m => by
            rw [hb.out_projs_eq r] at hp_m; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp_m; rfl
        rw [List.flatMap_append, hbm_o, List.append_nil, List.filterMap_append, hpb_o, List.append_nil, List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · have hbm_le : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) (A_ext r).1 ≤ 1 := fun ℓ => by
            obtain ⟨id_m, wa, edges, hmemA⟩ := buildNestedAbsList_mem_main (absIds := absIds) (pipeIds := pipeIds)
              (outerOf := fd.outerRegionsOfInner) (pProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
              (mVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
              (mProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
              (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) hr
            have hmemA' : RegionAbs.mk id_m [r] ((A_ext r).1 ++ (A_out_params r).1)
                ((A_ext r).2 ++ (A_out_params r).2) wa edges (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ∈ (fd.initSymState paramVals A_in).abs := by
              rw [FunDecl.initSymState_abs, hA_in]; exact List.mem_append_left _ hmemA
            have hamo := (atMostOneBorrowMut_iff.mp (hpwf.uniqueBorrowMut ℓ)).2.2.1
            have hleA := absSumCnt_mem_le_ns (f := Val.countBorrowMut ℓ) hmemA'
            change listSumCnt (Val.countBorrowMut ℓ) ((A_ext r).1 ++ (A_out_params r).1) ≤ _ at hleA
            rw [listSumCnt_append] at hleA; omega
          have hext_vals : ∀ w ∈ (A_ext r).1,
              (∃ ℓ τ', w = .borrowShr ℓ τ') ∨ (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) := fun w hw => by
            rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
            · exact .inl ⟨_, _, rfl⟩
            · exact .inr ⟨_, _, rfl⟩
          clear hbm_o hpb_o hno_sym_ext hsbf
          generalize (A_ext r).1 = ext_ws at hbm_le hext_vals
          induction ext_ws with
          | nil => simp
          | cons w ws ih =>
            have hih := ih (fun ℓ => Nat.le_trans (Nat.le_add_left _ _) (by simpa [listSumCnt] using hbm_le ℓ))
              (fun u hu => hext_vals u (.tail _ hu))
            rcases hext_vals w (.head _) with ⟨_, _, rfl⟩ | ⟨ℓ₀, τ₀, rfl⟩
            · simp [List.flatMap_cons, Val.activeBorrowsMutData, hih]
            · simp only [List.flatMap_cons, Val.activeBorrowsMutData, Val.ty, List.singleton_append,
                List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, hih⟩
              obtain ⟨⟨ℓ', τ''⟩, hm', heq⟩ := List.mem_map.mp hm
              simp only [Prod.mk.injEq, SlotKey.loan.injEq] at heq; obtain ⟨rfl, _⟩ := heq
              obtain ⟨u, hu, hum⟩ := List.mem_flatMap.mp hm'
              have huc : 1 ≤ u.countBorrowMut ℓ' := by
                rcases hext_vals u (.tail _ hu) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                · simp [Val.activeBorrowsMutData] at hum
                · simp only [Val.activeBorrowsMutData, List.mem_singleton] at hum; cases hum; simp [Val.countBorrowMut]
              have hle := hbm_le ℓ'; have hus := Nat.le_trans huc (listSumCnt_mem_le_ns hu)
              dsimp only [listSumCnt] at hle hus
              simp only [List.map_cons, List.sum_cons, Val.countBorrowMut, beq_self_eq_true, ↓reduceIte] at hle; omega
        · rw [hb.ext_projs_eq r]
          have hnd_filt : ((symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map InitSymBLeaf.σ_ext).Nodup :=
            ((sublist_filter_and_left InitSymBLeaf.isOwned (fun b => b.τ.containsRegion r) symBs).map
              InitSymBLeaf.σ_ext).nodup hb.symBs_ext_nodup
          clear hbm_o hpb_o hno_sym_ext hsbf
          generalize symBs.filter (fun b => b.isOwned && b.τ.containsRegion r) = bs at hnd_filt
          induction bs with
          | nil => simp
          | cons b bs ih =>
            rw [List.map_cons, List.nodup_cons] at hnd_filt
            simp only [List.map_cons, List.filterMap_cons, AbsProj.projBorrowsSlotData?]
            cases giveBackDataTy? [r] b.τ with
            | none => exact ih hnd_filt.2
            | some _ =>
              simp only [Option.map_some, List.nodup_cons]
              refine ⟨fun hm => ?_, ih hnd_filt.2⟩
              obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hm
              obtain ⟨b', hb'_m, rfl⟩ := List.mem_map.mp hp_m
              simp only [AbsProj.projBorrowsSlotData?] at hp_d
              obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hp_d
              simp only [Prod.mk.injEq, SlotKey.symProj.injEq] at heq
              exact hnd_filt.1 (heq.1.1 ▸ List.mem_map_of_mem hb'_m)
        · intro x hx y hy heq
          obtain ⟨⟨ℓ, τ_l⟩, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hy
          rw [hb.ext_projs_eq r] at hp_m; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp_m
          simp only [AbsProj.projBorrowsSlotData?] at hp_d
          obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp hp_d; cases heq
    · obtain ⟨_, _, hvals_s, hprojs_s⟩ := mem_mkStaticOutAbs_absId hAs
      simp [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
        hvals_s, hprojs_s, hbm_out_nil staticRegion]
  · -- noProjBorrowsInValSymBs
    intro A hA σ τ R hpb hsb
    have hmem_ext : ∃ r, AbsProj.projBorrows σ τ R ∈ (A_ext r).2 := by
      rw [FunDecl.initSymState_abs, hA_in] at hA
      rcases List.mem_append.mp hA with hAm | hAs
      · rcases buildNestedAbsList_mem_cases hAm with ⟨r, _, _, _, _, hp⟩ | ⟨r, _, _, _, hp⟩
        · rw [hp] at hpb; rcases List.mem_append.mp hpb with h1 | h2
          · rw [hb.pipe_ext_eq r] at h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
          · rw [hb.pipe_out_eq r] at h2; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2; cases heq
        · rw [hp] at hpb; rcases List.mem_append.mp hpb with h1 | h2
          · exact ⟨r, h1⟩
          · rw [hb.out_projs_eq r] at h2; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2; cases heq
      · rw [(mem_mkStaticOutAbs_absId hAs).2.2.2] at hpb; cases hpb
    obtain ⟨r, hpb_e⟩ := hmem_ext
    have hno_a := (hdisjExtParamsSym σ (.inl ⟨r, .inr ⟨.projBorrows σ τ R, hpb_e, by simp [AbsProj.containsSym]⟩⟩)).2.1
    rw [stateValSymBs, List.mem_append] at hsb
    rcases hsb with h_env | h_abs
    · obtain ⟨⟨id', v'⟩, hg', hcb'⟩ := List.mem_flatMap.mp h_env
      rcases InitSym.env_lookup_cases h_init (Iris.Std.LawfulFiniteMap.toList_get.mp hg') with ⟨_, rfl⟩ | ⟨_, _, hzm⟩
      · simp [valAllSymBs] at hcb'
      · have hcs := valContainsSym_of_mem_valAllSymBs_ns hcb'
        have hall := List.any_eq_false.mp (hdisjExtParamsSym σ (.inl ⟨r, .inr ⟨.projBorrows σ τ R, hpb_e, by simp [AbsProj.containsSym]⟩⟩)).1
          v' (List.of_mem_zip hzm).2
        simp [hcs] at hall
    · obtain ⟨B', hB', hB'_sb⟩ := List.mem_flatMap.mp h_abs
      obtain ⟨v', hv', hv'_sb⟩ := List.mem_flatMap.mp hB'_sb
      have hcs := valContainsSym_of_mem_valAllSymBs_ns hv'_sb
      rw [FunDecl.initSymState_abs, hA_in] at hB'
      rcases List.mem_append.mp hB' with hBm | hBs
      · rcases buildNestedAbsList_mem_cases hBm with ⟨_, _, _, _, hv, _⟩ | ⟨r', _, _, hv, _⟩
        · rw [hv] at hv'; cases hv'
        · rw [hv] at hv'; rcases List.mem_append.mp hv' with hv_e | hv_o
          · rw [hno_sym_ext r' v' hv_e σ] at hcs; cases hcs
          · exact hno_a ⟨r', .inl ⟨v', hv_o, hcs⟩⟩
      · rw [(mem_mkStaticOutAbs_absId hBs).2.2.1] at hv'
        exact hno_a ⟨staticRegion, .inl ⟨v', hv', hcs⟩⟩
  · -- noRefInRef
    intro σ τ hsb
    rcases hsb with ⟨id', v', hg', hcb'⟩ | ⟨B', hB', w', hw', hcb'⟩
    · rcases InitSym.env_lookup_cases h_init hg' with ⟨_, rfl⟩ | ⟨_, _, hzm⟩
      · simp [valContainsSymBWithTy] at hcb'
      · exact tyNoRefInRef_of_noRefInRef (hsbf.1 v' (List.of_mem_zip hzm).2 σ τ hcb')
    · rw [FunDecl.initSymState_abs, hA_in] at hB'
      rcases List.mem_append.mp hB' with hBm | hBs
      · rcases buildNestedAbsList_mem_cases hBm with ⟨_, _, _, _, hv, _⟩ | ⟨r', _, _, hv, _⟩
        · rw [hv] at hw'; cases hw'
        · rw [hv] at hw'; rcases List.mem_append.mp hw' with hw_e | hw_o
          · rcases (hb.ext_mem r' w').mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [valContainsSymBWithTy] at hcb'
          · exact tyNoRefInRef_of_noRefInRef (hsbf.2.1 r' w' σ τ hw_o hcb')
      · rw [(mem_mkStaticOutAbs_absId hBs).2.2.1] at hw'
        exact tyNoRefInRef_of_noRefInRef (hsbf.2.1 staticRegion w' σ τ hw' hcb')
  · -- projLoanRegionsNodup
    intro σ
    have hstat_nil : (mkStaticOutAbs staticId (A_out_params staticRegion).1).flatMap
        (fun A => (A.projs.filter fun q => q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions) = [] :=
      List.flatMap_eq_nil_iff.mpr fun A hA => by simp [(mem_mkStaticOutAbs_absId hA).2.2.2]
    rw [FunDecl.initSymState_abs, hA_in, List.flatMap_append, hstat_nil, List.append_nil]
    dsimp only [buildNestedAbsList]
    have hstep : ∀ r ∈ fd.regions,
        ((let id_main := (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0
          if fd.nestedInnerRegions.contains r then
            let id_pipe := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r).getD 0
            [RegionAbs.mk id_pipe [r] []
               (P_ext r ++ P_out_params r)
               ((fd.outerRegionsOfInner r).filterMap (lookupRegionAbsId? (absIds.zip fd.regions)))
               [(id_main, [])] (fd.hasNonStaticMutSignature || !fd.isPureShrCallee),
             RegionAbs.mk id_main [r]
               ((A_ext r).1 ++ (A_out_params r).1) ((A_ext r).2 ++ (A_out_params r).2)
               [id_pipe] [] (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)]
          else
            let outEdges := (fd.nestedInnerRegions.filter (fun r_in => (fd.outerRegionsOfInner r_in).contains r)).filterMap fun r_in =>
              (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe => (id_pipe, ([] : List DataTy))
            [RegionAbs.mk id_main [r]
               ((A_ext r).1 ++ (A_out_params r).1) ((A_ext r).2 ++ (A_out_params r).2)
               [] outEdges (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)]).flatMap
          fun A => (A.projs.filter fun q => q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions).Sublist [r] := by
      intro r _
      have hp_nil : ((P_ext r ++ P_out_params r).filter fun q => q.isProjLoans && (q.symId == σ)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · rw [hb.pipe_ext_eq r] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; simp [AbsProj.isProjLoans]
          · rw [hb.pipe_out_eq r] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; simp [AbsProj.isProjLoans]
      have hm_sub : ((((A_ext r).2 ++ (A_out_params r).2).filter
          fun q => q.isProjLoans && (q.symId == σ)).flatMap AbsProj.regions).Sublist [r] := by
        rw [List.filter_append, hb.ext_projs_eq r, hb.out_projs_eq r]
        have hf_e : ((symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map
            fun b => AbsProj.projBorrows b.σ_ext b.τ [r]).filter (fun q => q.isProjLoans && (q.symId == σ)) = [] :=
          List.filter_eq_nil_iff.mpr fun q hq => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; simp [AbsProj.isProjLoans]
        rw [hf_e, List.nil_append]
        have hnd_filt : ((symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map InitSymBLeaf.σ).Nodup :=
          (List.Sublist.map InitSymBLeaf.σ List.filter_sublist).nodup hb.symBs_nodup
        generalize symBs.filter (fun b => b.isOwned && b.τ.containsRegion r) = bs at hnd_filt
        induction bs with
        | nil => simp
        | cons b bs ih =>
          rw [List.map_cons, List.nodup_cons] at hnd_filt
          simp only [List.map_cons, List.filter_cons]
          have hhd : ((AbsProj.projLoans b.σ b.τ [r]).isProjLoans && ((AbsProj.projLoans b.σ b.τ [r]).symId == σ)) = (b.σ == σ) := rfl
          rw [hhd]
          by_cases hs : b.σ == σ
          · have hb_σ : b.σ = σ := beq_iff_eq.mp hs
            have hnil : ((bs.map fun b => AbsProj.projLoans b.σ b.τ [r]).filter
                fun q => q.isProjLoans && (q.symId == σ)) = [] :=
              List.filter_eq_nil_iff.mpr fun q hq => by
                obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hq
                simp only [AbsProj.isProjLoans, AbsProj.symId, Bool.true_and, beq_iff_eq]
                intro h
                exact hnd_filt.1 (hb_σ ▸ h ▸ List.mem_map_of_mem hb')
            simp [hs, hnil, AbsProj.regions]
          · have hbf : (b.σ == σ) = false := Bool.eq_false_iff.mpr hs
            simp [hbf, ih hnd_filt.2]
      split <;> simpa [hp_nil, List.filter_append, List.flatMap_append] using hm_sub
    have hflat_sub : ∀ (rs : List RegionVar)
        (g : RegionVar → List RegionAbs) (f : RegionAbs → List RegionVar),
        (∀ r ∈ rs, ((g r).flatMap f).Sublist [r]) →
        ((rs.flatMap g).flatMap f).Sublist rs := by
      intro rs g f hf; induction rs with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatMap_cons, List.flatMap_append]
        exact (hf r (.head _)).append (ih fun r' hr' => hf r' (.tail _ hr'))
    exact (hflat_sub fd.regions _ _ hstep).nodup hnodupRegions

theorem InitSym.extSymCtxPin_of_mkNested {fd : FunDecl} {absIds pipeIds : List AbsId}
    {staticId : AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs}
    (hne : fd.nestedInnerRegions ≠ []) (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false)
    (hlenAbs : absIds.length = fd.regions.length) (hlenPipe : pipeIds.length = fd.nestedInnerRegions.length)
    (hnodupAbs : (absIds ++ pipeIds).Nodup)
    (hext : InitExternNestedList State.empty (fd.params.map Prod.snd) A_ext P_ext)
    (hparams : ProjOutputNestedList State.empty (fd.params.map Prod.snd) paramVals A_out_params P_out_params)
    (hdisjExtParams : ∀ ℓ, (AbsMap.containsLoan A_ext ℓ ∨ PipeProjMap.containsLoan P_ext ℓ) →
      (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧
        ¬ AbsMap.containsLoan A_out_params ℓ ∧ ¬ PipeProjMap.containsLoan P_out_params ℓ)
    (hdisjExtParamsSym : ∀ σ, (AbsMap.containsSym A_ext σ ∨ PipeProjMap.containsSym P_ext σ) →
      (paramVals.any (fun v => v.containsSym σ)) = Bool.false ∧
        ¬ AbsMap.containsSym A_out_params σ ∧ ¬ PipeProjMap.containsSym P_out_params σ)
    (hA_in : A_in = buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds
      fd.outerRegionsOfInner (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1)
    (hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)
    (hnodupRegions : fd.regions.Nodup)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (houtlives : fd.outlives = [])
    (hstaticDisj : staticId ∉ absIds ++ pipeIds)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hparamShape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    (hparam_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions)
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundleNested fd.params A_ext P_ext paramVals A_out_params P_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs) :
    ExtSymCtxPin (initExtSymCtx symBs) (initSymCtx symBs) (fd.initSymState paramVals A_in) := by
  have h_init : InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in) :=
    .mkNested hne hself hlenAbs hlenPipe hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym
      hA_in hnodupVars hnodupRegions hws2 houtlives hstaticDisj hnoStaticReg hparamShape
  intro σ sr hext_ctx
  simp only [initExtSymCtx, Option.map_eq_some_iff] at hext_ctx
  obtain ⟨b, hfind_b, rfl⟩ := hext_ctx
  have hb_filt := List.mem_of_find?_eq_some hfind_b
  have hσ_eq : b.σ_ext = σ := beq_iff_eq.mp (List.find?_some (p := fun x : InitSymBLeaf => x.σ_ext == σ) hfind_b)
  have hb_mem := (List.mem_filter.mp hb_filt).1
  have hb_own := (List.mem_filter.mp hb_filt).2
  obtain ⟨r₀, hcr₀⟩ := Ty.exists_containsRegion_of_hasBorrows b.hasBorrows
  have hpb₀ : AbsProj.projBorrows σ b.τ [r₀] ∈ (A_ext r₀).2 := by
    rw [hb.ext_projs_eq r₀, ← hσ_eq]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hb_mem, by simp [hb_own, hcr₀]⟩)
  have hex_sym : AbsMap.containsSym A_ext σ :=
    ⟨r₀, .inr ⟨.projBorrows σ b.τ [r₀], hpb₀, by simp [AbsProj.containsSym]⟩⟩
  obtain ⟨hno_v, hno_a, hno_p⟩ := hdisjExtParamsSym σ (.inl hex_sym)
  have hr₀_ne : r₀ ≠ staticRegion := fun heq => by
    subst heq
    rw [(hext.staticRegion_projs_nil hparamShape).1] at hpb₀
    cases hpb₀
  have hr₀_fd : r₀ ∈ fd.regions := by
    obtain ⟨τ_p, hτ_p, hr₀_p⟩ := initExternNestedList_projBorrows_mem_allRegions hext hpb₀
    obtain ⟨p, hp_m, rfl⟩ := List.mem_map.mp hτ_p
    exact mem_regions_of_allRegions_ne_static (hparam_regs p hp_m) hr₀_p hr₀_ne
  obtain ⟨id_m, wa, edges, hmem_main⟩ := buildNestedAbsList_mem_main (absIds := absIds) (pipeIds := pipeIds)
    (outerOf := fd.outerRegionsOfInner) (pProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
    (mVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
    (mProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
    (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) hr₀_fd
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨RegionAbs.mk id_m [r₀] ((A_ext r₀).1 ++ (A_out_params r₀).1)
        ((A_ext r₀).2 ++ (A_out_params r₀).2) wa edges (fd.hasNonStaticMutSignature || !fd.isPureShrCallee),
      ?_, b.τ, [r₀], List.mem_append_left _ hpb₀⟩
    rw [FunDecl.initSymState_abs, hA_in]; exact List.mem_append_left _ hmem_main
  · intro A hA p hp_m hp_l heq_sym
    rw [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildNestedAbsList_mem_cases hAm with ⟨r, _, _, _, _, hp⟩ | ⟨r, _, _, _, hp⟩
      · rw [hp] at hp_m; rcases List.mem_append.mp hp_m with h1 | h2
        · rw [hb.pipe_ext_eq r] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; simp [AbsProj.isProjLoans] at hp_l
        · rw [hb.pipe_out_eq r] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; simp [AbsProj.isProjLoans] at hp_l
      · rw [hp] at hp_m; rcases List.mem_append.mp hp_m with h_e | h_o
        · rw [hb.ext_projs_eq r] at h_e; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h_e; simp [AbsProj.isProjLoans] at hp_l
        · have hnp : p.isPending = Bool.false := by
            cases p <;> simp_all [AbsProj.isProjLoans, AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]
          exact hno_a ⟨r, .inr ⟨p, h_o, by simp [AbsProj.containsSym_iff_symId_of_not_pending hnp, heq_sym]⟩⟩
    · rw [(mem_mkStaticOutAbs_absId hAs).2.2.2] at hp_m; cases hp_m
  · rintro (⟨id, v, hg, hcs⟩ | ⟨A, hA, hcs⟩)
    · rcases InitSym.env_lookup_cases h_init hg with ⟨_, rfl⟩ | ⟨_, _, hzm⟩
      · simp [Val.containsSym] at hcs
      · have hall := List.any_eq_false.mp hno_v v (List.of_mem_zip hzm).2; simp [hcs] at hall
    · rw [FunDecl.initSymState_abs, hA_in] at hA
      rcases List.mem_append.mp hA with hAm | hAs
      · rcases buildNestedAbsList_mem_cases hAm with ⟨_, _, _, _, hv, _⟩ | ⟨r, _, _, hv, _⟩
        · dsimp only [RegionAbs.containsValsSym] at hcs; rw [hv] at hcs; simp at hcs
        · dsimp only [RegionAbs.containsValsSym] at hcs; rw [hv] at hcs
          obtain ⟨w, hw, hws⟩ := List.any_eq_true.mp hcs
          rcases List.mem_append.mp hw with hw_e | hw_o
          · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsSym] at hws
          · exact hno_a ⟨r, .inl ⟨w, hw_o, hws⟩⟩
      · dsimp only [RegionAbs.containsValsSym] at hcs
        rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hcs
        obtain ⟨w, hw, hws⟩ := List.any_eq_true.mp hcs
        exact hno_a ⟨staticRegion, .inl ⟨w, hw, hws⟩⟩
  · have hfind_none : symBs.find? (fun x => x.σ == σ) = none := by
      cases hf : symBs.find? (fun x => x.σ == σ) with
      | none => rfl
      | some b' =>
        exfalso
        have hb'_m := List.mem_of_find?_eq_some hf
        have hb'_σ : b'.σ = σ := beq_iff_eq.mp (List.find?_some (p := fun x : InitSymBLeaf => x.σ == σ) hf)
        obtain ⟨s, hs_m, hs_eq⟩ := List.mem_map.mp (hb.symB_sub_syms b' hb'_m)
        have hs_σ : s.σ = b'.σ := congrArg Prod.fst hs_eq
        rcases hb.sym_occurs s hs_m with hc_v | ⟨r, hw | hp⟩
        · rw [hs_σ, hb'_σ] at hc_v; rw [hno_v] at hc_v; cases hc_v
        · obtain ⟨w, hw_m, hws⟩ := hw; rw [hs_σ, hb'_σ] at hws; exact hno_a ⟨r, .inl ⟨w, hw_m, hws⟩⟩
        · obtain ⟨p, hp_m, hps⟩ := hp; rw [hs_σ, hb'_σ] at hps; exact hno_a ⟨r, .inr ⟨p, hp_m, hps⟩⟩
    simp [initSymCtx, hfind_none, initExtSymCtx, hfind_b]

theorem InitSym.waitsOnWF_of_mkNested {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hne : fd.nestedInnerRegions ≠ [])
    (hws : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true) :
    Ω₀.WaitsOnWF := by
  refine InitSym.waitsOnWF hinit ⟨fun ρ => if fd.nestedInnerRegions.contains ρ then 1 else 0, ?_⟩
  have hni_eq : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = fd.nestedInnerRegions := by
    rw [nestedInnerRegionsOf_eq]; rfl
  intro ρ hρ ρ' hρ' _
  have hr'_p := LLBCSharp.wellShapedNested2Sig_outer_closed (hni_eq ▸ hne) hws (hni_eq.symm ▸ hρ) ρ'
    (by rw [outerRegionsOfInnerTys_eq]; exact hρ')
  have hnot : ρ' ∉ fd.nestedInnerRegions := by
    have := hr'_p.2; simp only [hni_eq, Bool.eq_false_iff] at this; simpa [List.contains_iff_mem] using this
  simp [hρ, hnot]

end InitNestedWFFinal

/-! ## Section 2: `InitSym.mkNested` Entry Soundness -/

section InitNestedEntrySound

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-- Abstract residual resource context for `InitSym.mkNested` entry soundness:
    each nested mutable leaf `m ∈ muts` shares a single persistent `GhostMap` fragment
    on `γOf m.ℓ_ext` between `resBor m.ℓ_ext` (produced by `main_{m.ρ}`) and
    `resLoan m.ℓ_out` (consumed by every `pipe_r` waiting on `m.ρ`). -/
private def initSyncResCtx {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γOf : Loan → GName) (muts : List InitMutLeaf) (A_in : List RegionAbs := []) : NestedResCtx GF :=
  { resBor := fun ℓ v shr =>
      iprop(γOf ℓ ↪◯MAP[(LLBC.Iris.RtLoc.anon 0)]{.discard} LLBC.Val.pair v (encodeShrListNested shr))
    resLoan := fun ℓ v shr _ =>
      match (muts.filter fun m => isNestedMutSlot m.τ).find? (fun m => m.ℓ_out == ℓ) with
      | some m =>
          iprop(γOf m.ℓ_ext ↪◯MAP[(LLBC.Iris.RtLoc.anon 0)]{.discard} LLBC.Val.pair v (encodeShrListNested shr))
      | none => iprop(emp)
    consumers := fun pid =>
      match A_in.find? (fun P => P.absId == pid) with
      | some P => P.consumers
      | none => []
    edgeChildTys := fun _ _ => []
    remAbs := fun _ _ _ => iprop(emp)
    remAbsShr := fun _ _ => iprop(emp)
    loanChildSlot? := fun _ => none }

private theorem initSyncResCtx_universalWF {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γOf : Loan → GName) (muts : List InitMutLeaf) (A_in : List RegionAbs := []) :
    UniversalNestedCtxWF (initSyncResCtx (GF := GF) γOf muts A_in) where
  loanChildSlot_isChildOut := fun _ _ h => by cases h
  hresLoan_indep := fun _ _ _ _ _ => .rfl
  hresBor_dup := fun _ _ _ => by dsimp only [initSyncResCtx]; iintro #H; isplit <;> iexact H
  hresLoan_dup := fun _ _ _ _ => by
    dsimp only [initSyncResCtx]
    split
    · iintro #H; isplit <;> iexact H
    · exact BI.emp_sep.mpr

private theorem list_map_zero_sum {α : Type _} (l : List α) : (l.map fun _ => 0).sum = 0 := by
  induction l <;> simp [*]

private theorem emp_to_absChildOutShrOutputs_sync {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γOf : Loan → GName) (muts : List InitMutLeaf)
    (A_in : List RegionAbs) (pid : AbsId) :
    ∀ cs : List AbsId, (emp : IProp GF) ⊢ absChildOutShrOutputs (initSyncResCtx γOf muts A_in) pid cs
  | [] => .rfl
  | c :: cs => by
    dsimp only [absChildOutShrOutputs, initSyncResCtx]
    exact BI.emp_sep.mpr.trans (BI.sep_mono .rfl (emp_to_absChildOutShrOutputs_sync γOf muts A_in pid cs))

private theorem emp_to_absChildOutOutputs_sync {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γOf : Loan → GName) (muts : List InitMutLeaf)
    (A_in : List RegionAbs) (pid : AbsId) :
    ∀ cs : List AbsId, (emp : IProp GF) ⊢ absChildOutOutputs (initSyncResCtx γOf muts A_in) pid cs []
  | [] => .rfl
  | c :: cs => by
    dsimp only [absChildOutOutputs, initSyncResCtx]
    simp only [List.length_nil, Nat.le_refl, ↓reduceIte, List.drop_zero]
    exact BI.emp_sep.mpr.trans (BI.sep_mono .rfl (emp_to_absChildOutOutputs_sync γOf muts A_in pid cs))

private theorem find?_nestedMuts_eq_some {ms : List InitMutLeaf}
    (hnd : (ms.map InitMutLeaf.ℓ_out).Nodup) {m : InitMutLeaf}
    (hm : m ∈ ms) (hns : isNestedMutSlot m.τ = Bool.true) :
    (ms.filter fun m' => isNestedMutSlot m'.τ).find? (fun m' => m'.ℓ_out == m.ℓ_out) = some m := by
  have hnd_f : ((ms.filter fun m' => isNestedMutSlot m'.τ).map InitMutLeaf.ℓ_out).Nodup :=
    (List.Sublist.map InitMutLeaf.ℓ_out List.filter_sublist).nodup hnd
  have hm_f : m ∈ ms.filter (fun m' => isNestedMutSlot m'.τ) := List.mem_filter.mpr ⟨hm, hns⟩
  generalize ms.filter (fun m' => isNestedMutSlot m'.τ) = xs at hnd_f hm_f
  induction xs with
  | nil => cases hm_f
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd_f
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hm_f with rfl | htl
    · simp
    · have hne : (x.ℓ_out == m.ℓ_out) = Bool.false :=
        beq_false_of_ne fun he => hnd_f.1 (he ▸ List.mem_map_of_mem htl)
      simp [hne, ih hnd_f.2 htl]

private theorem initSync_agree {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γOf : Loan → GName} {muts : List InitMutLeaf} {A_in : List RegionAbs}
    (hnd : (muts.map InitMutLeaf.ℓ_out).Nodup) {m : InitMutLeaf}
    (hm : m ∈ muts) (hns : isNestedMutSlot m.τ = Bool.true)
    {v_new v_gb : LLBC.Val} {shr_new shr_gb : ShrList} {hv_gb : DataVal} :
    (initSyncResCtx (GF := GF) γOf muts A_in).resBor m.ℓ_ext v_new shr_new -∗
    (initSyncResCtx (GF := GF) γOf muts A_in).resLoan m.ℓ_out v_gb shr_gb hv_gb -∗
      ⌜v_new = v_gb ∧ ShrListSnapEqNested shr_new shr_gb⌝ := by
  dsimp only [initSyncResCtx]
  rw [find?_nestedMuts_eq_some hnd hm hns]
  iintro H1 H2
  icases (Iris.ghost_map_elem_agree (H := LLBC.Iris.RtStateF) (γOf m.ℓ_ext) (LLBC.Iris.RtLoc.anon 0) .discard .discard
    (LLBC.Val.pair v_new (encodeShrListNested shr_new))
    (LLBC.Val.pair v_gb (encodeShrListNested shr_gb))) $$ [$H1 $H2] with %heq
  injection heq with hv_eq henc
  ipureintro
  exact ⟨hv_eq, shrListSnapEqNested_of_encodeShrListNested_eq henc⟩

private theorem absPendingProjShrInputs_skip_borrows {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps₁ ps₂ : List AbsProj},
      (∀ p ∈ ps₂, p.isPendingProjLoans = Bool.false) →
      absPendingProjShrInputs (GF := GF) γt ctx (ps₁ ++ ps₂) = absPendingProjShrInputs γt ctx ps₁
  | [], ps₂, h => by
    induction ps₂ with
    | nil => rfl
    | cons p _ ih =>
      have hp := h p List.mem_cons_self
      cases p <;> simp [AbsProj.isPendingProjLoans] at hp
      all_goals exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
  | p :: ps₁, ps₂, h => by
    have ih := absPendingProjShrInputs_skip_borrows (γt := γt) (ctx := ctx) (ps₁ := ps₁) (ps₂ := ps₂) h
    cases p <;> simp [absPendingProjShrInputs, ih]

private theorem absPendingProjShrOutputs_skip_loans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF} :
    ∀ {ps₁ ps₂ : List AbsProj},
      (∀ p ∈ ps₁, p.isPendingProjBorrows = Bool.false) →
      absPendingProjShrOutputs (GF := GF) γt M ctx (ps₁ ++ ps₂) = absPendingProjShrOutputs γt M ctx ps₂
  | [], _, _ => rfl
  | p :: ps₁, _, h => by
    have hp := h p List.mem_cons_self
    cases p <;> simp [AbsProj.isPendingProjBorrows] at hp
    all_goals exact absPendingProjShrOutputs_skip_loans (ps₁ := ps₁) (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem absPendingProjInputs_skip_borrows {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps₁ ps₂ : List AbsProj} {hvs : List DataVal},
      (∀ p ∈ ps₂, p.isPendingProjLoans = Bool.false) →
      absPendingProjInputs (GF := GF) γt ctx (ps₁ ++ ps₂) hvs = absPendingProjInputs γt ctx ps₁ hvs
  | [], ps₂, hvs, h => by
    induction ps₂ with
    | nil => cases hvs <;> rfl
    | cons p _ ih =>
      have hp := h p List.mem_cons_self
      cases p with
      | pendingProjLoans _ _ _ => simp [AbsProj.isPendingProjLoans] at hp
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
        simpa [List.nil_append, absPendingProjInputs] using ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
  | p :: ps₁, ps₂, _, h => by
    have ih : ∀ vs, absPendingProjInputs (GF := GF) γt ctx (ps₁ ++ ps₂) vs =
        absPendingProjInputs γt ctx ps₁ vs := fun vs => absPendingProjInputs_skip_borrows (hvs := vs) h
    cases p <;> simp only [List.cons_append, absPendingProjInputs, ih]

private theorem absPendingProjOutputs_skip_loans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps₁ ps₂ : List AbsProj} {hvs : List DataVal},
      (∀ p ∈ ps₁, p.isPendingProjBorrows = Bool.false) →
      absPendingProjOutputs (GF := GF) γt M ctx inTable (ps₁ ++ ps₂) hvs =
        absPendingProjOutputs γt M ctx inTable ps₂ hvs
  | [], _, _, _ => rfl
  | p :: ps₁, _, _, h => by
    have hp := h p List.mem_cons_self
    cases p <;> simp [AbsProj.isPendingProjBorrows] at hp
    all_goals exact absPendingProjOutputs_skip_loans (ps₁ := ps₁) (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem pipePendingShr_transfer {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset}
    {γOf : Loan → GName} {muts : List InitMutLeaf} {A_in : List RegionAbs}
    (hnd : (muts.map InitMutLeaf.ℓ_out).Nodup) (r : RegionVar) :
    ∀ (ms : List InitMutLeaf),
      (∀ m ∈ ms, m ∈ muts ∧ isNestedMutSlot m.τ = Bool.true) →
      absPendingProjShrInputs (GF := GF) γt (initSyncResCtx γOf muts A_in)
        (ms.map fun m => AbsProj.pendingProjLoans m.ℓ_ext m.τ [r]) ⊢
      absPendingProjShrOutputs γt M (initSyncResCtx γOf muts A_in)
        (ms.map fun m => AbsProj.pendingProjBorrows m.ℓ_out m.τ [r])
  | [], _ => .rfl
  | m :: ms, hm => by
    have hm0 := hm m List.mem_cons_self
    simp only [List.map_cons]
    dsimp only [absPendingProjShrInputs, absPendingProjShrOutputs, pendingProjLoanShrAtom, pendingProjBorrowShrAtom]
    iintro ⟨⟨%v_new, %shr_new, Hres, Hshr⟩, Htl⟩
    isplitr [Htl]
    · iintro %v_gb %shr_gb %hv_gb Hloan
      icases initSync_agree hnd hm0.1 hm0.2 $$ Hres Hloan with ⟨%hv_eq, %hsnap⟩
      subst hv_eq
      imodintro
      rw [← ProjResShr_congr_shrListSnapEqNested hsnap]
      iexact Hshr
    · iapply (pipePendingShr_transfer hnd r ms fun m' hm' => hm m' (.tail _ hm'))
      iexact Htl

private theorem pipePendingMut_transfer {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset}
    {γOf : Loan → GName} {muts : List InitMutLeaf} {A_in : List RegionAbs}
    (hnd : (muts.map InitMutLeaf.ℓ_out).Nodup) (r : RegionVar)
    (inTable : List ((SlotKey × DataTy) × DataVal)) :
    ∀ (ms : List InitMutLeaf) (hvs : List DataVal),
      (∀ m ∈ ms, m ∈ muts ∧ isNestedMutSlot m.τ = Bool.true) →
      absPendingProjInputs (GF := GF) γt (initSyncResCtx γOf muts A_in)
        (ms.map fun m => AbsProj.pendingProjLoans m.ℓ_ext m.τ [r]) hvs ⊢
      absPendingProjOutputs γt M (initSyncResCtx γOf muts A_in) inTable
        (ms.map fun m => AbsProj.pendingProjBorrows m.ℓ_out m.τ [r]) hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ => by simp only [List.map_nil]; dsimp only [absPendingProjInputs]; exact BI.false_elim
  | m :: ms, hvs, hm => by
    have hm0 := hm m List.mem_cons_self
    simp only [List.map_cons]
    dsimp only [absPendingProjInputs, absPendingProjOutputs]
    cases hg : giveBackDataTy? [r] m.τ with
    | none =>
      dsimp only [pendingProjLoanShrAtom, pendingProjBorrowShrAtom]
      iintro ⟨⟨%v_new, %shr_new, Hres, Hshr⟩, Htl⟩
      isplitr [Htl]
      · iintro %v_gb %shr_gb %hv_gb Hloan
        icases initSync_agree hnd hm0.1 hm0.2 $$ Hres Hloan with ⟨%hv_eq, %hsnap⟩
        subst hv_eq
        imodintro
        rw [← ProjResShr_congr_shrListSnapEqNested hsnap]
        iexact Hshr
      · iapply (pipePendingMut_transfer hnd r inTable ms hvs fun m' hm' => hm m' (.tail _ hm'))
        iexact Htl
    | some _ =>
      cases hvs with
      | nil => exact BI.false_elim
      | cons _ _ =>
        dsimp only [pendingProjLoanAtom, pendingProjBorrowAtom]
        iintro ⟨⟨%v_new, %shr_new, Hres, Hshr, Hmut⟩, Htl⟩
        isplitr [Htl]
        · iintro %v_gb %shr_gb Hloan
          icases initSync_agree hnd hm0.1 hm0.2 $$ Hres Hloan with ⟨%hv_eq, %hsnap⟩
          subst hv_eq
          imodintro
          isplitl [Hshr]
          · rw [← ProjResShr_congr_shrListSnapEqNested hsnap]; iexact Hshr
          · iexact Hmut
        · iapply (pipePendingMut_transfer hnd r inTable ms _ fun m' hm' => hm m' (.tail _ hm'))
          iexact Htl

private theorem absProjShrInputs_eq_emp_of_pending {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.true) →
      absProjShrInputs (GF := GF) γt S_sym ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have ih := absProjShrInputs_eq_emp_of_pending (GF := GF) (γt := γt) (S_sym := S_sym) (ps := ps)
      (fun q hq => h q (.tail _ hq))
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp <;>
      simp [absProjShrInputs, ih]

private theorem absProjShrOutputs_eq_emp_of_pending {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.true) →
      absProjShrOutputs (GF := GF) γt S_sym ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have ih := absProjShrOutputs_eq_emp_of_pending (GF := GF) (γt := γt) (S_sym := S_sym) (ps := ps)
      (fun q hq => h q (.tail _ hq))
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp <;>
      simp [absProjShrOutputs, ih]

private theorem absProjMutOutputs_eq_emp_of_pending {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.true) →
      absProjMutOutputs (GF := GF) γt S_sym ps [] = iprop(emp)
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have ih := absProjMutOutputs_eq_emp_of_pending (GF := GF) (γt := γt) (S_sym := S_sym) (ps := ps)
      (fun q hq => h q (.tail _ hq))
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp <;>
      simp [absProjMutOutputs, ih]

private theorem initNested_pipe_entry {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val × List AbsProj}
    {P_ext P_out : RegionVar → List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {muts : List InitMutLeaf}
    {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundleNested params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
      muts paramShrs syms symBs)
    {γOf : Loan → GName} {ρ : SemEnv Eff} {id_p : AbsId} {r : RegionVar} {wa : List AbsId}
    (hne_r : r ≠ staticRegion)
    (hback : ρ.getBack id_p = some fun vals => Pure.pure vals)
    (A_in : List RegionAbs := []) (edges : List (AbsId × List DataTy) := []) (noPureShr : Bool := Bool.false) :
    let B_pipe : RegionAbs := {
      absId := id_p, regions := [r], vals := [], projs := P_ext r ++ P_out r, waitsOn := wa,
      edgeOutTys := edges, noPureShr := noPureShr };
    ⊢ OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ (initSyncResCtx γOf muts A_in) FracMap.empty FracMap.empty B_pipe := by
  intro B_pipe
  rw [ownAbsEntryNested_of_not_isStatic (isStatic_false_of_regions_singleton_ne rfl hne_r)]
  isplitl []
  · iapply TriplesAddrAgree.of_empty; rintro _ _ _ ⟨_, hz, _⟩; cases hz
  iexists (fun vals => Pure.pure vals), [], [], iprop(emp), iprop(emp), iprop(emp)
  isplitl []
  · ipureintro; exact ⟨hback, (fun _ h => by simp [FracMap.empty] at h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  isplitl []; · simp [rawShrTokBag]; ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  dsimp only [InterpAbsNested]
  isplitl []; · ipureintro; intro _; simp [FracMap.empty, B_pipe, RegionAbs.containsTopBorrowShrRes]
  have hp_sub : P_ext r = (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      (fun m => AbsProj.pendingProjLoans m.ℓ_ext m.τ [r]) := hb.pipe_ext_eq r
  have ho_sub : P_out r = (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      (fun m => AbsProj.pendingProjBorrows m.ℓ_out m.τ [r]) := hb.pipe_out_eq r
  have hno_l : ∀ p ∈ P_ext r, p.isPendingProjBorrows = Bool.false := fun p hp => by
    rw [hp_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hno_b : ∀ p ∈ P_out r, p.isPendingProjLoans = Bool.false := fun p hp => by
    rw [ho_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hms : ∀ m ∈ muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r),
      m ∈ muts ∧ isNestedMutSlot m.τ = Bool.true := fun m hm => by
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
    simp only [Bool.and_eq_true] at hm2; exact ⟨hm1, hm2.1⟩
  have hp_pend : ∀ p ∈ P_ext r ++ P_out r, p.isPending = Bool.true := fun p hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · rw [hp_sub] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    · rw [ho_sub] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
  isplit
  · iintro _ %ls_in ⟨%hls, _⟩ Hshr _ _ _ Hpend_shr _ _
    imodintro; iexists ls_in
    isplitl []; · ipureintro; exact ⟨hls, fun _ h => by simp [FracMap.empty] at h⟩
    iframe Hshr
    isplitl []
    · dsimp only [B_pipe]; rw [absProjShrOutputs_eq_emp_of_pending hp_pend]; ipureintro; trivial
    · isplitl [Hpend_shr]
      · dsimp only [B_pipe]
        rw [absPendingProjShrOutputs_skip_loans (GF := GF) hno_l]
        irevert Hpend_shr
        have hskip := absPendingProjShrInputs_skip_borrows (hlc := hlc) (GF := GF)
          (γt := γt) (ctx := initSyncResCtx (GF := GF) γOf muts A_in) (ps₁ := P_ext r) hno_b
        rw [hskip, hp_sub, ho_sub]
        iapply (pipePendingShr_transfer hb.muts_out_nodup r _ hms)
      · isplitl []; · iapply emp_to_absChildOutShrOutputs_sync; ipureintro; trivial
        · simp [extraShrEval]; ipureintro; trivial
  · iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hallLen, %hls, _⟩ Hwp Hmut Hpmut Hpnd _ _ _ _ _ _ Hshr _ _ _
    have hin_0 : B_pipe.numInSlots = 0 := by
      have hp0 : (P_ext r ++ P_out r).filterMap AbsProj.projLoansSlotData? = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · rw [hp_sub] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
          · rw [ho_sub] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
      simp [B_pipe, RegionAbs.numInSlots, RegionAbs.inSlotData, RegionAbs.loansMutData,
        RegionAbs.projLoansData, hp0]
    have hch_nil : B_pipe.childOutSlotData (initSyncResCtx (GF := GF) γOf muts A_in).edgeChildTys = [] := by
      simp [RegionAbs.childOutSlotData, initSyncResCtx, List.flatMap_eq_nil_iff]
    have hpnd_len : B_pipe.pendingProjLoansData.length = B_pipe.pendingProjBorrowsData.length := by
      dsimp only [B_pipe, RegionAbs.pendingProjLoansData, RegionAbs.pendingProjBorrowsData]
      rw [List.filterMap_append, List.filterMap_append]
      have h1 : (P_out r).filterMap AbsProj.pendingProjLoansSlotData? = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          rw [ho_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      have h2 : (P_ext r).filterMap AbsProj.pendingProjBorrowsSlotData? = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          rw [hp_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      rw [h1, List.append_nil, h2, List.nil_append, hp_sub, ho_sub, List.filterMap_map, List.filterMap_map]
      clear hin_0 hch_nil hp_sub ho_sub hno_l hno_b hms hp_pend
      induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
      | nil => rfl
      | cons m ms ih =>
        simp only [List.filterMap_cons, Function.comp_def, AbsProj.pendingProjLoansSlotData?,
          AbsProj.pendingProjBorrowsSlotData?] at ih ⊢
        cases giveBackDataTy? [r] m.τ <;> simp [ih]
    have hpe_l : (P_ext r).filterMap AbsProj.projLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p h1 => by rw [hp_sub] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    have hpo_l : (P_out r).filterMap AbsProj.projLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p h2 => by rw [ho_sub] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
    have hpe_b : (P_ext r).filterMap AbsProj.projBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p h1 => by rw [hp_sub] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    have hpo_b : (P_out r).filterMap AbsProj.projBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p h2 => by rw [ho_sub] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
    have hout_len : (B_pipe.allOutSlotData).length = allIns.length := by
      have hall_in : B_pipe.allInSlotData (initSyncResCtx (GF := GF) γOf muts A_in).edgeChildTys = B_pipe.pendingProjLoansData := by
        simp [B_pipe, RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData,
          RegionAbs.projLoansData, hch_nil, List.filterMap_append, hpe_l, hpo_l]
      have hall_out : B_pipe.allOutSlotData = B_pipe.pendingProjBorrowsData := by
        simp [B_pipe, RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData,
          RegionAbs.projBorrowsData, List.filterMap_append, hpe_b, hpo_b]
      rw [hall_out, ← hpnd_len, ← hall_in, hallLen]
    have hlm0 : regionAbsLoanMutTys B_pipe = [] := by simp [B_pipe, regionAbsLoanMutTys]
    have hnlm0 : B_pipe.numLoansMut = 0 := by simp [B_pipe, RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI]
    rcases nestedIns with _ | ⟨_, _⟩
    · have hret_eq : LeanDev.ITree.Iris.wpMWith (hlc := hlc) (GF := GF) (E := Eff) M Φ_panic
          (Pure.pure allIns) Ψ = iprop(|={M}=> Ψ allIns) := by
        dsimp only [LeanDev.ITree.Iris.wpMWith]
        exact LeanDev.ITree.Iris.wpWith_ret allIns Ψ
      irevert Hwp; rw [hret_eq]; iintro Hwp; imod Hwp with HΨ; imodintro
      iexists allIns, ls_in
      isplitl []
      · ipureintro; refine ⟨by simp [NestedResCtx.childTys, initSyncResCtx, hout_len, list_map_zero_sum], hls, fun _ h => by simp [FracMap.empty] at h⟩
      iframe HΨ
      isplitl []
      · simp [B_pipe, regionAbsBorrowMutTys, RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI,
          RegionAbs.borrowsMutI, absMutBorrowOutputsNested]
        ipureintro; trivial
      isplitl []
      · dsimp only [B_pipe]
        have hdrop_nil : (List.drop B_pipe.numBorrowsMut
            (List.take B_pipe.numOutSlots (List.take B_pipe.allOutSlotData.length allIns))) = [] := by
          have hno0 : B_pipe.numOutSlots = 0 := by
            simp [B_pipe, RegionAbs.numOutSlots, RegionAbs.outSlotData, RegionAbs.borrowsMutData,
              RegionAbs.projBorrowsData, List.filterMap_append, hpe_b, hpo_b]
          simp [hno0]
        rw [hdrop_nil, absProjMutOutputs_eq_emp_of_pending hp_pend]
        ipureintro; trivial
      isplitl [Hpnd]
      · dsimp only [B_pipe]
        rw [absPendingProjOutputs_skip_loans (GF := GF) hno_l]
        have hdrop0 : allIns.drop B_pipe.numInSlots = allIns := by simp [hin_0]
        have htake0 : (allIns.drop B_pipe.numInSlots).take B_pipe.pendingProjLoansData.length = allIns := by
          rw [hdrop0, List.take_of_length_le]; rw [hallLen]
          have his_nil : B_pipe.inSlotData = [] := by
            simp [B_pipe, RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
              List.filterMap_append, hpe_l, hpo_l]
          simp [RegionAbs.allInSlotData, hch_nil, his_nil]
        have htake_out : (allIns.take B_pipe.allOutSlotData.length).drop B_pipe.numOutSlots = allIns := by
          have hno0 : B_pipe.numOutSlots = 0 := by
            simp [B_pipe, RegionAbs.numOutSlots, RegionAbs.outSlotData, RegionAbs.borrowsMutData,
              RegionAbs.projBorrowsData, List.filterMap_append, hpe_b, hpo_b]
          rw [hno0, List.drop_zero, List.take_of_length_le (by rw [hout_len]; exact Nat.le_refl _)]
        rw [htake_out]
        irevert Hpnd
        have hskip := absPendingProjInputs_skip_borrows (hlc := hlc) (GF := GF)
          (γt := γt) (ctx := initSyncResCtx (GF := GF) γOf muts A_in) (ps₁ := P_ext r) (hvs := allIns) hno_b
        rw [htake0, hskip, hp_sub, ho_sub]
        iapply (pipePendingMut_transfer hb.muts_out_nodup r _ _ _ hms)
      isplitl []
      · rw [hlm0, hnlm0, List.take_zero,
          absNestedLoanResiduals_eq_emp (slots := []) (hvs := []) rfl (fun _ h => by cases h)]
        ipureintro; trivial
      isplitl []; · simp [hout_len]; iapply emp_to_absChildOutOutputs_sync; ipureintro; trivial
      isplitl []; · iapply emp_to_absChildOutShrOutputs_sync; ipureintro; trivial
      iframe Hshr
      isplitl []; · dsimp only [B_pipe]; rw [absProjShrOutputs_eq_emp_of_pending hp_pend]; ipureintro; trivial
      isplitl []; · simp [extraOutsEval]; ipureintro; trivial
      · simp [extraShrEval]; ipureintro; trivial
    · irevert Hmut; rw [hlm0, hnlm0, List.take_zero]
      dsimp only [absMutLoanInputsNested]
      iintro Hbot; iapply BI.false_elim; iexact Hbot

private theorem absMutLoanInputsNested_to_borrowOutputs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {γOf : Loan → GName}
    {muts : List InitMutLeaf} {A_in : List RegionAbs}
    (hnd : (muts.map InitMutLeaf.ℓ_out).Nodup) :
    ∀ (ms : List InitMutLeaf) (hvs : List DataVal) (nestedIns : List (LLBC.Val × ShrList)),
      (∀ m ∈ ms, L m.ℓ_out = L m.ℓ_ext ∧ (isNestedMutSlot m.τ = Bool.true → m ∈ muts)) →
      ([∗list] m ∈ ms, if isNestedMutSlot m.τ then γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val) else iprop(emp)) -∗
        absMutLoanInputsNested (GF := GF) γt L (ms.map fun m => (m.ℓ_out, m.τ)) hvs nestedIns ={M}=∗
          absMutBorrowOutputsNested γt L (initSyncResCtx γOf muts A_in)
              (ms.map fun m => (m.ℓ_ext, m.τ)) hvs ∗
            absNestedLoanResiduals (initSyncResCtx γOf muts A_in) (ms.map fun m => (m.ℓ_out, m.τ)) hvs nestedIns
  | [], [], [], _ => by
    iintro _ _; imodintro; simp [absMutBorrowOutputsNested, absNestedLoanResiduals]; ipureintro; trivial
  | [], [], _ :: _, _ => by
    simp only [List.map_nil, absMutLoanInputsNested]; iintro _ Hbot; iapply BI.false_elim; iexact Hbot
  | [], _ :: _, _, _ => by
    simp only [List.map_nil, absMutLoanInputsNested]; iintro _ Hbot; iapply BI.false_elim; iexact Hbot
  | _ :: _, [], _, _ => by
    simp only [List.map_cons, absMutLoanInputsNested]; iintro _ Hbot; iapply BI.false_elim; iexact Hbot
  | m :: ms, hv :: hvs, nestedIns, hm => by
    have hm0 := hm m List.mem_cons_self
    have hm_tl : ∀ m' ∈ ms, L m'.ℓ_out = L m'.ℓ_ext ∧ (isNestedMutSlot m'.τ = Bool.true → m' ∈ muts) :=
      fun m' hm' => hm m' (.tail _ hm')
    by_cases hns : isNestedMutSlot m.τ = Bool.true
    · rcases nestedIns with _ | ⟨⟨v_gb, shr_gb⟩, restIns⟩
      · simp only [List.map_cons, absMutLoanInputsNested, hns, ↓reduceIte]
        iintro _ Hbot; iapply BI.false_elim; iexact Hbot
      · simp only [List.map_cons, absMutLoanInputsNested, hns, ↓reduceIte]
        iintro ⟨Hauth, Hauth_tl⟩ Hmut
        irevert Hauth; simp only [hns, ↓reduceIte]; iintro Hauth
        icases Hmut with ⟨⟨Hloan, Hbag, %Hpure⟩, Hmut_tl⟩
        imod (Iris.ghost_map_insert_persist (H := LLBC.Iris.RtStateF) (LLBC.Iris.RtLoc.anon 0)
            (LLBC.Val.pair v_gb (encodeShrListNested shr_gb))
            (Iris.Std.LawfulPartialMap.get?_empty (M := LLBC.Iris.RtStateF) (LLBC.Iris.RtLoc.anon 0))) $$ Hauth with
          ⟨_, #Hfrag⟩
        ihave Hstep := absMutLoanInputsNested_to_borrowOutputs hnd ms hvs restIns hm_tl $$ Hauth_tl Hmut_tl
        imod Hstep with ⟨Hbor_tl, Hres_tl⟩
        imodintro
        isplitl [Hloan Hbag Hbor_tl]
        · simp only [absMutBorrowOutputsNested, hns, ↓reduceIte]
          isplitr [Hbor_tl]
          · iexists v_gb, shr_gb; rw [← hm0.1]; iframe Hloan Hbag
            isplitl []; · simp [initSyncResCtx]; iexact Hfrag
            · ipureintro; exact Hpure
          · iexact Hbor_tl
        · simp only [absNestedLoanResiduals, hns, ↓reduceIte]
          isplitr [Hres_tl]
          · dsimp only [initSyncResCtx]
            rw [find?_nestedMuts_eq_some hnd (hm0.2 hns) hns]
            iexact Hfrag
          · iexact Hres_tl
    · have hnf : isNestedMutSlot m.τ = Bool.false := Bool.eq_false_iff.mpr hns
      simp only [List.map_cons, absMutLoanInputsNested, hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨_, Hauth_tl⟩ Hmut
      icases Hmut with ⟨⟨%v_gb, Hloan, %Hplain⟩, Hmut_tl⟩
      ihave Hstep := absMutLoanInputsNested_to_borrowOutputs hnd ms hvs nestedIns hm_tl $$ Hauth_tl Hmut_tl
      imod Hstep with ⟨Hbor_tl, Hres_tl⟩
      imodintro
      isplitl [Hloan Hbor_tl]
      · simp only [absMutBorrowOutputsNested, hnf, Bool.false_eq_true, ↓reduceIte]
        isplitr [Hbor_tl]
        · iexists v_gb; rw [← hm0.1]; iframe Hloan; ipureintro; exact Hplain
        · iexact Hbor_tl
      · simp only [absNestedLoanResiduals, hnf, Bool.false_eq_true, ↓reduceIte]
        iexact Hres_tl

private theorem absProjShrInputs_skip_nonLoans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps₁ ps₂ : List AbsProj}, (∀ p ∈ ps₁, p.isProjLoans = Bool.false) →
      absProjShrInputs (GF := GF) γt S_sym (ps₁ ++ ps₂) = absProjShrInputs γt S_sym ps₂
  | [], _, _ => rfl
  | p :: ps₁, ps₂, h => by
    have hp := h p List.mem_cons_self
    have ih := absProjShrInputs_skip_nonLoans (GF := GF) (γt := γt) (S_sym := S_sym)
      (ps₁ := ps₁) (ps₂ := ps₂) (fun q hq => h q (.tail _ hq))
    cases p <;> simp [AbsProj.isProjLoans] at hp <;> simp [absProjShrInputs, ih]

private theorem absProjShrOutputs_skip_nonBorrows {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps₁ ps₂ : List AbsProj}, (∀ p ∈ ps₂, p.isProjBorrows = Bool.false) →
      absProjShrOutputs (GF := GF) γt S_sym (ps₁ ++ ps₂) = absProjShrOutputs γt S_sym ps₁
  | [], ps₂, h => by
    induction ps₂ with
    | nil => rfl
    | cons p ps₂ ih =>
      have hp := h p List.mem_cons_self
      cases p with
      | projBorrows _ _ _ => simp [AbsProj.isProjBorrows] at hp
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simpa [List.nil_append, absProjShrOutputs] using ih (fun q hq => h q (.tail _ hq))
  | p :: ps₁, _, h => by
    have ih := absProjShrOutputs_skip_nonBorrows (GF := GF) (γt := γt) (S_sym := S_sym)
      (ps₁ := ps₁) h
    cases p <;> simp [absProjShrOutputs, ih]

private theorem absProjMutInputs_skip_nonLoans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps₁ ps₂ : List AbsProj} {hvs : List DataVal}, (∀ p ∈ ps₁, p.isProjLoans = Bool.false) →
      absProjMutInputs (GF := GF) γt S_sym (ps₁ ++ ps₂) hvs = absProjMutInputs γt S_sym ps₂ hvs
  | [], _, _, _ => rfl
  | p :: ps₁, ps₂, hvs, h => by
    have hp := h p List.mem_cons_self
    have ih : ∀ vs, absProjMutInputs (GF := GF) γt S_sym (ps₁ ++ ps₂) vs =
        absProjMutInputs γt S_sym ps₂ vs := fun vs =>
      absProjMutInputs_skip_nonLoans (GF := GF) (γt := γt) (S_sym := S_sym) (ps₁ := ps₁) (ps₂ := ps₂)
        (fun q hq => h q (.tail _ hq))
    cases p <;> simp [AbsProj.isProjLoans] at hp <;> simp [absProjMutInputs, ih]

private theorem absProjMutOutputs_skip_nonBorrows {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps₁ ps₂ : List AbsProj} {hvs : List DataVal}, (∀ p ∈ ps₂, p.isProjBorrows = Bool.false) →
      absProjMutOutputs (GF := GF) γt S_sym (ps₁ ++ ps₂) hvs = absProjMutOutputs γt S_sym ps₁ hvs
  | [], ps₂, hvs, h => by
    induction ps₂ with
    | nil => cases hvs <;> rfl
    | cons p ps₂ ih =>
      have hp := h p List.mem_cons_self
      cases p with
      | projBorrows _ _ _ => simp [AbsProj.isProjBorrows] at hp
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        cases hvs <;> simpa [List.nil_append, absProjMutOutputs] using ih (fun q hq => h q (.tail _ hq))
  | p :: ps₁, ps₂, hvs, h => by
    have ih : ∀ vs, absProjMutOutputs (GF := GF) γt S_sym (ps₁ ++ ps₂) vs =
        absProjMutOutputs γt S_sym ps₁ vs := fun vs =>
      absProjMutOutputs_skip_nonBorrows (GF := GF) (γt := γt) (S_sym := S_sym) (ps₁ := ps₁) h
    cases p with
    | projBorrows _ _ _ =>
      cases hvs <;> simp [absProjMutOutputs, ih]
    | _ => simp [absProjMutOutputs, ih]

private theorem absPendingProjInputs_eq_emp_of_nonPending {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps : List AbsProj} {hvs : List DataVal}, (∀ p ∈ ps, p.isPending = Bool.false) →
      hvs = [] → absPendingProjInputs (GF := GF) γt ctx ps hvs = iprop(emp)
  | [], [], _, _ => rfl
  | p :: ps, [], h, _ => by
    have hp := h p List.mem_cons_self
    have ih := absPendingProjInputs_eq_emp_of_nonPending (GF := GF) (γt := γt) (ctx := ctx) (ps := ps)
      (fun q hq => h q (.tail _ hq)) rfl
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp <;>
      simp [absPendingProjInputs, ih]

private theorem absPendingProjOutputs_eq_emp_of_nonPending {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List AbsProj} {hvs : List DataVal}, (∀ p ∈ ps, p.isPending = Bool.false) →
      hvs = [] → absPendingProjOutputs (GF := GF) γt M ctx inTable ps hvs = iprop(emp)
  | [], [], _, _ => rfl
  | p :: ps, [], h, _ => by
    have hp := h p List.mem_cons_self
    have ih := absPendingProjOutputs_eq_emp_of_nonPending (GF := GF) (γt := γt) (M := M) (ctx := ctx)
      (inTable := inTable) (ps := ps) (fun q hq => h q (.tail _ hq)) rfl
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp <;>
      simp [absPendingProjOutputs, ih]

private theorem absPendingProjShrInputs_eq_emp_of_nonPending {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.false) →
      absPendingProjShrInputs (GF := GF) γt ctx ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have ih := absPendingProjShrInputs_eq_emp_of_nonPending (GF := GF) (γt := γt) (ctx := ctx) (ps := ps)
      (fun q hq => h q (.tail _ hq))
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp <;>
      simp [absPendingProjShrInputs, ih]

private theorem absPendingProjShrOutputs_eq_emp_of_nonPending {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.false) →
      absPendingProjShrOutputs (GF := GF) γt M ctx ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have ih := absPendingProjShrOutputs_eq_emp_of_nonPending (GF := GF) (γt := γt) (M := M) (ctx := ctx) (ps := ps)
      (fun q hq => h q (.tail _ hq))
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp <;>
      simp [absPendingProjShrOutputs, ih]

private theorem bigSepL_filter_nestedMut_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γOf : Loan → GName) (r : RegionVar)
    (ms : List InitMutLeaf) :
    (([∗list] m ∈ ms.filter (fun m => isNestedMutSlot m.τ && (m.ρ == r)),
      γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val)) : IProp GF) ⊢
    ([∗list] m ∈ ms.filter (fun m => m.ρ == r),
      if isNestedMutSlot m.τ then γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val) else iprop(emp)) := by
  induction ms with
  | nil => exact .rfl
  | cons m ms ih =>
    by_cases hρ : m.ρ == r <;> by_cases hns : isNestedMutSlot m.τ = Bool.true
    · simp only [List.filter_cons, hρ, hns, Bool.true_and, ↓reduceIte]
      iintro ⟨H0, Htl⟩; isplitl [H0]; · simp only [hns, ↓reduceIte]; iexact H0
      · iapply ih; iexact Htl
    · have hnf : isNestedMutSlot m.τ = Bool.false := Bool.eq_false_iff.mpr hns
      simp only [List.filter_cons, hρ, hnf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      iintro Htl; isplitl []; · simp only [hnf, Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
      · iapply ih; iexact Htl
    · simp only [List.filter_cons, hρ, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [List.filter_cons, hρ, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem shrOutFullFold_isSome_iff_ns {es : List InitShrLeaf} {ℓ : Loan} :
    ((shrOutFullFold es) ℓ).isSome = Bool.true ↔ ∃ e ∈ es, e.ℓ_out = ℓ := by
  induction es with
  | nil => simp [shrOutFullFold, FracMap.empty]
  | cons e es ih =>
    simp only [shrOutFullFold, FracMap.add_apply, FracMap.single, optQpAdd]
    by_cases he : e.ℓ_out = ℓ
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, exists_eq_or_imp, true_or, iff_true]
      cases shrOutFullFold es e.ℓ_out <;> rfl
    · have hne : ℓ ≠ e.ℓ_out := Ne.symm he
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        exists_eq_or_imp, he, _root_.false_or]
      simpa using ih

private theorem shrExtFullFold_isSome_iff_ns {es : List InitShrLeaf} {ℓ : Loan} :
    ((shrExtFullFold es) ℓ).isSome = Bool.true ↔ ∃ e ∈ es, e.ρ ≠ staticRegion ∧ e.ℓ_ext = ℓ :=
  shrExtFullFold_isSome_iff_static

private theorem initNested_main_entry {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {params : List (Var × Ty)} {A_ext A_out : RegionVar → List Val × List AbsProj}
    {P_ext P_out : RegionVar → List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {muts : List InitMutLeaf}
    {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundleNested params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
      muts paramShrs syms symBs)
    (hL_mut : ∀ m ∈ muts, m.ρ ≠ staticRegion → L m.ℓ_out = L m.ℓ_ext)
    (hLS_shr : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion → L e.ℓ_out = L e.ℓ_ext ∧ S e.ℓ_out = S e.ℓ_ext)
    (hS_eq : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ = S_sym b.σ_ext)
    {γOf : Loan → GName} {ρ : SemEnv Eff} {id_r : AbsId} {r : RegionVar} {wa : List AbsId}
    (hne_r : r ≠ staticRegion)
    (hback : ρ.getBack id_r = some fun vals => Pure.pure vals)
    (A_in : List RegionAbs := []) (edges : List (AbsId × List DataTy) := []) (noPureShr : Bool := Bool.false) :
    let B_main : RegionAbs := {
      absId := id_r, regions := [r],
      vals := (A_ext r).1 ++ (A_out r).1, projs := (A_ext r).2 ++ (A_out r).2, waitsOn := wa,
      edgeOutTys := edges, noPureShr := noPureShr };
    ([∗list] m ∈ muts.filter (fun m => isNestedMutSlot m.τ && (m.ρ == r)),
      γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val)) ⊢
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ (initSyncResCtx γOf muts A_in)
      (shrOutFullFold (paramShrs.flatten.filter fun e => e.ρ == r))
      (shrExtFullFold (paramShrs.flatten.filter fun e => e.ρ == r)) B_main := by
  intro B_main
  have hns_r : ∀ e ∈ paramShrs.flatten.filter (fun e => e.ρ == r), e.ρ ≠ staticRegion :=
    fun e he => (beq_iff_eq.mp (List.mem_filter.mp he).2).symm ▸ hne_r
  rw [ownAbsEntryNested_of_not_isStatic (isStatic_false_of_regions_singleton_ne rfl hne_r)]
  iintro HresAuth
  isplitl []
  · iapply TriplesAddrAgree.of_empty; rintro _ _ _ ⟨_, hz, hT⟩
    rcases List.mem_append.mp hz with h1 | h2
    · rcases (hb.ext_mem r _).mp h1 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hT
    · rcases (hb.out_mem r _).mp h2 with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1] at hT
          cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, valShrNodes, valShrTriples] at hT
        · have hp := unfoldedValMatch_final_props hm.2.2.2.2
          rcases hT with ⟨_, hn⟩ | ht
          · exact hp.2.2.2.2.2.1 _ _ hn
          · exact hp.2.2.2.2.2.2.1 _ _ _ ht
      · cases hT
  iexists (fun vals => Pure.pure vals), [], [], iprop(emp), iprop(emp),
    iprop([∗list] m ∈ muts.filter (fun m => isNestedMutSlot m.τ && (m.ρ == r)),
      γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val))
  have hshrs_out_nd : ((paramShrs.flatten.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_out).Nodup :=
    (List.Sublist.map InitShrLeaf.ℓ_out List.filter_sublist).nodup hb.shrs_out_nodup
  have hshrs_ext_nd : ((paramShrs.flatten.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext).Nodup :=
    (List.Sublist.map InitShrLeaf.ℓ_ext List.filter_sublist).nodup hb.shrs_ext_nodup
  have he_sub : (A_ext r).2 = (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map
      (fun b => AbsProj.projBorrows b.σ_ext b.τ [r]) := hb.ext_projs_eq r
  have ho_sub : (A_out r).2 = (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map
      (fun b => AbsProj.projLoans b.σ b.τ [r]) := hb.out_projs_eq r
  have hno_l : ∀ p ∈ (A_ext r).2, p.isProjLoans = Bool.false := fun p hp => by
    rw [he_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hno_b : ∀ p ∈ (A_out r).2, p.isProjBorrows = Bool.false := fun p hp => by
    rw [ho_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hno_pend : ∀ p ∈ (A_ext r).2 ++ (A_out r).2, p.isPending = Bool.false := fun p hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · rw [he_sub] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    · rw [ho_sub] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
  have hS_sub : ∀ b ∈ symBs.filter (fun b => b.isOwned && b.τ.containsRegion r),
      S_sym b.σ = S_sym b.σ_ext := fun b hb' => by
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hb'
    simp only [Bool.and_eq_true] at hm2; exact hS_eq b hm1 hm2.1
  have hfq_sub : ∀ ℓ, ((shrOutFullFold (paramShrs.flatten.filter fun e => e.ρ == r)) ℓ).isSome = Bool.true →
      B_main.containsLoanShr ℓ = Bool.true := fun ℓ h => by
    obtain ⟨e, he, rfl⟩ := shrOutFullFold_isSome_iff_ns.mp h
    obtain ⟨he1, he2⟩ := List.mem_filter.mp he
    simp only [B_main, RegionAbs.containsLoanShr, List.any_eq_true]
    exact ⟨Val.loanShr e.ℓ_out e.v_in,
      List.mem_append.mpr (.inr ((hb.out_mem r _).mpr (.inl ⟨e, he1, beq_iff_eq.mp he2, rfl⟩))),
      by simp [Val.containsLoanShr]⟩
  have hf_ext_cov : ∀ ℓ, ((shrExtFullFold (paramShrs.flatten.filter fun e => e.ρ == r)) ℓ).isSome = Bool.true →
      ℓ ∈ (paramShrs.flatten.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext := fun ℓ h => by
    obtain ⟨e, he, _, rfl⟩ := shrExtFullFold_isSome_iff_ns.mp h
    exact List.mem_map_of_mem he
  have hcb_eq : ∀ ℓ, ((shrExtFullFold (paramShrs.flatten.filter fun e => e.ρ == r)) ℓ).isSome =
      B_main.containsTopBorrowShrRes ℓ := fun ℓ => Bool.eq_iff_iff.mpr ⟨fun h => by
    obtain ⟨e, he, _, rfl⟩ := shrExtFullFold_isSome_iff_ns.mp h
    obtain ⟨he1, he2⟩ := List.mem_filter.mp he
    simp only [B_main, RegionAbs.containsTopBorrowShrRes, List.any_eq_true]
    exact ⟨Val.borrowShr e.ℓ_ext e.τ,
      List.mem_append.mpr (.inl ((hb.ext_mem r _).mpr (.inl ⟨e, he1, beq_iff_eq.mp he2, rfl⟩))),
      by simp [Val.containsTopBorrowShrRes]⟩,
    fun h => by
      simp only [B_main, RegionAbs.containsTopBorrowShrRes, List.any_eq_true] at h
      obtain ⟨w, hw, hcb⟩ := h
      rcases List.mem_append.mp hw with h1 | h2
      · rcases (hb.ext_mem r _).mp h1 with ⟨e, he1, he2, rfl⟩ | ⟨_, _, _, rfl⟩
        · simp only [Val.containsTopBorrowShrRes, beq_iff_eq] at hcb
          subst hcb
          exact shrExtFullFold_isSome_iff_ns.mpr
            ⟨e, List.mem_filter.mpr ⟨he1, beq_iff_eq.mpr he2⟩, he2 ▸ hne_r, rfl⟩
        · simp [Val.containsTopBorrowShrRes] at hcb
      · rcases (hb.out_mem r _).mp h2 with ⟨e, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
          simp [Val.containsTopBorrowShrRes] at hcb⟩
  isplitl []
  · ipureintro; refine ⟨hback, hfq_sub, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  isplitl []; · simp [rawShrTokBag]; ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl [HresAuth]; · iexact HresAuth
  dsimp only [InterpAbsNested]
  isplitl []
  · ipureintro; exact hcb_eq
  isplit
  · iintro _ %ls_in ⟨%hls, %hcov⟩ Hshr _ _ Hpshr _ _ _
    imodintro; iexists ((paramShrs.flatten.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext)
    isplitl []; · ipureintro; exact ⟨hshrs_ext_nd, hf_ext_cov⟩
    isplitl [Hshr]
    · iapply (shrTokBag_out_to_ext_ns hns_r hshrs_out_nd hshrs_ext_nd
        (fun e he => hLS_shr e (List.mem_filter.mp he).1 (hns_r e he)) hls hcov)
      iexact Hshr
    isplitl [Hpshr]
    · irevert Hpshr
      dsimp only [B_main]
      rw [absProjShrInputs_skip_nonLoans (GF := GF) hno_l,
        absProjShrOutputs_skip_nonBorrows (GF := GF) hno_b, he_sub, ho_sub]
      iapply (absProjShrInputs_to_outputs_ns hS_sub)
    isplitl []; · dsimp only [B_main]; rw [absPendingProjShrOutputs_eq_emp_of_nonPending hno_pend]; ipureintro; trivial
    isplitl []; · iapply emp_to_absChildOutShrOutputs_sync; ipureintro; trivial
    · simp [extraShrEval]; ipureintro; trivial
  · iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hallLen, %hls, %hcov⟩ Hwp Hmut Hpmut Hpnd _ _ _ Hres _ _ Hshr _ _ Hpshr
    have hmut_tys : regionAbsLoanMutTys B_main =
        (muts.filter fun m => m.ρ == r).map (fun m => (m.ℓ_out, m.τ)) := by
      simp only [B_main, regionAbsLoanMutTys, List.flatMap_append]
      have hl_e : (A_ext r).1.flatMap activeLoanMutTys = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases (hb.ext_mem r _).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
      rw [hl_e, List.nil_append, hb.mut_out r]
    have hbor_tys : regionAbsBorrowMutTys B_main =
        (muts.filter fun m => m.ρ == r).map (fun m => (m.ℓ_ext, m.τ)) := by
      simp only [B_main, regionAbsBorrowMutTys, List.flatMap_append]
      have hb_o : (A_out r).1.flatMap activeBorrowMutTys = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases (hb.out_mem r _).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · have hm := hb.shr_match e he
            cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
            · rw [hm.1]; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, activeBorrowMutTys]
            · exact (unfoldedValMatch_final_props hm.2.2.2.2).2.2.1
          · rfl
      rw [hb_o, List.append_nil, hb.mut_ext r]
    have hlen_lmd : B_main.loansMutData.length = (muts.filter fun m => m.ρ == r).length := by
      have hl_e : (A_ext r).1.flatMap Val.activeLoansMutData = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases (hb.ext_mem r _).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
      have hlen_o : ((A_out r).1.flatMap Val.activeLoansMutData).length =
          ((A_out r).1.flatMap activeLoanMutTys).length := by
        have hmem : ∀ w ∈ (A_out r).1, (w.activeLoansMutData).length = (activeLoanMutTys w).length := fun w hw => by
          rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · have hm := hb.shr_match e he
            cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
            · rw [hm.1]; cases htb : e.τ.hasBorrows <;>
                simp [Val.mkSym, htb, Val.activeLoansMutData, activeLoanMutTys]
            · simp [Val.activeLoansMutData, activeLoanMutTys,
                hm.2.2.2.2.valProps.2.2.1, hm.2.2.2.2.valProps.2.2.2.2.2.2]
          · simp [Val.activeLoansMutData, activeLoanMutTys]
        clear hl_e hmut_tys hbor_tys
        generalize (A_out r).1 = ws at hmem
        induction ws with
        | nil => rfl
        | cons w ws ih =>
          simp only [List.flatMap_cons, List.length_append]
          rw [hmem w (.head _), ih fun u hu => hmem u (.tail _ hu)]
      simp only [B_main, RegionAbs.loansMutData, List.flatMap_append, hl_e, List.nil_append]
      rw [hlen_o, hb.mut_out r, List.length_map]
    have hlen_bmd : B_main.borrowsMutData.length = (muts.filter fun m => m.ρ == r).length := by
      have hb_o : (A_out r).1.flatMap Val.activeBorrowsMutData = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases (hb.out_mem r _).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · have hm := hb.shr_match e he
            cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
            · rw [hm.1]; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.activeBorrowsMutData]
            · simp [Val.activeBorrowsMutData, hm.2.2.2.2.valProps.2.2.2.1]
          · rfl
      have hlen_e : ((A_ext r).1.flatMap Val.activeBorrowsMutData).length =
          ((A_ext r).1.flatMap activeBorrowMutTys).length := by
        have hmem : ∀ w ∈ (A_ext r).1, (w.activeBorrowsMutData).length = (activeBorrowMutTys w).length := fun w hw => by
          rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
            simp [Val.activeBorrowsMutData, activeBorrowMutTys]
        clear hb_o hmut_tys hbor_tys hlen_lmd
        generalize (A_ext r).1 = ws at hmem
        induction ws with
        | nil => rfl
        | cons w ws ih =>
          simp only [List.flatMap_cons, List.length_append]
          rw [hmem w (.head _), ih fun u hu => hmem u (.tail _ hu)]
      simp only [B_main, RegionAbs.borrowsMutData, List.flatMap_append, hb_o, List.append_nil]
      rw [hlen_e, hb.mut_ext r, List.length_map]
    have hlen_nlm : B_main.numLoansMut = (muts.filter fun m => m.ρ == r).length := by
      have hl_e : (A_ext r).1.flatMap Val.activeLoansMutI = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases (hb.ext_mem r _).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
      have hlen_o : ((A_out r).1.flatMap Val.activeLoansMutI).length =
          ((A_out r).1.flatMap activeLoanMutTys).length := by
        have hmem : ∀ w ∈ (A_out r).1, (w.activeLoansMutI).length = (activeLoanMutTys w).length := fun w hw => by
          rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · have hm := hb.shr_match e he
            cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
            · rw [hm.1]; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.activeLoansMutI, activeLoanMutTys]
            · simp [Val.activeLoansMutI, activeLoanMutTys,
                (unfoldedValMatch_final_props hm.2.2.2.2).1, hm.2.2.2.2.valProps.2.2.2.2.2.2]
          · simp [Val.activeLoansMutI, activeLoanMutTys]
        clear hl_e hmut_tys hbor_tys hlen_lmd hlen_bmd
        generalize (A_out r).1 = ws at hmem
        induction ws with
        | nil => rfl
        | cons w ws ih =>
          simp only [List.flatMap_cons, List.length_append]
          rw [hmem w (.head _), ih fun u hu => hmem u (.tail _ hu)]
      simp only [B_main, RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI,
        List.flatMap_append, hl_e, List.nil_append]
      rw [hlen_o, hb.mut_out r, List.length_map]
    have hlen_nbm : B_main.numBorrowsMut = (muts.filter fun m => m.ρ == r).length := by
      have hb_o : (A_out r).1.flatMap Val.activeBorrowsMutI = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases (hb.out_mem r _).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · have hm := hb.shr_match e he
            cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
            · rw [hm.1]; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.activeBorrowsMutI]
            · simp [Val.activeBorrowsMutI, (unfoldedValMatch_final_props hm.2.2.2.2).2.1]
          · rfl
      have hlen_e : ((A_ext r).1.flatMap Val.activeBorrowsMutI).length =
          ((A_ext r).1.flatMap activeBorrowMutTys).length := by
        have hmem : ∀ w ∈ (A_ext r).1, (w.activeBorrowsMutI).length = (activeBorrowMutTys w).length := fun w hw => by
          rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
            simp [Val.activeBorrowsMutI, activeBorrowMutTys]
        clear hb_o hmut_tys hbor_tys hlen_lmd hlen_bmd hlen_nlm
        generalize (A_ext r).1 = ws at hmem
        induction ws with
        | nil => rfl
        | cons w ws ih =>
          simp only [List.flatMap_cons, List.length_append]
          rw [hmem w (.head _), ih fun u hu => hmem u (.tail _ hu)]
      simp only [B_main, RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI,
        List.flatMap_append, hb_o, List.append_nil]
      rw [hlen_e, hb.mut_ext r, List.length_map]
    have hlen_proj : B_main.projLoansData.length = B_main.projBorrowsData.length := by
      dsimp only [B_main, RegionAbs.projLoansData, RegionAbs.projBorrowsData]
      rw [List.filterMap_append, List.filterMap_append]
      have h1 : (A_ext r).2.filterMap AbsProj.projLoansSlotData? = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          rw [he_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      have h2 : (A_out r).2.filterMap AbsProj.projBorrowsSlotData? = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          rw [ho_sub] at hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      rw [h1, List.nil_append, h2, List.append_nil, ho_sub, he_sub, List.filterMap_map, List.filterMap_map]
      clear h1 h2 hlen_lmd hlen_bmd hlen_nlm hlen_nbm hmut_tys hbor_tys
      induction (symBs.filter fun b => b.isOwned && b.τ.containsRegion r) with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.filterMap_cons, Function.comp_def, AbsProj.projLoansSlotData?,
          AbsProj.projBorrowsSlotData?] at ih ⊢
        cases giveBackDataTy? [r] b.τ <;> simp [ih]
    have hpnd_in_nil : B_main.pendingProjLoansData = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        have hnp := hno_pend p hp; cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans,
          AbsProj.isPendingProjBorrows] at hnp <;> rfl
    have hpnd_out_nil : B_main.pendingProjBorrowsData = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        have hnp := hno_pend p hp; cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans,
          AbsProj.isPendingProjBorrows] at hnp <;> rfl
    have hch_nil : B_main.childOutSlotData (initSyncResCtx (GF := GF) γOf muts A_in).edgeChildTys = [] := by
      simp [RegionAbs.childOutSlotData, initSyncResCtx, List.flatMap_eq_nil_iff]
    have hout_len : B_main.allOutSlotData.length = allIns.length := by
      rw [hallLen]
      simp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, hpnd_out_nil, List.append_nil,
        RegionAbs.allInSlotData, RegionAbs.inSlotData, hpnd_in_nil, hch_nil, List.length_append,
        List.length_map, hlen_lmd, hlen_bmd, hlen_proj]
    have hret_eq : LeanDev.ITree.Iris.wpMWith (hlc := hlc) (GF := GF) (E := Eff) M Φ_panic
        (Pure.pure allIns) Ψ = iprop(|={M}=> Ψ allIns) := by
      dsimp only [LeanDev.ITree.Iris.wpMWith]
      exact LeanDev.ITree.Iris.wpWith_ret allIns Ψ
    irevert Hwp; rw [hret_eq]; iintro Hwp; imod Hwp with HΨ
    have hdrop_eq : List.take B_main.projLoansData.length (List.drop B_main.numLoansMut allIns) =
        List.drop B_main.numLoansMut allIns := by
      rw [List.take_of_length_le]; rw [List.length_drop, hallLen]
      simp only [RegionAbs.allInSlotData, RegionAbs.inSlotData, hpnd_in_nil, hch_nil, List.append_nil,
        List.length_append, List.length_map, hlen_lmd, hlen_nlm]; omega
    have htake_out_mut : List.take B_main.numBorrowsMut (List.take B_main.allOutSlotData.length allIns) =
        List.take B_main.numLoansMut allIns := by
      rw [hout_len, List.take_length, hlen_nbm, hlen_nlm]
    have hdrop_out_proj : List.drop B_main.numBorrowsMut
        (List.take B_main.numOutSlots (List.take B_main.allOutSlotData.length allIns)) =
        List.drop B_main.numLoansMut allIns := by
      have hno : B_main.numOutSlots = B_main.allOutSlotData.length := by
        simp [RegionAbs.numOutSlots, RegionAbs.allOutSlotData, hpnd_out_nil]
      rw [hno, hout_len, List.take_length, List.take_length, hlen_nbm, hlen_nlm]
    have hpend_out_nil : List.drop B_main.numOutSlots (List.take B_main.allOutSlotData.length allIns) = [] := by
      have hno : B_main.numOutSlots = B_main.allOutSlotData.length := by
        simp [RegionAbs.numOutSlots, RegionAbs.allOutSlotData, hpnd_out_nil]
      rw [hno, hout_len, List.take_length, List.drop_length]
    have hm_rel : ∀ m ∈ muts.filter (fun m => m.ρ == r),
        L m.ℓ_out = L m.ℓ_ext ∧ (isNestedMutSlot m.τ = Bool.true → m ∈ muts) := fun m hm =>
      let ⟨hm1, hm2⟩ := List.mem_filter.mp hm
      ⟨hL_mut m hm1 ((beq_iff_eq.mp hm2).symm ▸ hne_r), fun _ => hm1⟩
    ihave Hres' := (bigSepL_filter_nestedMut_eq (hlc := hlc) (GF := GF) γOf r muts) $$ Hres
    irevert Hmut; rw [hmut_tys]; iintro Hmut
    ihave HmutStep := absMutLoanInputsNested_to_borrowOutputs hb.muts_out_nodup
      (muts.filter fun m => m.ρ == r) (List.take B_main.numLoansMut allIns) nestedIns hm_rel $$
      Hres' Hmut
    imod HmutStep with ⟨Hbm_out, Hres_out⟩
    imodintro
    iexists allIns, ((paramShrs.flatten.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext)
    isplitl []
    · ipureintro; exact ⟨by simp [NestedResCtx.childTys, initSyncResCtx, hout_len, list_map_zero_sum], hshrs_ext_nd, hf_ext_cov⟩
    iframe HΨ
    isplitl [Hbm_out]
    · rw [hbor_tys, htake_out_mut]; iexact Hbm_out
    isplitl [Hpmut]
    · rw [hdrop_out_proj]; irevert Hpmut
      rw [hdrop_eq, hlen_nlm]
      dsimp only [B_main]
      rw [absProjMutInputs_skip_nonLoans (GF := GF) hno_l,
        absProjMutOutputs_skip_nonBorrows (GF := GF) hno_b, he_sub, ho_sub]
      iapply (absProjMutInputs_to_outputs_ns hS_sub)
    isplitl []
    · rw [hpend_out_nil]; dsimp only [B_main]
      rw [absPendingProjOutputs_eq_emp_of_nonPending hno_pend rfl]; ipureintro; trivial
    isplitl [Hres_out]
    · iexact Hres_out
    isplitl []; · simp [hout_len]; iapply emp_to_absChildOutOutputs_sync; ipureintro; trivial
    isplitl []; · iapply emp_to_absChildOutShrOutputs_sync; ipureintro; trivial
    isplitl [Hshr]
    · iapply (shrTokBag_out_to_ext_ns hns_r hshrs_out_nd hshrs_ext_nd
        (fun e he => hLS_shr e (List.mem_filter.mp he).1 (hns_r e he)) hls hcov)
      iexact Hshr
    isplitl [Hpshr]
    · irevert Hpshr; dsimp only [B_main]
      rw [absProjShrInputs_skip_nonLoans (GF := GF) hno_l,
        absProjShrOutputs_skip_nonBorrows (GF := GF) hno_b, he_sub, ho_sub]
      iapply (absProjShrInputs_to_outputs_ns hS_sub)
    isplitl []; · simp [extraOutsEval]; ipureintro; trivial
    · simp [extraShrEval]; ipureintro; trivial

private theorem bigSepL_split_filter {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {α : Type _} (P : α → IProp GF) (p : α → Bool) :
    ∀ (xs : List α), (([∗list] x ∈ xs, P x) : IProp GF) ⊢
      ([∗list] x ∈ xs.filter p, P x) ∗ ([∗list] x ∈ xs.filter (fun x => !p x), P x)
  | [] => by simp only [List.filter_nil]; exact BI.emp_sep.symm.1
  | x :: xs => by
    have ih := bigSepL_split_filter P p xs
    by_cases hp : p x = Bool.true
    · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hx, Htl⟩; ihave ⟨H1, H2⟩ := ih $$ Htl
      isplitl [Hx H1]
      · isplitl [Hx]
        · iexact Hx
        · iexact H1
      · iexact H2
    · have hpf : p x = Bool.false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpf, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      iintro ⟨Hx, Htl⟩; ihave ⟨H1, H2⟩ := ih $$ Htl
      isplitl [H1]; · iexact H1
      · isplitl [Hx]
        · iexact Hx
        · iexact H2

private theorem bigSepL_partition_by_region {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (P : InitMutLeaf → IProp GF) :
    ∀ (rs : List RegionVar) (ms : List InitMutLeaf),
      rs.Nodup → (∀ m ∈ ms, m.ρ ∈ rs) →
      (([∗list] m ∈ ms, P m) : IProp GF) ⊢
        [∗list] r ∈ rs, [∗list] m ∈ ms.filter (fun m => m.ρ == r), P m
  | [], [], _, _ => .rfl
  | [], m :: _, _, hm => False.elim (List.not_mem_nil (hm m List.mem_cons_self))
  | r :: rs, ms, hnd, hm => by
    rw [List.nodup_cons] at hnd
    have hm_tl : ∀ m ∈ ms.filter (fun m => !(m.ρ == r)), m.ρ ∈ rs := fun m hmf => by
      obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hmf
      rcases List.mem_cons.mp (hm m hm1) with rfl | hr
      · simp at hm2
      · exact hr
    iintro Hms
    ihave ⟨H1, H2⟩ := bigSepL_split_filter P (fun m => m.ρ == r) ms $$ Hms
    isplitl [H1]; · iexact H1
    · ihave Htl := bigSepL_partition_by_region P rs (ms.filter fun m => !(m.ρ == r)) hnd.2 hm_tl $$ H2
      have heq_sub : ∀ r' ∈ rs, (ms.filter fun m => !(m.ρ == r)).filter (fun m => m.ρ == r') =
          ms.filter (fun m => m.ρ == r') := fun r' hr' => by
        rw [List.filter_filter]; refine List.filter_congr fun m _ => ?_
        by_cases h1 : m.ρ == r' <;> simp [h1]
        rintro rfl; exact hnd.1 (beq_iff_eq.mp h1 ▸ hr')
      clear hm hm_tl
      have hcongr : ∀ rs' : List RegionVar,
          (∀ r' ∈ rs', (ms.filter fun m => !(m.ρ == r)).filter (fun m => m.ρ == r') =
            ms.filter (fun m => m.ρ == r')) →
          (([∗list] r' ∈ rs', [∗list] m ∈ (ms.filter fun m => !(m.ρ == r)).filter (fun m => m.ρ == r'), P m) : IProp GF) ⊢
            [∗list] r' ∈ rs', [∗list] m ∈ ms.filter (fun m => m.ρ == r'), P m := by
        intro rs' hsub; induction rs' with
        | nil => exact .rfl
        | cons r' rs'' ih =>
          iintro ⟨H1, H2⟩; isplitl [H1]
          · rw [hsub r' List.mem_cons_self]; iexact H1
          · iapply (ih fun x hx => hsub x (.tail _ hx)); iexact H2
      iapply (hcongr rs heq_sub); iexact Htl

private theorem lookupRegionAbsId_mem {absIds : List AbsId} {rs : List RegionVar}
    (hlen : absIds.length = rs.length) {r : RegionVar} (hr : r ∈ rs) :
    ∃ id, lookupRegionAbsId? (absIds.zip rs) r = some id ∧ (id, r) ∈ absIds.zip rs := by
  induction absIds generalizing rs with
  | nil => cases rs <;> simp at hlen hr
  | cons a absIds ih =>
    cases rs with
    | nil => simp at hlen
    | cons r0 rs =>
      simp only [List.zip_cons_cons, lookupRegionAbsId?, List.findSome?_cons]
      by_cases he : r0 == r
      · rw [beq_iff_eq] at he; subst he; exact ⟨a, by simp, List.mem_cons_self⟩
      · have hr' : r ∈ rs := (List.mem_cons.mp hr).resolve_left fun h => he (beq_iff_eq.mpr h.symm)
        obtain ⟨id, h1, h2⟩ := ih (Nat.succ.inj hlen) hr'
        have hf : (r0 == r) = Bool.false := Bool.eq_false_iff.mpr he
        exact ⟨id, by simpa [lookupRegionAbsId?, hf] using h1, List.mem_cons_of_mem _ h2⟩

private theorem initRegionOf_mem_nested {absIds : List AbsId} {regions : List RegionVar}
    (hlen : absIds.length = regions.length) (hnd : absIds.Nodup)
    {id : AbsId} {r : RegionVar} (hm : (id, r) ∈ absIds.zip regions) :
    initRegionOf absIds regions id = some r := by
  induction absIds generalizing regions with
  | nil => cases hm
  | cons a absIds ih =>
    cases regions with
    | nil => cases hm
    | cons r0 regions =>
      rw [List.nodup_cons] at hnd
      simp only [initRegionOf, List.zip_cons_cons, List.find?_cons]
      rcases List.mem_cons.mp hm with heq | htl
      · cases heq; simp
      · have hne : a ≠ id := fun h => hnd.1 (h ▸ (List.of_mem_zip htl).1)
        have hf : (a == id) = Bool.false := beq_false_of_ne hne
        simpa [initRegionOf, hf] using ih (Nat.succ.inj hlen) hnd.2 htl

private theorem initRegionOf_none_of_not_mem {absIds : List AbsId} {regions : List RegionVar}
    {id : AbsId} (hnot : id ∉ absIds) :
    initRegionOf absIds regions id = none := by
  unfold initRegionOf
  have hf : (absIds.zip regions).find? (fun p => p.1 == id) = none :=
    List.find?_eq_none.mpr fun p hp he => hnot ((beq_iff_eq.mp he) ▸ (List.of_mem_zip hp).1)
  rw [hf]; rfl

private theorem foldAbsFrac_buildNested_eq {shrs : List InitShrLeaf} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pProjs : RegionVar → List AbsProj}
    {mVals : RegionVar → List Val} {mProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlenAbs : absIds.length = regions.length) (hlenPipe : pipeIds.length = nestedInner.length)
    (hndAll : (absIds ++ pipeIds).Nodup) (hndReg : regions.Nodup)
    (hnoStaticReg : regions.contains staticRegion = Bool.false)
    (hshrs_reg : ∀ e ∈ shrs, e.ρ ≠ staticRegion → e.ρ ∈ regions) :
    foldAbsFrac (buildNestedAbsList regions nestedInner absIds pipeIds outerOf (fun _ => [])
        pProjs mVals mProjs pipeChildTys outerEdgeTys noPureShr)
      (initFracsOut shrs absIds regions) = shrExtFullFold shrs := by
  have hndA := (List.nodup_append.mp hndAll).1
  have hdisj := (List.nodup_append.mp hndAll).2.2
  have hstep : ∀ rs : List RegionVar, rs.Nodup → (∀ r ∈ rs, r ∈ regions) →
      foldAbsFrac (rs.flatMap fun r =>
        let id_main := (lookupRegionAbsId? (absIds.zip regions) r).getD 0
        if nestedInner.contains r then
          let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
          [{ absId := id_pipe,
             regions := [r], vals := [], projs := pProjs r,
             waitsOn := (outerOf r).filterMap (lookupRegionAbsId? (absIds.zip regions)),
             edgeOutTys := [(id_main, pipeChildTys r)], noPureShr := noPureShr },
           { absId := id_main,
             regions := [r], vals := mVals r, projs := mProjs r,
             waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr }]
        else
          let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap fun r_in =>
            (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, outerEdgeTys r r_in)
          [{ absId := id_main,
             regions := [r], vals := mVals r, projs := mProjs r,
             waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr }])
        (initFracsOut shrs absIds regions) =
      shrExtFullFold (shrs.filter fun e => rs.contains e.ρ) := by
    intro rs hnd_rs hrs; induction rs with
    | nil =>
      have hf : shrs.filter (fun _ => Bool.false) = [] :=
        List.filter_eq_nil_iff.mpr fun _ _ => Bool.false_ne_true
      simp only [List.flatMap_nil, foldAbsFrac, List.contains_nil]
      rw [hf]; rfl
    | cons r rs ih =>
      rw [List.nodup_cons] at hnd_rs
      have ih' := ih hnd_rs.2 fun x hx => hrs x (.tail _ hx)
      obtain ⟨id_m, hl_m, hm_m⟩ := lookupRegionAbsId_mem hlenAbs (hrs r List.mem_cons_self)
      have hro : initRegionOf absIds regions id_m = some r := initRegionOf_mem_nested hlenAbs hndA hm_m
      have hfm : initFracsOut shrs absIds regions id_m = shrExtFullFold (shrs.filter fun e => e.ρ == r) := by
        simp [initFracsOut, hro]
      have hne_r : r ≠ staticRegion := ne_staticRegion_of_mem_regions hnoStaticReg (hrs r List.mem_cons_self)
      have hsplit : shrExtFullFold (shrs.filter fun e => (r :: rs).contains e.ρ) =
          FracMap.add (shrExtFullFold (shrs.filter fun e => e.ρ == r))
            (shrExtFullFold (shrs.filter fun e => rs.contains e.ρ)) := by
        clear ih ih' hro hfm
        have hpred : (fun e : InitShrLeaf => (r :: rs).contains e.ρ) =
            (fun e : InitShrLeaf => e.ρ == r || rs.contains e.ρ) := by
          funext e; by_cases h1 : e.ρ = r <;> by_cases h2 : e.ρ ∈ rs <;> simp [h1, h2]
        rw [hpred]
        induction shrs with
        | nil => simp [shrExtFullFold]
        | cons e es ihs =>
          have ihs' := ihs fun x hx => hshrs_reg x (.tail _ hx)
          by_cases h1 : e.ρ == r <;> by_cases h2 : rs.contains e.ρ
          · exfalso; exact hnd_rs.1 (beq_iff_eq.mp h1 ▸ List.contains_iff_mem.mp h2)
          · have hne_e : e.ρ ≠ staticRegion := (beq_iff_eq.mp h1).symm ▸ hne_r
            simp only [List.filter_cons, h1, h2, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
            rw [shrExtFullFold_cons_of_ne_static hne_e, shrExtFullFold_cons_of_ne_static hne_e,
              FracMap.add_assoc, ihs']
          · have hne_e : e.ρ ≠ staticRegion :=
              ne_staticRegion_of_mem_regions hnoStaticReg (hrs e.ρ (.tail _ (List.contains_iff_mem.mp h2)))
            simp only [List.filter_cons, h1, h2, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
            rw [shrExtFullFold_cons_of_ne_static hne_e, shrExtFullFold_cons_of_ne_static hne_e,
              ihs', ← FracMap.add_assoc, FracMap.add_comm (FracMap.single e.ℓ_ext e.q.toShrFrac),
              FracMap.add_assoc]
          · simp only [List.filter_cons, h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            exact ihs'
      simp only [List.flatMap_cons]
      rw [foldAbsFrac_append, ih', hsplit]
      by_cases hc : nestedInner.contains r
      · obtain ⟨id_p, hl_p, hm_p⟩ := lookupRegionAbsId_mem hlenPipe (List.contains_iff_mem.mp hc)
        have hp_not : id_p ∉ absIds := fun h => hdisj id_p h id_p (List.of_mem_zip hm_p).1 rfl
        have hfp : initFracsOut shrs absIds regions id_p = FracMap.empty := by
          simp [initFracsOut, initRegionOf_none_of_not_mem hp_not]
        simp only [hc, ↓reduceIte, foldAbsFrac, List.foldr_cons, List.foldr_nil, hl_p, hl_m,
          Option.getD_some, hfp, hfm, FracMap.empty_add, FracMap.add_empty]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, foldAbsFrac, List.foldr_cons, List.foldr_nil,
          hl_m, Option.getD_some, hfm, FracMap.add_empty]
  dsimp only [buildNestedAbsList]
  rw [hstep regions hndReg (fun _ h => h)]
  have hfilt_fold : ∀ (xs : List InitShrLeaf),
      (∀ e ∈ xs, e.ρ ≠ staticRegion → e.ρ ∈ regions) →
      shrExtFullFold (xs.filter fun e => regions.contains e.ρ) = shrExtFullFold xs := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      by_cases hst : (e.ρ == staticRegion) = Bool.true
      · have heq := beq_iff_eq.mp hst
        have hcf : regions.contains e.ρ = Bool.false := heq ▸ hnoStaticReg
        simp only [List.filter_cons, hcf, Bool.false_eq_true, ↓reduceIte]
        dsimp only [shrExtFullFold]
        rw [hst]; simp only [↓reduceIte]
        exact ih fun e' he' => hxs e' (.tail _ he')
      · simp only [Bool.not_eq_true] at hst
        have hne_e : e.ρ ≠ staticRegion := fun h => by rw [h, beq_self_eq_true] at hst; cases hst
        have hct : regions.contains e.ρ = Bool.true := List.contains_iff_mem.mpr (hxs e (.head _) hne_e)
        simp only [List.filter_cons, hct, ↓reduceIte]
        rw [shrExtFullFold_cons_of_ne_static hne_e, shrExtFullFold_cons_of_ne_static hne_e,
          ih fun e' he' => hxs e' (.tail _ he')]
  exact hfilt_fold shrs hshrs_reg

private theorem initNestedAbsList_own {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {fd : FunDecl}
    {absIds pipeIds : List AbsId}
    {A_ext A_out : RegionVar → List Val × List AbsProj}
    {P_ext P_out : RegionVar → List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {muts : List InitMutLeaf}
    {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundleNested fd.params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
      muts paramShrs syms symBs)
    (hlenAbs : absIds.length = fd.regions.length)
    (hlenPipe : pipeIds.length = fd.nestedInnerRegions.length)
    (hndAll : (absIds ++ pipeIds).Nodup) (hndReg : fd.regions.Nodup)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hmut_regs : ∀ m ∈ muts, m.ρ ≠ staticRegion → m.ρ ∈ fd.regions)
    (hmut_nest_ns : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.ρ ≠ staticRegion)
    (hshr_regs : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion → e.ρ ∈ fd.regions)
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    (hL_mut : ∀ m ∈ muts, m.ρ ≠ staticRegion → L m.ℓ_out = L m.ℓ_ext)
    (hLS_shr : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion → L e.ℓ_out = L e.ℓ_ext ∧ S e.ℓ_out = S e.ℓ_ext)
    (hS_eq : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ = S_sym b.σ_ext)
    {γOf : Loan → GName} {ρ : SemEnv Eff}
    (noPureShr : Bool := Bool.false)
    (hbacks : ∀ id ∈ (buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds fd.outerRegionsOfInner
        (fun _ => []) (fun r => P_ext r ++ P_out r) (fun r => (A_ext r).1 ++ (A_out r).1)
        (fun r => (A_ext r).2 ++ (A_out r).2) (fun _ => []) (fun _ _ => []) noPureShr).map RegionAbs.absId,
      ρ.getBack id = some fun vals => Pure.pure vals) :
    let shrs := paramShrs.flatten;
    let A_in := buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds fd.outerRegionsOfInner
      (fun _ => []) (fun r => P_ext r ++ P_out r) (fun r => (A_ext r).1 ++ (A_out r).1)
      (fun r => (A_ext r).2 ++ (A_out r).2) (fun _ => []) (fun _ _ => []) noPureShr;
    foldAbsFrac A_in (initFracsOut shrs absIds fd.regions) = shrExtFullFold shrs ∧
    (([∗list] m ∈ muts.filter (fun m => isNestedMutSlot m.τ),
        γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val)) ⊢
      OwnAbsListNested (GF := GF) γt E L S S_sym ρ (initSyncResCtx γOf muts A_in)
        (initFracsReq shrs absIds fd.regions) (initFracsOut shrs absIds fd.regions) A_in) := by
  intro shrs A_in
  refine ⟨foldAbsFrac_buildNested_eq hlenAbs hlenPipe hndAll hndReg hnoStaticReg hshr_regs, ?_⟩
  have hndA := (List.nodup_append.mp hndAll).1
  have hdisj := (List.nodup_append.mp hndAll).2.2
  have hmut_f_regs : ∀ m ∈ muts.filter (fun m => isNestedMutSlot m.τ), m.ρ ∈ fd.regions :=
    fun m hm =>
      let ⟨hm1, hm2⟩ := List.mem_filter.mp hm
      hmut_regs m hm1 (hmut_nest_ns m hm1 hm2)
  have hpart := bigSepL_partition_by_region (fun m => (γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val) : IProp GF))
    fd.regions (muts.filter fun m => isNestedMutSlot m.τ) hndReg hmut_f_regs
  iintro Hauths
  ihave Hparts := hpart $$ Hauths
  have hstep : ∀ rs : List RegionVar, (∀ r ∈ rs, r ∈ fd.regions) →
      (∀ id ∈ (rs.flatMap fun r =>
        let id_main := (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0
        if fd.nestedInnerRegions.contains r then
          let id_pipe := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r).getD 0
          [{ absId := id_pipe,
             regions := [r], vals := [], projs := P_ext r ++ P_out r,
             waitsOn := (fd.outerRegionsOfInner r).filterMap (lookupRegionAbsId? (absIds.zip fd.regions)),
             edgeOutTys := [(id_main, [])], noPureShr := noPureShr },
           { absId := id_main,
             regions := [r], vals := (A_ext r).1 ++ (A_out r).1, projs := (A_ext r).2 ++ (A_out r).2,
             waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr }]
        else
          let outEdges := (fd.nestedInnerRegions.filter (fun r_in => (fd.outerRegionsOfInner r_in).contains r)).filterMap fun r_in =>
            (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe => (id_pipe, [])
          [{ absId := id_main,
             regions := [r], vals := (A_ext r).1 ++ (A_out r).1, projs := (A_ext r).2 ++ (A_out r).2,
             waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr }]).map RegionAbs.absId,
        ρ.getBack id = some fun vals => Pure.pure vals) →
      (([∗list] r ∈ rs, [∗list] m ∈ (muts.filter fun m => isNestedMutSlot m.τ).filter (fun m => m.ρ == r),
        γOf m.ℓ_ext ↪●MAP (∅ : LLBC.Iris.RtStateF LLBC.Val)) : IProp GF) ⊢
      OwnAbsListNested (GF := GF) γt E L S S_sym ρ (initSyncResCtx γOf muts A_in)
        (initFracsReq shrs absIds fd.regions) (initFracsOut shrs absIds fd.regions)
        (rs.flatMap fun r =>
          let id_main := (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0
          if fd.nestedInnerRegions.contains r then
            let id_pipe := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r).getD 0
            [{ absId := id_pipe,
               regions := [r], vals := [], projs := P_ext r ++ P_out r,
               waitsOn := (fd.outerRegionsOfInner r).filterMap (lookupRegionAbsId? (absIds.zip fd.regions)),
               edgeOutTys := [(id_main, [])], noPureShr := noPureShr },
             { absId := id_main,
               regions := [r], vals := (A_ext r).1 ++ (A_out r).1, projs := (A_ext r).2 ++ (A_out r).2,
               waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr }]
          else
            let outEdges := (fd.nestedInnerRegions.filter (fun r_in => (fd.outerRegionsOfInner r_in).contains r)).filterMap fun r_in =>
              (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe => (id_pipe, [])
            [{ absId := id_main,
               regions := [r], vals := (A_ext r).1 ++ (A_out r).1, projs := (A_ext r).2 ++ (A_out r).2,
               waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr }]) := by
    intro rs hrs hbk
    induction rs with
    | nil => simp [OwnAbsListNested]
    | cons r rs ih =>
      have hr0 := hrs r List.mem_cons_self
      have hne_r : r ≠ staticRegion := ne_staticRegion_of_mem_regions hnoStaticReg hr0
      obtain ⟨id_m, hl_m, hm_m⟩ := lookupRegionAbsId_mem hlenAbs hr0
      have hro : initRegionOf absIds fd.regions id_m = some r := initRegionOf_mem_nested hlenAbs hndA hm_m
      have hreq_m : initFracsReq shrs absIds fd.regions id_m = shrOutFullFold (shrs.filter fun e => e.ρ == r) := by
        simp [initFracsReq, hro]
      have hout_m : initFracsOut shrs absIds fd.regions id_m = shrExtFullFold (shrs.filter fun e => e.ρ == r) := by
        simp [initFracsOut, hro]
      iintro ⟨Hr, Hrs⟩
      ihave htl := ih (fun x hx => hrs x (.tail _ hx)) (fun id hid => hbk id (by
        simp only [List.flatMap_cons, List.map_append, List.mem_append]; exact .inr hid)) $$ Hrs
      have hfilt_eq : (muts.filter fun m => isNestedMutSlot m.τ).filter (fun m => m.ρ == r) =
          muts.filter (fun m => isNestedMutSlot m.τ && (m.ρ == r)) := by
        rw [List.filter_filter]; exact List.filter_congr fun m _ => Bool.and_comm _ _
      rw [hfilt_eq] at *
      simp only [List.flatMap_cons]
      by_cases hc : fd.nestedInnerRegions.contains r
      · obtain ⟨id_p, hl_p, hm_p⟩ := lookupRegionAbsId_mem hlenPipe (List.contains_iff_mem.mp hc)
        have hp_not : id_p ∉ absIds := fun h => hdisj id_p h id_p (List.of_mem_zip hm_p).1 rfl
        have hreq_p : initFracsReq shrs absIds fd.regions id_p = FracMap.empty := by
          simp [initFracsReq, initRegionOf_none_of_not_mem hp_not]
        have hout_p : initFracsOut shrs absIds fd.regions id_p = FracMap.empty := by
          simp [initFracsOut, initRegionOf_none_of_not_mem hp_not]
        have hb_p : ρ.getBack id_p = some fun vals => Pure.pure vals :=
          hbk id_p (List.mem_map.mpr ⟨{
            absId := id_p, regions := [r], vals := [], projs := P_ext r ++ P_out r,
            waitsOn := (fd.outerRegionsOfInner r).filterMap (lookupRegionAbsId? (absIds.zip fd.regions)),
            edgeOutTys := [(id_m, [])], noPureShr := noPureShr },
            List.mem_flatMap.mpr ⟨r, List.mem_cons_self, by simp [hl_p, hl_m, List.contains_iff_mem.mp hc]⟩, rfl⟩)
        have hb_m : ρ.getBack id_m = some fun vals => Pure.pure vals :=
          hbk id_m (List.mem_map.mpr ⟨{
            absId := id_m, regions := [r], vals := (A_ext r).1 ++ (A_out r).1,
            projs := (A_ext r).2 ++ (A_out r).2,
            waitsOn := [id_p], edgeOutTys := [], noPureShr := noPureShr },
            List.mem_flatMap.mpr ⟨r, List.mem_cons_self, by simp [hl_p, hl_m, List.contains_iff_mem.mp hc]⟩, rfl⟩)
        simp only [hc, ↓reduceIte, hl_p, hl_m, Option.getD_some, List.cons_append, List.nil_append]
        dsimp only [OwnAbsListNested]
        isplitl []
        · rw [hreq_p, hout_p]; iapply (initNested_pipe_entry hb hne_r hb_p A_in [(id_m, [])] noPureShr)
        · isplitl [Hr]
          · rw [hreq_m, hout_m]; iapply (initNested_main_entry hb hL_mut hLS_shr hS_eq hne_r hb_m A_in [] noPureShr); iexact Hr
          · iexact htl
      · have hnc : r ∉ fd.nestedInnerRegions := fun h => hc (List.contains_iff_mem.mpr h)
        let outEdges := (fd.nestedInnerRegions.filter (fun r_in => (fd.outerRegionsOfInner r_in).contains r)).filterMap fun r_in =>
          (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe => (id_pipe, ([] : List DataTy))
        have hb_m : ρ.getBack id_m = some fun vals => Pure.pure vals :=
          hbk id_m (List.mem_map.mpr ⟨{
            absId := id_m, regions := [r], vals := (A_ext r).1 ++ (A_out r).1,
            projs := (A_ext r).2 ++ (A_out r).2, waitsOn := [],
            edgeOutTys := outEdges, noPureShr := noPureShr },
            List.mem_flatMap.mpr ⟨r, List.mem_cons_self, by simp [hl_m, hnc, outEdges]⟩, rfl⟩)
        simp only [hc, Bool.false_eq_true, ↓reduceIte, hl_m, Option.getD_some, List.cons_append,
          List.nil_append]
        dsimp only [OwnAbsListNested]
        isplitl [Hr]
        · rw [hreq_m, hout_m]; iapply (initNested_main_entry hb hL_mut hLS_shr hS_eq hne_r hb_m A_in outEdges noPureShr); iexact Hr
        · iexact htl
  ihave Hres := (hstep fd.regions (fun _ h => h) (by dsimp only [A_in, buildNestedAbsList] at hbacks; exact hbacks)) $$ Hparts
  have h_eq :
      OwnAbsListNested (GF := GF) γt E L S S_sym ρ (initSyncResCtx γOf muts A_in)
        (initFracsReq shrs absIds fd.regions) (initFracsOut shrs absIds fd.regions)
        (fd.regions.flatMap fun r =>
          let id_main := (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0
          if fd.nestedInnerRegions.contains r then
            let id_pipe := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r).getD 0
            [{ absId := id_pipe,
               regions := [r], vals := [], projs := P_ext r ++ P_out r,
               waitsOn := (fd.outerRegionsOfInner r).filterMap (lookupRegionAbsId? (absIds.zip fd.regions)),
               edgeOutTys := [(id_main, [])], noPureShr := noPureShr },
             { absId := id_main,
               regions := [r], vals := (A_ext r).1 ++ (A_out r).1, projs := (A_ext r).2 ++ (A_out r).2,
               waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr }]
          else
            let outEdges := (fd.nestedInnerRegions.filter (fun r_in => (fd.outerRegionsOfInner r_in).contains r)).filterMap fun r_in =>
              (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe => (id_pipe, [])
            [{ absId := id_main,
               regions := [r], vals := (A_ext r).1 ++ (A_out r).1, projs := (A_ext r).2 ++ (A_out r).2,
               waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr }]) =
      OwnAbsListNested (GF := GF) γt E L S S_sym ρ (initSyncResCtx γOf muts A_in)
        (initFracsReq shrs absIds fd.regions) (initFracsOut shrs absIds fd.regions) A_in := rfl
  irevert Hres; rw [h_eq]; iintro Hres'; iexact Hres'

private theorem find?_eq_some_of_nodup {α : Type _} (key : α → Loan) {x : α} :
    ∀ (xs : List α), (xs.map key).Nodup → x ∈ xs →
      xs.find? (fun y => key y == key x) = some x
  | [], _, h => nomatch h
  | y :: ys, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · simp
    · have hne : key y ≠ key x := fun h => hnd.1 (h ▸ List.mem_map_of_mem htl)
      simp [beq_false_of_ne hne, find?_eq_some_of_nodup key ys hnd.2 htl]

private theorem find?_eq_none_of_ne {α : Type _} (key : α → Loan) {xs : List α} {ℓ : Loan}
    (hne : ∀ x ∈ xs, key x ≠ ℓ) : xs.find? (fun x => key x == ℓ) = none :=
  List.find?_eq_none.mpr fun x hx h => hne x hx (beq_iff_eq.mp h)

private theorem initParamsBundleNested_disj_ext_out {params : List (Var × Ty)}
    {A_ext A_out : RegionVar → List Val × List AbsProj}
    {P_ext P_out : RegionVar → List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {muts : List InitMutLeaf}
    {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundleNested params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
      muts paramShrs syms symBs)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ) :
    (∀ m ∈ muts, ∀ m' ∈ muts, m.ℓ_ext ≠ m'.ℓ_out) ∧
    (∀ e ∈ paramShrs.flatten, ∀ e' ∈ paramShrs.flatten, e.ℓ_ext ≠ e'.ℓ_out) ∧
    (∀ m ∈ muts, ∀ e ∈ paramShrs.flatten, m.ℓ_ext ≠ e.ℓ_out ∧ e.ℓ_ext ≠ m.ℓ_out) := by
  have hm_ext : ∀ m ∈ muts, AbsMap.containsLoan A_ext m.ℓ_ext := fun m hm =>
    ⟨m.ρ, .inl ⟨.borrowMut m.ℓ_ext (.ignored m.τ),
      (hb.ext_mem m.ρ (.borrowMut m.ℓ_ext (.ignored m.τ))).mpr (.inr ⟨m, hm, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have hm_out : ∀ m ∈ muts, AbsMap.containsLoan A_out m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ,
      (hb.out_mem m.ρ (.loanMut m.ℓ_out m.τ)).mpr (.inr ⟨m, hm, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have he_ext : ∀ e ∈ paramShrs.flatten, AbsMap.containsLoan A_ext e.ℓ_ext := fun e he =>
    ⟨e.ρ, .inl ⟨.borrowShr e.ℓ_ext e.τ,
      (hb.ext_mem e.ρ (.borrowShr e.ℓ_ext e.τ)).mpr (.inl ⟨e, he, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have he_out : ∀ e ∈ paramShrs.flatten, AbsMap.containsLoan A_out e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in,
      (hb.out_mem e.ρ (.loanShr e.ℓ_out e.v_in)).mpr (.inl ⟨e, he, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  refine ⟨fun m hm m' hm' h => hdisjExt m.ℓ_ext (hm_ext m hm) (h ▸ hm_out m' hm'),
    fun e he e' he' h => hdisjExt e.ℓ_ext (he_ext e he) (h ▸ he_out e' he'),
    fun m hm e he => ⟨fun h => hdisjExt m.ℓ_ext (hm_ext m hm) (h ▸ he_out e he),
      fun h => hdisjExt e.ℓ_ext (he_ext e he) (h ▸ hm_out m hm)⟩⟩

private theorem initParamsBundleNested_maps_agree {params : List (Var × Ty)}
    {A_ext A_out : RegionVar → List Val × List AbsProj}
    {P_ext P_out : RegionVar → List AbsProj} {paramVals : List Val}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {muts : List InitMutLeaf}
    {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundleNested params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
      muts paramShrs syms symBs)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ) :
    (∀ m ∈ muts, initLoanMap muts paramShrs.flatten m.ℓ_out = m.ℓ_pl ∧
      initLoanMap muts paramShrs.flatten m.ℓ_ext = m.ℓ_pl ∧
      (m.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl) ∧
      initLoanExt muts paramShrs.flatten m.ℓ_out = none) ∧
    (∀ e ∈ paramShrs.flatten, initLoanMap muts paramShrs.flatten e.ℓ_out = e.ℓ_pl ∧
      initLoanMap muts paramShrs.flatten e.ℓ_ext = e.ℓ_pl ∧
      (e.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl) ∧
      initLoanExt muts paramShrs.flatten e.ℓ_out = none ∧
      initShrCtxStatic paramShrs.flatten e.ℓ_out = some (e.u_pl, e.hv) ∧
      (e.ρ ≠ staticRegion → initShrCtxStatic paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv)) ∧
      (e.ρ ≠ staticRegion → initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv)) ∧
      initShrExt paramShrs.flatten e.ℓ_out = none) := by
  obtain ⟨hmm, hee, hme⟩ := initParamsBundleNested_disj_ext_out hb hdisjExt
  refine ⟨fun m hm => ?_, fun e he => ?_⟩
  · have hm_ext := find?_eq_some_of_nodup InitMutLeaf.ℓ_ext muts hb.muts_ext_nodup hm
    have hm_out := find?_eq_some_of_nodup InitMutLeaf.ℓ_out muts hb.muts_out_nodup hm
    have hn_m_ext := find?_eq_none_of_ne InitMutLeaf.ℓ_ext (fun m' hm' h => hmm m' hm' m hm h)
    have hn_s_ext := find?_eq_none_of_ne InitShrLeaf.ℓ_ext (fun e' he' h => (hme m hm e' he').2 h)
    have hfn_m_ext := list_find?_filter_eq_none_of_find?_none (fun x : InitMutLeaf => x.ρ != staticRegion) _ hn_m_ext
    have hfn_s_ext := list_find?_filter_eq_none_of_find?_none (fun x : InitShrLeaf => x.ρ != staticRegion) _ hn_s_ext
    have hlext_e : m.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl := fun hne => by
      dsimp only [initLoanExt]
      rw [list_find?_filter_key_unique (fun x : InitMutLeaf => x.ρ != staticRegion) InitMutLeaf.ℓ_ext hb.muts_ext_nodup hm,
        bne_iff_ne.mpr hne]; rfl
    have hlext_o : initLoanExt muts paramShrs.flatten m.ℓ_out = none := by
      dsimp only [initLoanExt]; rw [hfn_m_ext, hfn_s_ext]; rfl
    refine ⟨?_, ?_, hlext_e, hlext_o⟩
    · dsimp only [initLoanMap]; rw [hn_m_ext, hn_s_ext, hm_out]
    · dsimp only [initLoanMap]; rw [hm_ext]
  · have he_ext := find?_eq_some_of_nodup InitShrLeaf.ℓ_ext paramShrs.flatten hb.shrs_ext_nodup he
    have he_out := find?_eq_some_of_nodup InitShrLeaf.ℓ_out paramShrs.flatten hb.shrs_out_nodup he
    have hn_m_ext := find?_eq_none_of_ne InitMutLeaf.ℓ_ext (fun m' hm' h => (hme m' hm' e he).1 h)
    have hn_m_out := find?_eq_none_of_ne InitMutLeaf.ℓ_out (fun m' hm' h => hb.out_mut_shr_disj m' hm' e he h)
    have hn_s_ext := find?_eq_none_of_ne InitShrLeaf.ℓ_ext (fun e' he' h => hee e' he' e he h)
    have hn_m_ee := find?_eq_none_of_ne InitMutLeaf.ℓ_ext (fun m' hm' h => hb.ext_mut_shr_disj m' hm' e he h)
    have hfn_m_ext := list_find?_filter_eq_none_of_find?_none (fun x : InitMutLeaf => x.ρ != staticRegion) _ hn_m_ext
    have hfn_s_ext := list_find?_filter_eq_none_of_find?_none (fun x : InitShrLeaf => x.ρ != staticRegion) _ hn_s_ext
    have hfn_m_ee := list_find?_filter_eq_none_of_find?_none (fun x : InitMutLeaf => x.ρ != staticRegion) _ hn_m_ee
    have hlext_e : e.ρ ≠ staticRegion → initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl := fun hne => by
      dsimp only [initLoanExt]
      rw [hfn_m_ee,
        list_find?_filter_key_unique (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he,
        bne_iff_ne.mpr hne]; rfl
    have hlext_o : initLoanExt muts paramShrs.flatten e.ℓ_out = none := by
      dsimp only [initLoanExt]; rw [hfn_m_ext, hfn_s_ext]; rfl
    have hsext_e : e.ρ ≠ staticRegion → initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv) := fun hne => by
      dsimp only [initShrExt]
      rw [list_find?_filter_key_unique (fun x : InitShrLeaf => x.ρ != staticRegion) InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he,
        bne_iff_ne.mpr hne]; rfl
    have hsext_o : initShrExt paramShrs.flatten e.ℓ_out = none := by
      dsimp only [initShrExt]; rw [hfn_s_ext]; rfl
    refine ⟨?_, ?_, hlext_e, hlext_o, ?_, ?_, hsext_e, hsext_o⟩
    · dsimp only [initLoanMap]; rw [hn_m_ext, hn_s_ext, hn_m_out, he_out]
    · dsimp only [initLoanMap]; rw [hn_m_ee, he_ext]
    · dsimp only [initShrCtxStatic]; rw [hsext_o, he_out]; rfl
    · intro hne; dsimp only [initShrCtxStatic]; rw [hsext_e hne]

private theorem vars_initSymsEnv {Eff : LeanDev.ITree.Effect.{0}} (paramVals : List Val)
    (arg_hvs : List DataVal) (As : List RegionAbs) (ρ : SemEnv Eff) :
    (initSymsEnv paramVals arg_hvs As ρ).vars =
      (paramVals.zip arg_hvs).foldl
        (fun acc x => bindValSymsData (Val.expandShrLoans As x.1) x.2 acc) ρ.vars := by
  dsimp only [initSymsEnv]
  generalize paramVals.zip arg_hvs = pairs
  induction pairs generalizing ρ with
  | nil => rfl
  | cons _ _ ih => dsimp only [List.foldl_cons]; rw [ih]; rfl

theorem initSym_rho0_props_nested {params : List (Var × Ty)} {Eff : LeanDev.ITree.Effect.{0}}
    {fd : FunDecl}
    {A_ext A_out : RegionVar → List Val × List AbsProj} {P_ext P_out : RegionVar → List AbsProj}
    {paramVals : List Val} {As : List RegionAbs}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {muts : List InitMutLeaf}
    {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundleNested params A_ext P_ext paramVals A_out P_out arg_llbcs arg_hvs shrArgs
      muts paramShrs syms symBs)
    (hnd_p : (fd.params.map Prod.fst).Nodup) (hh_len : arg_hvs.length = fd.params.length)
    (hnd_As : (As.map RegionAbs.absId).Nodup)
    (hexp : ∀ e ∈ paramShrs.flatten,
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in) :
    have ρ₀ := initSymEnv (E := Eff) fd (As.map RegionAbs.absId) paramVals As arg_hvs
    (∀ s ∈ syms, ρ₀.getVar (.sym s.σ) = some s.hv) ∧
      (∀ A ∈ As, A.isStatic = Bool.false → ρ₀.getBack A.absId = some fun vals => Pure.pure vals) ∧
      (∀ A ∈ As, A.isStatic = Bool.true → ρ₀.getBack A.absId = some fun _ => Pure.pure []) ∧
      List.Forall₂ (fun x hv => ρ₀.getVar (.prog x) = some hv) (fd.params.map Prod.fst) arg_hvs := by
  have hbind := hb.bind_syms As (initParamsEnv (E := Eff) (fd.params.map Prod.fst) arg_hvs).vars hexp
  refine ⟨fun s hs => ?_,
    fun A hA hns => getBack_initSymEnv_nonStatic_of_nodup fd paramVals As arg_hvs hnd_As hA hns,
    fun A hA hst => getBack_initSymEnv_static_of_nodup fd paramVals As arg_hvs hnd_As hA hst, ?_⟩
  · dsimp only [initSymEnv]
    change (initAbsEnv (As.map RegionAbs.absId) As (initSymsEnv paramVals arg_hvs As
      (initParamsEnv (fd.params.map Prod.fst) arg_hvs))).vars.lookup? (.sym s.σ) = some s.hv
    have hvars_abs : ∀ (ids : List AbsId) (ρ : SemEnv Eff), (initAbsEnv ids As ρ).vars = ρ.vars := fun ids ρ => by
      dsimp only [initAbsEnv]
      induction ids generalizing ρ with
      | nil => rfl
      | cons _ _ ih => exact ih _
    rw [hvars_abs, vars_initSymsEnv]
    exact hbind.1 s hs
  · have hstep_fa : ∀ (xs : List Var) (dvs : List DataVal),
        dvs.length = xs.length →
        (∀ (j : Nat) x dv, xs[j]? = some x → dvs[j]? = some dv →
          (initSymEnv (E := Eff) fd (As.map RegionAbs.absId) paramVals As arg_hvs).getVar (.prog x) = some dv) →
        List.Forall₂ (fun x hv =>
          (initSymEnv (E := Eff) fd (As.map RegionAbs.absId) paramVals As arg_hvs).getVar (.prog x) = some hv) xs dvs := by
      intro xs; induction xs with
      | nil => intro dvs hlen _; cases dvs with | nil => exact .nil | cons _ _ => simp at hlen
      | cons x xs ih =>
        intro dvs hlen hget
        cases dvs with
        | nil => simp at hlen
        | cons dv dvs =>
          refine .cons (hget 0 x dv rfl rfl) (ih dvs (Nat.succ.inj hlen) fun j x' dv' hx hd => ?_)
          exact hget (j + 1) x' dv' (by simpa using hx) (by simpa using hd)
    exact hstep_fa (fd.params.map Prod.fst) arg_hvs (by simp [hh_len]) fun j x dv hx hd => by
      have hx' : ∃ τ, fd.params[j]? = some (x, τ) := by
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨⟨x', τ⟩, hfj, hxeq⟩ := hx; subst hxeq; exact ⟨τ, hfj⟩
      obtain ⟨τ, hfj⟩ := hx'
      exact getVar_initSymEnv_prog fd (As.map RegionAbs.absId) paramVals As arg_hvs hnd_p hfj hd

private theorem initExtern_vals_mem_allRegions {Ω : State} {τ : Ty}
    {A : RegionVar → List Val × List AbsProj}
    (h : InitExtern Ω τ A) {r : RegionVar} {w : Val} (hw : w ∈ (A r).1) :
    r ∈ τ.allRegions := by
  induction h with
  | symbolic _ => simp at hw
  | pair _ _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact List.mem_append_left _ (ih₀ hw₀)
    · exact List.mem_append_right _ (ih₁ hw₁)
  | @shared ρ τ' _ _ _ | @sharedOpaque ρ τ' _ _ _ _ _ | @«mut» ρ τ' _ _ _ =>
    dsimp only at hw; split at hw
    · simp only [List.mem_singleton] at hw; subst hw
      rename_i h; rw [beq_iff_eq.mp h]; exact List.mem_cons_self
    · simp at hw
  | @sharedUnfold ρ _ _ _ _ _ _ _ _ ih =>
    rcases List.mem_append.mp hw with hw_hd | hw_tl
    · split at hw_hd
      · simp only [List.mem_singleton] at hw_hd; subst hw_hd
        rename_i h; rw [beq_iff_eq.mp h]; exact List.mem_cons_self
      · simp at hw_hd
    · exact List.mem_cons_of_mem ρ (ih hw_tl)
  | symProj _ _ _ _ =>
    dsimp only at hw; split at hw <;> simp at hw

private theorem initExternNested_vals_mem_allRegions {Ω : State} {τ : Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : InitExternNested Ω τ A_main A_pipe) {r : RegionVar} {w : Val} (hw : w ∈ (A_main r).1) :
    r ∈ τ.allRegions := by
  induction h with
  | base h0 => exact initExtern_vals_mem_allRegions h0 hw
  | pair h₀ h₁ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact List.mem_append_left _ (ih₀ hw₀)
    · exact List.mem_append_right _ (ih₁ hw₁)
  | @refMutNested ρ' τ_in _ _ _ _ _ _ _ _ =>
    dsimp only at hw; split at hw
    · simp only [List.mem_singleton] at hw; subst hw
      rename_i h; rw [beq_iff_eq.mp h]; exact List.mem_cons_self
    · simp at hw

private theorem initExternNestedList_vals_mem_allRegions {Ω : State} {τs : List Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : InitExternNestedList Ω τs A_main A_pipe) {r : RegionVar} {w : Val} (hw : w ∈ (A_main r).1) :
    ∃ τ ∈ τs, r ∈ τ.allRegions := by
  induction h with
  | nil => simp at hw
  | cons hh _ _ _ ih =>
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact ⟨_, List.mem_cons_self, initExternNested_vals_mem_allRegions hh hw₀⟩
    · obtain ⟨τ, hτ, hr⟩ := ih hw₁; exact ⟨τ, .tail _ hτ, hr⟩

private theorem projOutputNested_valLiveAgree_expandShrLoans {Ω : State} {τ : Ty} {v_param : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {v_llbc : LLBC.Val} {hv : DataVal} (As : List RegionAbs)
    (hout : ProjOutputNested Ω τ v_param A_out P_out) (htm : TyMatchesLLBC τ v_llbc hv)
    (hshr_ok : ∀ r ℓ u, Val.loanShr ℓ u ∈ (A_out r).1 →
      (∃ A ∈ As, ∃ z ∈ A.vals, z.containsLoanShr ℓ = Bool.true) ∧
      (∀ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w → w = u)) :
    ValLiveAgreeData (Val.expandShrLoans As v_param) hv hv := by
  induction hout generalizing v_llbc hv with
  | base h0 => exact projOutput_valLiveAgree_expandShrLoans_ns As h0 htm hshr_ok
  | pair h₀ h₁ _ ih₀ ih₁ =>
    rw [Val.expandShrLoans_pair]
    cases htm with
    | plain hnb hop =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      cases hop with
      | pair hop₀ hop₁ =>
        exact .pair
          (ih₀ (.plain hnb.1 hop₀) (fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_left _ hm)))
          (ih₁ (.plain hnb.2 hop₁) (fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_right _ hm)))
    | pair htm₀ htm₁ =>
      exact .pair
        (ih₀ htm₀ (fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_left _ hm)))
        (ih₁ htm₁ (fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_right _ hm)))
  | refMutNested _ _ _ _ _ =>
    rw [Val.expandShrLoans_borrowMut, Val.expandShrLoans_symB]
    exact .borrowMut _ (.symB _ _ _)

private theorem projOutputNestedList_valLiveAgree_expandShrLoans {Ω : State} {τs : List Ty}
    {vs : List Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {llbcs : List LLBC.Val} {hvs : List DataVal} (As : List RegionAbs)
    (hout : ProjOutputNestedList Ω τs vs A_out P_out)
    (hlen_l : llbcs.length = τs.length) (hlen_h : hvs.length = τs.length)
    (htm : List.Forall₂ (fun τ q => TyMatchesLLBC τ q.1 q.2) τs (llbcs.zip hvs))
    (hshr_ok : ∀ r ℓ u, Val.loanShr ℓ u ∈ (A_out r).1 →
      (∃ A ∈ As, ∃ z ∈ A.vals, z.containsLoanShr ℓ = Bool.true) ∧
      (∀ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w → w = u)) :
    List.Forall₂ (fun v hv => ValLiveAgreeData (Val.expandShrLoans As v) hv hv) vs hvs := by
  induction hout generalizing llbcs hvs with
  | nil =>
    cases hvs with
    | nil => exact .nil
    | cons _ _ => simp at hlen_h
  | cons hh _ _ ih =>
    cases llbcs with
    | nil => simp at hlen_l
    | cons l ls =>
      cases hvs with
      | nil => simp at hlen_h
      | cons d ds =>
        simp only [List.zip_cons_cons] at htm
        cases htm with
        | cons htm₀ htm_tl =>
          exact .cons
            (projOutputNested_valLiveAgree_expandShrLoans As hh htm₀
              (fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_left _ hm)))
            (ih (Nat.succ.inj hlen_l) (Nat.succ.inj hlen_h) htm_tl
              (fun r ℓ u hm => hshr_ok r ℓ u (List.mem_append_right _ hm)))

private theorem tyMatchesLLBC_dataValHasTy_nested {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBC τ v_llbc hv) (hsm : ShrTokMatch xs (llbcShrLeavesNested τ v_llbc hv)) :
    DataValHasTy hv (eraseTyData τ) := by
  induction htm generalizing xs with
  | plain _ hp => exact hp.valHasType
  | pair _ _ ih₀ ih₁ =>
    dsimp only [llbcShrLeavesNested] at hsm
    obtain ⟨xs₀, xs₁, _, hsm₀, hsm₁⟩ := hsm.split_append
    exact .pair (ih₀ hsm₀) (ih₁ hsm₁)
  | «mut» _ hp => exact hp.valHasType
  | @shr ρ τ₀ ℓ hv₀ hnb =>
    dsimp only [llbcShrLeavesNested] at hsm
    cases xs with
    | nil => simp at hsm
    | cons x xs' =>
      rw [ShrTokMatch_cons_cons] at hsm
      obtain ⟨_, _, hval, _⟩ := hsm
      simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hval
      exact hval.valHasType
  | left _ _ ih => exact .inl (ih hsm)
  | right _ _ ih => exact .inr (ih hsm)
  | @adt s s_llbc mv ownAux vs hbor heq hmv hlen =>
    exact (SymTyMatchesOwn.adt (ownAux := ownAux) heq hmv hlen (fun h => by rw [h] at hbor; cases hbor)).valHasType
  | mutProj _ _ hm => exact hm.valHasType
  | shrProj _ _ hd => exact hd

private theorem forall₂_dataValHasTy_of_tyMatchesLLBC_nested {ps : List (Var × Ty)}
    {vls : List LLBC.Val} {hvs : List DataVal}
    {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hlen_l : vls.length = ps.length) (hlen_h : hvs.length = ps.length)
    (htm : List.Forall₂ (fun p q => TyMatchesLLBC p.2 q.1 q.2) ps (vls.zip hvs))
    (hsm : ShrTokMatch xs (List.flatMap (fun q => llbcShrLeavesNested q.1.2 q.2.1 q.2.2)
      (ps.zip (vls.zip hvs)))) :
    List.Forall₂ (fun τ dv => DataValHasTy dv (eraseTyData τ)) (ps.map Prod.snd) hvs := by
  induction ps generalizing vls hvs xs with
  | nil =>
    cases vls <;> cases hvs <;> simp at hlen_l hlen_h; exact .nil
  | cons p ps ih =>
    cases vls with
    | nil => simp at hlen_l
    | cons vl vls =>
      cases hvs with
      | nil => simp at hlen_h
      | cons hv hvs =>
        simp only [List.zip_cons_cons, List.flatMap_cons] at htm hsm
        cases htm with
        | cons htm₀ htm_tl =>
          obtain ⟨xs₀, xs₁, _, hsm₀, hsm₁⟩ := hsm.split_append
          exact .cons (tyMatchesLLBC_dataValHasTy_nested htm₀ hsm₀)
            (ih (Nat.succ.inj hlen_l) (Nat.succ.inj hlen_h) htm_tl hsm₁)

private theorem projOutputNestedList_val_no_props {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputNestedList Ω τs vs A P) :
    ∀ v ∈ vs, ∀ ℓ, v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false ∧
      v.findSharedLoan? ℓ = none := by
  have hpo : ∀ {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → ∀ ℓ,
        v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false ∧ v.findSharedLoan? ℓ = none := by
    intro Ω τ v A h0; induction h0 with
    | symbolic _ | symProj _ _ _ _ => intro _; simp [Val.containsLoanShr, Val.containsLoanMut, Val.findSharedLoan?]
    | «mut» _ _ => intro _; simp [Val.containsLoanShr, Val.containsLoanMut, Val.findSharedLoan?]
    | shared _ _ _ _ _ | sharedUnfold _ _ _ _ _ => intro _; simp [Val.containsLoanShr, Val.containsLoanMut, Val.findSharedLoan?]
    | pair _ _ _ ih₀ ih₁ =>
      intro ℓ; obtain ⟨a₀, b₀, c₀⟩ := ih₀ ℓ; obtain ⟨a₁, b₁, c₁⟩ := ih₁ ℓ
      simp [Val.containsLoanShr, Val.containsLoanMut, Val.findSharedLoan?, a₀, a₁, b₀, b₁, c₀, c₁]
  have hpon : ∀ {Ω : State} {τ : Ty} {v : Val}
      {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputNested Ω τ v A P → ∀ ℓ,
        v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false ∧ v.findSharedLoan? ℓ = none := by
    intro Ω τ v A P h0; induction h0 with
    | base h1 => exact hpo h1
    | pair _ _ _ ih₀ ih₁ =>
      intro ℓ; obtain ⟨a₀, b₀, c₀⟩ := ih₀ ℓ; obtain ⟨a₁, b₁, c₁⟩ := ih₁ ℓ
      simp [Val.containsLoanShr, Val.containsLoanMut, Val.findSharedLoan?, a₀, a₁, b₀, b₁, c₀, c₁]
    | refMutNested _ _ _ _ _ => intro _; simp [Val.containsLoanShr, Val.containsLoanMut, Val.findSharedLoan?]
  induction h with
  | nil => intro _ hv; simp at hv
  | cons hh _ _ ih =>
    intro v hv ℓ; rcases List.mem_cons.mp hv with rfl | hv_tl
    · exact hpon hh ℓ
    · exact ih v hv_tl ℓ

private theorem lookupRegionAbsId?_mem_pair {absIds : List AbsId} {rs : List RegionVar}
    {r : RegionVar} {id : AbsId}
    (h : lookupRegionAbsId? (absIds.zip rs) r = some id) :
    (id, r) ∈ absIds.zip rs := by
  obtain ⟨_, p, _, hp_eq, hif, _⟩ := List.findSome?_eq_some_iff.mp h
  have hp : p ∈ absIds.zip rs := hp_eq ▸ List.mem_append_right _ List.mem_cons_self
  rcases p with ⟨id', r'⟩
  by_cases heq : r' == r <;> simp [heq] at hif
  rcases hif with rfl; rw [beq_iff_eq] at heq; subst heq; exact hp

private theorem zip_inj_snd_of_nodup_fst {α β : Type _} {xs : List α} {ys : List β}
    (hnd : xs.Nodup) {a : α} {b₁ b₂ : β}
    (h₁ : (a, b₁) ∈ xs.zip ys) (h₂ : (a, b₂) ∈ xs.zip ys) : b₁ = b₂ := by
  induction xs generalizing ys with
  | nil => simp at h₁
  | cons x xs ih =>
    cases ys with
    | nil => simp at h₁
    | cons y ys =>
      rw [List.nodup_cons] at hnd
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨h1, rfl⟩ | h₂
      · rfl
      · exact False.elim (hnd.1 (List.of_mem_zip h₂).1)
      · exact False.elim (hnd.1 (h1 ▸ (List.of_mem_zip h₁).1))
      · exact ih hnd.2 h₁ h₂

private theorem filterMap_nodup_of_inj {α β : Type _} {xs : List α} {f : α → Option β}
    (hnd : xs.Nodup) (hinj : ∀ {x₁ x₂ y}, f x₁ = some y → f x₂ = some y → x₁ = x₂) :
    (xs.filterMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    dsimp only [List.filterMap_cons]
    cases hx : f x with
    | none => exact ih hnd.2
    | some y =>
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2⟩
      obtain ⟨x', hx', hfx'⟩ := List.mem_filterMap.mp hm
      exact hnd.1 ((hinj hx hfx') ▸ hx')

private theorem buildNestedAbsList_syncCtx_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γOf : Loan → GName) (muts : List InitMutLeaf)
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {pProjs : RegionVar → List AbsProj} {mVals : RegionVar → List Val} {mProjs : RegionVar → List AbsProj}
    {noPureShr : Bool}
    (hne : fd.nestedInnerRegions ≠ [])
    (hlenAbs : absIds.length = fd.regions.length)
    (hlenPipe : pipeIds.length = fd.nestedInnerRegions.length)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hnodupReg : fd.regions.Nodup)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true) :
    let A_in := buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds fd.outerRegionsOfInner
      (fun _ => []) pProjs mVals mProjs (fun _ => []) (fun _ _ => []) noPureShr
    (A_in.map RegionAbs.absId).Nodup →
    ∀ P ∈ A_in,
      ((initSyncResCtx (GF := GF) γOf muts A_in).consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ (initSyncResCtx (GF := GF) γOf muts A_in).consumers P.absId ↔
        ∃ C ∈ A_in, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, (initSyncResCtx (GF := GF) γOf muts A_in).edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      (initSyncResCtx (GF := GF) γOf muts A_in).consumers P.absId = P.consumers := by
  intro A_in hnd_all P hP
  obtain ⟨hndAbs, hndPipe, hdisj⟩ := List.nodup_append.mp hnodupAll
  have hni_sub : ∀ ρ ∈ fd.nestedInnerRegions, ρ ∈ fd.regions := fun ρ h => (List.mem_filter.mp h).1
  have hni_nd : fd.nestedInnerRegions.Nodup := hnodupReg.filter _
  have hni_eq : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = fd.nestedInnerRegions :=
    nestedInnerRegionsOf_eq fd.regions fd.params fd.retTy
  have houter_not_in : ∀ r_in ∈ fd.nestedInnerRegions, ∀ r ∈ fd.outerRegionsOfInner r_in,
      r ∉ fd.nestedInnerRegions := by
    intro r_in hr_in r hr
    have hcl := LLBCSharp.wellShapedNested2Sig_outer_closed (hni_eq ▸ hne) hws2 (hni_eq.symm ▸ hr_in) r
      (by rw [outerRegionsOfInnerTys_eq]; exact hr)
    have hf : r ∉ fd.nestedInnerRegions := by simpa [hni_eq] using hcl.2
    exact hf
  have hinj_main : ∀ {r₁ r₂ id}, lookupRegionAbsId? (absIds.zip fd.regions) r₁ = some id →
      lookupRegionAbsId? (absIds.zip fd.regions) r₂ = some id → r₁ = r₂ := fun h₁ h₂ =>
    zip_inj_snd_of_nodup_fst hndAbs (lookupRegionAbsId?_mem_pair h₁) (lookupRegionAbsId?_mem_pair h₂)
  have hinj_pipe : ∀ {r₁ r₂ id}, lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r₁ = some id →
      lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r₂ = some id → r₁ = r₂ := fun h₁ h₂ =>
    zip_inj_snd_of_nodup_fst hndPipe (lookupRegionAbsId?_mem_pair h₁) (lookupRegionAbsId?_mem_pair h₂)
  have hcons_eq : (initSyncResCtx (GF := GF) γOf muts A_in).consumers P.absId = P.consumers := by
    dsimp only [initSyncResCtx]
    rw [list_find?_unique_key RegionAbs.absId hnd_all hP]
  rw [hcons_eq]
  have hP' := hP
  dsimp only [A_in, buildNestedAbsList] at hP'
  obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hP'
  obtain ⟨id_m, hl_m, hm_m⟩ := lookupRegionAbsId_mem hlenAbs hr
  have hid_m_mem : id_m ∈ absIds := (List.of_mem_zip hm_m).1
  by_cases hc : fd.nestedInnerRegions.contains r
  · have hr_ni : r ∈ fd.nestedInnerRegions := List.contains_iff_mem.mp hc
    obtain ⟨id_p, hl_p, hm_p⟩ := lookupRegionAbsId_mem hlenPipe hr_ni
    have hid_p_mem : id_p ∈ pipeIds := (List.of_mem_zip hm_p).1
    simp only [hc, ↓reduceIte, hl_m, hl_p, Option.getD_some, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
    rcases hm with rfl | rfl
    · refine ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun cid => ?_, fun cid => ?_, rfl⟩
      · simp only [RegionAbs.consumers, List.map_cons, List.map_nil, List.mem_singleton]
        constructor
        · rintro rfl
          refine ⟨RegionAbs.mk cid [r] (mVals r) (mProjs r) [id_p] [] noPureShr,
            List.mem_flatMap.mpr ⟨r, hr, by simp [hr_ni, hl_m, hl_p]⟩, rfl, by simp⟩
        · rintro ⟨C, hC, rfl, hwait⟩
          dsimp only [A_in, buildNestedAbsList] at hC
          obtain ⟨r', hr', hmC⟩ := List.mem_flatMap.mp hC
          by_cases hc' : fd.nestedInnerRegions.contains r'
          · simp only [hc', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmC
            rcases hmC with rfl | rfl
            · dsimp only at hwait
              obtain ⟨_, _, hlookup⟩ := List.mem_filterMap.mp hwait
              exact False.elim (hdisj _ (List.of_mem_zip (lookupRegionAbsId?_mem_pair hlookup)).1 _ hid_p_mem rfl)
            · dsimp only at hwait
              obtain ⟨id_p', hl_p', _⟩ := lookupRegionAbsId_mem hlenPipe (List.contains_iff_mem.mp hc')
              simp only [hl_p', Option.getD_some, List.mem_singleton] at hwait
              have hrr' : r = r' := hinj_pipe hl_p (hwait ▸ hl_p')
              subst hrr'; simp [hl_m]
          · simp only [hc', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmC
            subst hmC; simp at hwait
      · dsimp only [RegionAbs.edgeOutTysFor, initSyncResCtx]
        by_cases he : (id_m == cid) <;> simp [he]
    · refine ⟨List.nodup_nil, fun cid => ?_, fun _ => rfl, rfl⟩
      simp only [RegionAbs.consumers, List.map_nil, List.not_mem_nil, false_iff, not_exists, not_and]
      intro C hC _ hwait
      dsimp only [A_in, buildNestedAbsList] at hC
      obtain ⟨r', hr', hmC⟩ := List.mem_flatMap.mp hC
      by_cases hc' : fd.nestedInnerRegions.contains r'
      · simp only [hc', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmC
        rcases hmC with rfl | rfl
        · dsimp only at hwait
          obtain ⟨ρ', hρ', hlookup⟩ := List.mem_filterMap.mp hwait
          have hrr' : r = ρ' := hinj_main hl_m hlookup
          exact houter_not_in r' (List.contains_iff_mem.mp hc') r (hrr' ▸ hρ') hr_ni
        · dsimp only at hwait
          obtain ⟨id_p', hl_p', hm_p'⟩ := lookupRegionAbsId_mem hlenPipe (List.contains_iff_mem.mp hc')
          simp only [hl_p', Option.getD_some, List.mem_singleton] at hwait
          exact hdisj id_m hid_m_mem id_p' (List.of_mem_zip hm_p').1 hwait
      · simp only [hc', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmC
        subst hmC; simp at hwait
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, hl_m, Option.getD_some, List.mem_singleton] at hm
    subst hm
    let outEdges := (fd.nestedInnerRegions.filter (fun r_in => (fd.outerRegionsOfInner r_in).contains r)).filterMap
      fun r_in => (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe => (id_pipe, ([] : List DataTy))
    have hcons_rw : (RegionAbs.mk id_m [r] (mVals r) (mProjs r) [] outEdges noPureShr).consumers =
        (fd.nestedInnerRegions.filter (fun r_in => (fd.outerRegionsOfInner r_in).contains r)).filterMap
          (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions)) := by
      dsimp only [RegionAbs.consumers, outEdges]
      rw [List.map_filterMap]
      congr 1; funext r_in
      cases lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in <;> rfl
    refine ⟨?_, fun cid => ?_, fun cid => ?_, rfl⟩
    · rw [hcons_rw]
      exact filterMap_nodup_of_inj (hni_nd.filter _) fun h₁ h₂ => hinj_pipe h₁ h₂
    · rw [hcons_rw]
      constructor
      · intro hcid
        obtain ⟨r_in, hr_in_f, hlookup⟩ := List.mem_filterMap.mp hcid
        obtain ⟨hr_in, hr_out⟩ := List.mem_filter.mp hr_in_f
        refine ⟨RegionAbs.mk cid [r_in] [] (pProjs r_in)
            ((fd.outerRegionsOfInner r_in).filterMap (lookupRegionAbsId? (absIds.zip fd.regions)))
            [((lookupRegionAbsId? (absIds.zip fd.regions) r_in).getD 0, [])] noPureShr,
          List.mem_flatMap.mpr ⟨r_in, hni_sub r_in hr_in, by simp [hr_in, hlookup]⟩, rfl,
          List.mem_filterMap.mpr ⟨r, List.contains_iff_mem.mp hr_out, hl_m⟩⟩
      · rintro ⟨C, hC, rfl, hwait⟩
        dsimp only [A_in, buildNestedAbsList] at hC
        obtain ⟨r', hr', hmC⟩ := List.mem_flatMap.mp hC
        by_cases hc' : fd.nestedInnerRegions.contains r'
        · simp only [hc', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmC
          rcases hmC with rfl | rfl
          · dsimp only at hwait ⊢
            obtain ⟨ρ', hρ', hlookup⟩ := List.mem_filterMap.mp hwait
            have hrr' : r = ρ' := hinj_main hl_m hlookup
            have hr'_ni : r' ∈ fd.nestedInnerRegions := List.contains_iff_mem.mp hc'
            obtain ⟨id_p', hl_p', _⟩ := lookupRegionAbsId_mem hlenPipe hr'_ni
            refine List.mem_filterMap.mpr ⟨r', List.mem_filter.mpr ⟨hr'_ni, List.contains_iff_mem.mpr (hrr' ▸ hρ')⟩, ?_⟩
            rw [hl_p']; rfl
          · dsimp only at hwait
            obtain ⟨id_p', hl_p', hm_p'⟩ := lookupRegionAbsId_mem hlenPipe (List.contains_iff_mem.mp hc')
            simp only [hl_p', Option.getD_some, List.mem_singleton] at hwait
            exact False.elim (hdisj id_m hid_m_mem id_p' (List.of_mem_zip hm_p').1 hwait)
        · simp only [hc', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmC
          subst hmC; simp at hwait
    · dsimp only [RegionAbs.edgeOutTysFor, initSyncResCtx]
      cases hf : outEdges.find? (fun p => p.1 == cid) with
      | none => rfl
      | some p =>
        obtain ⟨r_in', _, hmap⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hf)
        cases hopt : lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in' with
        | none => simp [hopt] at hmap
        | some id_p' => simp [hopt] at hmap; cases hmap; rfl

private theorem collectNestedOuterRegions_mem_dag (ρ : RegionVar) :
    ∀ {τ : Ty} {r' : RegionVar},
      r' ∈ τ.collectNestedOuterRegions ρ → r' ∈ τ.collectNestedOuterRegionsDag ρ
  | .pair τ₀ τ₁, r', h => by
    simp only [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append,
      Ty.collectNestedOuterRegionsDag] at h ⊢
    exact h.imp (fun h0 => collectNestedOuterRegions_mem_dag ρ h0)
      (fun h1 => collectNestedOuterRegions_mem_dag ρ h1)
  | .refMut ρ' τ_in, r0, h => by
    dsimp only [Ty.collectNestedOuterRegions] at h
    dsimp only [Ty.collectNestedOuterRegionsDag]
    by_cases hc : (ρ' != ρ && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ) = Bool.true
    · have hc' : (ρ' != ρ && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion ρ) = Bool.true := by
        simp only [Bool.and_eq_true] at hc ⊢
        exact ⟨⟨⟨hc.1.1.1, hc.1.1.2⟩, Ty.flatMut_imp_nestedMutShapeOk hc.1.2⟩, hc.2⟩
      simp only [hc, ↓reduceIte, List.mem_eraseDups, List.mem_cons] at h
      simp only [hc', ↓reduceIte, List.mem_eraseDups, List.mem_cons]
      exact h.imp id (fun htl => collectNestedOuterRegions_mem_dag ρ htl)
    · have hcf : (ρ' != ρ && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ) = Bool.false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hc' : (ρ' != ρ && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion ρ) = Bool.true
      · simp only [hc', ↓reduceIte, List.mem_eraseDups, List.mem_cons]
        exact .inr (collectNestedOuterRegions_mem_dag ρ h)
      · have hcf' : (ρ' != ρ && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion ρ) = Bool.false :=
          Bool.eq_false_iff.mpr hc'
        simp only [hcf', Bool.false_eq_true, ↓reduceIte]
        exact collectNestedOuterRegions_mem_dag ρ h
  | .bool, _, h | .int, _, h | .unit, _, h | .rawPtr _, _, h | .adt _, _, h => by
    simp [Ty.collectNestedOuterRegions] at h
  | .ref _ τ₀, _, h | .unsafeCell τ₀, _, h =>
    collectNestedOuterRegions_mem_dag ρ (τ := τ₀) h
  | .sum τ₀ τ₁, _, h => by
    simp only [Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append,
      Ty.collectNestedOuterRegionsDag] at h ⊢
    exact h.imp (fun h0 => collectNestedOuterRegions_mem_dag ρ h0)
      (fun h1 => collectNestedOuterRegions_mem_dag ρ h1)

private theorem isStage1aFlatSig_false_of_nestedInnerRegions_ne_nil {fd : FunDecl}
    (hne : fd.nestedInnerRegions ≠ []) : fd.isStage1aFlatSig = Bool.false := by
  have hmem : ∃ ρ, ρ ∈ fd.nestedInnerRegions := List.exists_mem_of_ne_nil fd.nestedInnerRegions hne
  rcases hmem with ⟨ρ, hρ⟩
  dsimp only [FunDecl.nestedInnerRegions, nestedInnerRegionsOf, isNestedInnerRegion] at hρ
  rw [List.mem_filter] at hρ
  rcases hρ with ⟨hρ_reg, hρ_any⟩
  have hne_out : fd.outerRegionsOfInner ρ ≠ [] := by
    intro he; change (!(fd.outerRegionsOfInner ρ).isEmpty) = Bool.true at hρ_any
    simp [he] at hρ_any
  obtain ⟨r_out, hr_out⟩ := List.exists_mem_of_ne_nil _ hne_out
  dsimp only [FunDecl.outerRegionsOfInner, outerRegionsOfInner] at hr_out
  rw [List.mem_eraseDups, List.mem_append, List.mem_flatMap] at hr_out
  have hr_dag_mem : r_out ∈ outerRegionsOfInnerDag (List.map (fun τ => ("", τ)) (List.map Prod.snd fd.params)) fd.retTy ρ := by
    dsimp only [outerRegionsOfInnerDag]
    rw [List.mem_eraseDups, List.mem_append, List.mem_flatMap]
    rcases hr_out with ⟨p, hp, hpc⟩ | hrc
    · left; exact ⟨("", p.2), List.mem_map.mpr ⟨p.2, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩,
        collectNestedOuterRegions_mem_dag ρ hpc⟩
    · right; exact collectNestedOuterRegions_mem_dag ρ hrc
  have hρ_dag : ρ ∈ nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
    dsimp only [nestedInnerRegionsDagOf, isNestedInnerRegionDag]
    rw [List.mem_filter]
    refine ⟨hρ_reg, ?_⟩
    cases hd : outerRegionsOfInnerDag (List.map (fun τ => ("", τ)) (List.map Prod.snd fd.params)) fd.retTy ρ
    · rw [hd] at hr_dag_mem; cases hr_dag_mem
    · rfl
  have hne_dag : (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty = Bool.false := by
    cases hd : nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy
    · rw [hd] at hρ_dag; cases hρ_dag
    · rfl
  simp [FunDecl.isStage1aFlatSig, hne_dag]

private theorem initExtern_flatMut_fn {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj},
      InitExtern Ω τ A → τ.flatMut = Bool.true
  | _, _, .symbolic hnb => Ty.flatMut_of_hasBorrows_false hnb
  | _, _, .pair h₀ h₁ _ _ => by simp [Ty.flatMut, initExtern_flatMut_fn h₀, initExtern_flatMut_fn h₁]
  | _, _, .shared hnb _ => by simpa [Ty.flatMut] using Ty.flatMut_of_hasBorrows_false hnb
  | _, _, .sharedOpaque _ hfl _ _ _ => hfl
  | _, _, .sharedUnfold _ hunf _ _ _ => Ty.canUnfoldShared_flatMut hunf
  | _, _, .«mut» hnb _ => by simpa [Ty.flatMut] using hnb
  | _, _, .symProj _ hfl _ _ _ => hfl

private theorem tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      τ.flatMut = Bool.true → TyMatchesLLBCDag τ v hv → TyMatchesLLBC τ v hv
  | _, _, _, _, .plain hnb hp => .plain hnb hp
  | _, _, _, hfl, .pair h₀ h₁ => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hfl
    exact .pair (tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut hfl.1 h₀)
      (tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut hfl.2 h₁)
  | _, _, _, _, .«mut» hnb hp => .mut hnb hp
  | _, _, _, _, .shr hnb => .shr hnb
  | _, _, _, hfl, .left h₀ hsz => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hfl
    exact .left (tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut hfl.1 h₀) hsz
  | _, _, _, hfl, .right h₁ hsz => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hfl
    exact .right (tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut hfl.2 h₁) hsz
  | _, _, _, _, .adt hbor heq hmv hlen => .adt hbor heq hmv hlen
  | _, _, _, hfl, .mutProj hbor _ _ => by simp [Ty.flatMut, hbor] at hfl
  | _, _, _, _, .shrProj hbor hfl' ht => .shrProj hbor hfl' ht

private theorem initExternNested_tyMatchesLLBCDag_to_tyMatchesLLBC {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
      {v : LLBC.Val} {hv : DataVal},
      InitExternNested Ω τ A P → TyMatchesLLBCDag τ v hv → TyMatchesLLBC τ v hv
  | _, _, _, _, _, .base hb, hd => tyMatchesLLBCDag_to_tyMatchesLLBC_of_flatMut (initExtern_flatMut_fn hb) hd
  | _, _, _, _, _, .pair h₀ h₁ _ _, hd => by
    obtain ⟨v₀, v₁, hv₀, hv₁, rfl, rfl, hd₀, hd₁⟩ := hd.inv_pair
    exact .pair (initExternNested_tyMatchesLLBCDag_to_tyMatchesLLBC h₀ hd₀)
      (initExternNested_tyMatchesLLBCDag_to_tyMatchesLLBC h₁ hd₁)
  | _, _, _, _, _, .refMutNested hbor hflat _ _ _ _, hd => by
    cases hd with
    | plain hnb _ => simp [Ty.hasBorrows] at hnb
    | «mut» hnb _ => rw [hnb] at hbor; cases hbor
    | mutProj hbor' _ hown => exact .mutProj hbor' hflat hown

private theorem llbcShrLeaves_eq_nil_of_hasRef_false_fin :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      τ.hasRef = Bool.false → llbcShrLeaves τ v hv = []
  | .pair _ _, .pair v₀ v₁, .pair hv₀ hv₁, h => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    simp [llbcShrLeaves, llbcShrLeaves_eq_nil_of_hasRef_false_fin h.1,
      llbcShrLeaves_eq_nil_of_hasRef_false_fin h.2]
  | .sum _ _, .left _ _, .inl _, h => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    dsimp only [llbcShrLeaves]
    exact llbcShrLeaves_eq_nil_of_hasRef_false_fin h.1
  | .sum _ _, .right _ _, .inr _, h => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    dsimp only [llbcShrLeaves]
    exact llbcShrLeaves_eq_nil_of_hasRef_false_fin h.2
  | .ref _ _, .borrowShr _, _, h => by simp [Ty.hasRef] at h
  | .refMut _ _, .borrowMut _ _, _, h => by
    dsimp only [Ty.hasRef] at h
    simp [llbcShrLeaves, h]
  | .pair _ _, .lit _, _, _ | .pair _ _, .rawPtr _ _, _, _ | .pair _ _, .bot _, _, _
  | .pair _ _, .left _ _, _, _ | .pair _ _, .right _ _, _, _ | .pair _ _, .ptr _, _, _
  | .pair _ _, .borrowShr _, _, _ | .pair _ _, .borrowRes _, _, _ | .pair _ _, .loanMut _ _, _, _
  | .pair _ _, .loanShr _ _, _, _ | .pair _ _, .borrowMut _ _, _, _ | .pair _ _, .loc _ _, _, _
  | .pair _ _, .unsafeCell _ _ _, _, _ | .pair _ _, .adt _ _ _ _, _, _
  | .pair _ _, .unsafeCellShr _ _ _, _, _ | .pair _ _, .adtShr _ _ _, _, _
  | .pair _ _, .pair _ _, .lit _, _ | .pair _ _, .pair _ _, .rawPtr _ _, _
  | .pair _ _, .pair _ _, .cellId _, _ | .pair _ _, .pair _ _, .adt _ _, _
  | .pair _ _, .pair _ _, .inl _, _ | .pair _ _, .pair _ _, .inr _, _
  | .sum _ _, .lit _, _, _ | .sum _ _, .rawPtr _ _, _, _ | .sum _ _, .bot _, _, _
  | .sum _ _, .pair _ _, _, _ | .sum _ _, .ptr _, _, _
  | .sum _ _, .borrowShr _, _, _ | .sum _ _, .borrowRes _, _, _ | .sum _ _, .loanMut _ _, _, _
  | .sum _ _, .loanShr _ _, _, _ | .sum _ _, .borrowMut _ _, _, _ | .sum _ _, .loc _ _, _, _
  | .sum _ _, .unsafeCell _ _ _, _, _ | .sum _ _, .adt _ _ _ _, _, _
  | .sum _ _, .unsafeCellShr _ _ _, _, _ | .sum _ _, .adtShr _ _ _, _, _
  | .sum _ _, .left _ _, .lit _, _ | .sum _ _, .left _ _, .rawPtr _ _, _
  | .sum _ _, .left _ _, .cellId _, _ | .sum _ _, .left _ _, .adt _ _, _
  | .sum _ _, .left _ _, .pair _ _, _ | .sum _ _, .left _ _, .inr _, _
  | .sum _ _, .right _ _, .lit _, _ | .sum _ _, .right _ _, .rawPtr _ _, _
  | .sum _ _, .right _ _, .cellId _, _ | .sum _ _, .right _ _, .adt _ _, _
  | .sum _ _, .right _ _, .pair _ _, _ | .sum _ _, .right _ _, .inl _, _
  | .ref _ _, .lit _, _, _ | .ref _ _, .rawPtr _ _, _, _ | .ref _ _, .bot _, _, _
  | .ref _ _, .pair _ _, _, _ | .ref _ _, .left _ _, _, _ | .ref _ _, .right _ _, _, _
  | .ref _ _, .ptr _, _, _ | .ref _ _, .borrowRes _, _, _ | .ref _ _, .loanMut _ _, _, _
  | .ref _ _, .loanShr _ _, _, _ | .ref _ _, .borrowMut _ _, _, _ | .ref _ _, .loc _ _, _, _
  | .ref _ _, .unsafeCell _ _ _, _, _ | .ref _ _, .adt _ _ _ _, _, _
  | .ref _ _, .unsafeCellShr _ _ _, _, _ | .ref _ _, .adtShr _ _ _, _, _
  | .refMut _ _, .lit _, _, _ | .refMut _ _, .rawPtr _ _, _, _ | .refMut _ _, .bot _, _, _
  | .refMut _ _, .pair _ _, _, _ | .refMut _ _, .left _ _, _, _ | .refMut _ _, .right _ _, _, _
  | .refMut _ _, .ptr _, _, _ | .refMut _ _, .borrowShr _, _, _ | .refMut _ _, .borrowRes _, _, _
  | .refMut _ _, .loanMut _ _, _, _ | .refMut _ _, .loanShr _ _, _, _ | .refMut _ _, .loc _ _, _, _
  | .refMut _ _, .unsafeCell _ _ _, _, _ | .refMut _ _, .adt _ _ _ _, _, _
  | .refMut _ _, .unsafeCellShr _ _ _, _, _ | .refMut _ _, .adtShr _ _ _, _, _
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _ | .unsafeCell _, _, _, _
  | .adt _, _, _, _ => rfl

private theorem initExternNested_llbcShrLeaves_eq_nested {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
      (v : LLBC.Val) (hv : DataVal),
      InitExternNested Ω τ A P → llbcShrLeaves τ v hv = llbcShrLeavesNested τ v hv
  | τ, _, _, v, hv, .base hb => by
    have hfl := initExtern_flatMut_fn hb
    clear hb
    induction τ generalizing v hv with
    | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
    | ref _ _ => cases v <;> rfl
    | pair _ _ ih₀ ih₁ =>
      simp only [Ty.flatMut, Bool.and_eq_true] at hfl
      cases v <;> cases hv <;> simp [llbcShrLeaves, llbcShrLeavesNested, ih₀ _ _ hfl.1, ih₁ _ _ hfl.2]
    | sum _ _ ih₀ ih₁ =>
      simp only [Ty.flatMut, Bool.and_eq_true] at hfl
      cases v <;> cases hv <;> simp [llbcShrLeaves, llbcShrLeavesNested, ih₀ _ _ hfl.1, ih₁ _ _ hfl.2]
    | refMut _ τ_in =>
      simp only [Ty.flatMut, Bool.not_eq_true'] at hfl
      have hnr := Ty.hasRef_eq_false_of_hasBorrows_false hfl
      cases v <;> simp [llbcShrLeaves, llbcShrLeavesNested, hnr, hfl]
  | _, _, _, v, hv, .pair h₀ h₁ _ _ => by
    cases v <;> cases hv <;>
      simp [llbcShrLeaves, llbcShrLeavesNested,
        initExternNested_llbcShrLeaves_eq_nested _ _ h₀,
        initExternNested_llbcShrLeaves_eq_nested _ _ h₁]
  | .refMut _ τ_in, _, _, v, hv, .refMutNested hbor hflat _ _ _ _ => by
    cases v with
    | borrowMut _ v_in =>
      dsimp only [llbcShrLeaves, llbcShrLeavesNested]
      simp only [hbor, Bool.true_and, hflat, ↓reduceIte]
      cases hhr : τ_in.hasRef
      · simp [llbcShrLeaves_eq_nil_of_hasRef_false_fin hhr]
      · simp
    | _ => rfl

private theorem initExtern_borrowMut_hasBorrows_ne_static {Ω : State} {τ : Ty}
    {A : RegionVar → List Val × List AbsProj}
    (h : InitExtern Ω τ A) (hs : τ.staticShapeOk = Bool.true)
    {r : RegionVar} {ℓ : Loan} {τ_in : Ty}
    (hw : Val.borrowMut ℓ (.ignored τ_in) ∈ (A r).1)
    (hbor : τ_in.hasBorrows = Bool.true) : r ≠ staticRegion := by
  induction h with
  | symbolic _ => cases hw
  | shared _ _ | sharedOpaque _ _ _ _ _ | symProj _ _ _ _ _ =>
    dsimp only at hw; split at hw <;> simp at hw
  | «mut» hnb _ =>
    dsimp only at hw; split at hw
    · simp only [List.mem_singleton, Val.borrowMut.injEq, Val.ignored.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      rw [hnb] at hbor; cases hbor
    · cases hw
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    exact (List.mem_append.mp hw).elim (fun h₀ => ih₀ hs.1 h₀) (fun h₁ => ih₁ hs.2 h₁)
  | sharedUnfold hb_in _ _ _ _ ih =>
    have hs_in := (Ty.ref_hasBorrows_staticShapeOk hb_in (.inl hs)).2.2
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · split at hw₀ <;> simp at hw₀
    · exact ih hs_in hw₁

private theorem initExternNested_borrowMut_hasBorrows_ne_static {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternNested Ω τ A P → τ.staticShapeOk = Bool.true →
      ∀ {r ℓ} {τ_in : Ty}, Val.borrowMut ℓ (.ignored τ_in) ∈ (A r).1 →
      τ_in.hasBorrows = Bool.true → r ≠ staticRegion
  | _, _, _, .base h, hs, _, _, _, hw, hbor =>
    initExtern_borrowMut_hasBorrows_ne_static h hs hw hbor
  | _, _, _, .pair h₀ h₁ _ _, hs, _, _, _, hw, hbor => by
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    exact (List.mem_append.mp hw).elim
      (fun h => initExternNested_borrowMut_hasBorrows_ne_static h₀ hs.1 h hbor)
      (fun h => initExternNested_borrowMut_hasBorrows_ne_static h₁ hs.2 h hbor)
  | _, _, _, .refMutNested hb_in _ _ _ _ _, hs, r, _, _, hw, _ => by
    have hne := (Ty.ref_hasBorrows_staticShapeOk hb_in (.inr hs)).1
    dsimp only at hw; split at hw
    · rename_i hr_eq
      exact (beq_iff_eq.mp hr_eq).symm ▸ fun heq => by rw [heq, beq_self_eq_true] at hne; cases hne
    · cases hw

private theorem initExternNestedList_borrowMut_hasBorrows_ne_static {Ω : State} :
    ∀ {τs : List Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternNestedList Ω τs A P → τs.all Ty.staticShapeOk = Bool.true →
      ∀ {r ℓ} {τ_in : Ty}, Val.borrowMut ℓ (.ignored τ_in) ∈ (A r).1 →
      τ_in.hasBorrows = Bool.true → r ≠ staticRegion
  | _, _, _, .nil, _, _, _, _, hw, _ => by cases hw
  | _, _, _, .cons h₀ ht _ _, hs, _, _, _, hw, hbor => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    exact (List.mem_append.mp hw).elim
      (fun h => initExternNested_borrowMut_hasBorrows_ne_static h₀ hs.1 h hbor)
      (fun h => initExternNestedList_borrowMut_hasBorrows_ne_static ht hs.2 h hbor)

theorem initSym_mkNested_entry_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect.{0}} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {fd : SafeFunDecl} {f_sem : FnSem Eff}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = fd.toSymbolicFunDecl) (hfind_sem : fnEnv i.fnName = some f_sem)
    {absIds pipeIds : List AbsId} {staticId : AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs}
    {e_body : ContITree Eff (FnRetData Eff)}
    (hne : fd.toSymbolicFunDecl.nestedInnerRegions ≠ [])
    (hself : hasSelfNestedMut fd.toSymbolicFunDecl.params fd.toSymbolicFunDecl.retTy = Bool.false)
    (hlenAbs : absIds.length = fd.toSymbolicFunDecl.regions.length)
    (hlenPipe : pipeIds.length = fd.toSymbolicFunDecl.nestedInnerRegions.length)
    (hnodupAbs : (absIds ++ pipeIds).Nodup)
    (hext : InitExternNestedList State.empty (List.map Prod.snd fd.toSymbolicFunDecl.params) A_ext P_ext)
    (hparams : ProjOutputNestedList State.empty (List.map Prod.snd fd.toSymbolicFunDecl.params)
      paramVals A_out_params P_out_params)
    (hdisjExtParams : ∀ ℓ, (AbsMap.containsLoan A_ext ℓ ∨ PipeProjMap.containsLoan P_ext ℓ) →
      (paramVals.any fun v => Val.containsLoan ℓ v) = Bool.false ∧
        ¬ AbsMap.containsLoan A_out_params ℓ ∧ ¬ PipeProjMap.containsLoan P_out_params ℓ)
    (hdisjExtParamsSym : ∀ σ, (AbsMap.containsSym A_ext σ ∨ PipeProjMap.containsSym P_ext σ) →
      (paramVals.any fun v => Val.containsSym σ v) = Bool.false ∧
        ¬ AbsMap.containsSym A_out_params σ ∧ ¬ PipeProjMap.containsSym P_out_params σ)
    (hA_in : A_in = buildNestedAbsList fd.toSymbolicFunDecl.regions
      fd.toSymbolicFunDecl.nestedInnerRegions absIds pipeIds
      fd.toSymbolicFunDecl.outerRegionsOfInner (fun _ => [])
      (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
      (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee) ++
      mkStaticOutAbs staticId (A_out_params staticRegion).1)
    (hnodupVars : (fd.toSymbolicFunDecl.retVar ::
      (List.map Prod.fst fd.toSymbolicFunDecl.params ++
        List.map Prod.fst fd.toSymbolicFunDecl.locals)).Nodup)
    (hnodupRegions : fd.toSymbolicFunDecl.regions.Nodup)
    (hws2 : wellShapedNested2Sig fd.toSymbolicFunDecl.regions
      (List.map Prod.snd fd.toSymbolicFunDecl.params) fd.toSymbolicFunDecl.retTy = Bool.true)
    (houtlives : fd.toSymbolicFunDecl.outlives = [])
    (hstaticDisj : staticId ∉ absIds ++ pipeIds)
    (hnoStaticReg : fd.toSymbolicFunDecl.regions.contains staticRegion = Bool.false)
    (hparamShape : (List.map Prod.snd fd.toSymbolicFunDecl.params).all Ty.staticShapeOk = Bool.true)
    (hregs : ∀ p ∈ fd.toSymbolicFunDecl.params, ∀ ρ ∈ p.2.nonStaticRegions,
      ρ ∈ fd.toSymbolicFunDecl.regions)
    (hsem_eq : ∀ args : EraseTuple (List.map Prod.snd fd.toSymbolicFunDecl.params),
      f_sem (toDataTuple (List.map Prod.snd fd.toSymbolicFunDecl.params) args) =
        initSymWrapITree fd.toSymbolicFunDecl (A_in.map RegionAbs.absId) paramVals A_in e_body
          (toDataTuple (List.map Prod.snd fd.toSymbolicFunDecl.params) args))
    {calleeEnv : PL.Iris.VarEnv} {paramBlocks localBlocks' : List PL.BlockId}
    {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = i.arg_pls.length)
    (hl_len : localBlocks'.length = (PL.compileFunDecl fd.decl).locals.length)
    (henv : ∀ x : PL.Var, calleeEnv x = PL.lookupVarBlock
      ((PL.compileFunDecl fd.decl).params.zip paramBlocks ++
        ((PL.compileFunDecl fd.decl).retVar, retBlock) ::
          (List.map Prod.fst (PL.compileFunDecl fd.decl).locals).zip localBlocks') x) :
    have fd_sym := fd.toSymbolicFunDecl;
    have Ω₀ := fd_sym.initSymState paramVals A_in;
    ⊢ funSpecPreBodyNested γt E fnEnv i -∗
        retBlock ↦sz fd.decl.retTy.sizeof -∗
          { blockId := retBlock } ↦na_slice List.replicate fd.decl.retTy.sizeof PL.Cell.bot -∗
            PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
              localBlocks'.zip (List.map (fun p => List.replicate p.snd PL.Cell.bot)
                (PL.compileFunDecl fd.decl).locals)) -∗
              LLBC.Iris.LUpd γt E
                iprop(∃ muts paramShrs syms symBs ctx ρ₀,
                  ⌜InitParamsBundleNested fd_sym.params A_ext P_ext paramVals A_out_params P_out_params
                      i.arg_llbcs i.arg_hvs i.shrArgs muts paramShrs syms symBs ∧
                    (∀ ℓ, (AbsMap.containsLoan A_ext ℓ ∨ PipeProjMap.containsLoan P_ext ℓ) →
                      ¬ AbsMap.containsLoan A_out_params ℓ ∧ ¬ PipeProjMap.containsLoan P_out_params ℓ) ∧
                    (∀ σ, (AbsMap.containsSym A_ext σ ∨ PipeProjMap.containsSym P_ext σ) →
                      ¬ AbsMap.containsSym A_out_params σ ∧ ¬ PipeProjMap.containsSym P_out_params σ) ∧
                    (∀ (r : RegionVar) (S_sym' : SymCtx),
                      (∀ b ∈ symBs, b.isOwned = true → S_sym' b.σ_ext = some b.real) →
                      ∀ hvs, hvs.length = (List.flatMap (fun q =>
                        llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2)
                        (fd_sym.params.zip i.arg_llbcs)).length →
                      absProjMutOutputs (hlc := hlc) (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
                        concreteProjMut γt r (List.flatMap (fun q =>
                          llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2)
                          (fd_sym.params.zip i.arg_llbcs)) hvs) ∧
                    (∀ (r : RegionVar) (S_sym' : SymCtx),
                      (∀ b ∈ symBs, b.isOwned = true → S_sym' b.σ_ext = some b.real) →
                      absProjShrOutputs (hlc := hlc) (GF := GF) γt S_sym' (A_ext r).2 ⊢
                        rawShrTokBag γt (shrTokAt r (List.flatMap InitSymBLeaf.shrArgs symBs)) ∗
                          concreteProjShr γt r (List.flatMap (fun q =>
                            adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)
                            (fd_sym.params.zip i.arg_llbcs))) ∧
                    EnvMatchesBMap (entryBMap fd_sym paramBlocks localBlocks' retBlock) calleeEnv ∧
                    NestedReorgBaseWF Ω₀ ρ₀ ∧
                    ctx.remAbs = (fun _ _ _ => iprop(emp)) ∧
                    ctx.remAbsShr = (fun _ _ => iprop(emp)) ∧
                    ctx.edgeChildTys = (fun _ _ => []) ∧
                    ctx.loanChildSlot? = (fun _ => none) ∧
                    UniversalNestedCtxWF ctx⌝ ∗
                  OwnStateNestedBaseFrameAt γt E
                    (entryBMap fd_sym paramBlocks localBlocks' retBlock)
                    (shrExtFullFold paramShrs.flatten) (initLoanExt muts paramShrs.flatten)
                    (initShrExt paramShrs.flatten) ctx Ω₀ ρ₀ (initExtSymCtx symBs) ∗
                  LeanDev.ITree.Iris.wpMWith E i.Φ_panic (e_body ρ₀) i.Ψ_itree) := by
  intro fd_sym Ω₀
  iintro Hpre Hret_sz Hret_sl Hblks
  irevert Hpre; dsimp only [funSpecPreBodyNested]
  iintro ⟨%f_sem', %⟨hfn_eq, hll, hlh, _, htm_raw, hsm_raw⟩, Hown_vals, Hshr_bag, Hwp_sem⟩
  have hf_eq : f_sem' = f_sem := Option.some.inj (hfn_eq.symm.trans hfind_sem)
  subst hf_eq
  rw [hi_fd] at hll hlh htm_raw hsm_raw
  have hfl_sig : fd.toSymbolicFunDecl.isStage1aFlatSig = Bool.false :=
    isStage1aFlatSig_false_of_nestedInnerRegions_ne_nil hne
  have htm : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
      fd_sym.params (i.arg_llbcs.zip i.arg_hvs) := by
    dsimp only [fd_sym]
    by_cases hn2 : fd.toSymbolicFunDecl.isStage1bNested2Sig = Bool.true
    · simp only [hfl_sig, hn2, Bool.false_eq_true, ↓reduceIte] at htm_raw
      exact htm_raw
    · have hn2_f : fd.toSymbolicFunDecl.isStage1bNested2Sig = Bool.false := Bool.eq_false_iff.mpr hn2
      simp only [hfl_sig, hn2_f, Bool.false_eq_true, ↓reduceIte] at htm_raw
      let rec go : ∀ (ps : List (Var × Ty)) (qs : List (LLBC.Val × DataVal))
          {A_e : RegionVar → List Val × List AbsProj} {P_e : RegionVar → List AbsProj},
          InitExternNestedList State.empty (ps.map Prod.snd) A_e P_e →
          List.Forall₂ (fun p v_hv => TyMatchesLLBCDag p.2 v_hv.1 v_hv.2) ps qs →
          List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) ps qs
        | [], [], _, _, _, _ => .nil
        | _ :: ps', _ :: qs', _, _, he_l, .cons th tt => by
          cases he_l with
          | cons hh ht _ _ => exact .cons (initExternNested_tyMatchesLLBCDag_to_tyMatchesLLBC hh th) (go ps' qs' ht tt)
      exact go fd.toSymbolicFunDecl.params (i.arg_llbcs.zip i.arg_hvs) hext htm_raw
  have hsm : ShrTokMatch i.shrArgs ((fd_sym.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
      fun q => llbcShrLeavesNested q.1.2 q.2.1 q.2.2) := by
    dsimp only [fd_sym]
    by_cases hn2 : fd.toSymbolicFunDecl.isStage1bNested2Sig = Bool.true
    · simp only [hfl_sig, hn2, Bool.false_eq_true, ↓reduceIte] at hsm_raw
      exact hsm_raw
    · have hn2_f : fd.toSymbolicFunDecl.isStage1bNested2Sig = Bool.false := Bool.eq_false_iff.mpr hn2
      simp only [hfl_sig, hn2_f, Bool.false_eq_true, ↓reduceIte] at hsm_raw
      let rec go_eq : ∀ (ps : List (Var × Ty)) (qs : List (LLBC.Val × DataVal))
          {A_e : RegionVar → List Val × List AbsProj} {P_e : RegionVar → List AbsProj},
          InitExternNestedList State.empty (ps.map Prod.snd) A_e P_e →
          (ps.zip qs).flatMap (fun q => llbcShrLeavesDag q.1.2 q.2.1 q.2.2) =
            (ps.zip qs).flatMap (fun q => llbcShrLeavesNested q.1.2 q.2.1 q.2.2)
        | [], _, _, _, _ => rfl
        | _ :: _, [], _, _, _ => rfl
        | _ :: ps', q :: qs', _, _, he_l => by
          cases he_l with
          | cons hh ht _ _ =>
            simp only [List.zip_cons_cons, List.flatMap_cons]
            congr 1
            · rw [llbcShrLeavesDag_eq_llbcShrLeaves]
              exact initExternNested_llbcShrLeaves_eq_nested q.1 q.2 hh
            · exact go_eq ps' qs' ht
      rwa [go_eq fd.toSymbolicFunDecl.params (i.arg_llbcs.zip i.arg_hvs) hext] at hsm_raw
  have hni_eq : nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy =
      fd_sym.nestedInnerRegions := nestedInnerRegionsOf_eq fd_sym.regions fd_sym.params fd_sym.retTy
  obtain ⟨hnoSum, _, hnoDual⟩ := wellShapedNested2Sig_params_facts (hni_eq ▸ hne) hws2
    (fun p hp => List.all_eq_true.mp hparamShape p.2 (List.mem_map_of_mem hp)) hregs
  obtain ⟨muts, paramShrs, syms, symBs, hb, hconcMut, hconcShr, halloc⟩ :=
    InitParamsBundleNested.exists_of_projOutputNestedList (GF := GF) (γt := γt)
      hext hparams hll hlh hnoSum hnoDual htm hsm
  have hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out_params ℓ :=
    fun ℓ h => (hdisjExtParams ℓ (.inl h)).2.1
  have hdisjExtSym : ∀ σ, AbsMap.containsSym A_ext σ → ¬ AbsMap.containsSym A_out_params σ :=
    fun σ h => (hdisjExtParamsSym σ (.inl h)).2.1
  obtain ⟨hmap_m, hmap_s⟩ := initParamsBundleNested_maps_agree hb hdisjExt
  have h_init : InitSym fd_sym absIds A_ext paramVals Ω₀ :=
    .mkNested hne hself hlenAbs hlenPipe hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym
      hA_in hnodupVars hnodupRegions hws2 houtlives hstaticDisj hnoStaticReg hparamShape
  obtain ⟨hpwf, hu₀, hlsc⟩ := InitSym.partialWF_and_loanShr_of_mkNested
    hne hself hlenAbs hlenPipe hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym
    hA_in hnodupVars hnodupRegions hws2 hstaticDisj hnoStaticReg
  have hspwf : StateProjWF Ω₀ := InitSym.stateProjWF_of_mkNested
    hne hself hlenAbs hlenPipe hnodupAbs hext hparams hdisjExtParams hdisjExtParamsSym
    hA_in hnodupVars hnodupRegions hws2 houtlives hstaticDisj hnoStaticReg hparamShape hb
  have hwswf : Ω₀.WaitsOnWF := InitSym.waitsOnWF_of_mkNested h_init hne hws2
  have hppwf : Ω₀.PendingProjWF := InitSym.pendingProjWF h_init hregs
  have hpin : ExtSymCtxPin (initExtSymCtx symBs) (initSymCtx symBs) Ω₀ :=
    InitSym.extSymCtxPin_of_mkNested hne hself hlenAbs hlenPipe hnodupAbs hext hparams
      hdisjExtParams hdisjExtParamsSym hA_in hnodupVars hnodupRegions hws2 houtlives
      hstaticDisj hnoStaticReg hparamShape hregs hb
  have hhasTy := forall₂_dataValHasTy_of_tyMatchesLLBC_nested hll hlh htm hsm
  have hhasTy' : List.Forall₂ (fun τ dv => DataValHasTy dv (eraseTyData τ))
      (fd_sym.params.map Prod.snd) i.arg_hvs := hhasTy
  obtain ⟨args_t, hargs_t⟩ := exists_toDataTuple_of_forall2_hasTy hhasTy'
  have hmut_regs : ∀ m ∈ muts, m.ρ ≠ staticRegion → m.ρ ∈ fd_sym.regions := fun m hm hne_m => by
    have hme := (hb.ext_mem m.ρ (.borrowMut m.ℓ_ext (.ignored m.τ))).mpr (.inr ⟨m, hm, rfl, rfl⟩)
    obtain ⟨τ, hτ, hr⟩ := initExternNestedList_vals_mem_allRegions hext hme
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact mem_regions_of_allRegions_ne_static (hregs p hp) hr hne_m
  have hmut_nest_ns : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.ρ ≠ staticRegion := fun m hm hnest => by
    have hme := (hb.ext_mem m.ρ (.borrowMut m.ℓ_ext (.ignored m.τ))).mpr (.inr ⟨m, hm, rfl, rfl⟩)
    have hbor : m.τ.hasBorrows = Bool.true := (Bool.and_eq_true_iff.mp hnest).1
    exact initExternNestedList_borrowMut_hasBorrows_ne_static hext hparamShape hme hbor
  have hshr_regs : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion → e.ρ ∈ fd_sym.regions := fun e he hne_e => by
    have hee := (hb.ext_mem e.ρ (.borrowShr e.ℓ_ext e.τ)).mpr (.inl ⟨e, he, rfl, rfl⟩)
    obtain ⟨τ, hτ, hr⟩ := initExternNestedList_vals_mem_allRegions hext hee
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact mem_regions_of_allRegions_ne_static (hregs p hp) hr hne_e
  let shrs := paramShrs.flatten
  let L := initLoanMap muts shrs
  let S := initShrCtxStatic shrs
  let S_sym := initSymCtx symBs
  let A_in_main := buildNestedAbsList fd_sym.regions fd_sym.nestedInnerRegions absIds pipeIds
    fd_sym.outerRegionsOfInner (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
    (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
    (fun _ => []) (fun _ _ => []) (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee)
  let ρ₀ := initSymEnv (E := Eff) fd_sym (A_in.map RegionAbs.absId) paramVals A_in i.arg_hvs
  have hS_param : ∀ b ∈ symBs, S_sym b.σ = some b.real := fun b hb_m =>
    initSymCtx_apply_param hb.symBs_nodup hb_m
  have hS_ext : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real := fun b hb_m hb_own => by
    refine initSymCtx_apply_ext hb.symBs_ext_nodup (fun b₁ hb₁ hb₁_own b₂ hb₂ heq => ?_) hb_m hb_own
    obtain ⟨r₀, hr₀⟩ := Ty.exists_containsRegion_of_hasBorrows b₁.hasBorrows
    have hpb : AbsProj.projBorrows b₁.σ_ext b₁.τ [r₀] ∈ (A_ext r₀).2 := by
      rw [hb.ext_projs_eq r₀]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hb₁, by simp [hb₁_own, hr₀]⟩)
    have hsym_ext : AbsMap.containsSym A_ext b₁.σ_ext :=
      ⟨r₀, .inr ⟨_, hpb, by simp [AbsProj.containsSym]⟩⟩
    obtain ⟨hno_v, hno_a, _⟩ := hdisjExtParamsSym b₁.σ_ext (.inl hsym_ext)
    obtain ⟨s₂, hs₂_m, hs₂_eq⟩ := List.mem_map.mp (hb.symB_sub_syms b₂ hb₂)
    have hs₂_σ : s₂.σ = b₂.σ := congrArg Prod.fst hs₂_eq
    rcases hb.sym_occurs s₂ hs₂_m with hval | ⟨r₂, hA₂⟩
    · obtain ⟨v, hv, hcv⟩ := List.any_eq_true.mp hval
      have hf := List.any_eq_false.mp hno_v v hv
      rw [hs₂_σ, ← heq] at hcv; simp [hcv] at hf
    · exact hno_a ⟨r₂, by rwa [hs₂_σ, ← heq] at hA₂⟩
  have hS_eq : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ = S_sym b.σ_ext := fun b hb_m hb_own =>
    (hS_param b hb_m).trans (hS_ext b hb_m hb_own).symm
  have habs_fsl_out_val : ∀ {r : RegionVar} {v w : Val} {ℓ : Loan},
      v ∈ (A_out_params r).1 → Val.findSharedLoan? ℓ v = some w →
      ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = e.v_in := by
    intro r v w ℓ hv_o hfv
    rcases (hb.out_mem r v).mp hv_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp only [Val.findSharedLoan?] at hfv
      split at hfv
      · rename_i heq; cases hfv; exact ⟨e, he, beq_iff_eq.mp heq, rfl⟩
      · have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1] at hfv; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.findSharedLoan?] at hfv
        · rw [(unfoldedValMatch_final_props hm.2.2.2.2).2.2.2.2.1 ℓ] at hfv; cases hfv
    · simp [Val.findSharedLoan?] at hfv
  have habs_fsl_inv : ∀ ℓ w, A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = e.v_in := fun ℓ w hf => by
    obtain ⟨l₁, A, l₂, hA_eq, hfA, _⟩ := List.findSome?_eq_some_iff.mp hf
    have hA : A ∈ A_in := hA_eq ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨v₁, v, v₂, hv_eq, hfv, _⟩ := List.findSome?_eq_some_iff.mp hfA
    have hv : v ∈ A.vals := hv_eq ▸ List.mem_append_right _ List.mem_cons_self
    rw [hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildNestedAbsList_mem_cases hAm with ⟨_, _, _, _, hva, _⟩ | ⟨r, _, _, hva, _⟩
      · rw [hva] at hv; simp at hv
      · rw [hva] at hv
        rcases List.mem_append.mp hv with hv_e | hv_o
        · rcases (hb.ext_mem r v).mp hv_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.findSharedLoan?] at hfv
        · exact habs_fsl_out_val hv_o hfv
    · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hv
      exact habs_fsl_out_val hv hfv
  have habs_fsl_out : ∀ e ∈ shrs,
      A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in := by
    intro e he
    have hw_out : Val.loanShr e.ℓ_out e.v_in ∈ (A_out_params e.ρ).1 :=
      (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)
    have hex_A : ∃ A_r ∈ A_in, Val.loanShr e.ℓ_out e.v_in ∈ A_r.vals := by
      by_cases hst : e.ρ = staticRegion
      · rw [hst] at hw_out
        refine ⟨{ absId := staticId, regions := [staticRegion], vals := (A_out_params staticRegion).1, projs := [] }, ?_, hw_out⟩
        rw [hA_in]; exact List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hw_out)
      · have hr := hshr_regs e he hst
        obtain ⟨id_m, wa, edges, hmA⟩ := buildNestedAbsList_mem_main (absIds := absIds) (pipeIds := pipeIds)
          (outerOf := fd_sym.outerRegionsOfInner) (pProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
          (mVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
          (mProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
          (fun _ => []) (fun _ _ => []) (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) hr
        exact ⟨_, hA_in ▸ List.mem_append_left _ hmA, List.mem_append_right _ hw_out⟩
    obtain ⟨A_r, hmA', hvo⟩ := hex_A
    have hsome_A : ∃ wA, A_r.vals.findSome? (Val.findSharedLoan? e.ℓ_out) = some wA := by
      have hne_none : A_r.vals.findSome? (Val.findSharedLoan? e.ℓ_out) ≠ none := by
        intro hn
        have hnone := List.findSome?_eq_none_iff.mp hn _ hvo
        simp [Val.findSharedLoan?] at hnone
      exact Option.ne_none_iff_exists'.mp hne_none
    obtain ⟨wA, hwA⟩ := hsome_A
    have hne_all : A_in.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) ≠ none := by
      intro hn
      have hnone := List.findSome?_eq_none_iff.mp hn _ hmA'
      rw [hwA] at hnone; cases hnone
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne_all
    obtain ⟨e', he', heq_l, rfl⟩ := habs_fsl_inv e.ℓ_out w hw
    have hee : e' = e := by
      have hnd := hb.shrs_out_nodup
      have h1 := find?_eq_some_of_nodup InitShrLeaf.ℓ_out shrs hnd he
      have h2 := find?_eq_some_of_nodup InitShrLeaf.ℓ_out shrs hnd he'
      rw [heq_l] at h2; exact Option.some.inj (h2.symm.trans h1)
    subst hee; exact hw
  have hA_in_nd : (A_in.map RegionAbs.absId).Nodup := by
    simpa only [State.AllUniqueAbs, FunDecl.initSymState_abs] using hpwf.allUniqueAbs
  have hnd_p : (fd_sym.params.map Prod.fst).Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp hnodupVars).2).1
  obtain ⟨hsym_ρ, hbacks_ρ_ns, hbacks_ρ_st, hpar_ρ⟩ := initSym_rho0_props_nested (Eff := Eff)
    hb hnd_p hlh hA_in_nd habs_fsl_out
  have htm_snd : List.Forall₂ (fun τ q => TyMatchesLLBC τ q.1 q.2)
      (fd_sym.params.map Prod.snd) (i.arg_llbcs.zip i.arg_hvs) := by
    generalize fd_sym.params = ps at htm ⊢
    generalize i.arg_llbcs.zip i.arg_hvs = zs at htm ⊢
    induction htm with
    | nil => exact .nil
    | cons h _ ih => exact .cons h ih
  have hag : List.Forall₂ (fun v_param dv_param => ValLiveAgreeData (Val.expandShrLoans A_in v_param) dv_param dv_param)
      paramVals i.arg_hvs :=
    projOutputNestedList_valLiveAgree_expandShrLoans A_in hparams
      (by simpa [hparams.length_eq] using hll) (by simpa [hparams.length_eq] using hlh)
      htm_snd
      (fun r ℓ u hm => by
        rcases (hb.out_mem r _).mp hm with ⟨e, he, _, heq⟩ | ⟨_, _, _, heq⟩
        · cases heq
          refine ⟨?_, fun w hw => ?_⟩
          · have hw_out : Val.loanShr e.ℓ_out e.v_in ∈ (A_out_params e.ρ).1 :=
              (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)
            by_cases hst : e.ρ = staticRegion
            · rw [hst] at hw_out
              exact ⟨{ absId := staticId, regions := [staticRegion], vals := (A_out_params staticRegion).1, projs := [] },
                hA_in ▸ List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hw_out),
                .loanShr e.ℓ_out e.v_in, hw_out, by simp [Val.containsLoanShr]⟩
            · have hr := hshr_regs e he hst
              obtain ⟨id_m, wa, _, hmA⟩ := buildNestedAbsList_mem_main (absIds := absIds) (pipeIds := pipeIds)
                (outerOf := fd_sym.outerRegionsOfInner) (pProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
                (mVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
                (mProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
                (fun _ => []) (fun _ _ => []) (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) hr
              exact ⟨_, hA_in ▸ List.mem_append_left _ hmA, .loanShr e.ℓ_out e.v_in,
                List.mem_append_right _ hw_out, by simp [Val.containsLoanShr]⟩
          · obtain ⟨e', he', heq_l, rfl⟩ := habs_fsl_inv e.ℓ_out w hw
            have hee : e' = e := by
              have hnd := hb.shrs_out_nodup
              have h1 := find?_eq_some_of_nodup InitShrLeaf.ℓ_out shrs hnd he
              have h2 := find?_eq_some_of_nodup InitShrLeaf.ℓ_out shrs hnd he'
              rw [heq_l] at h2; exact Option.some.inj (h2.symm.trans h1)
            rw [hee]
        · cases heq)
  have hsem_body : f_sem' i.arg_hvs = e_body ρ₀ := by
    rw [← hargs_t, hsem_eq args_t, hargs_t, initSymWrapITree_eq _ _ _ _ _ _ hag]
  have hval_no_props := projOutputNestedList_val_no_props hparams
  have hval_no_ls : ∀ v ∈ paramVals, ∀ ℓ, v.containsLoanShr ℓ = Bool.false ∧ v.containsLoanMut ℓ = Bool.false :=
    fun v hv ℓ => ⟨(hval_no_props v hv ℓ).1, (hval_no_props v hv ℓ).2.1⟩
  have hval_no_fsl : ∀ v ∈ paramVals, ∀ ℓ, v.findSharedLoan? ℓ = none :=
    fun v hv ℓ => (hval_no_props v hv ℓ).2.2
  have habs_ls_out : ∀ {r : RegionVar} {w : Val} {ℓ : Loan},
      w ∈ (A_out_params r).1 → w.containsLoanShr ℓ = Bool.true → ∃ e ∈ shrs, e.ℓ_out = ℓ := by
    intro r w ℓ hw_o hcw
    rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp only [Val.containsLoanShr, Bool.or_eq_true] at hcw
      rcases hcw with heq | hsub
      · exact ⟨e, he, (beq_iff_eq.mp heq).symm⟩
      · have hm := hb.shr_match e he
        cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hm.1] at hsub; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, Val.containsLoanShr] at hsub
        · rw [hm.2.2.2.2.valProps.1 ℓ] at hsub; cases hsub
    · simp [Val.containsLoanShr] at hcw
  have habs_ls_mem : ∀ A ∈ A_in, ∀ ℓ, A.containsLoanShr ℓ = Bool.true → ∃ e ∈ shrs, e.ℓ_out = ℓ := by
    intro A hA ℓ hcls
    rw [hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildNestedAbsList_mem_cases hAm with ⟨_, _, _, _, hva, _⟩ | ⟨r, _, _, hva, _⟩
      · simp only [RegionAbs.containsLoanShr, hva, List.any_nil] at hcls; cases hcls
      · simp only [RegionAbs.containsLoanShr, hva, List.any_eq_true] at hcls
        obtain ⟨w, hw, hcw⟩ := hcls
        rcases List.mem_append.mp hw with hw_e | hw_o
        · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsLoanShr] at hcw
        · exact habs_ls_out hw_o hcw
    · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcls
      rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
      exact habs_ls_out hw hcw
  have habs_no_loan_of_ext : ∀ {ℓ : Loan}, ¬ AbsMap.containsLoan A_out_params ℓ →
      ∀ B ∈ A_in, B.containsLoanShr ℓ = Bool.false ∧ B.containsLoanMut ℓ = Bool.false := by
    intro ℓ hdm B hB
    have hno_out : ∀ {r : RegionVar} {w : Val}, w ∈ (A_out_params r).1 →
        w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false := by
      intro r w hw
      exact And.intro
        (Bool.eq_false_iff.mpr fun h => hdm ⟨r, .inl ⟨w, hw, Val.containsLoan_of_containsLoanShr h⟩⟩)
        (Bool.eq_false_iff.mpr fun h => hdm ⟨r, .inl ⟨w, hw, Val.containsLoan_of_containsLoanMut h⟩⟩)
    rw [hA_in] at hB
    rcases List.mem_append.mp hB with hBm | hBs
    · rcases buildNestedAbsList_mem_cases hBm with ⟨_, _, _, _, hvb, _⟩ | ⟨r, _, _, hvb, _⟩
      · simp [RegionAbs.containsLoanShr, RegionAbs.containsLoanMut, hvb]
      · have hno_ext : ∀ w ∈ (A_ext r).1, w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false :=
          fun w hw => by rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsLoanShr, Val.containsLoanMut]
        simp only [RegionAbs.containsLoanShr, RegionAbs.containsLoanMut, hvb, List.any_append, Bool.or_eq_false_iff, List.any_eq_false]
        exact ⟨⟨fun w hw => by rw [(hno_ext w hw).1]; simp, fun w hw => by rw [(hno_out hw).1]; simp⟩,
               ⟨fun w hw => by rw [(hno_ext w hw).2]; simp, fun w hw => by rw [(hno_out hw).2]; simp⟩⟩
    · have hvb := (mem_mkStaticOutAbs_absId hBs).2.2.1
      simp only [RegionAbs.containsLoanShr, RegionAbs.containsLoanMut, hvb, List.any_eq_false]
      exact ⟨fun w hw => by rw [(hno_out hw).1]; simp, fun w hw => by rw [(hno_out hw).2]; simp⟩
  have habs_mut_ext : ∀ m ∈ muts, m.ρ ≠ staticRegion → ∃ A ∈ A_in, Val.borrowMut m.ℓ_ext (Val.ignored m.τ) ∈ A.vals ∧
      ∀ B ∈ A_in, B.containsLoanShr m.ℓ_ext = Bool.false ∧ B.containsLoanMut m.ℓ_ext = Bool.false := by
    intro m hm hne_m
    obtain ⟨id_m, wa, _, hmA⟩ := buildNestedAbsList_mem_main (absIds := absIds) (pipeIds := pipeIds)
      (outerOf := fd_sym.outerRegionsOfInner) (pProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
      (mVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
      (mProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) (hmut_regs m hm hne_m)
    have hme := (hb.ext_mem m.ρ (.borrowMut m.ℓ_ext (.ignored m.τ))).mpr (.inr ⟨m, hm, rfl, rfl⟩)
    exact ⟨_, hA_in ▸ List.mem_append_left _ hmA, List.mem_append_left _ hme,
      habs_no_loan_of_ext (hdisjExtParams m.ℓ_ext (.inl ⟨m.ρ, .inl ⟨_, hme, by simp [Val.containsLoan]⟩⟩)).2.1⟩
  have habs_shr_ext : ∀ e ∈ shrs, e.ρ ≠ staticRegion → ∃ A ∈ A_in, Val.borrowShr e.ℓ_ext e.τ ∈ A.vals ∧
      ∀ B ∈ A_in, B.containsLoanShr e.ℓ_ext = Bool.false ∧ B.containsLoanMut e.ℓ_ext = Bool.false := by
    intro e he hne_e
    obtain ⟨id_m, wa, _, hmA⟩ := buildNestedAbsList_mem_main (absIds := absIds) (pipeIds := pipeIds)
      (outerOf := fd_sym.outerRegionsOfInner) (pProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
      (mVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
      (mProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) (hshr_regs e he hne_e)
    have hee := (hb.ext_mem e.ρ (.borrowShr e.ℓ_ext e.τ)).mpr (.inl ⟨e, he, rfl, rfl⟩)
    exact ⟨_, hA_in ▸ List.mem_append_left _ hmA, List.mem_append_left _ hee,
      habs_no_loan_of_ext (hdisjExtParams e.ℓ_ext (.inl ⟨e.ρ, .inl ⟨_, hee, by simp [Val.containsLoan]⟩⟩)).2.1⟩
  have hprojs_some : ∀ A ∈ A_in, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    have hb_ok : ∀ b : InitSymBLeaf, b.τ.hasShrBorrows = Bool.false →
        ShrSpineOK b.τ b.real.lv = Bool.true := fun b hno => by
      have hwf := b.real_wf
      cases hreal : b.real with
      | owned lv shrOrig =>
        rw [hreal] at hwf; exact ShrSpineOK_of_SymTyMatchesOwn hwf.1 hno
      | shared u_pl shrOrig =>
        rw [hreal] at hwf; exact ShrSpineOK_of_SymTyMatchesShr hwf.2.2.2.1 hno
    intro A hA p hp_m hp_np
    rw [hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildNestedAbsList_mem_cases hAm with ⟨r, _, _, _, _, hpa⟩ | ⟨r, _, _, _, hpa⟩
      · rw [hpa] at hp_m; rcases List.mem_append.mp hp_m with h1 | h2
        · rw [hb.pipe_ext_eq r] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp_np
        · rw [hb.pipe_out_eq r] at h2; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
          simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp_np
      · rw [hpa] at hp_m; rcases List.mem_append.mp hp_m with h_e | h_o
        · rw [hb.ext_projs_eq r] at h_e; obtain ⟨b, hb_f, rfl⟩ := List.mem_map.mp h_e
          have hb_mem := (List.mem_filter.mp hb_f).1
          have hb_own : b.isOwned = Bool.true := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hb_f).2).1
          exact ⟨b.real, hS_ext b hb_mem hb_own, hb_ok b⟩
        · rw [hb.out_projs_eq r] at h_o; obtain ⟨b, hb_f, rfl⟩ := List.mem_map.mp h_o
          exact ⟨b.real, hS_param b (List.mem_filter.mp hb_f).1, hb_ok b⟩
    · rw [(mem_mkStaticOutAbs_absId hAs).2.2.2] at hp_m; cases hp_m
  have hA_symB_out : ∀ {r : RegionVar} {w : Val} {σ : SymId},
      w ∈ (A_out_params r).1 → σ ∈ valAllSymBs w → ∃ u, S_sym σ = some (.shared u []) := by
    intro r w σ hw_o hσw
    rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · have hm_e := hb.shr_match e he
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm_e
      · rw [hm_e.1] at hσw
        cases htb : e.τ.hasBorrows
        · simp [Val.mkSym, htb, valAllSymBs] at hσw
        · simp only [Val.mkSym, htb, ↓reduceIte, valAllSymBs, List.mem_singleton] at hσw; subst hσw
          simp only [htb, ↓reduceIte] at hm_e
          obtain ⟨_, _, _, _, _, _, _, b, hb_m, hb_σ, _, _, hb_real⟩ := hm_e
          exact ⟨e.u_pl, hb_σ ▸ hb_real ▸ hS_param b hb_m⟩
      · simp [valAllSymBs, hm_e.2.2.2.2.valProps.2.2.2.2.1] at hσw
    · simp [valAllSymBs] at hσw
  have hA_symB_ex : ∀ σ ∈ A_in.flatMap (fun A => A.vals.flatMap valAllSymBs),
      ∃ u, S_sym σ = some (.shared u []) := by
    intro σ hσ
    rw [List.mem_flatMap] at hσ; obtain ⟨A, hA, hσA⟩ := hσ
    rw [List.mem_flatMap] at hσA; obtain ⟨w, hw, hσw⟩ := hσA
    rw [hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildNestedAbsList_mem_cases hAm with ⟨_, _, _, _, hva, _⟩ | ⟨r, _, _, hva, _⟩
      · rw [hva] at hw; simp at hw
      · rw [hva] at hw; rcases List.mem_append.mp hw with hw_e | hw_o
        · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [valAllSymBs] at hσw
        · exact hA_symB_out hw_o hσw
    · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
      exact hA_symB_out hw hσw
  have hdisj_eo : ∀ e ∈ shrs, ∀ e' ∈ shrs, e.ℓ_ext ≠ e'.ℓ_out :=
    (initParamsBundleNested_disj_ext_out hb hdisjExt).2.1
  have hfrac_req : ∀ ℓ (A : RegionAbs), A ∈ A_in → A.containsLoanShr ℓ = Bool.true →
      optQpLe (initFracsReq shrs absIds fd_sym.regions A.absId ℓ)
        (FracMap.add (shrPoolFracFold shrs) (FracMap.add (shrParamFracFold shrs) (shrExtFullFold shrs)) ℓ) := by
    intro ℓ A hA hc
    obtain ⟨e, he, rfl⟩ := habs_ls_mem A hA ℓ hc
    have hft_e : FracMap.add (shrPoolFracFold shrs) (FracMap.add (shrParamFracFold shrs) (shrExtFullFold shrs)) e.ℓ_out =
        some e.q.toShrFrac := by
      have hsum_map : FracMap.add (shrPoolFracFold shrs) (FracMap.add (shrParamFracFold shrs) (shrExtFullFold shrs)) =
          FracMap.add (shrOutFullFold shrs) (shrExtFullFold shrs) := by
        rw [← FracMap.add_assoc, FracMap.add_comm (shrPoolFracFold shrs) (shrParamFracFold shrs),
          shrParamFracFold_add_shrPoolFracFold]
        congr 1; induction shrs <;> simp [shrOutFullFold, *]
      have hf_o := list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup he
      have hf_e : shrs.find? (fun x => x.ρ != staticRegion && x.ℓ_ext == e.ℓ_out) = none :=
        List.find?_eq_none.mpr fun x hx hbc =>
          hdisj_eo x hx e he (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hbc).2)
      rw [hsum_map, FracMap.add_apply, shrOutFullFold_apply_ns hb.shrs_out_nodup,
        shrExtFullFold_apply_static hb.shrs_ext_nodup, hf_o, hf_e]; simp [optQpAdd]
    rw [hft_e]; dsimp only [initFracsReq]
    cases initRegionOf absIds fd_sym.regions A.absId with
    | none => trivial
    | some r =>
      dsimp only
      have hnd_r : ((shrs.filter (fun x => x.ρ == r)).map InitShrLeaf.ℓ_out).Nodup :=
        (List.Sublist.map InitShrLeaf.ℓ_out List.filter_sublist).nodup hb.shrs_out_nodup
      rw [shrOutFullFold_apply_ns hnd_r]
      cases hf : (shrs.filter (fun x => x.ρ == r)).find? (fun x => x.ℓ_out == e.ℓ_out) with
      | none => trivial
      | some e' =>
        have hm_f : e' ∈ shrs.filter (fun x => x.ρ == r) := List.mem_of_find?_eq_some hf
        have heq : e'.ℓ_out = e.ℓ_out :=
          beq_iff_eq.mp (List.find?_some (p := fun x : InitShrLeaf => x.ℓ_out == e.ℓ_out) hf)
        have he' : e' = e := by
          have h1 := list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup (List.mem_filter.mp hm_f).1
          rw [heq, list_find?_unique_key InitShrLeaf.ℓ_out hb.shrs_out_nodup he] at h1
          exact Option.some.inj h1.symm
        subst he'; exact optQpLe_refl _
  have hnd_filt : ((muts.filter fun m => isNestedMutSlot m.τ).map InitMutLeaf.ℓ_ext).Nodup :=
    (List.filter_sublist.map _).nodup hb.muts_ext_nodup
  have hinitReg_static : initRegionOf absIds fd_sym.regions staticId = none :=
    initRegionOf_none_of_not_mem fun h => hstaticDisj (List.mem_append_left _ h)
  have hfold_out : foldAbsFrac A_in (initFracsOut shrs absIds fd_sym.regions) = shrExtFullFold shrs := by
    rw [hA_in, foldAbsFrac_append_mkStaticOutAbs]
    · exact foldAbsFrac_buildNested_eq hlenAbs hlenPipe hnodupAbs hnodupRegions hnoStaticReg hshr_regs
    · intro B hB ℓ
      rw [(mem_mkStaticOutAbs_absId hB).1]
      simp [initFracsOut, hinitReg_static, FracMap.empty]
  have hb_len' : paramBlocks.length = fd_sym.params.length := by
    dsimp only [fd_sym]; rw [← hi_fd]; exact hb_len.trans i.hlen_pls
  have hb_len_pls : paramBlocks.length = i.arg_pls.length := hb_len
  have hl_len_pls : i.arg_llbcs.length = i.arg_pls.length :=
    hll.trans (hi_fd ▸ i.hlen_pls.symm)
  have hl_len' : localBlocks'.length = fd.decl.locals.length := by
    simpa [PL.compileFunDecl] using hl_len
  have hcomp_l : (PL.compileFunDecl fd.decl).locals = fd.decl.locals.map (fun p => (p.1, p.2.sizeof)) := rfl
  have hmap_l : List.map (fun p => List.replicate p.snd PL.Cell.bot) (PL.compileFunDecl fd.decl).locals =
      List.map (fun p => List.replicate p.snd.sizeof PL.Cell.bot) fd.decl.locals := by
    rw [hcomp_l, List.map_map]; rfl
  have hownState_from_abs := fun (ctx : NestedResCtx GF) => initSym_ownStateNested_from_abs (hlc := hlc) (GF := GF) (Eff := Eff)
    (γt := γt) (E := E) (fd := fd_sym) (paramVals := paramVals) (A_in := A_in)
    (arg_llbcs := i.arg_llbcs) (arg_hvs := i.arg_hvs) (shrArgs := i.shrArgs)
    (muts := muts) (paramShrs := paramShrs) (syms := syms) (symBs := symBs)
    (ctx := ctx) (S_sym := S_sym) (ρ₀ := ρ₀)
    (fracsAbsReq := initFracsReq shrs absIds fd_sym.regions)
    (fracsAbsOut := initFracsOut shrs absIds fd_sym.regions)
    (paramBlocks := paramBlocks)
    hA_in_nd
    (by simpa only [FunDecl.initSymState] using hu₀)
    (by simpa only [FunDecl.initSymState] using hpwf.uniqueSym)
    hnodupVars (by simpa only [List.length_map] using hparams.length_eq) hb_len' hb.len_shrs
    hll hlh hsym_ρ hpar_ρ hS_param hprojs_some
    hb.shrs_out_nodup hb.shrs_ext_nodup hdisj_eo
    (fun m hm => ⟨(hmap_m m hm).1, fun hne => ⟨(hmap_m m hm).2.1, (hmap_m m hm).2.2.1 hne⟩⟩)
    (fun e he => ⟨(hmap_s e he).1, (hmap_s e he).2.2.2.2.1,
      fun hne => ⟨(hmap_s e he).2.1, (hmap_s e he).2.2.1 hne,
        (hmap_s e he).2.2.2.2.2.1 hne, (hmap_s e he).2.2.2.2.2.2.1 hne⟩⟩)
    hb.shr_match hval_no_ls hval_no_fsl habs_ls_mem habs_fsl_inv habs_fsl_out
    habs_mut_ext habs_shr_ext hfrac_req hfold_out (hb.valAllSymBs_perm A_in habs_fsl_out) hA_symB_ex
    (halloc L S S_sym ρ₀.vars
      (fun m hm => (hmap_m m hm).1)
      (fun e he => ⟨(hmap_s e he).1, (hmap_s e he).2.2.2.2.1⟩)
      hsym_ρ hS_param)
  have hnd_vars_bmap : ((PL.compileFunDecl fd.decl).params ++
      (PL.compileFunDecl fd.decl).retVar :: (PL.compileFunDecl fd.decl).locals.map Prod.fst).Nodup := by
    have hp := (List.Perm.nodup_iff List.perm_middle.symm).mp hnodupVars
    simpa [PL.compileFunDecl, PL.compileVarDecl, SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl, toSymbolicVarTy,
      List.map_map, Function.comp_def] using hp
  have hbmap_eq : EnvMatchesBMap (entryBMap fd_sym paramBlocks localBlocks' retBlock) calleeEnv :=
    bMap_entry_matches_calleeEnv_ns hnd_vars_bmap
      (by simpa [fd_sym, SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl] using hb_len') hl_len' henv
  obtain ⟨henv_bor₀, hshr_bor₀⟩ := InitSym.borrowsHaveLoan h_init hregs
  have habs_sym_out : ∀ {r : RegionVar} {w : Val} {σ : SymId} {τ : Ty},
      w ∈ (A_out_params r).1 → valContainsSymWithTy w σ τ = Bool.true →
      ∃ hv, ρ₀.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := by
    intro r w σ τ hw_o hcw
    rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · have hm_e := hb.shr_match e he
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm_e
      · rw [hm_e.1] at hcw
        obtain ⟨s, hs_m, hs_eq⟩ := List.mem_map.mp hm_e.2.2.2.2.1
        simp only [Prod.mk.injEq] at hs_eq
        obtain ⟨hs1, _, hs3⟩ := hs_eq
        have hσ_eq : e.σ = σ ∧ e.τ = τ := by
          cases htb : e.τ.hasBorrows <;>
            simpa [Val.mkSym, htb, valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] using hcw
        refine ⟨e.hv, hσ_eq.1 ▸ hs1 ▸ hs3 ▸ hsym_ρ s hs_m, ?_⟩
        rw [← hσ_eq.2]
        cases htb : e.τ.hasBorrows
        · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hm_e; exact hm_e.2.2.2.2.2.valHasType
        · simp only [htb, ↓reduceIte] at hm_e; exact hm_e.2.2.2.2.2.1.valHasType
      · obtain ⟨s, hs_m, hs1, hs2, hty⟩ :=
          (unfoldedValMatch_final_props hm_e.2.2.2.2).2.2.2.2.2.2.2.2 σ τ hcw
        exact ⟨s.hv, hs1 ▸ hsym_ρ s hs_m, hs2 ▸ hty⟩
    · simp [valContainsSymWithTy] at hcw
  have habs_sym : ∀ σ τ, (∃ A ∈ Ω₀.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ₀.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := by
    rintro σ τ ⟨A, hA, w, hw, hcw⟩
    rw [FunDecl.initSymState_abs, hA_in] at hA
    rcases List.mem_append.mp hA with hAm | hAs
    · rcases buildNestedAbsList_mem_cases hAm with ⟨_, _, _, _, hva, _⟩ | ⟨r, _, _, hva, _⟩
      · rw [hva] at hw; simp at hw
      · rw [hva] at hw; rcases List.mem_append.mp hw with hw_e | hw_o
        · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [valContainsSymWithTy] at hcw
        · exact habs_sym_out hw_o hcw
    · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
      exact habs_sym_out hw hcw
  have habs_noNested_out : ∀ {r : RegionVar} {w : Val}, w ∈ (A_out_params r).1 → absValNoNestedRef w = Bool.true := by
    intro r w hw_o
    rcases (hb.out_mem r w).mp hw_o with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · have hm_e := hb.shr_match e he
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm_e
      · rw [hm_e.1]; cases htb : e.τ.hasBorrows <;> simp [Val.mkSym, htb, absValNoNestedRef]
      · exact (unfoldedValMatch_final_props hm_e.2.2.2.2).2.2.2.2.2.2.2.1
    · rfl
  have hnr_wf_base : (∀ id v, Ω₀.get? id = some v → EnvSymWTAt ρ₀.vars v) →
      NestedReorgBaseWF Ω₀ ρ₀ := fun hwt =>
    { wf := hpwf
      symWT := fun σ τ hcon => by
        rcases hcon with ⟨id, v, hg, hwc⟩ | hA
        · exact hwt id v hg σ τ hwc
        · exact habs_sym σ τ hA
      projWF := hspwf
      waitsOnWF := hwswf
      loanShrClean := hlsc
      pendingProjWF := hppwf
      pendingProjSlotWF := InitSym.pendingProjSlotWF h_init
      absNoNestedRef := fun A hA w hw => by
        rw [FunDecl.initSymState_abs, hA_in] at hA
        rcases List.mem_append.mp hA with hAm | hAs
        · rcases buildNestedAbsList_mem_cases hAm with ⟨_, _, _, _, hva, _⟩ | ⟨r, _, _, hva, _⟩
          · rw [hva] at hw; simp at hw
          · rw [hva] at hw; rcases List.mem_append.mp hw with hw_e | hw_o
            · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
            · exact habs_noNested_out hw_o
        · rw [(mem_mkStaticOutAbs_absId hAs).2.2.1] at hw
          exact habs_noNested_out hw
      uniqueLoanShr := hu₀
      envBorrowsHaveLoan := henv_bor₀
      sharedLoansBorrowsHaveLoan := hshr_bor₀
      staticRegionsWF := InitSym.staticRegionsWF h_init }
  have hA_main_nd : (A_in_main.map RegionAbs.absId).Nodup := by
    have hnd := hA_in_nd
    rw [hA_in, List.map_append, List.nodup_append] at hnd
    exact hnd.1
  have hwaits_disj_main : ∀ C ∈ A_in_main, staticId ∉ C.waitsOn := by
    intro C hC hmem_w
    dsimp only [A_in_main, buildNestedAbsList] at hC
    obtain ⟨r', _, hmem'⟩ := List.mem_flatMap.mp hC
    split at hmem'
    · rename_i hni'
      rcases List.mem_cons.mp hmem' with rfl | hmem2
      · obtain ⟨_, _, hlk⟩ := List.mem_filterMap.mp hmem_w
        exact hstaticDisj (List.mem_append_left _ (List.of_mem_zip (lookupRegionAbsId?_mem_pair hlk)).1)
      · rcases List.mem_cons.mp hmem2 with rfl | hnil
        · obtain ⟨id_p', hl_p', hm_p'⟩ := lookupRegionAbsId_mem hlenPipe (List.contains_iff_mem.mp hni')
          rw [hl_p', Option.getD_some] at hmem_w
          rw [List.mem_singleton.mp hmem_w] at hstaticDisj
          exact hstaticDisj (List.mem_append_right _ (List.of_mem_zip hm_p').1)
        · cases hnil
    · rcases List.mem_cons.mp hmem' with rfl | hnil
      · cases hmem_w
      · cases hnil
  unfold LLBC.Iris.LUpd
  iintro Hth
  imod (allocSyncGhostMaps (hlc := hlc) (GF := GF) hnd_filt) with Hghost_ex
  icases Hghost_ex with ⟨%γOf, Hghost⟩
  obtain ⟨hu_p, fe_p, Hown_p_rule⟩ := hownState_from_abs (initSyncResCtx γOf muts A_in_main)
    (by
      rw [hA_in]
      refine consumers_wf_append_mkStaticOutAbs hwaits_disj_main ?_ (fun _ => rfl) ?_
      · dsimp only [initSyncResCtx]
        have hfn : A_in_main.find? (fun P => P.absId == staticId) = none :=
          List.find?_eq_none.mpr fun P hP hc =>
            hstaticDisj ((beq_iff_eq.mp hc) ▸ buildNestedAbsList_absId_mem
              (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => [])
              (noPureShr := fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee)
              hlenAbs hlenPipe hnodupAbs hnodupRegions (hnodupRegions.filter _) hP)
        rw [hfn]
      · exact buildNestedAbsList_syncCtx_dag (GF := GF) γOf muts
          (pProjs := fun ρ => P_ext ρ ++ P_out_params ρ)
          (mVals := fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
          (mProjs := fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
          (noPureShr := fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee)
          hne hlenAbs hlenPipe hnodupAbs hnodupRegions hws2 hA_main_nd)
  have hmap_sep : ∀ (l : List InitMutLeaf) (P : Loan → IProp GF),
      ([∗list] ℓ ∈ l.map InitMutLeaf.ℓ_ext, P ℓ) ⊢ [∗list] m ∈ l, P m.ℓ_ext := fun l P => by
    induction l with
    | nil => exact .rfl
    | cons _ _ ih =>
      rw [List.map_cons]; iintro ⟨H1, H2⟩; isplitl [H1]; · iexact H1
      · iapply ih; iexact H2
  ihave Hghost' := hmap_sep _ _ $$ Hghost
  ihave Habs_own_main := (initNestedAbsList_own (hlc := hlc) (GF := GF) (Eff := Eff) (γt := γt) (E := E) (γOf := γOf) hb hlenAbs hlenPipe hnodupAbs
    hnodupRegions hnoStaticReg hmut_regs hmut_nest_ns hshr_regs
    (fun m hm _ => (hmap_m m hm).1.trans (hmap_m m hm).2.1.symm)
    (fun e he hne => ⟨(hmap_s e he).1.trans (hmap_s e he).2.1.symm,
      (hmap_s e he).2.2.2.2.1.trans ((hmap_s e he).2.2.2.2.2.1 hne).symm⟩)
    hS_eq (noPureShr := fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee)
    (fun id hid => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hid
      exact hbacks_ρ_ns B (hA_in ▸ List.mem_append_left _ hB)
        (isStatic_false_of_mem_buildNestedAbsList hnoStaticReg hB))).2 $$ Hghost'
  have hstat_noNested : ∀ w ∈ (A_out_params staticRegion).1, valNoNestedLoanShr w = Bool.true := by
    have hno_ls : ∀ (u : Val), (∀ ℓ, u.containsLoanShr ℓ = Bool.false) → valHasNoLoanShr u = Bool.true := by
      intro u; induction u with
      | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ | loanMut _ _ =>
        intro _; rfl
      | left a _ ih | right a _ ih | borrowMut _ a ih => intro h; exact ih h
      | pair a b iha ihb =>
        intro h; simp only [valHasNoLoanShr, Bool.and_eq_true]
        exact ⟨iha fun ℓ => (Bool.or_eq_false_iff.mp (h ℓ)).1, ihb fun ℓ => (Bool.or_eq_false_iff.mp (h ℓ)).2⟩
      | loanShr ℓ₀ _ _ => intro h; have h0 := h ℓ₀; simp [Val.containsLoanShr] at h0
    intro w hw
    rcases (hb.out_mem staticRegion w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · have hm := hb.shr_match e he
      cases hu : e.isUnfolded <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
      · rw [hm.1]; cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, valNoNestedLoanShr, valHasNoLoanShr]
      · exact hno_ls e.v_in hm.2.2.2.2.valProps.1
    · rfl
  ihave Habs_own_app := (ownAbsListNested_append_mkStaticOutAbs (ρ := ρ₀)
    (hparams.staticRegion_spec hparamShape).2.2 hstat_noNested
    (fun B hB => ⟨fun _ => .ret [], hbacks_ρ_st B (hA_in ▸ List.mem_append_right _ hB)
      (mkStaticOutAbs_staticWF (hparams.staticRegion_spec hparamShape).2.2 B hB).1⟩)
    (fun ℓ => by dsimp only [initFracsReq]; rw [hinitReg_static]; rfl)
    (fun ℓ => by dsimp only [initFracsOut]; rw [hinitReg_static]; rfl)) $$ Habs_own_main
  have hA_own_eq : OwnAbsListNested (GF := GF) γt E L S S_sym ρ₀ (initSyncResCtx γOf muts A_in_main)
      (initFracsReq shrs absIds fd_sym.regions) (initFracsOut shrs absIds fd_sym.regions)
      (A_in_main ++ mkStaticOutAbs staticId (A_out_params staticRegion).1) =
    OwnAbsListNested (GF := GF) γt E L S S_sym ρ₀ (initSyncResCtx γOf muts A_in_main)
      (initFracsReq shrs absIds fd_sym.regions) (initFracsOut shrs absIds fd_sym.regions) A_in :=
    congrArg (OwnAbsListNested (GF := GF) γt E L S S_sym ρ₀ (initSyncResCtx γOf muts A_in_main)
      (initFracsReq shrs absIds fd_sym.regions) (initFracsOut shrs absIds fd_sym.regions)) hA_in.symm
  irevert Habs_own_app; rw [hA_own_eq]; iintro Habs_own
  ihave Hblks_sp := (PL.Iris.ownBlocks_append _ _).mp $$ Hblks
  icases Hblks_sp with ⟨Hblks_p, Hblks_l⟩
  have hrp := register_param_blocks_ns (GF := GF) (γt := γt) (E := E) hb_len_pls hl_len_pls
  dsimp only [LLBC.Iris.LUpd] at hrp
  imod hrp $$ Hblks_p Hown_vals Hth with ⟨Hth, Hvar_p⟩
  irevert Hblks_l; rw [hmap_l]; iintro Hblks_l
  have hrb := register_bot_blocks_ns (GF := GF) (γt := γt) (E := E) hl_len'
  dsimp only [LLBC.Iris.LUpd] at hrb
  imod hrb $$ Hblks_l Hth with ⟨Hth, Hvar_l⟩
  have hrr := LLBC.Iris.llbcThread_register_block_bot (GF := GF) (γt := γt) (E := E) (bi := retBlock) (τ := fd.decl.retTy)
  dsimp only [LLBC.Iris.LUpd] at hrr
  imod hrr $$ Hret_sz Hret_sl Hth with ⟨Hth, Hvar_r⟩
  ihave Hst_p := Hown_p_rule $$ Hvar_p Hshr_bag Habs_own
  irevert Hvar_r; rw [← toLLBCTy_toSymbolicTy_eq_ns fd.decl.retTy]; iintro Hvar_r
  ihave Hvar_r' := (by exact .rfl : (retBlock ↦var[γt] LLBC.Val.bot (toLLBCTy (toSymbolicTy fd.decl.retTy)) : IProp GF) ⊢
    retBlock ↦var[γt] LLBC.Val.bot (toLLBCTy (toSymbolicFunDecl fd.decl).retTy)) $$ Hvar_r
  have hnodupVars_decl : ((toSymbolicFunDecl fd.decl).retVar ::
      ((toSymbolicFunDecl fd.decl).params.map Prod.fst ++ (toSymbolicFunDecl fd.decl).locals.map Prod.fst)).Nodup :=
    hnodupVars
  have hu_p_decl : ((State.empty.pushAbsList A_in).bindVars
      (((toSymbolicFunDecl fd.decl).params.map Prod.fst).zip paramVals)).UniqueLoanShr :=
    hu_p
  have hpin_decl : ExtSymCtxPin (initExtSymCtx symBs) (initSymCtx symBs)
      ((toSymbolicFunDecl fd.decl).initSymState paramVals A_in) :=
    hpin
  have hst_p_rw : OwnStateNested (GF := GF) γt E (initLoanMap muts paramShrs.flatten)
      (initShrCtxStatic paramShrs.flatten) S_sym (fun x => none)
      (bindBMap (fun x => none) ((List.map Prod.fst fd_sym.params).zip paramBlocks))
      (initSyncResCtx γOf muts A_in_main) fe_p (fun x => FracMap.empty)
      (initFracsReq shrs absIds fd_sym.regions) (initFracsOut shrs absIds fd_sym.regions)
      (shrPoolFracFold paramShrs.flatten) (shrExtFullFold paramShrs.flatten)
      (List.map InitShrLeaf.ℓ_out paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
      ((State.empty.pushAbsList A_in).bindVars ((List.map Prod.fst fd_sym.params).zip paramVals)) ρ₀ =
      OwnStateNested (GF := GF) γt E (initLoanMap muts paramShrs.flatten)
        (initShrCtxStatic paramShrs.flatten) S_sym (fun x => none)
        (bindBMap (fun x => none) ((List.map Prod.fst (toSymbolicFunDecl fd.decl).params).zip paramBlocks))
        (initSyncResCtx γOf muts A_in_main) fe_p (fun x => FracMap.empty)
        (initFracsReq shrs absIds (toSymbolicFunDecl fd.decl).regions)
        (initFracsOut shrs absIds (toSymbolicFunDecl fd.decl).regions)
        (shrPoolFracFold paramShrs.flatten) (shrExtFullFold paramShrs.flatten)
        (List.map InitShrLeaf.ℓ_out paramShrs.flatten)
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
        ((State.empty.pushAbsList A_in).bindVars
          ((List.map Prod.fst (toSymbolicFunDecl fd.decl).params).zip paramVals)) ρ₀ := rfl
  irevert Hst_p; rw [hst_p_rw]; iintro Hst_p
  ihave Hbase_decl := initSym_register_locals_ret (retBlock := retBlock) hnodupVars_decl hl_len' hu_p_decl hpin_decl $$ Hst_p Hvar_l Hvar_r'
  have hbase_rw : OwnStateNestedBaseFrameAt (GF := GF) (Eff := Eff) γt E
      (entryBMap (toSymbolicFunDecl fd.decl) paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten) (initLoanExt muts paramShrs.flatten)
      (initShrExt paramShrs.flatten) (initSyncResCtx γOf muts A_in_main)
      ((toSymbolicFunDecl fd.decl).initSymState paramVals A_in) ρ₀ (initExtSymCtx symBs) =
      OwnStateNestedBaseFrameAt (GF := GF) (Eff := Eff) γt E
        (entryBMap fd_sym paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten) (initLoanExt muts paramShrs.flatten)
        (initShrExt paramShrs.flatten) (initSyncResCtx γOf muts A_in_main) Ω₀ ρ₀ (initExtSymCtx symBs) := rfl
  irevert Hbase_decl; rw [hbase_rw]; iintro Hbase
  ihave ⟨%hwt, Hbase⟩ := ownStateNestedBaseFrameAt_extract_envSymWT $$ Hbase
  imodintro
  isplitl [Hth]; · iexact Hth
  iexists muts, paramShrs, syms, symBs, (initSyncResCtx γOf muts A_in_main), ρ₀
  isplitl []
  · ipureintro
    refine ⟨hb, fun ℓ h => ⟨(hdisjExtParams ℓ h).2.1, (hdisjExtParams ℓ h).2.2⟩,
      fun σ h => ⟨(hdisjExtParamsSym σ h).2.1, (hdisjExtParamsSym σ h).2.2⟩,
      fun r S_sym' hS hlen => hconcMut r S_sym' hS hlen,
      fun r S_sym' hS => hconcShr r S_sym' hS,
      hbmap_eq, hnr_wf_base hwt, rfl, rfl, rfl, rfl, initSyncResCtx_universalWF γOf muts A_in_main⟩
  · isplitl [Hbase]; · iexact Hbase
    · rw [← hsem_body]; iexact Hwp_sem

end InitNestedEntrySound

/-! ## Section 3: Stage 1b Exit Extraction & `finalSym_{mk,mkNested}_exit_to_funSpecPostNested` -/

section ExitExtractionNested

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

theorem finalContNestedITree_eq {E : LeanDev.ITree.Effect} (fd : FunDecl)
    (allAbsIds : List AbsId) (Ω₁ : State) (ρ : SemEnv E) {dv_ret : DataVal} {backs : List (BackClosure E)}
    (hret : if fd.retTy == .unit then dv_ret = .lit .unit
      else ρ.getVar (.prog fd.retVar) = some dv_ret)
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ allAbsIds = some backs else backs = []) :
    finalContNestedITree fd allAbsIds Ω₁ ρ =
      LeanDev.ITree.ITree.ret (dv_ret, normalizeFinalBacksNested fd (adaptFinalBacksNested fd Ω₁ allAbsIds backs)) := by
  dsimp only [finalContNestedITree]
  have hnil : normalizeFinalBacksNested (E := E) fd (adaptFinalBacksNested fd Ω₁ allAbsIds []) = [] := by
    have ha : adaptFinalBacksNested (E := E) fd Ω₁ allAbsIds [] = [] := by
      dsimp only [adaptFinalBacksNested]; split
      · rfl
      · cases fd.regions with
        | nil => rfl
        | cons _ _ =>
          cases allAbsIds with
          | nil => rfl
          | cons _ ids => cases ids <;> rfl
    rw [ha]; dsimp only [normalizeFinalBacksNested]; split <;> simp
  cases hu : fd.retTy == .unit <;> simp only [hu, ↓reduceIte, Bool.false_eq_true] at hret ⊢
  · simp [hret]; cases hm : fd.hasNonStaticMutSignature <;> simp_all
  · subst hret; simp; cases hm : fd.hasNonStaticMutSignature <;> simp_all

theorem wpWith_finalContNestedITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect} (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF E)
    (M : CoPset) (Φ_panic : IProp GF)
    (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁ : State) (ρ : SemEnv E)
    {dv_ret : DataVal} {backs : List (BackClosure E)}
    (hret : if fd.retTy == .unit then dv_ret = .lit .unit
      else ρ.getVar (.prog fd.retVar) = some dv_ret)
    (hbacks : if fd.hasNonStaticMutSignature then lookupBacksITree ρ allAbsIds = some backs else backs = [])
    (Φ : FnRetData E → IProp GF) :
    LeanDev.ITree.Iris.wpWith MSpecs M Φ_panic (finalContNestedITree fd allAbsIds Ω₁ ρ) Φ =
      iprop(|={M}=> Φ (dv_ret, normalizeFinalBacksNested fd (adaptFinalBacksNested fd Ω₁ allAbsIds backs))) := by
  rw [finalContNestedITree_eq fd allAbsIds Ω₁ ρ hret hbacks, LeanDev.ITree.Iris.wpWith_ret]

theorem normalizeFinalBacksNested_eq_normalizeFinalBacks {E : LeanDev.ITree.Effect}
    (fd : FunDecl) (hnested : fd.nestedInnerRegions = []) (backs : List (BackClosure E)) :
    normalizeFinalBacksNested fd backs = normalizeFinalBacks fd backs := by
  have hno_inner : ∀ ρ ∈ fd.regions, isNestedInnerRegion fd.params fd.retTy ρ = Bool.false := by
    intro ρ hρ
    by_cases hc : isNestedInnerRegion fd.params fd.retTy ρ = Bool.true
    · have hmem : ρ ∈ fd.nestedInnerRegions := by
        dsimp only [FunDecl.nestedInnerRegions]
        exact List.mem_filter.mpr ⟨hρ, hc⟩
      rw [hnested] at hmem; cases hmem
    · exact Bool.eq_false_iff.mpr hc
  have go_list : ∀ rs : List RegionVar,
      (∀ ρ ∈ rs, isNestedInnerRegion fd.params fd.retTy ρ = Bool.false) →
      (rs.flatMap fun ρ =>
        if isNestedInnerRegion fd.params fd.retTy ρ then [fd.pipeInDataTysAt ρ, fd.mainInDataTysAt ρ]
        else [fd.retTy.mutBorrowDataTysAt ρ]) =
        rs.map (fun ρ => fd.retTy.mutBorrowDataTysAt ρ) := by
    intro rs hrs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons, List.map_cons, hrs r List.mem_cons_self,
        Bool.false_eq_true, ↓reduceIte, List.singleton_append]
      exact congrArg _ (ih fun ρ hρ => hrs ρ (List.mem_cons_of_mem _ hρ))
  have hlist : fd.nestedBackInDataTysList = fd.regions.map (fun ρ => fd.retTy.mutBorrowDataTysAt ρ) :=
    go_list fd.regions hno_inner
  dsimp only [normalizeFinalBacksNested, normalizeFinalBacks]
  rw [hlist, List.length_map]
  have go_zip : ∀ (rs : List RegionVar) (bs : List (BackClosure E)),
      ((rs.map (fun ρ => fd.retTy.mutBorrowDataTysAt ρ)).zip bs).map (fun (inTys, b) => normalizeBackIn inTys b) =
        (rs.zip bs).map (fun (r, b) => normalizeBackIn (fd.retTy.mutBorrowDataTysAt r) b) := by
    intro rs bs
    induction rs generalizing bs with
    | nil => simp
    | cons r rs ih =>
      cases bs with
      | nil => simp
      | cons b bs =>
        simp only [List.map_cons, List.zip_cons_cons]
        exact congrArg _ (ih bs)
  split
  · exact go_zip fd.regions backs
  · rfl

theorem funSpecPostNested_eq_funSpecPost {hlc : HasLC} (γt : LLBC.ThreadId) (E : CoPset)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog)
    (hflat : i.fd.isStage1aFlatSig = Bool.true) :
    funSpecPostNested γt E i =
      funSpecPost γt E ⟨i.fnName, i.fd, i.hfd, i.arg_pls, i.arg_llbcs, i.arg_hvs, i.shrArgs,
        i.hlen_pls, i.Φ_panic, i.Ψ_itree⟩ := by
  funext w
  cases w with
  | val vs_ret =>
    dsimp only [funSpecPostNested, funSpecPost]
    simp only [hflat, ↓reduceIte]
    rfl
  | eff e =>
    cases e <;> rfl

private theorem hasNestedMut_eq_false_of_flatMut :
    ∀ (τ : Ty), τ.flatMut = Bool.true → τ.hasNestedMut = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [Ty.flatMut, Bool.and_eq_true] at h
    simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_flatMut τ₀ h.1,
      hasNestedMut_eq_false_of_flatMut τ₁ h.2]
  | .sum τ₀ τ₁, h => by
    simp only [Ty.flatMut, Bool.and_eq_true] at h
    simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_flatMut τ₀ h.1,
      hasNestedMut_eq_false_of_flatMut τ₁ h.2]
  | .ref _ τ₀, h => by
    dsimp only [Ty.flatMut] at h
    exact hasNestedMut_eq_false_of_flatMut τ₀ h
  | .refMut _ τ₀, h => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at h
    simp [Ty.hasNestedMut, h, hasNestedMut_eq_false_of_hasBorrows_false h]
  | .unsafeCell τ₀, h => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at h
    simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_hasBorrows_false h]

private theorem projOutput_hasNoNestedMut {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → τ.hasNestedMut = Bool.false
  | _, _, _, .symbolic hnb _ => hasNestedMut_eq_false_of_hasBorrows_false hnb
  | _, _, _, .pair h₀ h₁ _ => by
    dsimp only [Ty.hasNestedMut]
    rw [projOutput_hasNoNestedMut h₀, projOutput_hasNoNestedMut h₁]
  | _, _, _, .shared hflat _ _ _ _ => by
    dsimp only [Ty.hasNestedMut]
    exact hasNestedMut_eq_false_of_flatMut _ hflat
  | _, _, _, .sharedUnfold _ hunf _ _ _ => by
    dsimp only [Ty.hasNestedMut]
    exact hasNestedMut_eq_false_of_flatMut _ (Ty.canUnfoldShared_flatMut hunf)
  | _, _, _, .mut hnb _ _ => by
    simp only [Ty.hasNestedMut, hnb, Bool.false_and, Bool.false_or]
    exact hasNestedMut_eq_false_of_hasBorrows_false hnb
  | _, _, _, .symProj _ hflat _ _ _ => hasNestedMut_eq_false_of_flatMut _ hflat

/-- Stage 1b return bundle extracted from `ProjOutputNested` + `OwnValLoanFrac` + `symRawShrBagOf`. -/
structure RetProjBundleNested (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (τ : Ty)
    (A_out_ret_main : RegionVar → List Val × List AbsProj)
    (A_out_ret_pipe : RegionVar → List AbsProj)
    (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
    (f_bor f_loan : FracMap) (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List RetMutLeaf) (shrs : List RetShrLeaf)
    (symBs nestedSymBs : List RetSymBLeaf) : Prop where
  f_loan_empty : f_loan = FracMap.empty
  f_bor_eq : f_bor = retShrEnvFold shrs
  ty_match : TyMatchesLLBC τ v_ret_llbc hv_ret
  shr_match : ShrTokMatch shrRets (llbcShrLeavesNested τ v_ret_llbc hv_ret)
  shrRets_perm : shrRets.Perm
    ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++
      (symBs ++ nestedSymBs).flatMap RetSymBLeaf.shrRets)
  shr_LS : ∀ e ∈ shrs, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv)
  symB_S : ∀ b ∈ symBs, S_sym b.σ = some b.real
  nestedSymB_S : ∀ b ∈ nestedSymBs, S_sym b.σ = some b.real
  v_in_noBorrowMut : ∀ e ∈ shrs, e.v_in.activeBorrowsMutData = []
  mut_out : ∀ r, (A_out_ret_main r).1.flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ret, m.τ)
  mut_llbc : ∀ r, llbcLoansAt r τ v_ret_llbc =
    (muts.filter (fun m => m.ρ == r)).map fun m => (L m.ℓ_ret, m.τ)
  mut_nested_props : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false ∨
    (m.τ.hasBorrows = Bool.true ∧ m.τ.flatMut = Bool.true ∧
      m.τ.noRefInRef = Bool.true ∧ m.τ.containsRegion m.ρ = Bool.false)
  pipe_projs_eq : ∀ r, A_out_ret_pipe r =
    (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m =>
      .pendingProjBorrows m.ℓ_ret m.τ [r]
  pipe_llbc_eq : ∀ r, llbcNestedPendingBorrowsAt r τ v_ret_llbc =
    (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m =>
      (L m.ℓ_ret, m.τ)
  out_mem : ∀ r w, w ∈ (A_out_ret_main r).1 ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_ret e.v_in) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_ret m.τ)
  out_projs_mem : ∀ r p, p ∈ (A_out_ret_main r).2 ↔
    ∃ b ∈ symBs ++ nestedSymBs,
      b.isOwned = Bool.true ∧ b.τ.containsRegion r = Bool.true ∧ p = .projLoans b.σ b.τ [r]
  shrs_nodup : (shrs.map RetShrLeaf.ℓ_ret).Nodup
  projLoans_len : ∀ r, ((A_out_ret_main r).2.filterMap AbsProj.projLoansSlotData?).length =
    (llbcMutProjSlotsAt r τ v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r τ v_ret_llbc).length

private theorem retProjOutput_mut_noBor {Ω₀ : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω₀ τ v A → ∀ r w, w ∈ (A r).1 →
      ∀ ℓ τ', w = .loanMut ℓ τ' → τ'.hasBorrows = Bool.false
  | _, _, _, .symbolic _ _, _, _, h, _, _, _ => by cases h
  | _, _, _, .pair h₀ h₁ _, r, w, hw, ℓ, τ', hwe => by
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact retProjOutput_mut_noBor h₀ r w hw₀ ℓ τ' hwe
    · exact retProjOutput_mut_noBor h₁ r w hw₁ ℓ τ' hwe
  | _, _, _, .shared _ _ _ _ _, r, w, hw, ℓ, τ', hwe => by
    dsimp only at hw; split at hw
    · simp only [List.mem_singleton] at hw; cases hw.symm.trans hwe
    · cases hw
  | _, _, _, .sharedUnfold _ _ _ hinner _, r, w, hw, ℓ, τ', hwe => by
    rcases List.mem_append.mp hw with h0 | h1
    · split at h0
      · simp only [List.mem_singleton] at h0; cases h0.symm.trans hwe
      · cases h0
    · exact retProjOutput_mut_noBor hinner r w h1 ℓ τ' hwe
  | _, _, _, .mut hnb _ _, r, w, hw, ℓ, τ', hwe => by
    dsimp only at hw; split at hw
    · simp only [List.mem_singleton] at hw; cases hw.symm.trans hwe; exact hnb
    · cases hw
  | _, _, _, .symProj _ _ _ _ _, r, w, hw, ℓ, τ', hwe => by
    dsimp only at hw; split at hw <;> cases hw

theorem retProjOutputNested_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω₀ : State}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {τ : Ty} {v_out : Val}
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    (hret : ProjOutputNested Ω₀ τ v_out A_out_ret_main A_out_ret_pipe)
    (hshr_val : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ v u_pl hv_s S_sym)
    {ls_pool : List Loan} (hls_nd : ls_pool.Nodup) :
    ∀ {f_bor f_loan f_pool : FracMap} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal},
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) →
      (∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 → optFracIsPos (f_pool ℓ)) →
      OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v_out v_ret_llbc hv_ret S_sym ∗
        symRawShrBagOf γt S_sym (valAllSymBs v_out) ∗
        shrTokBag γt L S f_pool ls_pool ⊢
        ∃ (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
            (muts : List RetMutLeaf) (shrs : List RetShrLeaf)
            (symBs nestedSymBs : List RetSymBLeaf) (f_pool' : FracMap),
          ⌜RetProjBundleNested L S S_sym τ A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
              f_bor f_loan shrRets muts shrs symBs nestedSymBs ∧
            f_pool = FracMap.add (retShrPoolFold shrs) f_pool' ∧
            (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ))⌝ ∗
          rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag γt L S f_pool' ls_pool ∗
          ⌜(∀ r hvs,
              (llbcMutProjSlotsAt r τ v_ret_llbc = [] ∨
                llbcNestedRetMutProjSlotsAt r τ v_ret_llbc = []) →
              hvs.length =
                (llbcMutProjSlotsAt r τ v_ret_llbc ++
                  llbcNestedRetMutProjSlotsAt r τ v_ret_llbc).length →
              (concreteProjMut (GF := GF) γt r
                (llbcMutProjSlotsAt r τ v_ret_llbc ++
                  llbcNestedRetMutProjSlotsAt r τ v_ret_llbc) hvs ⊢
                absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs)) ∧
           (∀ r,
            (rawShrTokBag (GF := GF) γt
                (shrTokAt r ((symBs ++ nestedSymBs).flatMap RetSymBLeaf.shrRets)) ∗
              concreteProjShr γt r
                (adtShrSlotsAt r τ v_ret_llbc ++ llbcNestedAdtShrSlotsAt r τ v_ret_llbc) ⊢
              absProjShrInputs γt S_sym (A_out_ret_main r).2))⌝ := by
  induction hret with
  | @base τ v A_m hp =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov hf_pos
    have hnn := projOutput_hasNoNestedMut hp
    iintro H
    icases (retProjOutput_extract (GF := GF) (γt := γt) hp hshr_val hls_nd hf_cov hf_pos) $$ H with
      ⟨%shrRets, %muts, %shrs, %symBs, %f_pool', ⟨%hb, %hf_eq', %hf_cov', %hf_pos'⟩, Hraw, Hpool', ⟨%hpm, %hps⟩⟩
    have hno_bor : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false := fun m hm => by
      have hw : .loanMut m.ℓ_ret m.τ ∈ (A_m m.ρ).1 :=
        (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩)
      exact retProjOutput_mut_noBor hp m.ρ _ hw m.ℓ_ret m.τ rfl
    have hfil_nil : ∀ r, (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) = [] := fun r =>
      List.filter_eq_nil_iff.mpr fun m hm => by
        simp [isNestedMutSlot, hno_bor m hm]
    iexists shrRets, muts, shrs, symBs, [], f_pool'
    isplitl []
    · ipureintro
      refine ⟨⟨hb.f_loan_empty, hb.f_bor_eq, hb.ty_match, ?_, by simpa using hb.shrRets_perm,
        hb.shr_LS, hb.symB_S, (by nofun), hb.v_in_noBorrowMut, hb.mut_out, hb.mut_llbc,
        fun m hm => .inl (hno_bor m hm),
        fun r => by rw [hfil_nil r]; rfl,
        fun r => by
          rw [hfil_nil r, List.map_nil]
          exact llbcNestedPendingLoansAt_eq_nil_of_hasNestedMut_false hnn,
        hb.out_mem, by simpa using hb.out_projs_mem, hb.shrs_nodup, fun r => ?_⟩,
        hf_eq', hf_cov', hf_pos'⟩
      · rw [llbcShrLeavesNested_eq_of_hasNestedMut_false hnn hb.ty_match]; exact hb.shr_match
      · dsimp only [llbcNestedRetMutProjSlotsAt]
        rw [llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false hnn, List.append_nil]
        exact hb.projLoans_len r
    isplitl [Hraw]; · iexact Hraw
    isplitl [Hpool']; · iexact Hpool'
    · ipureintro
      refine ⟨fun r hvs _ hlen => ?_, fun r => ?_⟩
      · dsimp only [llbcNestedRetMutProjSlotsAt] at hlen ⊢
        rw [llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false hnn, List.append_nil] at hlen ⊢
        exact hpm r hvs hlen
      · rw [List.append_nil, llbcNestedAdtShrSlotsAt_eq_nil_of_hasNestedMut_false hnn, List.append_nil]
        exact hps r
  | @refMutNested ρ' τ_in ℓ σ hbor hflat hnoSelf _ _ hnoRef =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov _
    dsimp only [OwnValLoanFrac, valAllSymBs, symRawShrBagOf]
    iintro ⟨⟨%v_in_llbc, %hveq, %shrOrig, ⟨%hρ_lk, %hS_sym, %hsym_own, %hsm_orig, %hsz, %hfb, %hfl⟩⟩, Hsb, Hpool⟩
    subst hveq
    irevert Hsb; rw [hS_sym]; dsimp only [SymReal.shrOrig]; iintro ⟨Htok, _⟩
    obtain ⟨shrRets, hsm_r, hmap_eq⟩ := symShrLeaves_to_shrTokMatch_refl hflat hsym_own hsm_orig
    let m : RetMutLeaf := ⟨ρ', ℓ, L ℓ, τ_in⟩
    let b : RetSymBLeaf := ⟨σ, τ_in, hv_ret, .owned v_in_llbc shrOrig, shrRets, true,
      hnoRef, hflat, hbor, ⟨hsym_own, hsm_orig, hsm_r, hmap_eq.symm, rfl⟩⟩
    have htm_r : TyMatchesLLBC τ_in v_in_llbc hv_ret := hsym_own.to_tyMatchesLLBC_of_flatMut hflat
    have htm_mut : TyMatchesLLBC (.refMut ρ' τ_in) (.borrowMut (L ℓ) v_in_llbc) hv_ret :=
      .mutProj hbor hflat hsym_own
    have hmap_fr : shrOrig.map (fun x => (x.1, x.2.1.toShrFrac, x.2.2)) =
        shrRets.map (fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := by
      rw [← hmap_eq, List.map_map]; rfl
    iexists shrRets, [m], [], [], [b], f_pool
    isplitl []
    · ipureintro
      refine ⟨⟨hfl, hfb, htm_mut, ?_, by simp [b], (by nofun), (by nofun),
        fun b' hb' => by simp only [List.mem_singleton] at hb'; subst hb'; exact hS_sym,
        (by nofun),
        fun r => ?_, fun r => ?_,
        fun m' hm' => by simp only [List.mem_singleton] at hm'; subst hm'; exact .inr ⟨hbor, hflat, hnoRef, hnoSelf⟩,
        fun r => ?_, fun r => ?_, fun r w => ?_, fun r p => ?_, .nil, fun r => ?_⟩,
        (FracMap.empty_add f_pool).symm, hf_cov, fun _ h => h⟩
      · simp [llbcShrLeavesNested, hbor, hflat, hsm_r]
      · by_cases h : ρ' == r
        · have h' : r == ρ' := by rw [beq_iff_eq] at h ⊢; exact h.symm
          simp [m, h, h', activeLoanMutTys]
        · have h' : (r == ρ') = false := Bool.eq_false_iff.mpr fun hc => h (by rw [beq_iff_eq] at hc ⊢; exact hc.symm)
          simp [m, h, h']
      · by_cases h : ρ' = r <;> simp [m, h, llbcLoansAt]
      · have hshape : τ_in.nestedMutShapeOk = Bool.true := Ty.flatMut_imp_nestedMutShapeOk hflat
        by_cases hcr : τ_in.containsRegion r = Bool.true
        · simp [m, isNestedMutSlot, hbor, hshape, hcr]
        · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          simp [m, isNestedMutSlot, hbor, hshape, hcf]
      · have hshape : τ_in.nestedMutShapeOk = Bool.true := Ty.flatMut_imp_nestedMutShapeOk hflat
        have hne_or : (ρ' != r) = true ∨ τ_in.containsRegion r = Bool.false := by
          by_cases hcr : τ_in.containsRegion r = Bool.true
          · left; simp only [bne_iff_ne, ne_eq]; intro heq; subst heq; rw [hnoSelf] at hcr; cases hcr
          · right; exact Bool.eq_false_iff.mpr hcr
        rcases hne_or with hne | hcf
        · by_cases hcr : τ_in.containsRegion r = Bool.true
          · simp [m, isNestedMutSlot, hbor, hflat, hshape, llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt, hne, hcr]
          · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
            simp [m, isNestedMutSlot, hbor, hshape, llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt, hne, hcf]
        · simp [m, isNestedMutSlot, hbor, hshape, llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt, hcf]
      · by_cases h : r = ρ'
        · subst h; simp [m]
        · have h' : ρ' ≠ r := fun hc => h hc.symm
          simp [m, h, h']
      · by_cases hcr : τ_in.containsRegion r = Bool.true <;> simp [hcr, b]
      · simp only [llbcMutProjSlotsAt, List.nil_append, llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt]
        by_cases hcr : τ_in.containsRegion r = Bool.true
        · have hne : (ρ' != r) = true := by
            simp only [bne_iff_ne, ne_eq]; intro heq; subst heq; rw [hnoSelf] at hcr; cases hcr
          simp only [hcr, hne, hbor, hflat, Bool.and_self, ↓reduceIte, AbsProj.projLoansSlotData?,
            List.filterMap_cons, List.filterMap_nil]
          cases giveBackDataTy? [r] τ_in <;> rfl
        · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          simp [hcf]
    isplitl [Htok]
    · rw [← hmap_fr]
      iapply (symRawShrTokBag_iff_rawShrTokBag (GF := GF) (γt := γt) shrOrig).mp $$ Htok
    isplitl [Hpool]; · iexact Hpool
    · ipureintro
      refine ⟨fun r hvs _ hlen => ?_, fun r => ?_⟩
      · by_cases hcr : τ_in.containsRegion r = Bool.true
        · have hne : (ρ' != r) = true := by
            simp only [bne_iff_ne, ne_eq]; intro heq; subst heq; rw [hnoSelf] at hcr; cases hcr
          simp only [llbcMutProjSlotsAt, List.nil_append, llbcNestedRetMutProjSlotsAt,
            llbcNestedParamMutSlotsAt, hne, hbor, hflat, hcr, Bool.and_self, ↓reduceIte] at hlen ⊢
          cases hgb : giveBackDataTy? [r] τ_in with
          | none =>
            simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.length_nil] at hlen ⊢
            cases hvs with
            | nil => dsimp only [absProjMutInputs]; rw [hgb]; iintro _; ipureintro; trivial
            | cons _ _ => simp at hlen
          | some _ =>
            simp only [hgb, Option.isSome_some, ↓reduceIte, List.length_cons, List.length_nil] at hlen ⊢
            cases hvs with
            | nil => simp at hlen
            | cons dv rest =>
              cases rest with
              | cons _ _ => simp at hlen
              | nil =>
                dsimp only [concreteProjMut, absProjMutInputs, projMutAtom]
                rw [hS_sym, hgb]; dsimp only [SymReal.lv]
                iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
                · ipureintro; trivial
        · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          simp only [llbcMutProjSlotsAt, List.nil_append, llbcNestedRetMutProjSlotsAt,
            llbcNestedParamMutSlotsAt, hcf, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            List.length_nil] at hlen ⊢
          cases hvs with
          | nil => dsimp only [absProjMutInputs]; iintro _; ipureintro; trivial
          | cons _ _ => simp at hlen
      · simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, b,
          adtShrSlotsAt, llbcNestedAdtShrSlotsAt]
        by_cases hcr : τ_in.containsRegion r = Bool.true
        · have hne : (ρ' != r) = true := by
            simp only [bne_iff_ne, ne_eq]; intro heq; subst heq; rw [hnoSelf] at hcr; cases hcr
          simp only [hcr, hne, hbor, hflat, Bool.and_self, ↓reduceIte, absProjShrInputs, projShrAtom]
          rw [hS_sym]; dsimp only [SymReal.shrOrig, SymReal.lv]; rw [← hmap_eq]
          iintro ⟨Hraw, Hconc⟩
          isplitl [Hraw Hconc]
          · iapply (projResShr_iff_rawShrTokBag_concreteProjShr (γt := γt) (r := r) htm_r hflat hsm_r).mpr
            iframe Hraw Hconc
          · ipureintro; trivial
        · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          simp only [hcf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, absProjShrInputs]
          iintro _; ipureintro; trivial
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ P₀ P₁ h₀ h₁ hdisj ih₀ ih₁ =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov hf_pos
    dsimp only [OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, ⟨%hveq, %hheq, %hfb, %hfl⟩, Hv₀, Hv₁⟩, Hsb, Hpool⟩
    subst hveq hheq
    icases (symRawShrBagOf_append _ _).mp $$ Hsb with ⟨Hsb₀, Hsb₁⟩
    icases ih₀ (fun r ℓ v hm => hshr_val r ℓ v (List.mem_append_left _ hm))
      hf_cov (fun r ℓ v hm => hf_pos r ℓ v (List.mem_append_left _ hm)) $$ [Hv₀ Hsb₀ Hpool] with
      ⟨%xr₀, %m₀, %sh₀, %sb₀, %nsb₀, %f_pool₁, ⟨%hb₀, %hf_eq₀, %hf_cov₀, %hf_pos₀⟩, Hraw₀, Hpool₁, ⟨%hpm₀, %hps₀⟩⟩
    · iframe Hv₀ Hsb₀ Hpool
    icases ih₁ (fun r ℓ v hm => hshr_val r ℓ v (List.mem_append_right _ hm))
      hf_cov₀ (fun r ℓ v hm => hf_pos₀ ℓ (hf_pos r ℓ v (List.mem_append_right _ hm))) $$ [Hv₁ Hsb₁ Hpool₁] with
      ⟨%xr₁, %m₁, %sh₁, %sb₁, %nsb₁, %f_pool₂, ⟨%hb₁, %hf_eq₁, %hf_cov₁, %hf_pos₁⟩, Hraw₁, Hpool₂, ⟨%hpm₁, %hps₁⟩⟩
    · iframe Hv₁ Hsb₁ Hpool₁
    iexists xr₀ ++ xr₁, m₀ ++ m₁, sh₀ ++ sh₁, sb₀ ++ sb₁, nsb₀ ++ nsb₁, f_pool₂
    isplitl []
    · ipureintro
      refine ⟨⟨by rw [hfl, hb₀.f_loan_empty, hb₁.f_loan_empty, FracMap.empty_add],
        by rw [hfb, hb₀.f_bor_eq, hb₁.f_bor_eq, retShrEnvFold_append],
        .pair hb₀.ty_match hb₁.ty_match,
        by simp only [llbcShrLeavesNested]; exact hb₀.shr_match.append hb₁.shr_match,
        ?_,
        fun e he => (List.mem_append.mp he).elim (hb₀.shr_LS e) (hb₁.shr_LS e),
        fun b hb => (List.mem_append.mp hb).elim (hb₀.symB_S b) (hb₁.symB_S b),
        fun b hb => (List.mem_append.mp hb).elim (hb₀.nestedSymB_S b) (hb₁.nestedSymB_S b),
        fun e he => (List.mem_append.mp he).elim (hb₀.v_in_noBorrowMut e) (hb₁.v_in_noBorrowMut e),
        fun r => by simp [List.filter_append, hb₀.mut_out r, hb₁.mut_out r],
        fun r => by simp [llbcLoansAt, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r],
        fun m hm => (List.mem_append.mp hm).elim (hb₀.mut_nested_props m) (hb₁.mut_nested_props m),
        fun r => by simp [List.filter_append, hb₀.pipe_projs_eq r, hb₁.pipe_projs_eq r],
        fun r => by simp [llbcNestedPendingBorrowsAt, llbcNestedPendingLoansAt, List.filter_append,
          hb₀.pipe_llbc_eq r, hb₁.pipe_llbc_eq r],
        ?_, ?_, ?_, ?_⟩,
        by rw [retShrPoolFold_append, FracMap.add_assoc, ← hf_eq₁, hf_eq₀],
        hf_cov₁, fun ℓ hp => hf_pos₁ ℓ (hf_pos₀ ℓ hp)⟩
      · refine (List.Perm.append hb₀.shrRets_perm hb₁.shrRets_perm).trans ?_
        rw [List.map_append]
        have hperm4 : ∀ {α : Type _} (a b c d : List α),
            ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := fun a b c d => by
          simpa [List.append_assoc] using (List.Perm.append (.refl a) (List.perm_append_comm_assoc b c d))
        have hfm : ((sb₀ ++ sb₁ ++ (nsb₀ ++ nsb₁)).flatMap RetSymBLeaf.shrRets).Perm
            ((sb₀ ++ nsb₀).flatMap RetSymBLeaf.shrRets ++ (sb₁ ++ nsb₁).flatMap RetSymBLeaf.shrRets) := by
          simp only [List.flatMap_append]
          exact hperm4 _ _ _ _
        refine .trans ?_ (.append .rfl hfm.symm)
        exact hperm4 _ _ _ _
      · intro r w; rw [List.mem_append, hb₀.out_mem r w, hb₁.out_mem r w]
        constructor
        · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
          · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
          · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
          · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
          · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
        · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
          · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩)) (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
          · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩)) (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
      · intro r p; rw [List.mem_append, hb₀.out_projs_mem r p, hb₁.out_projs_mem r p]
        constructor
        · rintro (⟨b, h, h1, h2, h3⟩ | ⟨b, h, h1, h2, h3⟩)
          · rcases List.mem_append.mp h with h' | h'
            · exact ⟨b, List.mem_append_left _ (List.mem_append_left _ h'), h1, h2, h3⟩
            · exact ⟨b, List.mem_append_right _ (List.mem_append_left _ h'), h1, h2, h3⟩
          · rcases List.mem_append.mp h with h' | h'
            · exact ⟨b, List.mem_append_left _ (List.mem_append_right _ h'), h1, h2, h3⟩
            · exact ⟨b, List.mem_append_right _ (List.mem_append_right _ h'), h1, h2, h3⟩
        · rintro ⟨b, hb, h1, h2, h3⟩
          rcases List.mem_append.mp hb with hb' | hb' <;> rcases List.mem_append.mp hb' with h' | h'
          · exact .inl ⟨b, List.mem_append_left _ h', h1, h2, h3⟩
          · exact .inr ⟨b, List.mem_append_left _ h', h1, h2, h3⟩
          · exact .inl ⟨b, List.mem_append_right _ h', h1, h2, h3⟩
          · exact .inr ⟨b, List.mem_append_right _ h', h1, h2, h3⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.shrs_nodup, hb₁.shrs_nodup, fun _ ha _ hb heq => ?_⟩
        obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
        have hlo₀ : AbsMap.containsLoan A₀ a.ℓ_ret :=
          ⟨a.ρ, .inl ⟨.loanShr a.ℓ_ret a.v_in,
            (hb₀.out_mem a.ρ _).mpr (.inl ⟨a, ha_m, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
        have hlo₁ : AbsMap.containsLoan A₁ b.ℓ_ret :=
          ⟨b.ρ, .inl ⟨.loanShr b.ℓ_ret b.v_in,
            (hb₁.out_mem b.ρ _).mpr (.inl ⟨b, hb_m, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
        exact (hdisj.2 a.ℓ_ret (.inr (.inl hlo₀))).2.1 (heq ▸ hlo₁)
      · intro r
        simp only [List.filterMap_append, List.length_append, llbcMutProjSlotsAt,
          llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt]
        have h0 := hb₀.projLoans_len r; have h1 := hb₁.projLoans_len r
        dsimp only [llbcNestedRetMutProjSlotsAt] at h0 h1
        rw [h0, h1]; simp only [List.length_append]; omega
    isplitl [Hraw₀ Hraw₁]
    · rw [List.map_append]; iapply (rawShrTokBag_append (γt := γt) _ _).mpr; iframe Hraw₀ Hraw₁
    isplitl [Hpool₂]; · iexact Hpool₂
    · ipureintro
      refine ⟨fun r hvs hdual hlen => ?_, fun r => ?_⟩
      · dsimp only [llbcMutProjSlotsAt, llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt] at hdual hlen ⊢
        rcases hdual with hm_nil | hn_nil
        · obtain ⟨hm0, hm1⟩ := List.append_eq_nil_iff.mp hm_nil
          have hlen0 := hb₀.projLoans_len r
          dsimp only [llbcNestedRetMutProjSlotsAt] at hlen0
          rw [hm0, List.nil_append] at hlen0
          rw [hm0, hm1, List.nil_append, List.nil_append] at hlen ⊢
          exact concreteProjMut_ent_absProjMutInputs_append hlen0
            (fun hvs₀ hl₀ => by
              have h' := hpm₀ r hvs₀ (.inl hm0) (by simpa [hm0] using hl₀)
              simpa [hm0] using h')
            (fun hvs₁ hl₁ => by
              have h' := hpm₁ r hvs₁ (.inl hm1) (by simpa [hm1] using hl₁)
              simpa [hm1] using h')
            hvs hlen
        · obtain ⟨hn0, hn1⟩ := List.append_eq_nil_iff.mp hn_nil
          have hlen0 := hb₀.projLoans_len r
          dsimp only [llbcNestedRetMutProjSlotsAt] at hlen0
          rw [hn0, List.append_nil] at hlen0
          rw [hn0, hn1, List.append_nil, List.append_nil] at hlen ⊢
          exact concreteProjMut_ent_absProjMutInputs_append hlen0
            (fun hvs₀ hl₀ => by
              have h' := hpm₀ r hvs₀ (.inr hn0) (by simpa [hn0] using hl₀)
              simpa [hn0] using h')
            (fun hvs₁ hl₁ => by
              have h' := hpm₁ r hvs₁ (.inr hn1) (by simpa [hn1] using hl₁)
              simpa [hn1] using h')
            hvs hlen
      · dsimp only [adtShrSlotsAt, llbcNestedAdtShrSlotsAt]
        have hperm_tok : (shrTokAt r ((sb₀ ++ sb₁ ++ (nsb₀ ++ nsb₁)).flatMap RetSymBLeaf.shrRets)).Perm
            (shrTokAt r ((sb₀ ++ nsb₀).flatMap RetSymBLeaf.shrRets) ++
             shrTokAt r ((sb₁ ++ nsb₁).flatMap RetSymBLeaf.shrRets)) := by
          simp only [shrTokAt, ← List.map_append, ← List.filter_append]
          apply shrTokAt_perm
          simp only [List.flatMap_append]
          simpa [List.append_assoc] using (List.Perm.append (.refl (sb₀.flatMap RetSymBLeaf.shrRets))
            (List.perm_append_comm_assoc (sb₁.flatMap RetSymBLeaf.shrRets)
              (nsb₀.flatMap RetSymBLeaf.shrRets) (nsb₁.flatMap RetSymBLeaf.shrRets)))
        iintro ⟨Htok_app, Hconc_app⟩
        icases (rawShrTokBag_perm hperm_tok).mp $$ Htok_app with Htok_app'
        icases (rawShrTokBag_append _ _).mp $$ Htok_app' with ⟨Ht₀, Ht₁⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hconc_app with ⟨Hc_m, Hc_n⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hc_m with ⟨Hm₀, Hm₁⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hc_n with ⟨Hn₀, Hn₁⟩
        iapply (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr
        isplitl [Ht₀ Hm₀ Hn₀]
        · iapply hps₀ r; isplitl [Ht₀]; · iexact Ht₀
          · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Hm₀ Hn₀
        · iapply hps₁ r; isplitl [Ht₁]; · iexact Ht₁
          · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Hm₁ Hn₁

private theorem OwnStateNested.unregister_block {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {x : LLBCSharp.Var} {v : LLBCSharp.Val}
    (hget : Ω (.var x) = some v)
    (hu : Ω.UniqueLoanShr)
    (hnolb : v.hasNoLoansOrBorrows = Bool.true) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnVarEntry γt L S S_sym ρ.vars bMap FracMap.empty FracMap.empty x v ∗
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext (Ω.erase (.var x)) ρ := by
  have hnob : ∀ {v : LLBCSharp.Val}, v.hasNoLoansOrBorrows = Bool.true →
      v.hasNoBorrows = Bool.true ∧ valHasNoLoanShr v = Bool.true := by
    intro w; induction w with
    | pair _ _ ih₀ ih₁ =>
      intro h; simp only [LLBCSharp.Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
      have h0 := ih₀ h.1; have h1 := ih₁ h.2
      exact ⟨by simp [LLBCSharp.Val.hasNoBorrows, h0.1, h1.1],
        by simp [valHasNoLoanShr, h0.2, h1.2]⟩
    | left _ _ ih | right _ _ ih =>
      intro h; simp only [LLBCSharp.Val.hasNoLoansOrBorrows] at h
      exact ⟨(ih h).1, (ih h).2⟩
    | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ =>
      intro _; exact ⟨rfl, rfl⟩
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ =>
      intro h; simp [LLBCSharp.Val.hasNoLoansOrBorrows] at h
  obtain ⟨hnb, hno_ls⟩ := hnob hnolb
  have hv_ncl : ∀ ℓ, v.containsLoan ℓ = Bool.false :=
    LLBCSharp.Val.containsLoan_false_of_hasNoLoansOrBorrows hnolb
  have hnob_ls : ∀ {w : LLBCSharp.Val}, valHasNoLoanShr w = Bool.true →
      ∀ ℓ, w.containsLoanShr ℓ = Bool.false := by
    intro w; induction w with
    | pair _ _ ih₀ ih₁ =>
      intro h ℓ; simp only [valHasNoLoanShr, Bool.and_eq_true] at h
      simp [LLBCSharp.Val.containsLoanShr, ih₀ h.1 ℓ, ih₁ h.2 ℓ]
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
      intro h ℓ; exact ih h ℓ
    | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ =>
      intro _ _; rfl
    | loanShr _ _ _ => intro h _; simp [valHasNoLoanShr] at h
  have hv_nls : ∀ ℓ, v.containsLoanShr ℓ = Bool.false := hnob_ls hno_ls
  have hnob_sb : ∀ {w : LLBCSharp.Val}, w.hasNoLoansOrBorrows = Bool.true →
      valAllSymBs w = [] := by
    intro w; induction w with
    | pair _ _ ih₀ ih₁ =>
      intro h; simp only [LLBCSharp.Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
      simp [valAllSymBs, ih₀ h.1, ih₁ h.2]
    | left _ _ ih | right _ _ ih =>
      intro h; exact ih h
    | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ =>
      intro _; rfl
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ =>
      intro h; simp [LLBCSharp.Val.hasNoLoansOrBorrows] at h
  have hv_nbr : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false := fun ℓ => by
    cases hb : v.containsBorrowShrRes ℓ with
    | false => rfl
    | true =>
      have := LLBCSharp.Val.containsBorrowShrRes_imp_containsLoan hb
      rw [hv_ncl ℓ] at this; cases this
  let Ω' := Ω.erase (.var x)
  have hfind : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := fun ℓ =>
    LLBCSharp.State.findSharedLoanVal?_eq_of_erase_no_loanShr (hu ℓ)
      (fun w hw => by rw [hget] at hw; cases hw; exact hv_nls ℓ)
  have hcls : ∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := fun ℓ => by
    refine ⟨?_, ?_⟩
    · rintro (⟨id', u', hg, hc⟩ | hA)
      · rw [LLBCSharp.State.erase_apply] at hg; split at hg
        · cases hg
        · exact Or.inl ⟨id', u', hg, hc⟩
      · exact Or.inr hA
    · rintro (⟨id', u', hg, hc⟩ | hA)
      · by_cases heq : id' = .var x
        · subst heq; rw [hget] at hg; cases hg; rw [hv_nls ℓ] at hc; cases hc
        · exact Or.inl ⟨id', u', by rw [LLBCSharp.State.erase_apply]; simp [beq_false_of_ne heq, hg], hc⟩
      · exact Or.inr hA
  have hcbr : ∀ ℓ, Ω.containsBorrowShrRes ℓ → Ω'.containsBorrowShrRes ℓ := by
    rintro ℓ (⟨id', u', hg, hc⟩ | hA)
    · by_cases heq : id' = .var x
      · subst heq; rw [hget] at hg; cases hg; rw [hv_nbr ℓ] at hc; cases hc
      · exact Or.inl ⟨id', u', by rw [LLBCSharp.State.erase_apply]; simp [beq_false_of_ne heq, hg], hc⟩
    · exact Or.inr hA
  have hcl : ∀ ℓ, Ω.containsLoan ℓ → Ω'.containsLoan ℓ := by
    rintro ℓ (⟨id', u', hg, hc⟩ | hA)
    · by_cases heq : id' = .var x
      · subst heq; rw [hget] at hg; cases hg; rw [hv_ncl ℓ] at hc; cases hc
      · exact Or.inl ⟨id', u', by rw [LLBCSharp.State.erase_apply]; simp [beq_false_of_ne heq, hg], hc⟩
    · exact Or.inr hA
  have hsb_perm : (stateValSymBs Ω').Perm (stateValSymBs Ω) := by
    dsimp only [Ω', LLBCSharp.State.erase, stateValSymBs]
    have h1 := stateEnvSymBs_delete hget
    rw [hnob_sb hnolb, List.nil_append] at h1
    exact List.Perm.append_right _ h1.symm
  unfold OwnStateNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hx_id, Henv_del⟩
  irevert Hx_id; dsimp only [OwnIdEntry]; unfold OwnVarEntry; iintro ⟨%bi, %v_llbc, %hv, %hp_x, Hbi, Hv⟩
  icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows hnb)).trans
    BI.persistent_and_sep_mp) $$ Hv with ⟨Hv, %hfb⟩
  icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hno_ls)).trans
    BI.persistent_and_sep_mp) $$ Hv with ⟨Hv, %hfl⟩
  have hfe : foldEnvFrac Ω.env fracsEnv = foldEnvFrac Ω'.env fracsEnv := by
    rw [foldEnvFrac_delete fracsEnv hget, hfb, FracMap.empty_add]; rfl
  have hfle : foldEnvFrac Ω.env loanFracsEnv = foldEnvFrac Ω'.env loanFracsEnv := by
    rw [foldEnvFrac_delete loanFracsEnv hget, hfl, FracMap.empty_add]; rfl
  have hft : FracMap.add f_pool (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsAbsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) := by
    rw [← hfe]; rfl
  isplitl [Hbi Hv]
  · iexists bi, v_llbc, hv
    isplitl []; · ipureintro; exact hp_x
    isplitl [Hbi]; · iexact Hbi
    · have hv_eq : OwnValLoanFrac (GF := GF) γt L S ρ.vars (fracsEnv (.var x)) (loanFracsEnv (.var x)) v v_llbc hv S_sym ⊢
          OwnValLoanFrac γt L S ρ.vars FracMap.empty FracMap.empty v v_llbc hv S_sym := by
        rw [hfb, hfl]
      iapply hv_eq $$ Hv
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ hm => hsb_some σ (hsb_perm.subset hm), hproj_some, hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hcls ℓ).mp hc),
      fun ℓ ⟨id', u', hg, hc⟩ => ?_,
      fun ℓ A hA hc => by rw [hft]; exact hshr_a ℓ A hA hc,
      fun ℓ q hq => ⟨hcbr ℓ (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hcls ℓ).mp hc), by rw [hft]; exact (hqt ℓ q hq).2.2⟩,
      fun ℓ hs => by rw [hft] at hs; exact hS ℓ hs,
      fun ℓ v_shr hf => hval ℓ v_shr ((hfind ℓ).symm.trans hf),
      hagree.congr_state (fun ℓ _ _ => hfind ℓ) (fun ℓ _ => hfind ℓ),
      fun ℓ ℓ_pl hLe => ?_,
      hS_ext, hdag⟩, hedges⟩
    · rw [hft, ← hfle]
      rw [LLBCSharp.State.erase_apply] at hg; split at hg
      · cases hg
      · exact hshr_e ℓ ⟨id', u', hg, hc⟩
    · obtain ⟨hcl₀, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨hcl ℓ hcl₀, fun hc => hnshr ((hcls ℓ).mp hc), ?_, heqL⟩
      rintro (⟨id', u', hg, hc⟩ | hA)
      · rw [LLBCSharp.State.erase_apply] at hg; split at hg
        · cases hg
        · exact hnmut (Or.inl ⟨id', u', hg, hc⟩)
      · exact hnmut (Or.inr hA)
  dsimp only [Ω', LLBCSharp.State.erase]
  isplitl [Henv_del]; · iexact Henv_del
  isplitl [Habs]; · iexact Habs
  isplitl [Hpool]; · iexact Hpool
  · dsimp only [Ω', LLBCSharp.State.set, LLBCSharp.State.erase] at hsb_perm
    iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb

private theorem unregister_bot_vars_bMap_ns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {Ω : State} {ρ : SemEnv Eff}
    {vars : List (Var × Ty)} {blocks : List PL.BlockId}
    (hlen : blocks.length = vars.length)
    (hnd : (vars.map Prod.fst).Nodup)
    (hget : ∀ p ∈ vars, Ω (.var p.1) = some (.bot p.2))
    (hb : ∀ k (hv : k < vars.length) (hb_k : k < blocks.length), bMap (vars[k]'hv).1 = some (blocks[k]'hb_k))
    (hu : Ω.UniqueLoanShr) :
    OwnStateNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ∃ vs_llbc,
        ⌜blocks.length = vs_llbc.length ∧ ∀ v ∈ vs_llbc, v.hasOuterLoan = Bool.false⌝ ∗
        ([∗list] q ∈ blocks.zip vs_llbc, (q.1 ↦var[γt] q.2)) ∗
        OwnStateNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (vars.foldl (fun acc p => acc.erase (.var p.1)) Ω) ρ := by
  induction vars generalizing Ω blocks with
  | nil =>
    cases blocks <;> simp at hlen
    simp only [List.zip_nil_left, List.foldl_nil]
    iintro Hst; iexists []; isplitl []; · ipureintro; exact ⟨rfl, by nofun⟩
    isplitl []; · (iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial)
    · iexact Hst
  | cons p vs ih =>
    cases blocks with | nil => simp at hlen | cons bi bs =>
    rcases p with ⟨x, τ⟩
    obtain ⟨hx_not, hnd_vs⟩ := List.nodup_cons.mp hnd
    have hget_vs : ∀ q ∈ vs, (Ω.erase (.var x)) (.var q.1) = some (.bot q.2) := fun q hq => by
      have hne : Ident.var q.1 ≠ Ident.var x := fun h =>
        hx_not ((by injection h : q.1 = x) ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [State.erase_apply]; simp [beq_false_of_ne hne, hget q (.tail _ hq)]
    have hu' : (Ω.erase (.var x)).UniqueLoanShr := fun ℓ => (hu ℓ).of_erase (.var x)
    iintro Hst
    icases OwnStateNested.unregister_block (hget (x, τ) (.head _)) hu rfl $$ Hst with ⟨Hvar, Hst'⟩
    unfold OwnVarEntry OwnValLoanFrac
    icases Hvar with ⟨%bi', %v_llbc, %_, ⟨%hb₀, %_⟩, Hbi, %τ_llbc, %hv_eq, %_, %_, %_⟩
    have hbi_eq : bi' = bi := by
      have h0 := hb 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      exact Option.some.inj (hb₀.symm.trans h0)
    subst hbi_eq hv_eq
    icases (ih (Nat.succ.inj hlen) hnd_vs hget_vs
      (fun k hv hb_k => hb (k + 1) (Nat.succ_lt_succ hv) (Nat.succ_lt_succ hb_k)) hu') $$ Hst'
      with ⟨%vs_tl, ⟨%hlen_tl, %hloan_tl⟩, Hbs, Hst_fin⟩
    simp only [List.foldl_cons]
    iexists (LLBC.Val.bot τ_llbc :: vs_tl)
    isplitl []
    · ipureintro; exact ⟨congrArg Nat.succ hlen_tl,
        fun v hv => (List.mem_cons.mp hv).elim (fun h => by subst h; rfl) (hloan_tl v)⟩
    isplitl [Hbi Hbs]
    · simp only [List.zip_cons_cons]; iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hbi Hbs
    · iexact Hst_fin

private theorem entryBMap_props_ns {fd_sym : FunDecl} {paramBlocks localBlocks' : List PL.BlockId}
    {retBlock : PL.BlockId}
    (hnd : (fd_sym.retVar :: (fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst)).Nodup)
    (hb_len : paramBlocks.length = fd_sym.params.length)
    (hl_len : localBlocks'.length = fd_sym.locals.length) :
    let bMap := entryBMap fd_sym paramBlocks localBlocks' retBlock
    let vars := fd_sym.params ++ fd_sym.locals
    let blocks := paramBlocks ++ localBlocks'
    bMap fd_sym.retVar = some retBlock ∧
    ∀ k (hv : k < vars.length) (hb_k : k < blocks.length),
      bMap (vars[k]'hv).1 = some (blocks[k]'hb_k) := by
  intro bMap vars blocks
  obtain ⟨hr_not, hnd_pl⟩ := List.nodup_cons.mp hnd
  have hfst_zip : ∀ {xs : List Var} {bs : List PL.BlockId}, bs.length = xs.length →
      (xs.zip bs).map Prod.fst = xs := by
    intro xs bs hl; induction xs generalizing bs with
    | nil => simp
    | cons y ys ih =>
      cases bs with
      | nil => simp at hl
      | cons b bs => simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (y :: ·) (ih (Nat.succ.inj hl))
  have hlvb_get : ∀ {xs : List Var} {bs : List PL.BlockId}, xs.Nodup → bs.length = xs.length →
      ∀ k (hx : k < xs.length) (hb_k : k < bs.length), PL.lookupVarBlock (xs.zip bs) (xs[k]'hx) = some (bs[k]'hb_k) := by
    intro xs bs hnd_x hl; induction xs generalizing bs with
    | nil => intro k hk; cases hk
    | cons x xs ih =>
      cases bs with | nil => simp at hl | cons b bs =>
      obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd_x
      intro k hx hb_k; cases k with
      | zero => simp [PL.lookupVarBlock]
      | succ k =>
        simp only [List.getElem_cons_succ, List.zip_cons_cons, PL.lookupVarBlock, PL.Iris.lookupVarBlock]
        have hne : (xs[k]'(Nat.lt_of_succ_lt_succ hx) == x) = Bool.false :=
          beq_false_of_ne fun h => hx_not (h ▸ List.getElem_mem _)
        rw [hne]; exact ih hnd_xs (Nat.succ.inj hl) k _ _
  refine ⟨by simp [bMap, entryBMap], fun k hv hb_k => ?_⟩
  have hmem_k : (vars[k]'hv).1 ∈ fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst := by
    rw [← List.map_append]; exact List.mem_map.mpr ⟨vars[k]'hv, List.getElem_mem _, rfl⟩
  have hne_ret : ((vars[k]'hv).1 == fd_sym.retVar) = Bool.false :=
    beq_false_of_ne fun h => hr_not (h ▸ hmem_k)
  have hbind_app : ∀ (bm : Var → Option PL.BlockId) (qs₁ qs₂ : List (Var × PL.BlockId)) (x : Var),
      bindBMap (bindBMap bm qs₁) qs₂ x = bindBMap bm (qs₁ ++ qs₂) x := by
    intro bm qs₁ qs₂ x; induction qs₁ generalizing bm with
    | nil => rfl
    | cons _ _ ih => exact ih _
  have hbind_lvb : ∀ {qs : List (Var × PL.BlockId)}, (qs.map Prod.fst).Nodup →
      ∀ (x : Var), bindBMap (fun _ => none) qs x = PL.lookupVarBlock qs x := by
    intro qs; induction qs with
    | nil => intro _ _; rfl
    | cons q qs ih =>
      intro hnd_q x
      obtain ⟨hx_n, hnd_tl⟩ := List.nodup_cons.mp hnd_q
      dsimp only [bindBMap, PL.lookupVarBlock, PL.Iris.lookupVarBlock]
      by_cases hx : x == q.1
      · have hxeq := beq_iff_eq.mp hx; subst hxeq
        simp only [beq_self_eq_true, ↓reduceIte]
        clear ih
        have go_none : ∀ (bm : Var → Option PL.BlockId) (rs : List (Var × PL.BlockId)),
            q.1 ∉ rs.map Prod.fst → bindBMap bm rs q.1 = bm q.1 := fun bm rs hx' => by
          induction rs generalizing bm with
          | nil => rfl
          | cons r rs ih_r =>
            simp only [List.map_cons, List.mem_cons, not_or] at hx'
            dsimp only [bindBMap]
            rw [ih_r (fun x' => if x' == r.1 then some r.2 else bm x') hx'.2]
            simp [hx'.1]
        exact (go_none (fun x' => if x' == q.1 then some q.2 else none) qs hx_n).trans (by simp)
      · have hne : x ≠ q.1 := fun h => hx (h ▸ beq_self_eq_true _)
        simp only [hx, Bool.false_eq_true, ↓reduceIte]
        have h_upd : ∀ (rs : List (Var × PL.BlockId)) (bm₁ bm₂ : Var → Option PL.BlockId) (w : Var),
            bm₁ w = bm₂ w → bindBMap bm₁ rs w = bindBMap bm₂ rs w := by
          intro rs; induction rs with
          | nil => intro bm₁ bm₂ w he; exact he
          | cons r rs ih_r =>
            intro bm₁ bm₂ w he; dsimp only [bindBMap]; apply ih_r
            by_cases hwr : w == r.1 <;> simp [hwr, he]
        rw [h_upd qs _ (fun _ => none) x (by simp [hx]), ih hnd_tl x]
  dsimp only [bMap, entryBMap]; rw [hne_ret]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hbind_app, ← List.zip_append (by simp [hb_len])]
  have hlen_all : blocks.length = (vars.map Prod.fst).length := by simp [vars, blocks, hb_len, hl_len]
  have hnd_zip : (((fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst).zip blocks).map Prod.fst).Nodup := by
    rw [hfst_zip (by simp [blocks, hb_len, hl_len])]; exact hnd_pl
  rw [hbind_lvb hnd_zip, ← List.map_append]
  have hget_map : (vars[k]'hv).1 = (vars.map Prod.fst)[k]'(by simp [hv]) := (List.getElem_map _).symm
  rw [hget_map]
  exact hlvb_get (by rwa [List.map_append]) hlen_all k _ hb_k

private theorem finalSym_foldl_erase_props_ns {fd_sym : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω₁ : State} {v_out : Val}
    (hnodupVars : (fd_sym.retVar :: (fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst)).Nodup)
    (_hfinal : FinalSym fd_sym absIds A_ext Ω₀ Ω' Ω₁)
    {A_sig : List RegionAbs} (hΩ₁ : Ω₁ = fd_sym.finalSymState v_out A_sig) :
    let vars := fd_sym.params ++ fd_sym.locals
    let Ω_rem := vars.foldl (fun acc p => acc.erase (.var p.1)) Ω₁
    (∀ p ∈ vars, Ω₁ (.var p.1) = some (.bot p.2)) ∧
    Ω_rem (.var fd_sym.retVar) = some v_out ∧
    Ω_rem.abs = Ω₁.abs ∧
    (∀ fracsEnv : Ident → FracMap, foldEnvFrac Ω_rem.env fracsEnv = fracsEnv (.var fd_sym.retVar)) := by
  intro vars Ω_rem
  obtain ⟨hr_not, hnd_pl⟩ := List.nodup_cons.mp hnodupVars
  have herase_list : ∀ (qs : List (Var × Ty)) (Ω : State) (id : Ident),
      (qs.foldl (fun acc p => acc.erase (.var p.1)) Ω) id =
        if id ∈ (qs.map fun p => Ident.var p.1) then none else Ω id := by
    intro qs Ω id; induction qs generalizing Ω with
    | nil => simp
    | cons q qs ih =>
      simp only [List.foldl_cons, List.map_cons, List.mem_cons, ih]
      by_cases hmem : id ∈ qs.map fun p => Ident.var p.1
      · simp [hmem]
      · simp only [hmem, or_false]
        by_cases heq : id = .var q.1
        · subst heq; simp [State.erase_apply]
        · simp [heq, State.erase_apply, beq_false_of_ne heq]
  have habs_eq : Ω_rem.abs = Ω₁.abs := by
    have go : ∀ (qs : List (Var × Ty)) (Ω : State),
        (qs.foldl (fun acc p => acc.erase (.var p.1)) Ω).abs = Ω.abs := fun qs Ω => by
      induction qs generalizing Ω with | nil => rfl | cons _ _ ih => exact ih _
    exact go vars Ω₁
  have hret_get : Ω₁ (.var fd_sym.retVar) = some v_out := by
    rw [hΩ₁]; dsimp only [FunDecl.finalSymState, State.pushAbsList]
    exact State.set_self _ _ _
  have hret_rem : Ω_rem (.var fd_sym.retVar) = some v_out := by
    rw [herase_list]
    have hnot : Ident.var fd_sym.retVar ∉ vars.map fun p => Ident.var p.1 := fun hm => by
      obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
      injection heq with heq'
      exact hr_not (heq' ▸ (by rw [← List.map_append]; exact List.mem_map.mpr ⟨p, hp, rfl⟩))
    simp [hnot, hret_get]
  have hdom_all : ∀ p ∈ vars, Ω₁ (.var p.1) = some (.bot p.2) := by
    intro p hp
    have hne : Ident.var p.1 ≠ Ident.var fd_sym.retVar := fun h => by
      injection h with h'
      exact hr_not (h' ▸ (by rw [← List.map_append]; exact List.mem_map.mpr ⟨p, hp, rfl⟩))
    rw [hΩ₁]; dsimp only [FunDecl.finalSymState, State.pushAbsList]
    change (((State.empty.bindBotVars fd_sym.params).bindBotVars fd_sym.locals).set (.var fd_sym.retVar) v_out) (.var p.1) =
      some (.bot p.2)
    rw [State.set_ne _ v_out hne]
    rw [List.nodup_append] at hnd_pl
    rcases List.mem_append.mp hp with hp_p | hp_l
    · have hnot_l : ∀ q ∈ fd_sym.locals, Ident.var p.1 ≠ .var q.1 := fun q hq h =>
        hnd_pl.2.2 p.1 (List.mem_map.mpr ⟨p, hp_p, rfl⟩) q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) (by injection h)
      rw [State.bindBotVars_apply_of_not_mem _ _ hnot_l]
      exact State.bindBotVars_apply_mem _ _ hnd_pl.1 hp_p
    · exact State.bindBotVars_apply_mem _ _ hnd_pl.2.1 hp_l
  have hfold_env : ∀ fracsEnv : Ident → FracMap, foldEnvFrac Ω_rem.env fracsEnv = fracsEnv (.var fd_sym.retVar) := by
    intro fracsEnv
    have hsupp_eq : ∀ id, id ≠ .var fd_sym.retVar → Ω_rem id = none := fun id hne => by
      rw [herase_list]
      by_cases hm : id ∈ vars.map fun p => Ident.var p.1
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        rw [hΩ₁]; dsimp only [FunDecl.finalSymState, State.pushAbsList]
        change (((State.empty.bindBotVars fd_sym.params).bindBotVars fd_sym.locals).set (.var fd_sym.retVar) v_out) id = none
        rw [State.set_ne _ v_out hne]
        cases id with
        | unnamed _ =>
          rw [State.bindBotVars_apply_of_not_mem _ _ (by nofun),
            State.bindBotVars_apply_of_not_mem _ _ (by nofun)]; rfl
        | var y =>
          have hy_not : y ∉ vars.map Prod.fst := fun hy => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
            exact hm (List.mem_map.mpr ⟨p, hp, rfl⟩)
          have hnot_l : ∀ q ∈ fd_sym.locals, Ident.var y ≠ .var q.1 := fun q hq h =>
            hy_not (List.mem_map.mpr ⟨q, List.mem_append_right _ hq, (by injection h : y = q.1).symm⟩)
          have hnot_p : ∀ q ∈ fd_sym.params, Ident.var y ≠ .var q.1 := fun q hq h =>
            hy_not (List.mem_map.mpr ⟨q, List.mem_append_left _ hq, (by injection h : y = q.1).symm⟩)
          rw [State.bindBotVars_apply_of_not_mem _ _ hnot_l,
            State.bindBotVars_apply_of_not_mem _ _ hnot_p]; rfl
    have hdel := foldEnvFrac_delete (env := Ω_rem.env) fracsEnv hret_rem
    have hnil_env : ∀ ℓ, foldEnvFrac (Ω_rem.erase (.var fd_sym.retVar)).env fracsEnv ℓ = none := by
      intro ℓ
      refine foldEnvFrac_eq_none_of_forall fun id v h => ?_
      change (Ω_rem.erase (.var fd_sym.retVar)) id = some v at h
      rw [State.erase_apply] at h
      split at h
      · cases h
      · next hne =>
        have : Ω_rem id = none := hsupp_eq id (fun heq => hne (by simp [heq]))
        rw [this] at h; cases h
    funext ℓ
    rw [hdel]
    change optQpAdd (fracsEnv (.var fd_sym.retVar) ℓ)
      (foldEnvFrac (Ω_rem.erase (.var fd_sym.retVar)).env fracsEnv ℓ) = fracsEnv (.var fd_sym.retVar) ℓ
    rw [hnil_env ℓ]
    cases fracsEnv (.var fd_sym.retVar) ℓ <;> rfl
  exact ⟨hdom_all, hret_rem, habs_eq, hfold_env⟩

private theorem ownAbsListNested_extract_fout_dom {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {extraOutsOf extraInsOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInsOf : AbsId → List (AbsId × IProp GF)}
    (abs : List RegionAbs) :
    OwnAbsListNested (GF := GF) (Eff := Eff) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInsOf extraShrOutsOf extraShrInsOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInsOf extraShrOutsOf extraShrInsOf ∗
      ⌜∀ A ∈ abs, ∀ ℓ, (fracsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ⌝ := by
  unfold OwnAbsListNested
  induction abs with
  | nil =>
    iintro H; isplitl [H]; · iexact H
    · ipureintro; nofun
  | cons A as_tl ih =>
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Ha, Htl⟩
    icases ownAbsEntryNested_extract_fout_dom_static $$ Ha with ⟨Ha, %hf₀⟩
    icases ih $$ Htl with ⟨Htl, %hf_tl⟩
    isplitl [Ha Htl]; · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Ha Htl
    · ipureintro; intro B hB; exact (List.mem_cons.mp hB).elim (fun h => h ▸ hf₀) (hf_tl B)

theorem finalSym_absFrac_values_gen
    {A_out_ret_main : RegionVar → List Val × List AbsProj} {A_out_ret_pipe : RegionVar → List AbsProj}
    {A_ext : RegionVar → List Val × List AbsProj}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {retTy : Ty}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {f_bor_ret f_loan_ret : FracMap} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret nestedSymBs_ret : List RetSymBLeaf}
    (hb_ret : RetProjBundleNested L S S_sym retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
      f_bor_ret f_loan_ret shrRets muts_ret shrs_ret symBs_ret nestedSymBs_ret)
    {paramShrs : List (List InitShrLeaf)} (hshrs_ext_nd : (paramShrs.flatten.map InitShrLeaf.ℓ_ext).Nodup)
    (hext_shr_mem : ∀ r w, w ∈ (A_ext r).1 →
      (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
      (∃ m_ℓ m_τ, w = .borrowMut m_ℓ (.ignored m_τ)))
    {absIds : List AbsId} {regions : List RegionVar} {fracsAbsOut : AbsId → FracMap}
    (hlen : absIds.length = regions.length) (hnd_abs : absIds.Nodup) (hnd_reg : regions.Nodup)
    (hnoStaticReg : regions.contains staticRegion = Bool.false)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext)
    {A_sig : List RegionAbs} (hA_nd : (A_sig.map RegionAbs.absId).Nodup)
    (hfout_dom : ∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ)
    (hB_shape : ∀ B ∈ A_sig,
      (∃ id_b r_b, (id_b, r_b) ∈ absIds.zip regions ∧ B.absId = id_b ∧
        ∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.true →
          ∃ w ∈ (A_out_ret_main r_b).1 ++ (A_ext r_b).1, w.containsTopBorrowShrRes ℓ = Bool.true) ∨
      (∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.false))
    (hmain_mem : ∀ id_r r, (id_r, r) ∈ absIds.zip regions → ∃ A ∈ A_sig, A.absId = id_r) :
    (∀ e_r ∈ shrs_ret, foldAbsFrac A_sig fracsAbsOut e_r.ℓ_ret = none) ∧
    (∀ e_i ∈ paramShrs.flatten, e_i.ρ ≠ staticRegion → retShrFold shrs_ret e_i.ℓ_ext = none) ∧
    (∀ id_r r, (id_r, r) ∈ absIds.zip regions → ∀ e_i ∈ paramShrs.flatten, e_i.ρ = r →
      foldAbsFrac A_sig fracsAbsOut e_i.ℓ_ext = fracsAbsOut id_r e_i.ℓ_ext) := by
  have hnone_of : ∀ {As : List RegionAbs} {ℓ : Loan},
      (∀ B ∈ As, fracsAbsOut B.absId ℓ = none) → foldAbsFrac As fracsAbsOut ℓ = none := by
    intro As ℓ hall; induction As with
    | nil => rfl
    | cons B Bs ih =>
      simp [foldAbsFrac_cons, FracMap.add_apply, hall B (.head _),
        ih (fun C hC => hall C (.tail _ hC)), optQpAdd]
  have hzip_inj_r : ∀ {xs : List AbsId} {ys : List RegionVar},
      xs.length = ys.length → xs.Nodup → ys.Nodup →
      ∀ {id₁ id₂ : AbsId} {r : RegionVar}, (id₁, r) ∈ xs.zip ys → (id₂, r) ∈ xs.zip ys → id₁ = id₂ := by
    intro xs ys; induction ys generalizing xs with
    | nil => intro _ _ _ _ _ _ h₁; simp at h₁
    | cons r₀ rs ih =>
      intro hl hnd_x hnd_y id₁ id₂ r h₁ h₂
      cases xs with | nil => simp at hl | cons a₀ as_tl =>
      obtain ⟨hr_not, hnd_rs⟩ := List.nodup_cons.mp hnd_y
      obtain ⟨_, hnd_as⟩ := List.nodup_cons.mp hnd_x
      rcases List.mem_cons.mp h₁ with h₁_eq | h₁_tl <;> rcases List.mem_cons.mp h₂ with h₂_eq | h₂_tl
      · cases h₁_eq; cases h₂_eq; rfl
      · cases h₁_eq; exact absurd (List.of_mem_zip h₂_tl).2 hr_not
      · cases h₂_eq; exact absurd (List.of_mem_zip h₁_tl).2 hr_not
      · exact ih (Nat.succ.inj hl) hnd_as hnd_rs h₁_tl h₂_tl
  have hfold_unique : ∀ {As : List RegionAbs} {A : RegionAbs} {ℓ : Loan},
      (As.map RegionAbs.absId).Nodup → A ∈ As →
      (∀ B ∈ As, B.absId ≠ A.absId → fracsAbsOut B.absId ℓ = none) →
      foldAbsFrac As fracsAbsOut ℓ = fracsAbsOut A.absId ℓ := by
    intro As A ℓ hnd_as hA hall; induction As with
    | nil => cases hA
    | cons B Bs ih =>
      obtain ⟨hB_not, hnd_bs⟩ := List.nodup_cons.mp hnd_as
      simp only [foldAbsFrac_cons, FracMap.add_apply]
      rcases List.mem_cons.mp hA with rfl | htl
      · rw [hnone_of fun C hC => hall C (.tail _ hC) fun heq => hB_not (heq ▸ List.mem_map_of_mem hC)]
        cases fracsAbsOut A.absId ℓ <;> rfl
      · have hne : B.absId ≠ A.absId := fun heq => hB_not (heq ▸ List.mem_map_of_mem htl)
        rw [hall B (.head _) hne, ih hnd_bs htl (fun C hC => hall C (.tail _ hC))]
        cases fracsAbsOut A.absId ℓ <;> rfl
  have hno_ret_cbr : ∀ r_b w ℓ, w ∈ (A_out_ret_main r_b).1 → w.containsTopBorrowShrRes ℓ = Bool.false := by
    intro r_b w ℓ hw
    rcases (hb_ret.out_mem r_b w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      simp [Val.containsTopBorrowShrRes]
  refine ⟨fun e_r her => hnone_of fun B hB => ?_, fun e_i hei hne_i => ?_, fun id_r r hz e_i hei hr_eq => ?_⟩
  · have hdom := hfout_dom B hB e_r.ℓ_ret
    have hnb : B.containsTopBorrowShrRes e_r.ℓ_ret = Bool.false := by
      rcases hB_shape B hB with ⟨id_b, r_b, hzb, _, hB_cbr⟩ | hno
      · refine Bool.eq_false_iff.mpr fun hc => ?_
        obtain ⟨w, hw, hwc⟩ := hB_cbr e_r.ℓ_ret hc
        rcases List.mem_append.mp hw with hwo | hwe
        · rw [hno_ret_cbr r_b w e_r.ℓ_ret hwo] at hwc; cases hwc
        · rcases hext_shr_mem r_b w hwe with ⟨ei, hei, hr_ei, rfl⟩ | ⟨_, _, rfl⟩
          · simp only [Val.containsTopBorrowShrRes, beq_iff_eq] at hwc
            have hne_ei : ei.ρ ≠ staticRegion :=
              hr_ei ▸ ne_staticRegion_of_mem_regions hnoStaticReg (List.of_mem_zip hzb).2
            exact hdisj_ri e_r her ei hei hne_ei hwc.symm
          · simp [Val.containsTopBorrowShrRes] at hwc
      · exact hno e_r.ℓ_ret
    rw [hnb] at hdom; cases h : fracsAbsOut B.absId e_r.ℓ_ret <;> simp_all
  · rw [retShrFold_apply hb_ret.shrs_nodup]
    have hnf : shrs_ret.find? (fun e => e.ℓ_ret == e_i.ℓ_ext) = none :=
      List.find?_eq_none.mpr fun er her hc => hdisj_ri er her e_i hei hne_i (beq_iff_eq.mp hc)
    simp [hnf]
  · obtain ⟨A_r, hAr_mem, hAr_id⟩ := hmain_mem id_r r hz
    rw [← hAr_id]
    refine hfold_unique hA_nd hAr_mem fun B hB_m hB_ne => ?_
    have hdom := hfout_dom B hB_m e_i.ℓ_ext
    have hnb : B.containsTopBorrowShrRes e_i.ℓ_ext = Bool.false := by
      rcases hB_shape B hB_m with ⟨id_b, r_b, hzb, hB_id, hB_cbr⟩ | hno
      · refine Bool.eq_false_iff.mpr fun hc => ?_
        obtain ⟨w, hw, hwc⟩ := hB_cbr e_i.ℓ_ext hc
        rcases List.mem_append.mp hw with hwo | hwe
        · rw [hno_ret_cbr r_b w e_i.ℓ_ext hwo] at hwc; cases hwc
        · rcases hext_shr_mem r_b w hwe with ⟨e', he', hr', rfl⟩ | ⟨_, _, rfl⟩
          · simp only [Val.containsTopBorrowShrRes, beq_iff_eq] at hwc
            have h1 := list_find?_unique_key InitShrLeaf.ℓ_ext hshrs_ext_nd he'
            rw [hwc, list_find?_unique_key InitShrLeaf.ℓ_ext hshrs_ext_nd hei] at h1
            have hrb : r_b = r := hr'.symm.trans ((Option.some.inj h1) ▸ hr_eq)
            subst hrb
            have hid_eq : id_b = id_r := hzip_inj_r hlen hnd_abs hnd_reg hzb hz
            exact hB_ne (hB_id.trans (hid_eq.trans hAr_id.symm))
          · simp [Val.containsTopBorrowShrRes] at hwc
      · exact hno e_i.ℓ_ext
    rw [hnb] at hdom; cases h : fracsAbsOut B.absId e_i.ℓ_ext <;> simp_all

private theorem finalSym_nested_env_ret_extract_sym {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd_sym : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {_paramVals : List Val}
    {Ω₀ Ω' : State} {v_out : Val}
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {A_sig : List RegionAbs}
    (hnodupVars : (fd_sym.retVar ::
      (fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst)).Nodup)
    (hfinal : FinalSym fd_sym absIds A_ext Ω₀ Ω' (fd_sym.finalSymState v_out A_sig))
    (hret_out : ProjOutputNested Ω' fd_sym.retTy v_out A_out_ret_main A_out_ret_pipe)
    (hA_ret_mem : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ A ∈ A_sig, .loanShr ℓ v ∈ A.vals)
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {symBs : List InitSymBLeaf}
    (hsymBs_ext_nd : ((symBs.filter InitSymBLeaf.isOwned).map InitSymBLeaf.σ_ext).Nodup)
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hb_len_s : paramBlocks.length = fd_sym.params.length)
    (hl_loc_s : localBlocks'.length = fd_sym.locals.length)
    {ctx₁ : NestedResCtx GF} {ρ₁ : SemEnv Eff}
    (hrwf₁ : NestedReorgBaseWF (fd_sym.finalSymState v_out A_sig) ρ₁) :
    let Ω₁_st := fd_sym.finalSymState v_out A_sig
    OwnStateNestedBaseFrameAt (GF := GF) (Eff := Eff) γt E
      (entryBMap fd_sym paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) ctx₁ Ω₁_st ρ₁
      (initExtSymCtx symBs) ⊢
      LLBC.Iris.LUpd γt E iprop(
        ∃ (bvs : List (PL.BlockId × PL.PLVal)) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
            (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
            (fracsAbsReq fracsAbsOut : AbsId → FracMap) (f_pool : FracMap) (ls_pool : List Loan)
            (edges : List (HandoffEdge GF))
            (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
            (muts_ret : List RetMutLeaf) (shrs_ret : List RetShrLeaf)
            (symBs_ret nestedSymBs_ret : List RetSymBLeaf),
          ⌜bvs.map Prod.fst = paramBlocks ++ localBlocks' ∧
            (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real) ∧
            RetProjBundleNested L S S_sym fd_sym.retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
              (retShrEnvFold shrs_ret) FracMap.empty shrRets muts_ret shrs_ret symBs_ret nestedSymBs_ret ∧
            ls_pool.Nodup ∧
            (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, ∀ A ∈ A_sig, A.containsLoanShr ℓ = Bool.true →
              optQpLe (fracsAbsReq A.absId ℓ)
                (optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)))) ∧
            (∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
              Ω₁_st.containsBorrowShrRes ℓ ∧ ¬ Ω₁_st.containsLoanShr ℓ ∧
                optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)) = some q) ∧
            (∀ ℓ ℓ_pl, initLoanExt muts paramShrs.flatten ℓ = some ℓ_pl → L ℓ = ℓ_pl) ∧
            (∀ ℓ us, initShrExt paramShrs.flatten ℓ = some us → S ℓ = some us) ∧
            HandoffEdgesWF Ω₁_st edges ∧
            (∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ) ∧
            (if fd_sym.retTy == .unit then hv_ret = .lit .unit
              else ρ₁.getVar (.prog fd_sym.retVar) = some hv_ret) ∧
            (∀ r hvs,
              (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] ∨
                llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc = []) →
              hvs.length =
                (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
                  llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc).length →
              (concreteProjMut (GF := GF) γt r
                (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
                  llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc) hvs ⊢
                absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs)) ∧
            (∀ r,
              (rawShrTokBag (GF := GF) γt
                  (shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) ∗
                concreteProjShr γt r
                  (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++
                    llbcNestedAdtShrSlotsAt r fd_sym.retTy v_ret_llbc) ⊢
                absProjShrInputs γt S_sym (A_out_ret_main r).2)) ∧
            (∀ P ∈ A_sig,
              (ctx₁.consumers P.absId).Nodup ∧
              (∀ cid, cid ∈ ctx₁.consumers P.absId ↔ ∃ C ∈ A_sig, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
              (∀ cid, ctx₁.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
              ctx₁.consumers P.absId = P.consumers) ∧
            (∀ A ∈ A_sig, ∀ p ∈ A.projs, p.isPending = Bool.false →
              ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))⌝ ∗
          PL.Iris.ownBlocks bvs ∗ (retBlock ↦var[γt] v_ret_llbc) ∗
          rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag γt L S f_pool ls_pool ∗
          OwnAbsListNested γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
            (edgesExtraOuts edges) (edgesExtraIns edges)
            (edgesExtraShrOuts edges) (edgesExtraShrIns edges)) := by
  intro Ω₁_st
  have hlen_pl_blk : (paramBlocks ++ localBlocks').length = (fd_sym.params ++ fd_sym.locals).length := by
    simp [hb_len_s, hl_loc_s]
  have hnd_pl : ((fd_sym.params ++ fd_sym.locals).map Prod.fst).Nodup := by
    rw [List.map_append]; exact (List.nodup_cons.mp hnodupVars).2
  obtain ⟨hb_ret_blk, hb_vars⟩ := entryBMap_props_ns hnodupVars hb_len_s hl_loc_s
  obtain ⟨hget_vars, hret_rem, habs_rem, hfe_rem⟩ :=
    finalSym_foldl_erase_props_ns hnodupVars hfinal rfl
  have hret_isBot : v_out.isBot = Bool.false := by
    have go : ∀ {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj}
        {P : RegionVar → List AbsProj}, ProjOutputNested Ω τ v A P → v.isBot = Bool.false := by
      intro Ω τ v A P h; induction h with
      | base hb => exact ProjOutput.isBot_false hb
      | pair _ _ _ => rfl
      | refMutNested _ _ _ _ _ _ => rfl
    exact go hret_out
  unfold OwnStateNestedBaseFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut,
    %f_pool, %ls_pool, %hpin, Hst₁⟩
  have hS_ext : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real := fun b hb_m hb_own =>
    (hpin b.σ_ext b.real (initExtSymCtx_apply_of_mem hsymBs_ext_nd hb_m hb_own)).2.2.2
  have hextr_val : OwnStateNested (GF := GF) (Eff := Eff) γt E L S S_sym uMap
      (entryBMap fd_sym paramBlocks localBlocks' retBlock) ctx₁ fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool (shrExtFullFold paramShrs.flatten) ls_pool
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) Ω₁_st ρ₁ ⊢
    OwnStateNested γt E L S S_sym uMap
      (entryBMap fd_sym paramBlocks localBlocks' retBlock) ctx₁ fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool (shrExtFullFold paramShrs.flatten) ls_pool
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) Ω₁_st ρ₁ ∗
    ⌜∀ ℓ v_shr, Ω₁_st.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ₁.vars v_shr u_pl hv_s S_sym⌝ := by
    refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
    unfold OwnStateNested
    iintro ⟨%_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _, %hv, _, _, _, _⟩, %_⟩, _, _, _, _⟩
    ipureintro; intro ℓ v_shr hf; obtain ⟨u_pl, hv_s, hS, _, hvm⟩ := hv ℓ v_shr hf; exact ⟨u_pl, hv_s, hS, hvm⟩
  icases hextr_val $$ Hst₁ with ⟨Hst₁, %hval₁⟩
  icases unregister_bot_vars_bMap_ns hlen_pl_blk hnd_pl hget_vars hb_vars hrwf₁.uniqueLoanShr $$ Hst₁
    with ⟨%vs_llbc, ⟨%hlen_vs, %hloan_vs⟩, Hbvars, Hst_rem⟩
  unfold OwnStateNested
  icases Hst_rem with ⟨%edges, ⟨⟨_, _, _, %hprojs_shr, %hls_nd, %hcov_pool, %hf_pool_pos, _, %hshr_a, %hqt, _, _, _, %hL_ext, %hS_ext_map, %hdag_rem⟩,
      %hedges⟩, Henv_rem, Habs_rem, Hpool, Hsb_rem⟩
  imod (LLBCSharp.IrisWP.llbcThread_unregister_blocks (paramBlocks ++ localBlocks') vs_llbc hlen_vs hloan_vs) $$
    Hbvars with ⟨%bvs, %hbvs_fst, Hbvs, _⟩
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hret_rem).1 $$ Henv_rem with ⟨Hret_id, _⟩
  dsimp only [OwnIdEntry]; unfold OwnVarEntry
  icases Hret_id with ⟨%bi_r, %v_ret_llbc, %hv_ret, ⟨%hbi_r, %hρ_ret_fn⟩, Hret_pt, Hv_ret⟩
  have hbi_eq : bi_r = retBlock := Option.some.inj (hbi_r.symm.trans hb_ret_blk)
  subst hbi_eq
  have hshr_val : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ₁.vars v u_pl hv_s S_sym := by
    intro r ℓ v hm
    obtain ⟨A_r, hA_mem, hw_mem⟩ := hA_ret_mem r ℓ v hm
    obtain ⟨j, hj, hw_eq⟩ := List.getElem_of_mem hw_mem
    have hA_mem' : A_r ∈ Ω₁_st.abs := by rw [FunDecl.finalSymState_abs]; exact hA_mem
    have hlook : Ω₁_st.lookup (.abs A_r.absId j) = some (.loanShr ℓ v) := by
      have hfa : Ω₁_st.findAbs? A_r.absId = some A_r :=
        list_find?_unique_key RegionAbs.absId hrwf₁.wf.allUniqueAbs hA_mem'
      unfold State.lookup; rw [hfa]; exact List.getElem?_eq_some_iff.mpr ⟨hj, hw_eq⟩
    exact hval₁ ℓ _ (State.findSharedLoanVal?_of_lookup_loanShr (hrwf₁.uniqueLoanShr ℓ) hlook
      (hrwf₁.wf.allUniqueAbs.uniqueAbsIn _))
  have hpool_pos_ret : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 → optFracIsPos (f_pool ℓ) := by
    intro r ℓ v hm
    obtain ⟨A_r, hA_mem, hw_mem⟩ := hA_ret_mem r ℓ v hm
    exact hf_pool_pos ℓ (.inr ⟨A_r, by rw [habs_rem, FunDecl.finalSymState_abs]; exact hA_mem,
      List.any_eq_true.mpr ⟨.loanShr ℓ v, hw_mem, by simp [Val.containsLoanShr]⟩⟩)
  ihave Hsb_ret := symRawShrBagOf_split_var hret_rem $$ Hsb_rem
  icases retProjOutputNested_extract hret_out hshr_val hls_nd hcov_pool hpool_pos_ret $$ [Hv_ret Hsb_ret Hpool]
    with ⟨%shrRets, %muts_ret, %shrs_ret, %symBs_ret, %nestedSymBs_ret, %f_pool',
      ⟨%hb_ret, %hf_eq', %hf_cov', %_⟩, Hraw_ret, Hpool', ⟨%hret_mut, %hret_shr⟩⟩
  · iframe Hv_ret Hsb_ret Hpool
  have hb_ret' : RetProjBundleNested L S S_sym fd_sym.retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
      (retShrEnvFold shrs_ret) FracMap.empty shrRets muts_ret shrs_ret symBs_ret nestedSymBs_ret := by
    rw [← hb_ret.f_bor_eq, ← hb_ret.f_loan_empty]; exact hb_ret
  have hedges' : HandoffEdgesWF Ω₁_st edges := by
    intro e he
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    rw [habs_rem] at hP hC
    exact ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩
  rw [habs_rem, FunDecl.finalSymState_abs] at hshr_a
  irevert Habs_rem; rw [habs_rem, FunDecl.finalSymState_abs]; iintro Habs_rem
  icases ownAbsListNested_extract_fout_dom A_sig $$ Habs_rem with ⟨Habs_rem, %hfout_dom⟩
  have hft_eq : ∀ ℓ,
      FracMap.add f_pool (FracMap.add
        (foldEnvFrac (((fd_sym.params ++ fd_sym.locals).foldl (fun acc p => acc.erase (.var p.1)) Ω₁_st).env) fracsEnv)
        (foldAbsFrac (((fd_sym.params ++ fd_sym.locals).foldl (fun acc p => acc.erase (.var p.1)) Ω₁_st).abs) fracsAbsOut)) ℓ =
      optQpAdd (f_pool' ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)) := fun ℓ => by
    have hsum : FracMap.add f_pool (FracMap.add (retShrEnvFold shrs_ret) (foldAbsFrac A_sig fracsAbsOut)) =
        FracMap.add f_pool' (FracMap.add (retShrFold shrs_ret) (foldAbsFrac A_sig fracsAbsOut)) := by
      rw [hf_eq', FracMap.add_comm (retShrPoolFold shrs_ret) f_pool', FracMap.add_assoc,
        ← FracMap.add_assoc (retShrPoolFold shrs_ret),
        FracMap.add_comm (retShrPoolFold shrs_ret) (retShrEnvFold shrs_ret),
        retShrEnvFold_add_retShrPoolFold shrs_ret]
    rw [hfe_rem fracsEnv, hb_ret.f_bor_eq, habs_rem, FunDecl.finalSymState_abs]
    exact congrArg (fun m => m ℓ) hsum
  have hret_cond : if fd_sym.retTy == .unit then hv_ret = .lit .unit
      else ρ₁.getVar (.prog fd_sym.retVar) = some hv_ret := by
    by_cases hu : fd_sym.retTy == .unit
    · have htm := hb_ret.ty_match; rw [beq_iff_eq.mp hu] at htm
      cases htm with | plain _ hp => cases hp; simp [hu]
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]; exact hρ_ret_fn hret_isBot
  have hqt_orig : ∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
      Ω₁_st.containsBorrowShrRes ℓ ∧ ¬ Ω₁_st.containsLoanShr ℓ := fun ℓ q hq => by
    obtain ⟨h1, h2, _⟩ := hqt ℓ q hq
    refine ⟨?_, ?_⟩
    · rcases h1 with ⟨id', u', hg, hc⟩ | hA
      · have herase_list : ∀ (qs : List (Var × Ty)) (Ω : State) (id : Ident),
            (qs.foldl (fun acc p => acc.erase (.var p.1)) Ω) id =
              if id ∈ (qs.map fun p => Ident.var p.1) then none else Ω id := by
          intro qs Ω id; induction qs generalizing Ω with
          | nil => simp
          | cons q qs ih =>
            simp only [List.foldl_cons, List.map_cons, List.mem_cons, ih]
            by_cases hmem : id ∈ qs.map fun p => Ident.var p.1
            · simp [hmem]
            · simp only [hmem, _root_.or_false]
              by_cases heq : id = .var q.1
              · subst heq; simp [State.erase_apply]
              · simp [heq, State.erase_apply, beq_false_of_ne heq]
        rw [herase_list] at hg; split at hg
        · cases hg
        · exact .inl ⟨id', u', hg, hc⟩
      · rw [habs_rem] at hA; exact .inr hA
    · intro hc; apply h2
      rcases hc with ⟨id', u', hg, hcu⟩ | hA
      · have herase_list : ∀ (qs : List (Var × Ty)) (Ω : State) (id : Ident),
            (qs.foldl (fun acc p => acc.erase (.var p.1)) Ω) id =
              if id ∈ (qs.map fun p => Ident.var p.1) then none else Ω id := by
          intro qs Ω id; induction qs generalizing Ω with
          | nil => simp
          | cons q qs ih =>
            simp only [List.foldl_cons, List.map_cons, List.mem_cons, ih]
            by_cases hmem : id ∈ qs.map fun p => Ident.var p.1
            · simp [hmem]
            · simp only [hmem, _root_.or_false]
              by_cases heq : id = .var q.1
              · subst heq; simp [State.erase_apply]
              · simp [heq, State.erase_apply, beq_false_of_ne heq]
        by_cases hm : id' ∈ (fd_sym.params ++ fd_sym.locals).map fun p => Ident.var p.1
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          rw [hget_vars p hp] at hg; cases hg; cases hcu
        · exact .inl ⟨id', u', by rw [herase_list]; simp only [hm, ↓reduceIte]; exact hg, hcu⟩
      · rw [← habs_rem] at hA; exact .inr hA
  iapply LLBC.Iris.LUpd_intro
  iexists bvs, v_ret_llbc, hv_ret, L, S, S_sym, fracsAbsReq, fracsAbsOut, f_pool', ls_pool, edges,
    shrRets, muts_ret, shrs_ret, symBs_ret, nestedSymBs_ret
  isplitl []
  · ipureintro
    refine ⟨hbvs_fst, hS_ext, hb_ret', hls_nd, hf_cov', ?_, ?_,
      fun ℓ ℓ_pl hLe => (hL_ext ℓ ℓ_pl hLe).2.2.2,
      fun ℓ us hSe => (hS_ext_map ℓ us hSe).2,
      hedges',
      hfout_dom, hret_cond, hret_mut, hret_shr,
      (by rw [habs_rem, FunDecl.finalSymState_abs] at hdag_rem; exact hdag_rem),
      fun A hA => hprojs_shr A (by rw [habs_rem, FunDecl.finalSymState_abs]; exact hA)⟩
    · intro ℓ A hA hc
      have hle := hshr_a ℓ A (by simpa [habs_rem, FunDecl.finalSymState_abs] using hA) hc
      have hft := hft_eq ℓ
      dsimp only [FracMap.add, Ω₁_st] at hft hle
      rw [habs_rem, FunDecl.finalSymState_abs] at hft
      rw [← hft]; exact hle
    · intro ℓ q hq
      obtain ⟨_, _, h3⟩ := hqt ℓ q hq
      have hft := hft_eq ℓ
      dsimp only [FracMap.add, Ω₁_st] at hft h3
      rw [hft] at h3
      exact ⟨(hqt_orig ℓ q hq).1, (hqt_orig ℓ q hq).2, h3⟩
  iframe Hbvs Hret_pt Hraw_ret Hpool' Habs_rem

theorem finalSym_nested_env_ret_extract_safe {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd : SafeFunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {_paramVals : List Val}
    {Ω₀ Ω' : State} {v_out : Val}
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {A_sig : List RegionAbs}
    (hnodupVars : (fd.toSymbolicFunDecl.retVar ::
      (fd.toSymbolicFunDecl.params.map Prod.fst ++ fd.toSymbolicFunDecl.locals.map Prod.fst)).Nodup)
    (hfinal : FinalSym fd.toSymbolicFunDecl absIds A_ext Ω₀ Ω' (fd.toSymbolicFunDecl.finalSymState v_out A_sig))
    (hret_out : ProjOutputNested Ω' fd.toSymbolicFunDecl.retTy v_out A_out_ret_main A_out_ret_pipe)
    (hA_ret_mem : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ A ∈ A_sig, .loanShr ℓ v ∈ A.vals)
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {symBs : List InitSymBLeaf}
    (hsymBs_ext_nd : ((symBs.filter InitSymBLeaf.isOwned).map InitSymBLeaf.σ_ext).Nodup)
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = fd.decl.params.length)
    (hl_loc_len : localBlocks'.length = fd.decl.locals.length)
    {ctx₁ : NestedResCtx GF} {ρ₁ : SemEnv Eff}
    (hrwf₁ : NestedReorgBaseWF (fd.toSymbolicFunDecl.finalSymState v_out A_sig) ρ₁) :
    let fd_sym := fd.toSymbolicFunDecl
    let Ω₁_st := fd_sym.finalSymState v_out A_sig
    OwnStateNestedBaseFrameAt (GF := GF) (Eff := Eff) γt E
      (entryBMap fd_sym paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) ctx₁ Ω₁_st ρ₁
      (initExtSymCtx symBs) ⊢
      LLBC.Iris.LUpd γt E iprop(
        ∃ (bvs : List (PL.BlockId × PL.PLVal)) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
            (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
            (fracsAbsReq fracsAbsOut : AbsId → FracMap) (f_pool : FracMap) (ls_pool : List Loan)
            (edges : List (HandoffEdge GF))
            (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
            (muts_ret : List RetMutLeaf) (shrs_ret : List RetShrLeaf)
            (symBs_ret nestedSymBs_ret : List RetSymBLeaf),
          ⌜bvs.map Prod.fst = paramBlocks ++ localBlocks' ∧
            (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real) ∧
            RetProjBundleNested L S S_sym fd_sym.retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
              (retShrEnvFold shrs_ret) FracMap.empty shrRets muts_ret shrs_ret symBs_ret nestedSymBs_ret ∧
            ls_pool.Nodup ∧
            (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, ∀ A ∈ A_sig, A.containsLoanShr ℓ = Bool.true →
              optQpLe (fracsAbsReq A.absId ℓ)
                (optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)))) ∧
            (∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
              Ω₁_st.containsBorrowShrRes ℓ ∧ ¬ Ω₁_st.containsLoanShr ℓ ∧
                optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)) = some q) ∧
            (∀ ℓ ℓ_pl, initLoanExt muts paramShrs.flatten ℓ = some ℓ_pl → L ℓ = ℓ_pl) ∧
            (∀ ℓ us, initShrExt paramShrs.flatten ℓ = some us → S ℓ = some us) ∧
            HandoffEdgesWF Ω₁_st edges ∧
            (∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ) ∧
            (if fd_sym.retTy == .unit then hv_ret = .lit .unit
              else ρ₁.getVar (.prog fd_sym.retVar) = some hv_ret) ∧
            (∀ r hvs,
              (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] ∨
                llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc = []) →
              hvs.length =
                (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
                  llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc).length →
              (concreteProjMut (GF := GF) γt r
                (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
                  llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc) hvs ⊢
                absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs)) ∧
            (∀ r,
              (rawShrTokBag (GF := GF) γt
                  (shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) ∗
                concreteProjShr γt r
                  (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++
                    llbcNestedAdtShrSlotsAt r fd_sym.retTy v_ret_llbc) ⊢
                absProjShrInputs γt S_sym (A_out_ret_main r).2)) ∧
            (∀ P ∈ A_sig,
              (ctx₁.consumers P.absId).Nodup ∧
              (∀ cid, cid ∈ ctx₁.consumers P.absId ↔ ∃ C ∈ A_sig, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
              (∀ cid, ctx₁.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
              ctx₁.consumers P.absId = P.consumers) ∧
            (∀ A ∈ A_sig, ∀ p ∈ A.projs, p.isPending = Bool.false →
              ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))⌝ ∗
          PL.Iris.ownBlocks bvs ∗ (retBlock ↦var[γt] v_ret_llbc) ∗
          rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag γt L S f_pool ls_pool ∗
          OwnAbsListNested γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
            (edgesExtraOuts edges) (edgesExtraIns edges)
            (edgesExtraShrOuts edges) (edgesExtraShrIns edges)) :=
  finalSym_nested_env_ret_extract_sym (_paramVals := _paramVals)
    hnodupVars hfinal hret_out hA_ret_mem hsymBs_ext_nd
    (by simpa [SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl] using hb_len)
    (by simpa [SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl] using hl_loc_len) hrwf₁

theorem finalSym_nested_env_ret_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd : LLBC.FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {_paramVals : List Val}
    {Ω₀ Ω' : State} {v_out : Val}
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {A_sig : List RegionAbs}
    (hnodupVars : ((toSymbolicFunDecl fd).retVar ::
      ((toSymbolicFunDecl fd).params.map Prod.fst ++ (toSymbolicFunDecl fd).locals.map Prod.fst)).Nodup)
    (hfinal : FinalSym (toSymbolicFunDecl fd) absIds A_ext Ω₀ Ω' ((toSymbolicFunDecl fd).finalSymState v_out A_sig))
    (hret_out : ProjOutputNested Ω' (toSymbolicFunDecl fd).retTy v_out A_out_ret_main A_out_ret_pipe)
    (hA_ret_mem : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ A ∈ A_sig, .loanShr ℓ v ∈ A.vals)
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {symBs : List InitSymBLeaf}
    (hsymBs_ext_nd : ((symBs.filter InitSymBLeaf.isOwned).map InitSymBLeaf.σ_ext).Nodup)
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = fd.params.length)
    (hl_loc_len : localBlocks'.length = fd.locals.length)
    {ctx₁ : NestedResCtx GF} {ρ₁ : SemEnv Eff}
    (hrwf₁ : NestedReorgBaseWF ((toSymbolicFunDecl fd).finalSymState v_out A_sig) ρ₁) :
    let fd_sym := toSymbolicFunDecl fd
    let Ω₁_st := fd_sym.finalSymState v_out A_sig
    OwnStateNestedBaseFrameAt (GF := GF) (Eff := Eff) γt E
      (entryBMap fd_sym paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) ctx₁ Ω₁_st ρ₁
      (initExtSymCtx symBs) ⊢
      LLBC.Iris.LUpd γt E iprop(
        ∃ (bvs : List (PL.BlockId × PL.PLVal)) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
            (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
            (fracsAbsReq fracsAbsOut : AbsId → FracMap) (f_pool : FracMap) (ls_pool : List Loan)
            (edges : List (HandoffEdge GF))
            (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
            (muts_ret : List RetMutLeaf) (shrs_ret : List RetShrLeaf)
            (symBs_ret nestedSymBs_ret : List RetSymBLeaf),
          ⌜bvs.map Prod.fst = paramBlocks ++ localBlocks' ∧
            (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real) ∧
            RetProjBundleNested L S S_sym fd_sym.retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
              (retShrEnvFold shrs_ret) FracMap.empty shrRets muts_ret shrs_ret symBs_ret nestedSymBs_ret ∧
            ls_pool.Nodup ∧
            (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, ∀ A ∈ A_sig, A.containsLoanShr ℓ = Bool.true →
              optQpLe (fracsAbsReq A.absId ℓ)
                (optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)))) ∧
            (∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
              Ω₁_st.containsBorrowShrRes ℓ ∧ ¬ Ω₁_st.containsLoanShr ℓ ∧
                optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)) = some q) ∧
            (∀ ℓ ℓ_pl, initLoanExt muts paramShrs.flatten ℓ = some ℓ_pl → L ℓ = ℓ_pl) ∧
            (∀ ℓ us, initShrExt paramShrs.flatten ℓ = some us → S ℓ = some us) ∧
            HandoffEdgesWF Ω₁_st edges ∧
            (∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ) ∧
            (if fd_sym.retTy == .unit then hv_ret = .lit .unit
              else ρ₁.getVar (.prog fd_sym.retVar) = some hv_ret) ∧
            (∀ r hvs,
              (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] ∨
                llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc = []) →
              hvs.length =
                (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
                  llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc).length →
              (concreteProjMut (GF := GF) γt r
                (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
                  llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc) hvs ⊢
                absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs)) ∧
            (∀ r,
              (rawShrTokBag (GF := GF) γt
                  (shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) ∗
                concreteProjShr γt r
                  (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++
                    llbcNestedAdtShrSlotsAt r fd_sym.retTy v_ret_llbc) ⊢
                absProjShrInputs γt S_sym (A_out_ret_main r).2)) ∧
            (∀ P ∈ A_sig,
              (ctx₁.consumers P.absId).Nodup ∧
              (∀ cid, cid ∈ ctx₁.consumers P.absId ↔ ∃ C ∈ A_sig, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
              (∀ cid, ctx₁.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
              ctx₁.consumers P.absId = P.consumers) ∧
            (∀ A ∈ A_sig, ∀ p ∈ A.projs, p.isPending = Bool.false →
              ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))⌝ ∗
          PL.Iris.ownBlocks bvs ∗ (retBlock ↦var[γt] v_ret_llbc) ∗
          rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag γt L S f_pool ls_pool ∗
          OwnAbsListNested γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
            (edgesExtraOuts edges) (edgesExtraIns edges)
            (edgesExtraShrOuts edges) (edgesExtraShrIns edges)) :=
  finalSym_nested_env_ret_extract_sym (_paramVals := _paramVals)
    hnodupVars hfinal hret_out hA_ret_mem hsymBs_ext_nd
    (by simpa [toSymbolicFunDecl] using hb_len)
    (by simpa [toSymbolicFunDecl] using hl_loc_len) hrwf₁

end ExitExtractionNested

end LeanDev.LLBCSharp.IrisWP
