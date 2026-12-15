import LeanDev.LLBCSharp.StateWF.PanicWF
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallFront

/-!
# Stage 1b Final Nested Call Soundness (`StmtSoundNestedCallFinal`)

Completes the post-call installation and top-level call soundness theorems for Stage 1b:
1. `call_flat_in_nested_post_assign` & `call_nested_post_assign`.
2. Top-level theorems `symEvalStmt_call_nested_sound`,
   `symEvalStmt_call_flat_in_nested_sound`, `box_leak_mut_wellShapedNested2Sig`, and
   `box_leak_mut_retNestedChildMatchesErase`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

section NestedCallFinal

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem flat_nn_sym_nil (fd : FunDecl) (argVals : List Val) (arg_llbcs : List LLBC.Val)
    (hnn : (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true) :
    ∀ r, (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
      fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = [] := fun r => by
  rw [List.flatMap_eq_nil_iff]
  intro q hq
  have hq1 : q.1 ∈ fd.params := (List.of_mem_zip hq).1
  have hτ : q.1.2.hasNestedMut = Bool.false := by
    have := List.all_eq_true.mp hnn q.1.2 (List.mem_map.mpr ⟨q.1, hq1, rfl⟩)
    simpa using this
  clear hq hq1
  rcases q with ⟨⟨_, τ⟩, v, vl⟩
  dsimp only at hτ ⊢
  induction τ generalizing v vl with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hτ
    cases v <;> cases vl <;> simp only [llbcNestedParamMutSlotsSym]
    rw [ih₀ _ _ hτ.1, ih₁ _ _ hτ.2, List.append_nil]
  | refMut ρ' τ_in =>
    cases v <;> cases vl <;> simp only [llbcNestedParamMutSlotsSym]
    simp only [Ty.hasNestedMut] at hτ
    by_cases hbor : (τ_in.hasBorrows && τ_in.flatMut) = Bool.true
    · rw [hbor] at hτ; cases hτ
    · have hbf : (τ_in.hasBorrows && τ_in.flatMut) = Bool.false := Bool.eq_false_iff.mpr hbor
      cases hc : (ρ' != r) <;> simp [hbf]
  | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
    rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem flat_nn_adt_nil (fd : FunDecl) (arg_llbcs : List LLBC.Val)
    (hnn : (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true) :
    ∀ r, (fd.params.zip arg_llbcs |>.flatMap
        fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) =
      (fd.params.zip arg_llbcs |>.flatMap fun q => adtShrSlotsAt r q.1.2 q.2) := fun r => by
  have hsub : ∀ q ∈ fd.params.zip arg_llbcs,
      adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2 = adtShrSlotsAt r q.1.2 q.2 := by
    intro q hq
    have hτ : q.1.2.hasNestedMut = Bool.false := by
      have := List.all_eq_true.mp hnn q.1.2 (List.mem_map.mpr ⟨q.1, (List.of_mem_zip hq).1, rfl⟩)
      simpa using this
    rw [llbcNestedAdtShrSlotsAt_eq_nil_of_hasNestedMut_false hτ, List.append_nil]
  generalize fd.params.zip arg_llbcs = xs at hsub ⊢
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons]
    rw [hsub q List.mem_cons_self, ih (fun q' hq' => hsub q' (List.mem_cons_of_mem _ hq'))]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flat_call_hq_mut
    {γt : LLBC.ThreadId}
    {S_sym S_sym' : SymCtx} {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {v_ret_llbc : LLBC.Val} {A_in A_out : RegionVar → List Val × List AbsProj}
    {symBs : List RetSymBLeafN} {aid : AbsId} {r : RegionVar}
    (noPureShr : Bool := Bool.false)
    (hr : r ∈ fd.regions)
    (hnn_ret : fd.retTy.hasNestedMut = Bool.false)
    (hpin_nested : ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
      (A_in r).1 [] (A_in r).2 [])
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hS_sym_in_eq : ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId)
    (h_no_pl_in : ∀ p ∈ (A_in r).2, p.isProjLoans = Bool.false)
    (h_no_pb_out : ∀ p ∈ (A_out r).2, p.isProjBorrows = Bool.false)
    (hpb_len : ((RegionAbs.mk aid [r] ((A_in r).1 ++ (A_out r).1)
      ((A_in r).2 ++ (A_out r).2) [] [] noPureShr).projs.filterMap AbsProj.projBorrowsSlotData?).length =
      (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length)
    (h_nn_sym_nil : (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
      fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = [])
    (h_ext_pm_out : ∀ r' ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r' argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ hvs : List DataVal,
        hvs.length = ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r' q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r' q.1.2 q.2.1 q.2.2))).length →
        concreteProjMut (GF := GF) γt r'
          ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r' q.1.2 q.2)) ++
           (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r' q.1.2 q.2.1 q.2.2))) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs_in hvs)
    (hret_pm_in : ∀ r' (S_s : SymCtx), (∀ b ∈ symBs, S_s b.σ = some b.real) →
      ∀ hvs : List DataVal,
        hvs.length = (llbcMutProjSlotsAt r' fd.retTy v_ret_llbc ++
          llbcNestedRetMutProjSlotsAt r' fd.retTy v_ret_llbc).length →
        absProjMutInputs (GF := GF) γt S_s (A_out r').2 hvs ⊢
          concreteProjMut γt r' (llbcMutProjSlotsAt r' fd.retTy v_ret_llbc ++
            llbcNestedRetMutProjSlotsAt r' fd.retTy v_ret_llbc) hvs) :
    let A : RegionAbs := RegionAbs.mk aid [r] ((A_in r).1 ++ (A_out r).1)
      ((A_in r).2 ++ (A_out r).2) [] [] noPureShr
    (∀ hvs, hvs.length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc).length →
      absProjMutInputs (GF := GF) γt S_sym' A.projs hvs ⊢
        concreteProjMut γt r (llbcMutProjSlotsAt r fd.retTy v_ret_llbc) hvs) ∧
    (∀ hvs, hvs.length = (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
      concreteProjMut (GF := GF) γt r
        (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs ⊢
        absProjMutOutputs γt S_sym' A.projs hvs) :=
  flat_call_region_step_mut (aid := aid) (r := r) (noPureShr := noPureShr) hr hnn_ret hpin_nested hS_sym_sb
    hS_sym_in_eq h_no_pl_in h_no_pb_out hpb_len h_nn_sym_nil h_ext_pm_out hret_pm_in

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flat_call_hq_shr
    {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {v_ret_llbc : LLBC.Val} {A_in A_out : RegionVar → List Val × List AbsProj}
    {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    {shrRets symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs' : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {aid : AbsId} {r : RegionVar} {req_r out_r : FracMap}
    (noPureShr : Bool := Bool.false)
    (hr : r ∈ fd.regions)
    (hr_ns : r ≠ staticRegion)
    (hnn_ret : fd.retTy.hasNestedMut = Bool.false)
    (hpin_nested : ProjInputsNested Ω_n r argVals
      (fd.params.map Prod.snd) (A_in r).1 [] (A_in r).2 [])
    (hL_shrs : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hS_old : ∀ ℓ, Ω_n.containsLoan ℓ → S' ℓ = S ℓ)
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hS_sym_in_eq : ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId)
    (hreq_eq : req_r = shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_eq : out_r = shrFoldNested (inShrs'.filter fun x => x.1 == r))
    (h_no_pb_out : ∀ p ∈ (A_out r).2, p.isProjBorrows = Bool.false)
    (hshrRets_perm : shrRets.Perm
      ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap RetSymBLeafN.shrRets))
    (hperm_all : (allShrs.filter (·.1 != staticRegion)).Perm
      (inShrs'.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_shr_info : ∀ x ∈ inShrs', x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (hL_in_s : ∀ x ∈ inShrs', L' x.2.1 = L x.2.1)
    (h_nn_adt_nil : (fd.params.zip arg_llbcs |>.flatMap
        fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) =
      (fd.params.zip arg_llbcs |>.flatMap fun q => adtShrSlotsAt r q.1.2 q.2))
    (h_ext_ps_out : ∀ r' ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r' argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r' symShrs) ∗
        concreteProjShr γt r' (fd.params.zip arg_llbcs |>.flatMap
          (fun q => adtShrSlotsAt r' q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r' q.1.2 q.2)) ⊢
        absProjShrOutputs (GF := GF) γt S_sym projs_in)
    (hret_ps_in : ∀ r' (S_s : SymCtx), (∀ b ∈ symBs, S_s b.σ = some b.real) →
      absProjShrInputs (GF := GF) γt S_s (A_out r').2 ⊢
        rawShrTokBag γt (shrTokAt r' (symBs.flatMap RetSymBLeafN.shrRets)) ∗
          concreteProjShr γt r' (adtShrSlotsAt r' fd.retTy v_ret_llbc ++
            llbcNestedAdtShrSlotsAt r' fd.retTy v_ret_llbc)) :
    let A : RegionAbs := RegionAbs.mk aid [r] ((A_in r).1 ++ (A_out r).1)
      ((A_in r).2 ++ (A_out r).2) [] [] noPureShr
    (∀ ls_in,
      iprop(⌜ls_in.Nodup ∧ (∀ ℓ, (req_r ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ ∗
        shrTokBag (GF := GF) γt L' S' req_r ls_in ∗ absProjShrInputs γt S_sym' A.projs) ⊢
        iprop(rawShrTokBag γt (shrTokAt r shrRets) ∗
          concreteProjShr γt r (adtShrSlotsAt r fd.retTy v_ret_llbc))) ∧
    (iprop(rawShrTokBag (GF := GF) γt (shrTokAt r allShrs) ∗
        concreteProjShr γt r (fd.params.zip arg_llbcs |>.flatMap fun q => adtShrSlotsAt r q.1.2 q.2)) ⊢
      iprop(∃ ls_out, ⌜ls_out.Nodup ∧ (∀ ℓ, (out_r ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
        shrTokBag γt L' S' out_r ls_out ∗ absProjShrOutputs γt S_sym' A.projs)) :=
  flat_call_region_step_shr (noPureShr := noPureShr) hr hr_ns hnn_ret hpin_nested hL_shrs hS_old hS_shrs hS_sym_sb
    hS_sym_in_eq hreq_eq hout_eq h_no_pb_out hshrRets_perm hperm_all hin_shr_info hL_in_s
    h_nn_adt_nil h_ext_ps_out hret_ps_in

private theorem retUnfoldedValMatch_extra {syms : List RetSymLeafN} {shrs : List RetShrLeafN} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatch syms shrs τ v u_pl hv →
      (∀ ℓ, v.findSharedLoan? ℓ = none) ∧
      (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
      activeBorrowMutTys v = [] ∧
      (∀ σ, v.containsSym σ = Bool.true → ∃ s ∈ syms, s.σ = σ)
  | _, _, _, _, @RetUnfoldedValMatch.sym _ _ _ σ_s _ _ _ _ hm _ _ =>
    ⟨fun _ => rfl, fun _ => rfl, rfl, fun σ hc => by
      simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
      obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm
      injection hseq with h1 _
      exact ⟨s, hs, h1⟩⟩
  | _, _, _, _, .pair h₀ h₁ =>
    let ih₀ := retUnfoldedValMatch_extra h₀
    let ih₁ := retUnfoldedValMatch_extra h₁
    ⟨fun ℓ => by simp [Val.findSharedLoan?, ih₀.1 ℓ, ih₁.1 ℓ],
     fun ℓ => by simp [Val.containsLoanMut, ih₀.2.1 ℓ, ih₁.2.1 ℓ],
     by simp [activeBorrowMutTys, ih₀.2.2.1, ih₁.2.2.1],
     fun σ hc => by
       simp only [Val.containsSym, Bool.or_eq_true] at hc
       exact hc.elim (ih₀.2.2.2 σ) (ih₁.2.2.2 σ)⟩
  | _, _, _, _, .borrowShr _ =>
    ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ hc => by simp [Val.containsSym] at hc⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flat_call_vals_no_nested_mut
    {Ω_n : State} {fd : FunDecl} {argVals : List Val}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {absIds : List AbsId}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnn : (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true)
    (hnn_ret : fd.retTy.hasNestedMut = Bool.false)
    (hpin_f : ∀ r ∈ fd.regions, ProjInputs Ω_n r argVals
      (fd.params.map Prod.snd) (A_in r).1 (A_in r).2)
    (hpin_nested : ∀ r ∈ fd.regions, ProjInputsNested Ω_n r argVals
      (fd.params.map Prod.snd) (A_in r).1 [] (A_in r).2 [])
    (hpout_f : ProjOutput Ω_n fd.retTy v_out A_out)
    (hb : RetOutBundleNested fd.retTy v_out A_out (fun _ => []) v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    {absMk : RegionVar → RegionAbs} {noPureShr : Bool}
    (habsMk : ∀ r, absMk r = RegionAbs.mk 0 [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2) [] [] noPureShr) :
    (∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
      ∀ p ∈ A.projs, p.isPending = Bool.false) ∧
    (∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
      ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false) ∧
    (∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
      ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA p hp
    obtain ⟨⟨aid, r⟩, hp_m, rfl⟩ := List.mem_map.mp hA
    have hr : r ∈ fd.regions := (List.of_mem_zip hp_m).2
    rw [habsMk r] at hp
    rcases List.mem_append.mp hp with hp_in | hp_out
    · obtain ⟨_, _, rfl, _⟩ := ProjInputs.projs_in_abs (hpin_f r hr) p hp_in; rfl
    · obtain ⟨_, _, rfl, _⟩ := ProjOutput.projs_in_abs hpout_f r p hp_out; rfl
  · intro A hA p hp
    obtain ⟨⟨aid, r⟩, hp_m, rfl⟩ := List.mem_map.mp hA
    have hr : r ∈ fd.regions := (List.of_mem_zip hp_m).2
    simp only [regionAbsLoanMutTys, habsMk r, List.flatMap_append, List.mem_append] at hp
    rcases hp with hp_in | hp_out
    · obtain ⟨w, hw, hwp⟩ := List.mem_flatMap.mp hp_in
      have hcm := (projInputsNested_vals_clean (hpin_nested r hr)).1 w (List.mem_append_left _ hw) |>.2.2.2
      clear hw hr hpin_nested; revert hwp; induction w with
      | loanMut ℓ _ =>
        intro _; have := hcm ℓ; simp [Val.containsLoanMut] at this
      | pair _ _ ih₀ ih₁ =>
        intro hwp; simp only [activeLoanMutTys, List.mem_append] at hwp
        rcases hwp with h0 | h1
        · exact ih₀ (fun ℓ => by have := hcm ℓ; simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at this; exact this.1) h0
        · exact ih₁ (fun ℓ => by have := hcm ℓ; simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at this; exact this.2) h1
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        intro hwp; exact ih (fun ℓ => by simpa [Val.containsLoanMut] using hcm ℓ) hwp
      | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
      | sym _ _ | symB _ _ | ignored _ => intro hwp; cases hwp
    · exact projOutput_loanMut_isNestedMutSlot_false_nl hpout_f hnn_ret r p.1 p.2 hp_out
  · intro A hA p hp
    obtain ⟨⟨aid, r⟩, hp_m, rfl⟩ := List.mem_map.mp hA
    have hr : r ∈ fd.regions := (List.of_mem_zip hp_m).2
    simp only [regionAbsBorrowMutTys, habsMk r, List.flatMap_append, List.mem_append] at hp
    rcases hp with hp_in | hp_out
    · exact (projInputs_borrowMut_facts_nl (hpin_f r hr) hnn p.1 p.2 hp_in).2
    · obtain ⟨w, hw, hwp⟩ := List.mem_flatMap.mp hp_out
      rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
      · have hsm := hb.shr_match e he
        cases hu : e.isUnfolded
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
          rw [hsm.1] at hwp
          dsimp only [Val.mkSym] at hwp
          cases hbor : e.τ.hasBorrows <;> simp only [hbor, ↓reduceIte, Bool.false_eq_true] at hwp <;> cases hwp
        · simp only [hu, ↓reduceIte] at hsm
          simp only [activeBorrowMutTys, (retUnfoldedValMatch_extra hsm.2.2.2.2).2.2.1] at hwp; cases hwp
      · cases hwp

theorem llbcBorrowsOutListAt_eq_flatMap_llbcLoansAt (r : RegionVar) :
    ∀ (ps : List (Var × Ty)) (vs : List LLBC.Val),
      llbcBorrowsOutListAt r ps vs = (ps.zip vs).flatMap fun q => llbcLoansAt r q.1.2 q.2
  | [], _ => by simp [llbcBorrowsOutListAt]
  | _ :: _, [] => by simp [llbcBorrowsOutListAt]
  | (_, τ) :: ps, v :: vs => by
    simp only [llbcBorrowsOutListAt, List.zip_cons_cons, List.flatMap_cons,
      llbcBorrowsOutListAt_eq_flatMap_llbcLoansAt r ps vs]
    congr 1
    clear ps vs
    induction τ generalizing v with
    | pair τ₀ τ₁ ih₀ ih₁ => cases v <;> simp [llbcBorrowsOutAt, llbcLoansAt, ih₀, ih₁]
    | refMut ρ' τ' => cases v <;> simp [llbcBorrowsOutAt, llbcLoansAt]
    | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
      cases v <;> rfl

def flatCallRegionPred (γt : LLBC.ThreadId) (E : CoPset)
    (fd : FunDecl) (arg_llbcs : List LLBC.Val) (v_ret_llbc : LLBC.Val)
    (shrRets allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (p : RegionVar × BackClosure Eff) : IProp GF :=
  if fd.hasProjSig = Bool.true then
    ConcreteAbsInterpProjG (GF := GF) γt E p.1 (llbcLoansAt p.1 fd.retTy v_ret_llbc)
      (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc) (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
      (llbcBorrowsOutListAt p.1 fd.params arg_llbcs)
      (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
      (fd.params.zip arg_llbcs |>.flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
      (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 !fd.emitBack
  else
    ConcreteAbsInterpG (GF := GF) γt E (llbcLoansAt p.1 fd.retTy v_ret_llbc)
      (fd.params.zip arg_llbcs |>.flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
      (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 !fd.emitBack

private theorem absMutLoanInputsNested_nil_of_non_nil_res
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan)
    (slots : List (Loan × Ty))
    (hnon : ∀ p ∈ slots, isNestedMutSlot p.2 = Bool.false) :
    ∀ (hvs : List DataVal) {nestedIns : List (LLBC.Val × ShrList)},
      absMutLoanInputsNested (GF := GF) γt L slots hvs nestedIns ⊢
        ⌜nestedIns = []⌝ ∗ absMutLoanInputsNested γt L slots hvs nestedIns := by
  induction slots with
  | nil =>
    intro hvs nestedIns
    cases hvs <;> cases nestedIns <;> dsimp only [absMutLoanInputsNested]
    · iintro _; isplitl []; · ipureintro; rfl
      · ipureintro; trivial
    all_goals exact BI.false_elim
  | cons p rest ih =>
    intro hvs nestedIns
    cases hvs with
    | nil =>
      dsimp only [absMutLoanInputsNested]; exact BI.false_elim
    | cons hv hvs' =>
      rcases p with ⟨ℓ, τ⟩
      dsimp only [absMutLoanInputsNested]
      rw [hnon (ℓ, τ) List.mem_cons_self]
      simp only [Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      icases ih (fun q hq => hnon q (List.mem_cons_of_mem _ hq)) hvs' $$ Htl with ⟨%hn, Htl'⟩
      isplitl []; · ipureintro; exact hn
      iframe Hhd Htl'

private theorem concreteAbsInterpProjG_to_ownAbsEntryNested_noPureShr
    {γt : LLBC.ThreadId} {E : CoPset} {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF} {A : RegionAbs} {r : RegionVar}
    {v_back : BackClosure Eff}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {q_req f_out : FracMap} {calleePureShr : Bool}
    (hnoPure : A.noPureShr = Bool.true)
    (hwaits : A.waitsOn = [])
    (hnop : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnolm : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnobm : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hcons : ctx'.consumers A.absId = [])
    (hρ_back : ρ_abs.getBack A.absId = some v_back)
    (hq_dom : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true)
    (hf_dom : ∀ ℓ, (f_out ℓ).isSome = A.containsTopBorrowShrRes ℓ)
    (hmut_in : ∀ hvs, absMutLoanInputs (GF := GF) γt L' (regionAbsLoanMutTys A) hvs ⊢
      absMutLoanInputs (GF := GF) γt id loansIn hvs)
    (hmut_len : loansIn.length = A.numLoansMut)
    (hbor_len : A.numBorrowsMut = borrowsOut.length)
    (hproj_mut_in_len : (A.projs.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (hproj_mut_out_len : (A.projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length)
    (hmut_out : ∀ hvs, hvs.length = A.numBorrowsMut →
      concreteAbsMutOutputs (GF := GF) γt borrowsOut hvs ⊢
        absMutBorrowOutputs γt L' (regionAbsBorrowMutTys A) hvs)
    (hproj_mut_in : ∀ hvs, hvs.length = projMutIn.length →
      absProjMutInputs (GF := GF) γt S_sym A.projs hvs ⊢ concreteProjMut γt r projMutIn hvs)
    (hproj_mut_out : ∀ hvs, hvs.length = projMutOut.length →
      concreteProjMut (GF := GF) γt r projMutOut hvs ⊢ absProjMutOutputs γt S_sym A.projs hvs)
    (hshr_in : ∀ ls_in,
      iprop(⌜ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ ∗
        shrTokBag (GF := GF) γt L' S' q_req ls_in ∗ absProjShrInputs γt S_sym A.projs) ⊢
        iprop(rawShrTokBag γt shrIn ∗ concreteProjShr γt r projShrIn))
    (hshr_out :
      iprop(rawShrTokBag (GF := GF) γt shrOut ∗ concreteProjShr γt r projShrOut) ⊢
        iprop(∃ ls_out, ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
          shrTokBag (GF := GF) γt L' S' f_out ls_out ∗ absProjShrOutputs γt S_sym A.projs))
    (hnn : ∀ w ∈ A.vals, valNoNestedLoanShr w = Bool.true)
    (hnotStatic : A.isStatic = Bool.false) :
    ConcreteAbsInterpProjG (GF := GF) γt E r loansIn projMutIn projShrIn
        borrowsOut projMutOut projShrOut shrIn shrOut v_back calleePureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym ρ_abs ctx' q_req f_out A := by
  have hall_in_eq : (A.allInSlotData ctx'.edgeChildTys).length = A.numInSlots := by
    have h1 : A.pendingProjLoansData = [] := by
      dsimp only [RegionAbs.pendingProjLoansData]
      rw [List.filterMap_eq_nil_iff]
      intro p hp
      cases p with
      | pendingProjLoans _ _ _ =>
        have := hnop _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => rfl
    have h2 : A.childOutSlotData ctx'.edgeChildTys = [] := by
      dsimp only [RegionAbs.childOutSlotData]; rw [hwaits]; rfl
    dsimp only [RegionAbs.allInSlotData, RegionAbs.numInSlots]
    rw [h1, h2, List.append_nil, List.append_nil]
  have hall_out_eq : A.allOutSlotData.length = A.numOutSlots := by
    have h1 : A.pendingProjBorrowsData = [] := by
      dsimp only [RegionAbs.pendingProjBorrowsData]
      rw [List.filterMap_eq_nil_iff]
      intro p hp
      cases p with
      | pendingProjBorrows _ _ _ =>
        have := hnop _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at this
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ => rfl
    dsimp only [RegionAbs.allOutSlotData, RegionAbs.numOutSlots]
    rw [h1, List.append_nil]
  have hchild : ctx'.childTys A.absId = [] := by
    dsimp only [NestedResCtx.childTys]; rw [hcons]; rfl
  have hno_pl : ∀ p ∈ A.projs, p.isPendingProjLoans = Bool.false := fun p hp => by
    have h := hnop p hp; cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at h ⊢
  have hno_pb : ∀ p ∈ A.projs, p.isPendingProjBorrows = Bool.false := fun p hp => by
    have h := hnop p hp; cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjBorrows] at h ⊢
  dsimp only [OwnAbsEntryNested, InterpAbsNested, ConcreteAbsInterpProjG]
  simp only [hnotStatic, Bool.false_eq_true, ↓reduceIte]
  iintro Hconc_both
  isplitl []; · iapply (TriplesAddrAgree.of_noNested hnn)
  iexists v_back, [], [], iprop(emp), iprop(emp), iprop(emp)
  isplitl []; · ipureintro; exact ⟨hρ_back, hq_dom, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  isplitl []; · (dsimp only [rawShrTokBag]; ipureintro; trivial)
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; exact hf_dom
  isplit
  · iintro ⟨%_, %hnp⟩
    rw [hnoPure] at hnp; cases hnp
  icases BI.and_elim_r $$ Hconc_both with Hconc
  iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_l, %hnd_in, %hcov_in⟩
    Hwp Hmut Hpmut _ _ _ _ _ _ _ Hshr _ _ Hpsi
  rw [hall_in_eq] at hlen_l
  have htake_le : A.numLoansMut ≤ allIns.length := by
    rw [hlen_l]
    dsimp only [RegionAbs.numInSlots, RegionAbs.inSlotData, RegionAbs.numLoansMut, RegionAbs.numLoansMutI]
    rw [List.length_append, List.length_map, RegionAbs.loansMutData_length]
    exact Nat.le_add_right _ _
  have hmut_len_eq : (allIns.take A.numLoansMut).length = A.numLoansMut :=
    List.length_take_of_le htake_le
  icases absMutLoanInputsNested_nil_of_non_nil_res γt L'
    (regionAbsLoanMutTys A) hnolm (allIns.take A.numLoansMut) $$ Hmut with ⟨%hn_nil, Hmut⟩
  irevert Hmut
  subst hn_nil
  rw [absMutLoanInputsNested_eq_stage1a hnolm]
  iintro Hmut
  have hproj_take_eq : (allIns.drop A.numLoansMut).take A.projLoansData.length =
      allIns.drop A.numLoansMut := by
    apply List.take_of_length_le
    rw [List.length_drop, hlen_l]
    dsimp only [RegionAbs.numInSlots, RegionAbs.inSlotData, RegionAbs.numLoansMut, RegionAbs.numLoansMutI]
    rw [List.length_append, List.length_map, RegionAbs.loansMutData_length]
    dsimp only [RegionAbs.numLoansMut, RegionAbs.numLoansMutI]
    omega
  irevert Hpmut; rw [hproj_take_eq]; iintro Hpmut
  have hlen_in : allIns.length = loansIn.length + projMutIn.length := by
    rw [hlen_l, RegionAbs.numInSlots_eq, hmut_len, hproj_mut_in_len]
  ihave Hmut_take : absMutLoanInputs (GF := GF) γt id loansIn (allIns.take loansIn.length) $$ [Hmut]
  · rw [hmut_len]; iapply hmut_in; iexact Hmut
  ihave Hpmut_drop : concreteProjMut (GF := GF) γt r projMutIn (allIns.drop loansIn.length) $$ [Hpmut]
  · rw [hmut_len]
    iapply (hproj_mut_in (allIns.drop A.numLoansMut) (by
      rw [List.length_drop, hlen_l, RegionAbs.numInSlots_eq, hproj_mut_in_len]; omega))
    iexact Hpmut
  ihave Hsi := hshr_in ls_in $$ [Hshr Hpsi]
  · isplitl []; · ipureintro; exact ⟨hnd_in, hcov_in⟩
    · iframe Hshr Hpsi
  ihave Hin : iprop(absMutLoanInputs (GF := GF) γt id loansIn (allIns.take loansIn.length) ∗
      concreteProjMut (GF := GF) γt r projMutIn (allIns.drop loansIn.length) ∗
      rawShrTokBag (GF := GF) γt shrIn ∗ concreteProjShr (GF := GF) γt r projShrIn) $$
      [Hmut_take Hpmut_drop Hsi]
  · iframe Hmut_take Hpmut_drop Hsi
  imod Hconc $$ %allIns %Φ_panic %Ψ %hlen_in Hwp Hin with
    ⟨%retHVs, %hlen_ret, HΨ, Hbor_out, Hpmut_out, Hso⟩
  have hlen_out : retHVs.length = A.numOutSlots := by
    rw [hlen_ret, RegionAbs.numOutSlots_eq, hbor_len, hproj_mut_out_len]
  have htake_len : (retHVs.take A.numBorrowsMut).length = A.numBorrowsMut := by
    rw [List.length_take_of_le (by rw [hlen_out, RegionAbs.numOutSlots_eq]; omega)]
  have hdrop_len : (retHVs.drop borrowsOut.length).length = projMutOut.length := by
    rw [List.length_drop, hlen_ret]; omega
  ihave Hbor_out' : absMutBorrowOutputs (GF := GF) γt L' (regionAbsBorrowMutTys A)
      (retHVs.take A.numBorrowsMut) $$ [Hbor_out]
  · iapply (hmut_out (retHVs.take A.numBorrowsMut) htake_len)
    rw [hbor_len]; iexact Hbor_out
  ihave Hpmut_abs : absProjMutOutputs (GF := GF) γt S_sym A.projs (retHVs.drop A.numBorrowsMut) $$ [Hpmut_out]
  · rw [hbor_len]
    iapply (hproj_mut_out (retHVs.drop borrowsOut.length) hdrop_len)
    iexact Hpmut_out
  ihave Hso' := hshr_out $$ Hso
  icases Hso' with ⟨%ls_out, %hcov_out, Hshr_out, Hpso⟩
  imodintro
  iexists retHVs, ls_out
  have hlen_out_all : retHVs.length = A.allOutSlotData.length + (ctx'.childTys A.absId).length := by
    rw [hall_out_eq, hchild, List.length_nil, Nat.add_zero]; exact hlen_out
  have htake_all_out : retHVs.take A.allOutSlotData.length = retHVs :=
    List.take_of_length_le (by rw [hall_out_eq]; exact Nat.le_of_eq hlen_out)
  have hdrop_all_out : retHVs.drop A.allOutSlotData.length = [] :=
    List.drop_of_length_le (by rw [hall_out_eq]; exact Nat.le_of_eq hlen_out)
  have htake_nout : retHVs.take A.numOutSlots = retHVs :=
    List.take_of_length_le (Nat.le_of_eq hlen_out)
  have hdrop_nout : retHVs.drop A.numOutSlots = [] :=
    List.drop_of_length_le (Nat.le_of_eq hlen_out)
  isplitl []; · ipureintro; exact ⟨hlen_out_all, hcov_out⟩
  rw [htake_all_out, hdrop_all_out, htake_nout, hdrop_nout]
  rw [absMutBorrowOutputsNested_eq_stage1a hnobm]
  iframe HΨ Hbor_out' Hpmut_abs Hshr_out Hpso
  isplitl []
  · iapply (absPendingProjOutputs_emp_of_noPending hno_pb); ipureintro; trivial
  isplitl []
  · rw [absNestedLoanResiduals_eq_emp (by rw [regionAbsLoanMutTys_length, hmut_len_eq]) hnolm]
    ipureintro; trivial
  isplitl []
  · rw [hcons]; dsimp only [absChildOutOutputs]; ipureintro; trivial
  isplitl []
  · rw [hcons]; dsimp only [absChildOutShrOutputs]; ipureintro; trivial
  isplitl []
  · dsimp only [extraOutsEval, List.foldr_nil]; ipureintro; trivial
  · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial

theorem concreteAbsInterpProjG_list_to_ownAbsListNested_noPureShr
    {γt : LLBC.ThreadId} {E : CoPset} {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF} {fracsReq' fracsOut' : AbsId → FracMap}
    {loansInFn : RegionVar → List (LLBC.Loan × Ty)}
    {projMutInFn projShrInFn : RegionVar → List (Ty × LLBC.Val)}
    {borrowsOutFn : RegionVar → List (LLBC.Loan × Ty)}
    {projMutOutFn projShrOutFn : RegionVar → List (Ty × LLBC.Val)}
    {shrInFn shrOutFn : RegionVar → List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {absMk : RegionVar → RegionAbs} {calleePureShr : Bool} :
    ∀ {absIds : List AbsId} {regions : List RegionVar} {backHVs : List (BackClosure Eff)},
      absIds.length = regions.length → backHVs.length = regions.length →
      (∀ A ∈ (absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 },
        A.noPureShr = Bool.true) →
      (∀ A ∈ (absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 },
        ctx'.consumers A.absId = []) →
      (∀ A ∈ (absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 }, A.waitsOn = []) →
      (∀ A ∈ (absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 },
        ∀ p ∈ A.projs, p.isPending = Bool.false) →
      (∀ A ∈ (absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 },
        ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false) →
      (∀ A ∈ (absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 },
        ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false) →
      (∀ A ∈ (absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 },
        A.isStatic = Bool.false) →
      (∀ q ∈ absIds.zip (regions.zip backHVs),
        let A : RegionAbs := { absMk q.2.1 with absId := q.1 }
        let r : RegionVar := q.2.1
        ρ_abs.getBack q.1 = some q.2.2 ∧
        (∀ ℓ, (fracsReq' q.1 ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
        (∀ ℓ, (fracsOut' q.1 ℓ).isSome = A.containsTopBorrowShrRes ℓ) ∧
        (∀ hvs, absMutLoanInputs (GF := GF) γt L' (regionAbsLoanMutTys A) hvs ⊢
          absMutLoanInputs (GF := GF) γt id (loansInFn r) hvs) ∧
        (loansInFn r).length = A.numLoansMut ∧
        A.numBorrowsMut = (borrowsOutFn r).length ∧
        (A.projs.filterMap AbsProj.projLoansSlotData?).length = (projMutInFn r).length ∧
        (A.projs.filterMap AbsProj.projBorrowsSlotData?).length = (projMutOutFn r).length ∧
        (∀ hvs, hvs.length = A.numBorrowsMut →
          concreteAbsMutOutputs (GF := GF) γt (borrowsOutFn r) hvs ⊢
            absMutBorrowOutputs γt L' (regionAbsBorrowMutTys A) hvs) ∧
        (∀ hvs, hvs.length = (projMutInFn r).length →
          absProjMutInputs (GF := GF) γt S_sym A.projs hvs ⊢ concreteProjMut γt r (projMutInFn r) hvs) ∧
        (∀ hvs, hvs.length = (projMutOutFn r).length →
          concreteProjMut (GF := GF) γt r (projMutOutFn r) hvs ⊢ absProjMutOutputs γt S_sym A.projs hvs) ∧
        (∀ ls_in,
          iprop(⌜ls_in.Nodup ∧ (∀ ℓ, (fracsReq' q.1 ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ ∗
            shrTokBag (GF := GF) γt L' S' (fracsReq' q.1) ls_in ∗ absProjShrInputs γt S_sym A.projs) ⊢
            iprop(rawShrTokBag γt (shrInFn r) ∗ concreteProjShr γt r (projShrInFn r))) ∧
        (iprop(rawShrTokBag (GF := GF) γt (shrOutFn r) ∗ concreteProjShr γt r (projShrOutFn r)) ⊢
          iprop(∃ ls_out, ⌜ls_out.Nodup ∧ (∀ ℓ, (fracsOut' q.1 ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L' S' (fracsOut' q.1) ls_out ∗ absProjShrOutputs γt S_sym A.projs)) ∧
        (∀ w ∈ A.vals, valNoNestedLoanShr w = Bool.true)) →
      ([∗list] p ∈ regions.zip backHVs,
        ConcreteAbsInterpProjG (GF := GF) γt E p.1 (loansInFn p.1) (projMutInFn p.1) (projShrInFn p.1)
          (borrowsOutFn p.1) (projMutOutFn p.1) (projShrOutFn p.1)
          (shrInFn p.1) (shrOutFn p.1) p.2 calleePureShr) ⊢
        OwnAbsListNested γt E L' S' S_sym ρ_abs ctx' fracsReq' fracsOut'
          ((absIds.zip regions).map fun p => { absMk p.2 with absId := p.1 })
  | [], [], [], _, _, _, _, _, _, _, _, _, _ => by simp [OwnAbsListNested]
  | a :: ids, r :: rs, b :: bs, hlen_a, hlen_b, hnp, hcons, hwaits, hnop, hnolm, hnobm, hnotSt, hq => by
    have h1 := hq (a, r, b) (.head _)
    dsimp only at h1
    rcases h1 with ⟨hρ, hqd, hfd, hmi, hml, hbl, hpil, hpol, hmkp, hpmi, hpmo, hsi, hso, hnn⟩
    have ih := concreteAbsInterpProjG_list_to_ownAbsListNested_noPureShr
      (E := E) (ctx' := ctx') (loansInFn := loansInFn) (projMutInFn := projMutInFn)
      (projShrInFn := projShrInFn) (borrowsOutFn := borrowsOutFn)
      (projMutOutFn := projMutOutFn) (projShrOutFn := projShrOutFn)
      (shrInFn := shrInFn) (shrOutFn := shrOutFn)
      (absMk := absMk) (calleePureShr := calleePureShr)
      (Nat.succ.inj hlen_a) (Nat.succ.inj hlen_b)
      (fun A hA => hnp A (List.mem_cons_of_mem _ hA))
      (fun A hA => hcons A (List.mem_cons_of_mem _ hA))
      (fun A hA => hwaits A (List.mem_cons_of_mem _ hA))
      (fun A hA => hnop A (List.mem_cons_of_mem _ hA))
      (fun A hA => hnolm A (List.mem_cons_of_mem _ hA))
      (fun A hA => hnobm A (List.mem_cons_of_mem _ hA))
      (fun A hA => hnotSt A (List.mem_cons_of_mem _ hA))
      (fun q hqm => hq q (.tail _ hqm))
    iintro H
    irevert H; dsimp only [List.zip_cons_cons]; iintro H
    icases (BI.BigSepL.bigSepL_cons).mp $$ H with ⟨H1, Hrest⟩
    dsimp only [List.zip_cons_cons, OwnAbsListNested]
    rw [List.map_cons]
    iapply (BI.BigSepL.bigSepL_cons (Φ := fun _ A =>
      OwnAbsEntryNested γt E L' S' S_sym ρ_abs ctx' (fracsReq' A.absId) (fracsOut' A.absId) A)).mpr
    isplitl [H1]
    · iapply (concreteAbsInterpProjG_to_ownAbsEntryNested_noPureShr
        (hnp _ (.head _)) (hwaits _ (.head _)) (hnop _ (.head _)) (hnolm _ (.head _))
        (hnobm _ (.head _)) (hcons _ (.head _)) hρ hqd hfd hmi hml hbl hpil hpol hmkp hpmi hpmo
        hsi hso hnn (hnotSt _ (.head _))) $$ H1
    · dsimp only [OwnAbsListNested] at ih; iapply ih $$ Hrest

theorem flat_call_in_nested_to_ownAbsList
    {γt : LLBC.ThreadId} {E : CoPset}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF} {fracsReq' fracsOut' : AbsId → FracMap}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {As : List RegionAbs} {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {absIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {shrRets symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs' : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {effBackHVs : List (BackClosure Eff)} {noPureShr : Bool}
    (hpure : ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → !fd.emitBack = Bool.true)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hlen_p : fd.params.length = arg_llbcs.length)
    (_hndR : fd.regions.Nodup)
    (_hnd_abs : absIds.Nodup) (hlen_abs : absIds.length = fd.regions.length)
    (hlen_eff : effBackHVs.length = fd.regions.length)
    (hAs_eq : As = (absIds.zip fd.regions).map fun (id, ρ) =>
      RegionAbs.mk id [ρ] ((A_in ρ).1 ++ (A_out ρ).1) ((A_in ρ).2 ++ (A_out ρ).2) [] [] noPureShr)
    (hnn : (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true)
    (hnn_ret : fd.retTy.hasNestedMut = Bool.false)
    (hwt_args : WellTypedArgs Ω_n fd.regions argVals (fd.params.map Prod.snd))
    (hpin_f : ∀ r ∈ fd.regions, ProjInputs Ω_n r argVals
      (fd.params.map Prod.snd) (A_in r).1 (A_in r).2)
    (hpin_nested : ∀ r ∈ fd.regions, ProjInputsNested Ω_n r argVals
      (fd.params.map Prod.snd) (A_in r).1 [] (A_in r).2 [])
    (hpout_f : ProjOutput Ω_n fd.retTy v_out A_out)
    (_hpout_nested : ProjOutputNested Ω_n fd.retTy v_out A_out (fun _ => []))
    (htm_ret : TyMatchesLLBC fd.retTy v_ret_llbc hv_ret)
    (_hno_loan_share : ∀ v ∈ argVals, ∀ ℓ,
      v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ → v.containsLoan ℓ = Bool.false)
    (hb : RetOutBundleNested fd.retTy v_out A_out (fun _ => []) v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (_hm_info : ∀ m ∈ muts, m.ρ ∈ fd.retTy.allRegions ∧ Ω_n.FreshLoan m.ℓ_out)
    (_he_info : ∀ e ∈ shrs, e.ρ ∈ fd.retTy.allRegions ∧ Ω_n.FreshLoan e.ℓ_out)
    (hL_muts : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (hL_shrs : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hS_old : ∀ ℓ, Ω_n.containsLoan ℓ → S' ℓ = S ℓ)
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hS_sym_in_eq : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId)
    (hback_new : ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs), ρ_abs.getBack q.1 = some q.2.2)
    (hctx_cons_nil : ∀ aid ∈ absIds, ctx'.consumers aid = [])
    (hfracs_req_eq : ∀ aid r, (aid, r) ∈ absIds.zip fd.regions →
      fracsReq' aid = shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hfracs_out_eq : ∀ aid r, (aid, r) ∈ absIds.zip fd.regions →
      fracsOut' aid = shrFoldNested (inShrs'.filter fun x => x.1 == r))
    (hperm_all : (allShrs.filter (·.1 != staticRegion)).Perm
      (inShrs'.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_shr_info : ∀ x ∈ inShrs', x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (h_in_bsr : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ) = Bool.true ↔
        ∃ x ∈ inShrs', x.1 = r ∧ x.2.1 = ℓ)
    (h_pb_len : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
        ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))).length)
    (h_bor_fa : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      List.Forall₂
        (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
        (ps_dir.flatMap activeBorrowMutTys))
    (h_ext_pm_out : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ hvs : List DataVal,
        hvs.length = ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))).length →
        concreteProjMut (GF := GF) γt r
          ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
           (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs_in hvs)
    (h_ext_ps_out : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r (fd.params.zip arg_llbcs |>.flatMap
          (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)) ⊢
        absProjShrOutputs (GF := GF) γt S_sym projs_in)
    (hret_pm_in : ∀ r (S_s : SymCtx), (∀ b ∈ symBs, S_s b.σ = some b.real) →
      ∀ hvs : List DataVal,
        hvs.length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++
          llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc).length →
        absProjMutInputs (GF := GF) γt S_s (A_out r).2 hvs ⊢
          concreteProjMut γt r (llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++
            llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc) hvs)
    (hret_ps_in : ∀ r (S_s : SymCtx), (∀ b ∈ symBs, S_s b.σ = some b.real) →
      absProjShrInputs (GF := GF) γt S_s (A_out r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) ∗
          concreteProjShr γt r (adtShrSlotsAt r fd.retTy v_ret_llbc ++
            llbcNestedAdtShrSlotsAt r fd.retTy v_ret_llbc))
    (hL_not_in_r : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).1.flatMap activeBorrowMutTys, L' p.1 = L p.1)
    (hL_in_s : ∀ x ∈ inShrs', L' x.2.1 = L x.2.1) :
    ([∗list] p ∈ fd.regions.zip effBackHVs,
      flatCallRegionPred (GF := GF) γt E fd arg_llbcs v_ret_llbc shrRets allShrs p) ⊢
      OwnAbsListNested (GF := GF) γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' As := by
  have h_nn_sym_nil := flat_nn_sym_nil fd argVals arg_llbcs hnn
  have h_nn_adt_nil := flat_nn_adt_nil fd arg_llbcs hnn
  have h1 : ([∗list] p ∈ fd.regions.zip effBackHVs,
        flatCallRegionPred (GF := GF) γt E fd arg_llbcs v_ret_llbc shrRets allShrs p) ⊢
      ([∗list] p ∈ fd.regions.zip effBackHVs,
        ConcreteAbsInterpProjG (GF := GF) γt E p.1 (llbcLoansAt p.1 fd.retTy v_ret_llbc)
          (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc) (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
          (llbcBorrowsOutListAt p.1 fd.params arg_llbcs)
          (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
          (fd.params.zip arg_llbcs |>.flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 !fd.emitBack) := by
    have h1_raw := flat_call_if_hasProjSig_to_projG (GF := GF) (γt := γt) (E := E)
      (v_ret_llbc := v_ret_llbc) (shrRets := shrRets) (allShrs := allShrs) hlen_p fd.regions effBackHVs
    have hcongr_in : ([∗list] p ∈ fd.regions.zip effBackHVs,
        flatCallRegionPred (GF := GF) γt E fd arg_llbcs v_ret_llbc shrRets allShrs p) =
        ([∗list] p ∈ fd.regions.zip effBackHVs,
          if fd.hasProjSig then
            ConcreteAbsInterpProjG (GF := GF) γt E p.1
              (llbcLoansAt p.1 fd.retTy v_ret_llbc)
              (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc)
              (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
              ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
              ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)
          else
            ConcreteAbsInterpG (GF := GF) γt E
              (llbcLoansAt p.1 fd.retTy v_ret_llbc)
              ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
              (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)) := by
      simp only [flatCallRegionPred, llbcBorrowsOutListAt_eq_flatMap_llbcLoansAt]
    have hcongr_out : ([∗list] p ∈ fd.regions.zip effBackHVs,
        ConcreteAbsInterpProjG (GF := GF) γt E p.1 (llbcLoansAt p.1 fd.retTy v_ret_llbc)
          (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc) (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
          ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
          (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
          (fd.params.zip arg_llbcs |>.flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 !fd.emitBack) =
        ([∗list] p ∈ fd.regions.zip effBackHVs,
          ConcreteAbsInterpProjG (GF := GF) γt E p.1 (llbcLoansAt p.1 fd.retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc) (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
            (llbcBorrowsOutListAt p.1 fd.params arg_llbcs)
            (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            (fd.params.zip arg_llbcs |>.flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 !fd.emitBack) := by
      simp only [llbcBorrowsOutListAt_eq_flatMap_llbcLoansAt]
    rw [hcongr_in, ← hcongr_out]
    exact h1_raw
  obtain ⟨absMk, habsMk⟩ : ∃ absMk : RegionVar → RegionAbs, ∀ r,
      absMk r = RegionAbs.mk 0 [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2) [] [] noPureShr :=
    ⟨_, fun _ => rfl⟩
  have hvn := flat_call_vals_no_nested_mut (absIds := absIds) (absMk := absMk)
    hnn hnn_ret hpin_f hpin_nested hpout_f hb habsMk
  have hcons : ∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
      ctx'.consumers A.absId = [] := fun A hA => by
    obtain ⟨⟨aid, r⟩, hp, rfl⟩ := List.mem_map.mp hA
    exact hctx_cons_nil aid (List.of_mem_zip hp).1
  have hwaits : ∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
      A.waitsOn = [] := fun A hA => by
    obtain ⟨⟨aid, r⟩, _, rfl⟩ := List.mem_map.mp hA
    simp [habsMk r]
  have hq_all : ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs),
      let A : RegionAbs := { absMk q.2.1 with absId := q.1 }
      let r : RegionVar := q.2.1
      ρ_abs.getBack q.1 = some q.2.2 ∧
      (∀ ℓ, (fracsReq' q.1 ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
      (∀ ℓ, (fracsOut' q.1 ℓ).isSome = A.containsTopBorrowShrRes ℓ) ∧
      (∀ hvs, absMutLoanInputs (GF := GF) γt L' (regionAbsLoanMutTys A) hvs ⊢
        absMutLoanInputs (GF := GF) γt id (llbcLoansAt r fd.retTy v_ret_llbc) hvs) ∧
      (llbcLoansAt r fd.retTy v_ret_llbc).length = A.numLoansMut ∧
      A.numBorrowsMut = (llbcBorrowsOutListAt r fd.params arg_llbcs).length ∧
      (A.projs.filterMap AbsProj.projLoansSlotData?).length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc).length ∧
      (A.projs.filterMap AbsProj.projBorrowsSlotData?).length =
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length ∧
      (∀ hvs, hvs.length = A.numBorrowsMut →
        concreteAbsMutOutputs (GF := GF) γt
          (llbcBorrowsOutListAt r fd.params arg_llbcs) hvs ⊢
          absMutBorrowOutputs γt L' (regionAbsBorrowMutTys A) hvs) ∧
      (∀ hvs, hvs.length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc).length →
        absProjMutInputs (GF := GF) γt S_sym' A.projs hvs ⊢
          concreteProjMut γt r (llbcMutProjSlotsAt r fd.retTy v_ret_llbc) hvs) ∧
      (∀ hvs, hvs.length = ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
        concreteProjMut (GF := GF) γt r
          ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs ⊢
          absProjMutOutputs γt S_sym' A.projs hvs) ∧
      (∀ ls_in,
        iprop(⌜ls_in.Nodup ∧ (∀ ℓ, (fracsReq' q.1 ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ ∗
          shrTokBag (GF := GF) γt L' S' (fracsReq' q.1) ls_in ∗ absProjShrInputs γt S_sym' A.projs) ⊢
          iprop(rawShrTokBag γt (shrTokAt r shrRets) ∗
            concreteProjShr γt r (adtShrSlotsAt r fd.retTy v_ret_llbc))) ∧
      (iprop(rawShrTokBag (GF := GF) γt (shrTokAt r allShrs) ∗
          concreteProjShr γt r ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)) ⊢
        iprop(∃ ls_out, ⌜ls_out.Nodup ∧ (∀ ℓ, (fracsOut' q.1 ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
          shrTokBag γt L' S' (fracsOut' q.1) ls_out ∗ absProjShrOutputs γt S_sym' A.projs)) ∧
      (∀ w ∈ A.vals, valNoNestedLoanShr w = Bool.true) := by
    rintro ⟨aid, r, bhv⟩ hq
    obtain ⟨hr, _, hreq_eq, hout_eq, h_no_pl_in, _, h_no_pb_out, _, _, _, hpb_len⟩ :=
      flat_call_region_pure (noPureShr := noPureShr) hlen_abs hlen_eff hwt_args hpin_f hpin_nested hpout_f htm_ret hb
        hL_muts hS_sym_in_eq hback_new hfracs_req_eq hfracs_out_eq h_pb_len h_bor_fa hL_not_in_r
        h_nn_sym_nil hq
    obtain ⟨hback_q, hshr_req_f, hshr_out_f, hloans_ent, hloans_len, hbmut_len, hpl_len, hpb_len2,
        hbor_ent, hval_no_ns⟩ :=
      flat_call_region_step_head (hlc := hlc) (GF := GF) (γt := γt) (noPureShr := noPureShr)
        hlen_abs hlen_eff hwt_args hpin_f hpin_nested hpout_f htm_ret hb
        hL_muts hS_sym_in_eq hback_new hfracs_req_eq hfracs_out_eq h_in_bsr h_pb_len h_bor_fa
        hL_not_in_r h_nn_sym_nil hq
    have hr_ns : r ≠ staticRegion := ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr
    obtain ⟨hpmi, hpmo⟩ := flat_call_hq_mut (hlc := hlc) (GF := GF) (γt := γt) (aid := aid) (r := r)
      noPureShr hr hnn_ret (hpin_nested r hr) hS_sym_sb (hS_sym_in_eq r hr) h_no_pl_in h_no_pb_out
      hpb_len (h_nn_sym_nil r) h_ext_pm_out hret_pm_in
    obtain ⟨hpsi, hpso⟩ := flat_call_hq_shr (hlc := hlc) (GF := GF) (γt := γt) (aid := aid) (r := r)
      (req_r := fracsReq' aid) (out_r := fracsOut' aid) noPureShr hr hr_ns hnn_ret (hpin_nested r hr)
      hL_shrs hS_old hS_shrs hS_sym_sb (hS_sym_in_eq r hr) hreq_eq hout_eq h_no_pb_out
      hb.shrRets_perm hperm_all hin_shr_info hL_in_s (h_nn_adt_nil r) h_ext_ps_out hret_ps_in
    rw [habsMk r]; dsimp only
    exact ⟨hback_q, hshr_req_f, hshr_out_f, hloans_ent, hloans_len, hbmut_len, hpl_len, hpb_len2,
      hbor_ent, hpmi, hpmo, hpsi, hpso, hval_no_ns⟩
  have hnotStatic : ∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
      A.isStatic = Bool.false := fun A hA => by
    obtain ⟨⟨aid, r⟩, hz, rfl⟩ := List.mem_map.mp hA
    have hr := (List.of_mem_zip hz).2
    have hreg : ({ absMk r with absId := aid } : RegionAbs).regions = [r] := by
      rw [habsMk r]
    exact isStatic_false_of_regions_singleton_ne_call hreg
      (ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr)
  have h2 :
      ([∗list] p ∈ fd.regions.zip effBackHVs,
        ConcreteAbsInterpProjG (GF := GF) γt E p.1 (llbcLoansAt p.1 fd.retTy v_ret_llbc)
          (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc) (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
          (llbcBorrowsOutListAt p.1 fd.params arg_llbcs)
          (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
          (fd.params.zip arg_llbcs |>.flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 !fd.emitBack) ⊢
      OwnAbsListNested (GF := GF) γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut'
        ((absIds.zip fd.regions).map fun p => { absMk p.2 with absId := p.1 }) := by
    by_cases hnp : noPureShr = Bool.false
    · have h2_raw := flat_call_projG_to_ownAbsList (hlc := hlc) (GF := GF) (Eff := Eff)
        (γt := γt) (E := E) (L' := L') (S' := S') (S_sym := S_sym')
        (ρ_abs := ρ_abs) (ctx' := ctx') (fracsReq' := fracsReq') (fracsOut' := fracsOut')
        (loansInFn := fun r => llbcLoansAt r fd.retTy v_ret_llbc)
        (projMutInFn := fun r => llbcMutProjSlotsAt r fd.retTy v_ret_llbc)
        (projShrInFn := fun r => adtShrSlotsAt r fd.retTy v_ret_llbc)
        (borrowsOutFn := fun r => llbcBorrowsOutListAt r fd.params arg_llbcs)
        (projMutOutFn := fun r => (fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
        (projShrOutFn := fun r => (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
        (shrInFn := fun r => shrTokAt r shrRets)
        (shrOutFn := fun r => shrTokAt r allShrs)
        (absMk := absMk) (calleePureShr := !fd.emitBack) (fun h => hpure h hnp) hlen_abs hlen_eff
        hcons hq_all hwaits hvn.1 hvn.2.1 hvn.2.2 hnotStatic
      dsimp only at h2_raw
      exact h2_raw
    · have hnp_t : noPureShr = Bool.true := by
        cases noPureShr with
        | false => exact absurd rfl hnp
        | true => rfl
      have hA_np : ∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
          A.noPureShr = Bool.true := fun A hA => by
        obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA
        rw [habsMk r, hnp_t]
      have h2_raw := concreteAbsInterpProjG_list_to_ownAbsListNested_noPureShr (GF := GF)
        (γt := γt) (E := E) (L' := L') (S' := S') (S_sym := S_sym')
        (ρ_abs := ρ_abs) (ctx' := ctx') (fracsReq' := fracsReq') (fracsOut' := fracsOut')
        (loansInFn := fun r => llbcLoansAt r fd.retTy v_ret_llbc)
        (projMutInFn := fun r => llbcMutProjSlotsAt r fd.retTy v_ret_llbc)
        (projShrInFn := fun r => adtShrSlotsAt r fd.retTy v_ret_llbc)
        (borrowsOutFn := fun r => llbcBorrowsOutListAt r fd.params arg_llbcs)
        (projMutOutFn := fun r => (fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
        (projShrOutFn := fun r => (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
        (shrInFn := fun r => shrTokAt r shrRets)
        (shrOutFn := fun r => shrTokAt r allShrs)
        (absMk := absMk) (calleePureShr := !fd.emitBack) hlen_abs hlen_eff
        hA_np hcons hwaits hvn.1 hvn.2.1 hvn.2.2 hnotStatic hq_all
      dsimp only at h2_raw
      exact h2_raw
  dsimp only at h2
  have hAs_mk : ((absIds.zip fd.regions).map fun p => { absMk p.2 with absId := p.1 }) = As := by
    rw [hAs_eq]; apply List.map_congr_left; rintro ⟨aid, r⟩ _; rw [habsMk r]
  rw [hAs_mk] at h2
  exact BI.entails_trans h1 h2


private theorem flat_projInput_no_symWithTy {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs →
      ∀ w ∈ vals, ∀ σ τ', valContainsSymWithTy w σ τ' = Bool.false
  | _, _, _, _, .ignore _, _, hw, _, _ => by cases hw
  | _, _, _, _, .pair h₀ h₁, _, hw, σ, τ' => by
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact flat_projInput_no_symWithTy h₀ _ hw₀ σ τ'
    · exact flat_projInput_no_symWithTy h₁ _ hw₁ σ τ'
  | _, _, _, _, .sumLeft h _ _, _, hw, σ, τ' => flat_projInput_no_symWithTy h _ hw σ τ'
  | _, _, _, _, .sumRight h _ _, _, hw, σ, τ' => flat_projInput_no_symWithTy h _ hw σ τ'
  | _, _, _, _, .shared _, w, hw, σ, τ' => by
    simp only [List.mem_singleton] at hw; subst hw; rfl
  | _, _, _, _, .sharedOpaque _ _ _ _ _, w, hw, σ, τ' => by
    split at hw
    · simp only [List.mem_singleton] at hw; subst hw; rfl
    · cases hw
  | _, _, _, _, .sharedNested _ _ _ _ hinner, w, hw, σ, τ' => by
    rcases List.mem_append.mp hw with hw_l | hw_in
    · split at hw_l
      · simp only [List.mem_singleton] at hw_l; subst hw_l; rfl
      · cases hw_l
    · exact flat_projInput_no_symWithTy hinner _ hw_in σ τ'
  | _, _, _, _, .mut _, w, hw, σ, τ' => by
    simp only [List.mem_singleton] at hw; subst hw; rfl
  | _, _, _, _, .symProj _ _ _ _ _, _, hw, _, _ => by cases hw

private theorem flat_projInputs_no_symWithTy {Ω : State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj},
      ProjInputs Ω r vs τs vals projs →
      ∀ w ∈ vals, ∀ σ τ', valContainsSymWithTy w σ τ' = Bool.false
  | _, _, _, _, .nil, _, hw, _, _ => by cases hw
  | _, _, _, _, .cons hh ht, _, hw, σ, τ' => by
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact flat_projInput_no_symWithTy hh _ hw₀ σ τ'
    · exact flat_projInputs_no_symWithTy ht _ hw₁ σ τ'

private theorem flat_expandShrLoansAux_freshSym {Ω : State} {As : List RegionAbs}
    (hfsl_inv : ∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∀ σ, w.containsSym σ = Bool.true → Ω.FreshSym σ) :
    ∀ (fuel : Nat) (v : Val) (σ : SymId),
      (∀ σ', v.containsSym σ' = Bool.true → Ω.FreshSym σ') →
      (v.expandShrLoansAux As fuel).containsSym σ = Bool.true → Ω.FreshSym σ
  | 0, v, σ, hv, hc => by rw [Val.expandShrLoansAux_zero] at hc; exact hv σ hc
  | fuel + 1, v, σ, hv, hc => by
    induction v with
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowRes _ _ | ignored _ =>
      simp [Val.expandShrLoansAux, Val.expandShrLoansStep, Val.containsSym] at hc
    | sym σ' _ =>
      rw [Val.expandShrLoansAux_sym] at hc
      simp only [Val.containsSym, beq_iff_eq] at hc; exact hv σ (hc ▸ by simp [Val.containsSym])
    | symB σ' _ =>
      rw [Val.expandShrLoansAux_symB] at hc
      simp only [Val.containsSym, beq_iff_eq] at hc; exact hv σ (hc ▸ by simp [Val.containsSym])
    | left v₀ _ ih =>
      rw [Val.expandShrLoansAux_left] at hc
      exact ih (fun σ' h => hv σ' (by simpa [Val.containsSym] using h)) hc
    | right v₀ _ ih =>
      rw [Val.expandShrLoansAux_right] at hc
      exact ih (fun σ' h => hv σ' (by simpa [Val.containsSym] using h)) hc
    | pair v₀ v₁ ih₀ ih₁ =>
      rw [Val.expandShrLoansAux_pair] at hc
      simp only [Val.containsSym, Bool.or_eq_true] at hc
      exact hc.elim
        (ih₀ (fun σ' h => hv σ' (by simp [Val.containsSym, h])))
        (ih₁ (fun σ' h => hv σ' (by simp [Val.containsSym, h])))
    | borrowMut _ v₀ ih =>
      rw [Val.expandShrLoansAux_borrowMut] at hc
      exact ih (fun σ' h => hv σ' (by simpa [Val.containsSym] using h)) hc
    | loanShr _ v₀ ih =>
      rw [Val.expandShrLoansAux_loanShr] at hc
      exact ih (fun σ' h => hv σ' (by simpa [Val.containsSym] using h)) hc
    | borrowShr ℓ₀ _ =>
      cases hfs : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) with
      | none =>
        rw [Val.expandShrLoansAux_borrowShr_of_none hfs] at hc; simp [Val.containsSym] at hc
      | some w =>
        rw [Val.expandShrLoansAux_borrowShr_of_some hfs] at hc
        exact flat_expandShrLoansAux_freshSym hfsl_inv fuel w σ (hfsl_inv ℓ₀ w hfs) hc

private theorem flat_projOutput_containsSym_fresh {Ω : State} {τ : Ty} {v_out : Val}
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
  | @shared ρ τ_s σ _ _ hf _ _ _ =>
    refine ⟨fun _ hc => by simp [Val.containsSym] at hc, fun r w σ' hw hcw => ?_⟩
    by_cases hcond : (r == ρ) = Bool.true
    · simp only [hcond, ↓reduceIte, List.mem_singleton] at hw; subst hw
      cases hbor : τ_s.hasBorrows
      · simp only [hbor, Val.mkSym, ↓reduceIte, Bool.false_eq_true, Val.containsSym, beq_iff_eq] at hcw
        subst hcw; exact hf
      · simp only [hbor, Val.mkSym, ↓reduceIte, Val.containsSym, beq_iff_eq] at hcw
        subst hcw; exact hf
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hw; cases hw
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
    · by_cases hcond : (r == ρ) = Bool.true
      · simp only [hcond, ↓reduceIte, List.mem_singleton] at hw; subst hw
        simp [Val.containsSym] at hcw
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hw; cases hw
  | @symProj τ_sp σ _ _ hf =>
    refine ⟨fun σ' hc => ?_, fun r _ _ hw => ?_⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hf
    · by_cases hcond : Ty.containsRegion r τ_sp = Bool.true <;> simp [hcond] at hw

private theorem flat_containsLoan_of_mem_flattenProjInput {ℓ : Loan} :
    ∀ {u w : Val}, w ∈ u.flattenProjInput → w.containsLoan ℓ = Bool.true →
      u.containsLoan ℓ = Bool.true
  | .ignored _, _, hw, _ => by cases hw
  | .pair v₀ v₁, w, hw, hwc => by
    simp only [Val.flattenProjInput, List.mem_append] at hw
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact hw.elim (fun h0 => .inl (flat_containsLoan_of_mem_flattenProjInput h0 hwc))
      (fun h1 => .inr (flat_containsLoan_of_mem_flattenProjInput h1 hwc))
  | .lit _, _, hw, hwc | .rawPtr _ _ _, _, hw, hwc | .sym _ _, _, hw, hwc
  | .symB _ _, _, hw, hwc | .bot _, _, hw, hwc | .loanMut _ _, _, hw, hwc
  | .borrowMut _ _, _, hw, hwc | .loanShr _ _, _, hw, hwc | .borrowShr _ _, _, hw, hwc
  | .borrowRes _ _, _, hw, hwc | .left _ _, _, hw, hwc | .right _ _, _, hw, hwc => by
    simp only [Val.flattenProjInput, List.mem_singleton] at hw; subst hw; exact hwc

private theorem flat_wellTypedArgs_containsLoan_in_projInput {Ω : State} {regions : List RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {A_in : RegionVar → List Val × List AbsProj},
      WellTypedArgs Ω regions vs τs →
      (∀ r ∈ regions, ProjInputs Ω r vs τs (A_in r).1 (A_in r).2) →
      ∀ v ∈ vs, ∀ ℓ, v.containsLoan ℓ = Bool.true →
        Ω.containsLoan ℓ ∨ ∃ r ∈ regions, ∃ w ∈ (A_in r).1, w.containsLoan ℓ = Bool.true := by
  intro vs τs A_in hwt
  induction hwt generalizing A_in with
  | nil => intro _ _ hv; cases hv
  | @cons v_hd vs_tl τ_hd τs_tl hh ht ih =>
    intro hpin v hv ℓ hvc
    have hsplit : ∀ r, ∃ p : List Val × List Val × List AbsProj × List AbsProj,
        r ∈ regions →
          ProjInput Ω r v_hd τ_hd p.1 p.2.2.1 ∧
          ProjInputs Ω r vs_tl τs_tl p.2.1 p.2.2.2 ∧
          (A_in r).1 = p.1 ++ p.2.1 := by
      intro r
      by_cases hr : r ∈ regions
      · obtain ⟨vals_r, projs_r, hveq, hpeq⟩ :
            ∃ vals_r projs_r, (A_in r).1 = vals_r ∧ (A_in r).2 = projs_r := ⟨_, _, rfl, rfl⟩
        have hpr := hpin r hr
        rw [hveq, hpeq] at hpr
        cases hpr with
        | cons hh_p ht_p =>
          exact ⟨(_, _, _, _), fun _ => ⟨hh_p, ht_p, hveq⟩⟩
      · exact ⟨([], [], [], []), fun h => absurd h hr⟩
    let sp := fun r => Classical.choose (hsplit r)
    have hsp : ∀ r, r ∈ regions →
        ProjInput Ω r v_hd τ_hd (sp r).1 (sp r).2.2.1 ∧
        ProjInputs Ω r vs_tl τs_tl (sp r).2.1 (sp r).2.2.2 ∧
        (A_in r).1 = (sp r).1 ++ (sp r).2.1 :=
      fun r => Classical.choose_spec (hsplit r)
    rcases List.mem_cons.mp hv with rfl | hv_tl
    · rcases wellTypedArgNested_projInput_containsLoan_nl (.base (allowAny := Bool.false) hh) hvc with
        hΩ | ⟨r, hr, _, hpi⟩
      · exact .inl hΩ
      · obtain ⟨hh_p, _, heq_a⟩ := hsp r hr
        obtain ⟨w, hw, hwc⟩ := hpi _ [] _ [] (.base (allowAny := Bool.false) hh_p)
        obtain ⟨u, hu, hwf⟩ := List.mem_flatMap.mp hw
        rw [List.append_nil] at hu
        exact .inr ⟨r, hr, u, heq_a ▸ List.mem_append_left _ hu,
          flat_containsLoan_of_mem_flattenProjInput hwf hwc⟩
    · rcases ih (A_in := fun r => ((sp r).2.1, (sp r).2.2.2)) (fun r hr => (hsp r hr).2.1) v hv_tl ℓ hvc with
        hΩ | ⟨r, hr, w, hw, hwc⟩
      · exact .inl hΩ
      · exact .inr ⟨r, hr, w, (hsp r hr).2.2 ▸ List.mem_append_right _ hw, hwc⟩

theorem call_flat_in_nested_post_assign
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {env : PL.Iris.VarEnv}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {ctx : NestedResCtx GF}
    {fracsEnv' loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool' : FracMap} {ls_pool : List Loan}
    {inSymBs : List SymId}
    {Ω₀ Ω_n Ω_abs Ω' : State} {ρ_n ρ_backs : SemEnv Eff}
    {fd : FunDecl} {args : List Operand} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {As : List RegionAbs} {v_out v_p : Val} {dest : Place} {h : Hole} {u : Unnamed}
    {v_ret_llbc : LLBC.Val} {vs_ret : PL.PLVal} {hv_ret dv_p : DataVal}
    {backHVs : List (BackClosure Eff)}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {R : Type} {k : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF}
    (CtxWF : NestedResCtx GF → Prop)
    (hCtx_pres : ∀ (ctx : NestedResCtx GF) consumers' edgeChildTys',
      CtxWF ctx → CtxWF { ctx with consumers := consumers', edgeChildTys := edgeChildTys' })
    (hCtxWF : CtxWF ctx)
    (henv : EnvMatchesBMap bMap env)
    (hstep_n : EnvStepRel Ω₀ Ω_n)
    (hL_ext_dom0 : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ)
    (hpin₀ : ExtSymCtxPin S_sym_ext S_sym Ω₀)
    (hΩ₀ : PartialStateWF Ω₀) (hu₀ : Ω₀.UniqueLoanShr) (hclean₀ : Ω₀.LoanShrClean)
    (hebor₀ : Ω₀.EnvBorrowsHaveLoan) (hsbor₀ : Ω₀.SharedLoansBorrowsHaveLoan)
    (hproj₀ : StateProjWF Ω₀) (hwaits₀ : Ω₀.WaitsOnWF) (hpend₀ : Ω₀.PendingProjWF)
    (hslot₀ : Ω₀.PendingProjSlotWF)
    (habs_nr₀ : ∀ A ∈ Ω₀.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hstatic₀ : Ω₀.StaticRegionsWF)
    (hΩ_n_abs_eq : Ω_n.abs = Ω₀.abs)
    (hndR : fd.regions.Nodup)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hflat : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hnn : (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true)
    (hnn_ret : fd.retTy.hasNestedMut = Bool.false)
    (hpure : ∀ A ∈ As, A.isStatic = Bool.false → ITree.Iris.pureShrM GF Eff = Bool.true →
      A.noPureShr = Bool.false → !fd.emitBack = Bool.true)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : Ω_abs.update h v_out = some Ω') (hfresh : Ω' (.unnamed u) = none)
    (hsize_p : v_p.sizeof = dest.ty.sizeof) (hsize_v : v_out.sizeof = dest.ty.sizeof)
    (hret_llbc_wf : v_ret_llbc.isLLBC = Bool.true ∧ v_ret_llbc.hasOuterLoan = Bool.false ∧
      v_ret_llbc.sizeof = fd.retTy.sizeof ∧ vs_ret.length = fd.retTy.sizeof)
    (htm_ret : TyMatchesLLBC fd.retTy v_ret_llbc hv_ret)
    (hshr_ret : ShrTokMatch shrRets (llbcShrLeaves fd.retTy v_ret_llbc hv_ret))
    (hback_len : backHVs.length = if fd.hasNonStaticMutSignature = Bool.true then fd.regions.length else 0)
    (hρ_backs_prog : ∀ x, ρ_backs.getVar (.prog x) = ρ_n.getVar (.prog x))
    (hρ_backs_sym : ∀ σ, ρ_backs.getVar (.sym σ) = ρ_n.getVar (.sym σ))
    (hρ_backs_anon : ∀ u', ρ_backs.getVar (.anon u') = ρ_n.getVar (.anon u'))
    (hρ_backs_back_old : ∀ A ∈ Ω_n.abs, ρ_backs.getBack A.absId = ρ_n.getBack A.absId)
    (hρ_backs_new :
      let effBackHVs := if fd.hasNonStaticMutSignature = Bool.true then backHVs
        else fd.regions.map (fun _ => unitBackITreeNested)
      ∀ (k : Nat) (A : RegionAbs) b, (As.filter (!·.isStatic))[k]? = some A →
        effBackHVs[k]? = some b → ρ_backs.getBack A.absId = some b)
    (hρ_backs_static : ∀ A ∈ As, A.isStatic = Bool.true →
      (ρ_backs.getBack A.absId).isSome = Bool.true)
    (hρ_peek_dest : v_p.isBot = Bool.false →
      ρ_n.getVar (.anon u) = some dv_p ∧
      ∃ hv_r, ρ_n.getVar (.prog dest.rootVar) = some hv_r ∧
        dataValLookup? hv_r (holeToValHole h) = some dv_p)
    (habs_n_wf : ∀ σ τ, (∃ A ∈ Ω_n.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ_n.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ))
    (hlen_p : fd.params.length = arg_llbcs.length)
    (hperm_all : (allShrs.filter (·.1 != staticRegion)).Perm
      (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_shr_info : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (_hsym_shr_info : ∀ x ∈ symShrs, x.1 ∈ fd.regions)
    (_hinSymBs_cov : ∀ σ, σ ∈ argVals.flatMap valAllSymBs → σ ∈ inSymBs)
    (hin_projs_spine : ∀ r ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ p ∈ projs_in, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (h_in_bsr : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (h_pb_len : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
        ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))).length)
    (h_bor_fa : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      List.Forall₂
        (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
        (ps_dir.flatMap activeBorrowMutTys))
    (h_ext_pm_out : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ hvs : List DataVal,
        hvs.length = ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))).length →
        concreteProjMut (GF := GF) γt r
          ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
           (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs_in hvs)
    (h_ext_ps_out : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r (fd.params.zip arg_llbcs |>.flatMap
          (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)) ⊢
        absProjShrOutputs (GF := GF) γt S_sym projs_in) :
    let effBackHVs := if fd.hasNonStaticMutSignature = Bool.true then backHVs
      else fd.regions.map (fun _ => unitBackITreeNested)
    OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool' (shrFoldNested inShrs) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_n -∗
      LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
      rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      ([∗list] p ∈ fd.regions.zip effBackHVs,
        flatCallRegionPred (GF := GF) γt E fd arg_llbcs v_ret_llbc shrRets allShrs p) -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (bindValSymsValITree (v_out.expandShrLoans As) hv_ret
          (fun ρ_sym => LeanDev.ITree.ITree.bind
            (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
            fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
          ρ_backs)
        Ψ -∗
      LLBC.Iris.LWP γt
        ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace dest)).store (.val (.val vs_ret))) st E
        (fun w => branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
          (Ω'.set (.unnamed u) v_p) k Φ_fail Ψ w) := by
  intro effBackHVs
  obtain ⟨absIds, A_in, A_out, noPureShr, staticId, hlen_abs, hnd_abs, hfresh_abs, hwt_args, hpin_f,
      hpout_f, _, hno_loan_share, hpart_ok, _, hstaticDisj, hstaticFresh, hnoStaticReg, _, hretShape, hAs_eq⟩ :=
    InstSig.abs_spec hinst hflat
  let As_fin : List RegionAbs := (absIds.zip fd.regions).map fun (id, ρ) =>
    RegionAbs.mk id [ρ] ((A_in ρ).1 ++ (A_out ρ).1) ((A_in ρ).2 ++ (A_out ρ).2) [] [] noPureShr
  have hAs_split : As = As_fin ++ mkStaticOutAbs staticId (A_out staticRegion).1 := hAs_eq
  have hAs_filt : As.filter (!·.isStatic) = As_fin := by
    rw [hAs_split, List.filter_append,
      filter_not_isStatic_zip_map _ hnoStaticReg (fun _ _ => rfl),
      mkStaticOutAbs_filter_not_isStatic, List.append_nil]
  have mem_zip_r : ∀ {r : RegionVar}, r ∈ fd.regions → ∃ aid, (aid, r) ∈ absIds.zip fd.regions := fun {r} hr => by
    obtain ⟨k_idx, hk_len, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨absIds[k_idx]'(hlen_abs ▸ hk_len), List.mem_iff_getElem.mpr
      ⟨k_idx, by simp [List.length_zip, hlen_abs, hk_len], by simp [List.getElem_zip]⟩⟩
  have hwt_nested : WellTypedArgsNested Ω_n fd.regions argVals (fd.params.map Prod.snd) :=
    WellTypedArgs.to_nested hwt_args
  have hpin_nested : ∀ r ∈ fd.regions, ProjInputsNested Ω_n r argVals
      (fd.params.map Prod.snd) (A_in r).1 [] (A_in r).2 [] :=
    fun r hr => ProjInputs.to_nested (hpin_f r hr)
  have hpout_nested : ProjOutputNested Ω_n fd.retTy v_out A_out (fun _ => []) :=
    .base hpout_f
  have hshr_ret_nest : ShrTokMatch shrRets (llbcShrLeavesNested fd.retTy v_ret_llbc hv_ret) := by
    rwa [llbcShrLeavesNested_eq_llbcShrLeaves_of_noNestedMut hnn_ret]
  obtain ⟨muts, shrs, syms, symBs, hb, hm_info, he_info, hs_info, hret_pm_in, hret_ps_in, hret_vf⟩ :=
    RetOutBundleNested.exists_of_projOutput_base (hlc := hlc) (GF := GF) (γt := γt)
      hpout_f hnn_ret htm_ret hshr_ret_nest
  have hL_ext_not := callSymbolic_L_ext_not_nl hargs hL_ext_dom0 hpout_nested hb
    (fun m hm => (hm_info m hm).2) (fun e he => (he_info e he).2) hno_loan_share
  have hAs_cov : ∀ v ∈ argVals, ∀ ℓ, v.containsLoan ℓ = Bool.true →
      Ω_n.containsLoan ℓ ∨ ∃ A ∈ As, ∃ w ∈ A.vals, w.containsLoan ℓ = Bool.true := by
    intro v hv ℓ hvc
    rcases flat_wellTypedArgs_containsLoan_in_projInput hwt_args hpin_f v hv ℓ hvc with
      hΩ | ⟨r, hr, w, hw, hwc⟩
    · exact .inl hΩ
    · obtain ⟨aid, haid⟩ := mem_zip_r hr
      have hA_mem : RegionAbs.mk aid [r] ((A_in r).1 ++ (A_out r).1)
          ((A_in r).2 ++ (A_out r).2) [] [] noPureShr ∈ As := by
        rw [hAs_split]; exact List.mem_append_left _ (List.mem_map.mpr ⟨(aid, r), haid, rfl⟩)
      exact .inr ⟨_, hA_mem, w, List.mem_append_left _ hw, hwc⟩
  have hL_ext_dom_fin := callSymbolic_L_ext_dom_final_nl hargs hAs_cov habs hres hlook hupd hfresh hL_ext_dom0
  have ⟨hΩ_fin, hu_fin, hclean_fin, hebor_fin, hsbor_fin, hproj_fin, hwaits_fin, hpend_fin, hslot_fin, habs_nr_fin, _⟩ :=
    callSymbolic_full_wf_nl hΩ₀ hu₀ hclean₀ hebor₀ hsbor₀ hproj₀ hwaits₀ hpend₀ hslot₀ habs_nr₀ hargs hinst hndR
      hret_regs hws2 (fun hne => absurd hflat hne) (fun hne => absurd hflat hne) habs hres hlook hupd hfresh
  have hstatic_fin : (Ω'.set (.unnamed u) v_p).StaticRegionsWF := by
    have hwf_abs := habs ▸ hinst.preserves_staticRegionsWF (hargs.preserves_staticRegionsWF hstatic₀)
    exact (hwf_abs.of_update_not_insideAbs (hres.insideAbs_false_of_ne_imm (by decide)) hupd).set _ _
  have hout_val_in_As : ∀ {ρ : RegionVar} {w : Val}, ρ ∈ fd.retTy.allRegions → w ∈ (A_out ρ).1 →
      ∃ A ∈ As, w ∈ A.vals := by
    intro ρ w hρ hw
    rcases List.mem_append.mp (mem_append_staticRegion_of_nonStaticRegions hret_regs ρ hρ) with hreg | hst
    · obtain ⟨aid, haid⟩ := mem_zip_r hreg
      exact ⟨_, hAs_split ▸ List.mem_append_left _ (List.mem_map.mpr ⟨(aid, ρ), haid, rfl⟩),
        List.mem_append_right _ hw⟩
    · rw [List.mem_singleton.mp hst] at hw
      have hne_st : ((A_out staticRegion).1).isEmpty = Bool.false := by
        cases hlst : (A_out staticRegion).1 with
        | nil => rw [hlst] at hw; cases hw
        | cons _ _ => rfl
      exact ⟨{ absId := staticId, regions := [staticRegion], vals := (A_out staticRegion).1, projs := [] },
        hAs_split ▸ List.mem_append_right _ (by simp [mkStaticOutAbs, hne_st]), hw⟩
  have hmuts_shrs_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_out ≠ e.ℓ_out := fun m hm e he heq => by
    obtain ⟨Am, hAm, hwm⟩ := hout_val_in_As (hm_info m hm).1
      ((hb.out_mem m.ρ (.loanMut m.ℓ_out m.τ)).mpr (.inr ⟨m, hm, rfl, rfl⟩))
    obtain ⟨Ae, hAe, hwe⟩ := hout_val_in_As (he_info e he).1
      ((hb.out_mem e.ρ (.loanShr e.ℓ_out e.v_in)).mpr (.inl ⟨e, he, rfl, rfl⟩))
    have habs_eq : (Ω'.set (.unnamed u) v_p).abs = Ω_n.abs ++ As := by
      rw [State.set_abs, State.update_abs_eq_of_not_insideAbs
        (ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)) hupd, habs]; rfl
    have hc_mut : (Ω'.set (.unnamed u) v_p).containsLoanMut m.ℓ_out := .inr ⟨Am, habs_eq ▸ List.mem_append_right _ hAm,
      List.any_eq_true.mpr ⟨.loanMut m.ℓ_out m.τ, hwm, by simp [Val.containsLoanMut]⟩⟩
    have hc_shr : (Ω'.set (.unnamed u) v_p).containsLoanShr e.ℓ_out := .inr ⟨Ae, habs_eq ▸ List.mem_append_right _ hAe,
      List.any_eq_true.mpr ⟨.loanShr e.ℓ_out e.v_in, hwe, by simp [Val.containsLoanShr]⟩⟩
    exact (hΩ_fin.noMixedLoans e.ℓ_out hc_shr).1 (heq ▸ hc_mut)
  let L' : Loan → LLBC.Loan := overrideLoanMapN L
    (muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++ shrs.map (fun e => (e.ℓ_out, e.ℓ_pl)))
  let S' : ShrCtx := overrideShrCtxN S shrs
  let S_sym' : SymCtx := overrideSymCtxN S_sym symBs
  have hL'_pairs_nd : ((muts.map (fun m => (m.ℓ_out, m.ℓ_pl)) ++
      shrs.map (fun e => (e.ℓ_out, e.ℓ_pl))).map Prod.fst).Nodup := by
    rw [List.map_append, List.map_map, List.map_map]
    refine List.nodup_append.mpr ⟨hb.muts_out_nodup, hb.shrs_out_nodup, fun _ hm _ he heq => ?_⟩
    obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp hm
    obtain ⟨e, he_m, h2⟩ := List.mem_map.mp he
    exact hmuts_shrs_disj m hm_m e he_m (heq.trans h2.symm)
  have hL_old : ∀ ℓ, Ω_n.containsLoan ℓ → L' ℓ = L ℓ := fun ℓ hc =>
    overrideLoanMapN_not_mem fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      rcases List.mem_append.mp hp with hp_m | hp_e
      · obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp hp_m; exact (hm_info m hm_m).2 hc
      · obtain ⟨e, he_m, rfl⟩ := List.mem_map.mp hp_e; exact (he_info e he_m).2 hc
  have hS_old : ∀ ℓ, Ω_n.containsLoan ℓ → S' ℓ = S ℓ := fun ℓ hc =>
    overrideShrCtxN_not_mem fun hm => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      exact (he_info e he).2 hc
  have hS_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafN.ℓ_out → S' ℓ = S ℓ := fun ℓ hnot =>
    overrideShrCtxN_not_mem hnot
  have hL_muts : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl := fun m hm =>
    overrideLoanMapN_mem hL'_pairs_nd (List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩))
  have hL_shrs : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl := fun e he =>
    overrideLoanMapN_mem hL'_pairs_nd (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv) := fun e he =>
    overrideShrCtxN_mem hb.shrs_out_nodup he
  have hS_sym_not : ∀ σ, σ ∉ symBs.map RetSymBLeafN.σ → S_sym' σ = S_sym σ := fun σ hnot =>
    overrideSymCtxN_not_mem hnot
  have hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real := fun b hb_m =>
    overrideSymCtxN_mem hb.symBs_nodup hb_m
  have hin_clean : ∀ r ∈ fd.regions, ∀ w ∈ (A_in r).1, ∀ ℓ, w.findSharedLoan? ℓ = none :=
    fun r hr w hw ℓ => (projInputsNested_vals_clean (hpin_nested r hr)).1 w (List.mem_append_left _ hw) |>.2.1 ℓ
  have hAs_shape : ∀ A ∈ As, A.vals = [] ∨ (∃ r, A.vals = (A_out r).1) ∨
      ∃ r ∈ fd.regions, A.vals = (A_in r).1 ++ (A_out r).1 := by
    intro A hA; rw [hAs_split] at hA
    rcases List.mem_append.mp hA with hA_fin | hst
    · obtain ⟨⟨aid, r⟩, hp, rfl⟩ := List.mem_map.mp hA_fin
      exact .inr (.inr ⟨r, (List.of_mem_zip hp).2, rfl⟩)
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst
      exact .inr (.inl ⟨staticRegion, rfl⟩)
  have he_vin_props : ∀ e ∈ shrs,
      (∀ ℓ, e.v_in.findSharedLoan? ℓ = none) ∧
      (∀ ℓ, e.v_in.containsLoanMut ℓ = Bool.false) ∧
      activeBorrowMutTys e.v_in = [] ∧
      (∀ σ, e.v_in.containsSym σ = Bool.true → ∃ s ∈ syms, s.σ = σ) := fun e he => by
    have hsm := hb.shr_match e he
    cases hu : e.isUnfolded
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
      rw [hsm.1]
      refine ⟨fun _ => by dsimp only [Val.mkSym]; split <;> rfl,
        fun _ => by dsimp only [Val.mkSym]; split <;> rfl,
        by dsimp only [Val.mkSym]; split <;> rfl,
        fun σ hc => ?_⟩
      obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hsm.2.2.2.2.1
      injection hseq with h1 _
      have hσ : σ = e.σ := by
        dsimp only [Val.mkSym] at hc
        cases hbor : e.τ.hasBorrows <;>
          simp only [hbor, ↓reduceIte, Bool.false_eq_true, Val.containsSym, beq_iff_eq] at hc <;>
          exact hc
      exact ⟨s, hs, h1.trans hσ.symm⟩
    · simp only [hu, ↓reduceIte] at hsm
      exact retUnfoldedValMatch_extra hsm.2.2.2.2
  have hexists_shr_As : ∀ e ∈ shrs, ∃ A ∈ As, Val.loanShr e.ℓ_out e.v_in ∈ A.vals := fun e he =>
    hout_val_in_As (he_info e he).1 ((hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩))
  have honly_shr_As : ∀ A ∈ As, ∀ w ∈ A.vals,
      (∀ ℓ, w.findSharedLoan? ℓ = none) ∨ ∃ e ∈ shrs, w = .loanShr e.ℓ_out e.v_in := by
    intro A hA w hw
    rcases hAs_shape A hA with hnil | ⟨r, hvals⟩ | ⟨r, hr, hvals⟩
    · rw [hnil] at hw; cases hw
    · rw [hvals] at hw
      rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact .inr ⟨e, he, rfl⟩
      · exact .inl fun _ => rfl
    · rw [hvals] at hw
      rcases List.mem_append.mp hw with hw_in | hw_out
      · exact .inl (hin_clean r hr w hw_in)
      · rcases (hb.out_mem r w).mp hw_out with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact .inr ⟨e, he, rfl⟩
        · exact .inl fun _ => rfl
  obtain ⟨h_exp_bind_1, hfsl_mem, hfsl_not, hfsl_shrs_full⟩ :=
    findSharedLoanVal?_pushAbsList_general Ω_n As shrs RetShrLeafN.ℓ_out RetShrLeafN.v_in
      (fun e he => (he_info e he).2) hb.shrs_out_nodup (fun e he => (he_vin_props e he).1)
      hexists_shr_As honly_shr_As
  have hperm_exp_split : (valAllSymBs (v_out.expandShrLoans As)).Perm
      (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs)) := by
    let regions' := fd.regions ++ [staticRegion]
    have hndR' : regions'.Nodup := nodup_append_staticRegion hndR hnoStaticReg
    have hret_regs' := mem_append_staticRegion_of_nonStaticRegions hret_regs
    have h1 := projOutputNested_valAllSymBs_expandShrLoans_perm hndR' hpout_nested hret_regs'
      fun r _ ℓ w hw => by
        rcases (hb.out_mem r (.loanShr ℓ w)).mp hw with ⟨e, he, _, heq⟩ | ⟨_, _, _, heq⟩
        · cases heq; exact h_exp_bind_1 e he
        · cases heq
    have h2 : (As.flatMap (fun A => A.vals.flatMap valAllSymBs)).Perm
        (regions'.flatMap fun r => (A_out r).1.flatMap valAllSymBs) := by
      rw [hAs_split, List.flatMap_append, flatMap_vals_symBs_mkStaticOutAbs]
      simp only [regions', List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine List.Perm.append ?_ .rfl
      have hperm_aux : ∀ (rs : List RegionVar) (aids : List AbsId),
          aids.length = rs.length → (∀ r ∈ rs, (A_in r).1.flatMap valAllSymBs = []) →
          (((aids.zip rs).map fun p =>
              RegionAbs.mk p.1 [p.2] ((A_in p.2).1 ++ (A_out p.2).1)
                ((A_in p.2).2 ++ (A_out p.2).2) [] [] noPureShr).flatMap
            fun A => A.vals.flatMap valAllSymBs).Perm
            (rs.flatMap fun r => (A_out r).1.flatMap valAllSymBs) := by
        intro rs
        induction rs with
        | nil => intro aids _ _; simp
        | cons r rs ih =>
          intro aids hlen_a hin_rs
          cases aids with
          | nil => cases hlen_a
          | cons aid aids =>
            simp only [List.zip_cons_cons, List.map_cons, List.flatMap_cons, List.flatMap_append]
            rw [hin_rs r List.mem_cons_self, List.nil_append]
            exact .append .rfl (ih aids (by simpa using hlen_a)
              fun r' hr' => hin_rs r' (List.mem_cons_of_mem _ hr'))
      exact hperm_aux fd.regions absIds hlen_abs fun r hr =>
        List.flatMap_eq_nil_iff.mpr fun w hw =>
          (projInputsNested_vals_clean (hpin_nested r hr)).1 w (List.mem_append_left _ hw) |>.1
    exact h1.trans (.append .rfl h2.symm)
  have h_exp_fresh : ∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω_n.FreshSym σ := by
    intro σ hc
    refine flat_expandShrLoansAux_freshSym (fun ℓ w hfind σ' hcw => ?_)
      (absListLoanShrCount As + 1) v_out σ (flat_projOutput_containsSym_fresh hpout_f).1 hc
    obtain ⟨e, he, _, rfl⟩ := hfsl_shrs_full ℓ w hfind
    obtain ⟨s, hs, rfl⟩ := (he_vin_props e he).2.2.2 σ' hcw
    exact hs_info s hs
  have hsymBs_fresh : ∀ b ∈ symBs, Ω_n.FreshSym b.σ := fun b hb_m => by
    have hm : b.σ ∈ valAllSymBs (v_out.expandShrLoans As) :=
      (hb.valAllSymBs_perm As h_exp_bind_1).mem_iff.mpr (List.mem_map.mpr ⟨b, hb_m, rfl⟩)
    exact h_exp_fresh b.σ (val_containsSym_of_mem_valAllSymBs hm)
  have hS_sym_in_eq : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId := by
    intro r hr p hp
    have hinP : p ∈ fd.regions.flatMap fun ρ => (A_in ρ).2 := List.mem_flatMap.mpr ⟨r, hr, hp⟩
    have ⟨hnl, hnp⟩ : p.isProjLoans = Bool.false ∧ p.isPending = Bool.false := by
      have := (projInputsNested_vals_clean (hpin_nested r hr)).2.1 p hp
      obtain ⟨_, _, rfl, _⟩ := ProjInputs.projs_in_abs (hpin_f r hr) p hp; exact ⟨rfl, rfl⟩
    have hnfr := instSig_inProjs_not_fresh_nl hpart_ok hinP hnl hnp
    exact hS_sym_not p.symId fun hm => by
      obtain ⟨b, hb_m, hb_eq⟩ := List.mem_map.mp hm
      exact hnfr (hb_eq ▸ hsymBs_fresh b hb_m)
  let reqPairs : List (AbsId × FracMap) :=
    (staticId, FracMap.empty) :: ((absIds.zip fd.regions).map fun (aid, r) =>
      (aid, shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))))
  let outPairs : List (AbsId × FracMap) :=
    (staticId, FracMap.empty) :: ((absIds.zip fd.regions).map fun (aid, r) =>
      (aid, shrFoldNested (inShrs.filter fun x => x.1 == r)))
  let fracsReq' : AbsId → FracMap := overrideAbsFracN fracsAbsReq reqPairs
  let fracsOut' : AbsId → FracMap := overrideAbsFracN fracsAbsOut outPairs
  have hnd_req_p : reqPairs.map Prod.fst = staticId :: absIds := by
    dsimp only [reqPairs]; simp only [List.map_cons, List.map_map]; congr 1
    exact List.map_fst_zip (by omega)
  have hnd_out_p : outPairs.map Prod.fst = staticId :: absIds := by
    dsimp only [outPairs]; simp only [List.map_cons, List.map_map]; congr 1
    exact List.map_fst_zip (by omega)
  have hnd_st_abs : (staticId :: absIds).Nodup := List.nodup_cons.mpr ⟨hstaticDisj, hnd_abs⟩
  have hreq_static : fracsReq' staticId = FracMap.empty :=
    overrideAbsFracN_mem (hnd_req_p ▸ hnd_st_abs) List.mem_cons_self
  have hout_static : fracsOut' staticId = FracMap.empty :=
    overrideAbsFracN_mem (hnd_out_p ▸ hnd_st_abs) List.mem_cons_self
  let ctx' : NestedResCtx GF := {
    ctx with
    consumers := fun aid => if aid ∈ staticId :: absIds then [] else ctx.consumers aid
    edgeChildTys := fun aid cid => if aid ∈ staticId :: absIds then [] else ctx.edgeChildTys aid cid
  }
  have hCtxWF' : CtxWF ctx' := hCtx_pres ctx _ _ hCtxWF
  have hAs_nd : (As.map RegionAbs.absId).Nodup := InstSig.abs_nodup hinst
  have hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId := fun A hA hm => by
    obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
    exact InstSig.freshAbs hinst A hA ⟨B, hB, hBid⟩
  have hA_in_clean : ∀ r ∈ fd.regions, ∀ w ∈ (A_in r).1, ∀ σ τ, valContainsSymWithTy w σ τ = Bool.false :=
    fun r hr w hw σ τ => flat_projInputs_no_symWithTy (hpin_f r hr) w hw σ τ
  let ρ_abs := SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs
  have hlen_eff : effBackHVs.length = fd.regions.length := by
    dsimp only [effBackHVs]
    cases hm : fd.hasNonStaticMutSignature
    · simp
    · simp only [hm, ↓reduceIte] at hback_len ⊢; exact hback_len
  have hback_new : ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs), ρ_abs.getBack q.1 = some q.2.2 := fun q hq => by
    obtain ⟨k_idx, hk_len, hget⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zip, hlen_abs, hlen_eff, Nat.min_self] at hk_len
    have hget_aid : absIds[k_idx]'(hlen_abs ▸ hk_len) = q.1 := by
      simpa [List.getElem_zip] using congrArg Prod.fst hget
    have hget_r : fd.regions[k_idx]? = some q.2.1 := by
      have hr_g : (fd.regions.zip effBackHVs)[k_idx]'(by simp [hlen_eff, hk_len]) = q.2 := by
        simpa [List.getElem_zip] using congrArg Prod.snd hget
      have := congrArg Prod.fst hr_g
      rw [List.getElem_zip] at this
      exact List.getElem?_eq_some_iff.mpr ⟨hk_len, this⟩
    have hget_b : effBackHVs[k_idx]? = some q.2.2 := by
      have hr_g : (fd.regions.zip effBackHVs)[k_idx]'(by simp [hlen_eff, hk_len]) = q.2 := by
        simpa [List.getElem_zip] using congrArg Prod.snd hget
      have := congrArg Prod.snd hr_g
      rw [List.getElem_zip] at this
      exact List.getElem?_eq_some_iff.mpr ⟨hlen_eff ▸ hk_len, this⟩
    have hA_k : (As.filter (!·.isStatic))[k_idx]? = some (RegionAbs.mk q.1 [q.2.1]
        ((A_in q.2.1).1 ++ (A_out q.2.1).1) ((A_in q.2.1).2 ++ (A_out q.2.1).2) [] [] noPureShr) := by
      have hzip : (absIds.zip fd.regions)[k_idx]? = some (q.1, q.2.1) :=
        List.getElem?_zip_eq_some.mpr
          ⟨List.getElem?_eq_some_iff.mpr ⟨hlen_abs ▸ hk_len, hget_aid⟩, hget_r⟩
      rw [hAs_filt]; dsimp only [As_fin]; rw [List.getElem?_map, hzip]
      rfl
    change (SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs).getBack q.1 = some q.2.2
    rw [getBack_bindValSyms]
    exact hρ_backs_new k_idx _ q.2.2 hA_k hget_b
  have hL_not_in_r : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).1.flatMap activeBorrowMutTys, L' p.1 = L p.1 :=
    fun r hr p hp => by
      obtain ⟨⟨v, hv, hvc⟩, _⟩ := projInputs_borrowMut_facts_nl (hpin_f r hr) hnn p.1 p.2 hp
      exact overrideLoanMapN_not_mem fun hm => by
        obtain ⟨_, hm', heq⟩ := List.mem_map.mp hm
        rcases List.mem_append.mp hm' with hm_m | hm_e
        · obtain ⟨m, hm_m', heq_m⟩ := List.mem_map.mp hm_m
          have hvo : v_out.containsLoan m.ℓ_out = Bool.true ∨ AbsMap.containsLoan A_out m.ℓ_out :=
            .inr ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ,
              (hb.out_mem m.ρ (.loanMut m.ℓ_out m.τ)).mpr (.inr ⟨m, hm_m', rfl, rfl⟩),
              by simp [Val.containsLoan]⟩⟩
          have hℓ : m.ℓ_out = p.1 := (congrArg Prod.fst heq_m).trans heq
          rw [← hℓ] at hvc
          exact absurd hvc (by simp [hno_loan_share v hv m.ℓ_out hvo])
        · obtain ⟨e, he_m, heq_e⟩ := List.mem_map.mp hm_e
          have hvo : v_out.containsLoan e.ℓ_out = Bool.true ∨ AbsMap.containsLoan A_out e.ℓ_out :=
            .inr ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out e.v_in,
              (hb.out_mem e.ρ (.loanShr e.ℓ_out e.v_in)).mpr (.inl ⟨e, he_m, rfl, rfl⟩),
              by simp [Val.containsLoan]⟩⟩
          have hℓ : e.ℓ_out = p.1 := (congrArg Prod.fst heq_e).trans heq
          rw [← hℓ] at hvc
          exact absurd hvc (by simp [hno_loan_share v hv e.ℓ_out hvo])
  have hL_in_s : ∀ x ∈ inShrs, L' x.2.1 = L x.2.1 := fun x hx =>
    overrideLoanMapN_not_mem fun hm => by
      obtain ⟨_, hm', heq⟩ := List.mem_map.mp hm
      have hcx := (hin_shr_info x hx).2.1
      rcases List.mem_append.mp hm' with hm_m | hm_e
      · obtain ⟨m, hm_m', heq_m⟩ := List.mem_map.mp hm_m
        have hℓ : m.ℓ_out = x.2.1 := (congrArg Prod.fst heq_m).trans heq
        rw [← hℓ] at hcx; exact State.not_containsLoanShr_of_freshLoan (hm_info m hm_m').2 hcx
      · obtain ⟨e, he_m, heq_e⟩ := List.mem_map.mp hm_e
        have hℓ : e.ℓ_out = x.2.1 := (congrArg Prod.fst heq_e).trans heq
        rw [← hℓ] at hcx; exact State.not_containsLoanShr_of_freshLoan (he_info e he_m).2 hcx
  have hperm_rets : (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)).Perm
      ((shrs.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
       ((symBs.flatMap RetSymBLeafN.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))) := by
    simpa [Function.comp_def, List.map_append, List.map_map] using
      (hb.shrRets_perm.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))
  have hbind_sy : ∀ s ∈ syms, ρ_abs.vars.lookup? (.sym s.σ) = some s.hv :=
    (hb.bind_syms As ρ_backs.vars h_exp_bind_1).1
  have hwaits_n : Ω_n.WaitsOnWF := by
    have := hwaits₀; exact ⟨fun C hC w hw => by
      obtain ⟨B, hB, rfl⟩ := this.targets_exist C (hΩ_n_abs_eq ▸ hC) w hw
      exact ⟨B, hΩ_n_abs_eq ▸ hB, rfl⟩,
      fun C hC => this.irrefl C (hΩ_n_abs_eq ▸ hC),
      fun C hC => this.nodup C (hΩ_n_abs_eq ▸ hC),
      let ⟨rank, hrk⟩ := this.acyclic; ⟨rank, fun C hC w hw => hrk C (hΩ_n_abs_eq ▸ hC) w hw⟩⟩
  have hnot_st_abs : ∀ {B : RegionAbs}, B ∈ Ω_n.abs → B.absId ∉ staticId :: absIds := fun {B} hB hm => by
    rcases List.mem_cons.mp hm with heq | hmem
    · exact hstaticFresh ⟨B, hB, heq⟩
    · exact hfresh_abs B.absId hmem ⟨B, hB, rfl⟩
  have hctx_old : ∀ A ∈ Ω_n.abs,
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resLoan ℓ = ctx.resLoan ℓ) ∧
      (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs →
        ctx'.resLoan ℓ = ctx.resLoan ℓ ∧ ctx'.loanChildSlot? ℓ = ctx.loanChildSlot? ℓ) ∧
      ctx'.consumers A.absId = ctx.consumers A.absId ∧
      (∀ cid, ctx'.edgeChildTys A.absId cid = ctx.edgeChildTys A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.edgeChildTys pid A.absId = ctx.edgeChildTys pid A.absId) ∧
      (∀ cid ∈ ctx.consumers A.absId, ∀ v, ctx'.remAbs A.absId cid v = ctx.remAbs A.absId cid v) ∧
      (∀ pid ∈ A.waitsOn, ∀ v, ctx'.remAbs pid A.absId v = ctx.remAbs pid A.absId v) ∧
      (∀ cid ∈ ctx.consumers A.absId, ctx'.remAbsShr A.absId cid = ctx.remAbsShr A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.remAbsShr pid A.absId = ctx.remAbsShr pid A.absId) := fun A hA => by
    have hnot_aid := hnot_st_abs hA
    have hnot_cid : ∀ cid ∈ A.waitsOn, cid ∉ staticId :: absIds := fun cid hcid hm => by
      obtain ⟨B, hB, rfl⟩ := hwaits_n.targets_exist A hA cid hcid
      exact hnot_st_abs hB hm
    refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩,
      by simp [ctx', hnot_aid],
      fun cid => by simp [ctx', hnot_aid],
      fun pid hpid => by simp [ctx', hnot_cid pid hpid],
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hreq_old : ∀ B ∈ Ω_n.abs, fracsReq' B.absId = fracsAbsReq B.absId := fun B hB =>
    overrideAbsFracN_not_mem fun hm => hnot_st_abs hB (hnd_req_p ▸ hm)
  have hout_old : ∀ B ∈ Ω_n.abs, fracsOut' B.absId = fracsAbsOut B.absId := fun B hB =>
    overrideAbsFracN_not_mem fun hm => hnot_st_abs hB (hnd_out_p ▸ hm)
  have hreq_new : ∀ A ∈ As, ∀ ℓ, optQpLe (fracsReq' A.absId ℓ)
      (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ) := fun A hA ℓ => by
    rw [hAs_split] at hA
    rcases List.mem_append.mp hA with hA_fin | hst
    · obtain ⟨⟨aid, r⟩, hp_m, rfl⟩ := List.mem_map.mp hA_fin
      have hreq_eq : fracsReq' aid =
          shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) :=
        overrideAbsFracN_mem (hnd_req_p ▸ hnd_st_abs)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(aid, r), hp_m, rfl⟩))
      dsimp only; rw [hreq_eq]
      simpa [List.map_map] using shrFoldNested_filter_le shrs (fun e => e.ρ == r) ℓ
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst
      dsimp only; rw [hreq_static]; exact optQpLe_none _
  have hfold_As : foldAbsFrac As fracsOut' = shrFoldNested inShrs := by
    rw [hAs_split, foldAbsFrac_append_mkStaticOutAbs_call As_fin staticId (A_out staticRegion).1 fracsOut' hout_static]
    let fSub : AbsId → FracMap := overrideAbsFracN fracsAbsOut
      ((absIds.zip fd.regions).map fun (aid, r) =>
        (aid, shrFoldNested (inShrs.filter fun x => x.1 == r)))
    have hcongr_fold : foldAbsFrac As_fin fracsOut' = foldAbsFrac As_fin fSub := by
      have hnd_sub : (((absIds.zip fd.regions).map fun (aid, r) =>
          (aid, shrFoldNested (inShrs.filter fun x => x.1 == r))).map Prod.fst).Nodup := by
        have hfst : (((absIds.zip fd.regions).map fun (aid, r) =>
            (aid, shrFoldNested (inShrs.filter fun x => x.1 == r))).map Prod.fst) = absIds := by
          rw [List.map_map]
          have hc : (Prod.fst ∘ fun (aid, r) =>
              (aid, shrFoldNested (inShrs.filter fun x => x.1 == r))) = (Prod.fst : AbsId × RegionVar → AbsId) :=
            funext fun ⟨_, _⟩ => rfl
          rw [hc, List.map_fst_zip (by omega)]
        rw [hfst]; exact hnd_abs
      have heq_on : ∀ A ∈ As_fin, fracsOut' A.absId = fSub A.absId := by
        intro A hA
        obtain ⟨⟨aid, r⟩, hp, rfl⟩ := List.mem_map.mp hA
        dsimp only [fracsOut', fSub, outPairs]
        rw [overrideAbsFracN_mem (hnd_out_p ▸ hnd_st_abs)
              (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(aid, r), hp, rfl⟩)),
            overrideAbsFracN_mem hnd_sub (List.mem_map.mpr ⟨(aid, r), hp, rfl⟩)]
      have hfold_eq : ∀ (xs : List RegionAbs),
          (∀ A ∈ xs, fracsOut' A.absId = fSub A.absId) →
          foldAbsFrac xs fracsOut' = foldAbsFrac xs fSub := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons A xs ih =>
          intro h
          change FracMap.add (fracsOut' A.absId) (foldAbsFrac xs fracsOut') =
            FracMap.add (fSub A.absId) (foldAbsFrac xs fSub)
          rw [h A List.mem_cons_self, ih fun B hB => h B (List.mem_cons_of_mem _ hB)]
      exact hfold_eq As_fin heq_on
    rw [hcongr_fold]
    dsimp only [fSub]
    rw [flat_foldAbsFrac_override (valF := fun ρ => (A_in ρ).1 ++ (A_out ρ).1)
      (projF := fun ρ => (A_in ρ).2 ++ (A_out ρ).2) hnd_abs hlen_abs
      (fun r => shrFoldNested (inShrs.filter fun x => x.1 == r)) (noPureShr := noPureShr)]
    exact shrFoldNested_regions_sum hndR fun x hx => (hin_shr_info x hx).1
  have hAs_ls_iff : ∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) ↔ ℓ ∈ shrs.map RetShrLeafN.ℓ_out := by
    intro ℓ; constructor
    · rintro ⟨A, hA, hc⟩
      have hout_ls : ∀ {r : RegionVar} {w : Val}, w ∈ (A_out r).1 → w.containsLoanShr ℓ = Bool.true →
          ℓ ∈ shrs.map RetShrLeafN.ℓ_out := by
        intro r w hw hc'
        rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc'
          rcases hc' with rfl | hsub
          · exact List.mem_map_of_mem he
          · have hsm := hb.shr_match e he
            cases hu : e.isUnfolded
            · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
              rw [hsm.1] at hsub; dsimp only [Val.mkSym] at hsub
              cases hbor : e.τ.hasBorrows <;>
                simp only [hbor, ↓reduceIte, Bool.false_eq_true, Val.containsLoanShr] at hsub <;>
                cases hsub
            · simp only [hu, ↓reduceIte] at hsm
              rw [(RetUnfoldedValMatch.valProps hsm.2.2.2.2).1 ℓ] at hsub; cases hsub
        · cases hc'
      rcases hAs_shape A hA with hnil | ⟨r, hvals⟩ | ⟨r, hr, hvals⟩
      · simp [RegionAbs.containsLoanShr, hnil] at hc
      · simp only [RegionAbs.containsLoanShr, hvals, List.any_eq_true] at hc
        obtain ⟨w, hw, hc'⟩ := hc
        exact hout_ls hw hc'
      · simp only [RegionAbs.containsLoanShr, hvals, List.any_append, Bool.or_eq_true, List.any_eq_true] at hc
        rcases hc with ⟨w, hw, hc'⟩ | ⟨w, hw, hc'⟩
        · have hcf := (projInputsNested_vals_clean (hpin_nested r hr)).1 w (List.mem_append_left _ hw) |>.2.2.1 ℓ
          rw [hcf] at hc'; cases hc'
        · exact hout_ls hw hc'
    · intro hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      obtain ⟨A, hA, hw⟩ := hexists_shr_As e he
      exact ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr e.ℓ_out e.v_in, hw, by simp [Val.containsLoanShr]⟩⟩
  have hL_ext_not_As : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ∀ A ∈ As, A.containsLoanMut ℓ = Bool.false := by
    intro ℓ ℓ_pl hLe A hA
    have hout_lm : ∀ {r : RegionVar} {w : Val}, w ∈ (A_out r).1 → w.containsLoanMut ℓ = Bool.false := by
      intro r w hw
      rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, hm, _, rfl⟩
      · simp [Val.containsLoanMut, (he_vin_props e he).2.1 ℓ]
      · have hne : ℓ ≠ m.ℓ_out := fun heq =>
          hL_ext_not ℓ ℓ_pl hLe (heq ▸ List.mem_append_left _ (List.mem_map_of_mem hm))
        simp [Val.containsLoanMut, hne]
    rcases hAs_shape A hA with hnil | ⟨r, hvals⟩ | ⟨r, hr, hvals⟩
    · simp [RegionAbs.containsLoanMut, hnil]
    · simp only [RegionAbs.containsLoanMut, hvals, List.any_eq_false]
      intro w hw; simp [hout_lm hw]
    · simp only [RegionAbs.containsLoanMut, hvals, List.any_append, Bool.or_eq_false_iff, List.any_eq_false]
      refine ⟨fun w hw => ?_, fun w hw => by simp [hout_lm hw]⟩
      have hcf := (projInputsNested_vals_clean (hpin_nested r hr)).1 w (List.mem_append_left _ hw) |>.2.2.2 ℓ
      simp [hcf]
  have hAs_projs_some : ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro A hA p hp hnp
    rw [hAs_split] at hA
    rcases List.mem_append.mp hA with hA_fin | hst
    · obtain ⟨⟨aid, r⟩, hp_m, rfl⟩ := List.mem_map.mp hA_fin
      have hr := (List.of_mem_zip hp_m).2
      rcases List.mem_append.mp hp with hp_in | hp_out
      · obtain ⟨sr, hsr, hsp⟩ := hin_projs_spine r _ _ _ _ (hpin_nested r hr) p hp_in hnp
        rw [hS_sym_in_eq r hr p hp_in]
        exact ⟨sr, hsr, hsp⟩
      · obtain ⟨b, hb_m, hbo, _, rfl⟩ := (hb.out_projs_mem r p).mp hp_out
        refine ⟨b.real, hS_sym_sb b hb_m, fun hno => ?_⟩
        have hwf := b.real_wf
        cases hr_b : b.real with
        | owned lv shrOrig =>
          rw [hr_b] at hwf
          exact ShrSpineOK_of_SymTyMatchesOwn hwf.1 hno
        | shared u_pl shrOrig =>
          rw [hr_b] at hwf
          exact False.elim (by rw [hwf.2.2.2.2.2] at hbo; cases hbo)
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst; cases hp
  have hpin' : ExtSymCtxPin S_sym_ext S_sym' (Ω'.set (.unnamed u) v_p) :=
    extSymCtxPin_of_callSymbolic_nl hΩ₀ hargs hinst (fun hne => absurd hflat hne)
      habs hres hlook hupd hΩ_fin.allUniqueAbs hpin₀ fun σ hnf =>
        hS_sym_not σ fun hm => by
          obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hm; exact hnf (hsymBs_fresh b hb_m)
  have hL_ext_not_l : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → L' ℓ = L ℓ := fun ℓ ℓ_pl hLe =>
    overrideLoanMapN_not_mem fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      rcases List.mem_append.mp hp with hp_m | hp_e
      · obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp hp_m
        exact hL_ext_not m.ℓ_out ℓ_pl hLe (List.mem_append_left _ (List.mem_map_of_mem hm_m))
      · obtain ⟨e, he_m, rfl⟩ := List.mem_map.mp hp_e
        exact hL_ext_not e.ℓ_out ℓ_pl hLe (List.mem_append_right _ (List.mem_map_of_mem he_m))
  have hL_ext_not_shrs : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ℓ ∉ shrs.map RetShrLeafN.ℓ_out :=
    fun ℓ ℓ_pl hLe hm => hL_ext_not ℓ ℓ_pl hLe (List.mem_append_right _ hm)
  have h_as_fin_ent :
      ([∗list] p ∈ fd.regions.zip effBackHVs,
        flatCallRegionPred (GF := GF) γt E fd arg_llbcs v_ret_llbc shrRets allShrs p) ⊢
      OwnAbsListNested (GF := GF) γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' As_fin
        (edgesExtraOuts []) (edgesExtraIns []) (edgesExtraShrOuts []) (edgesExtraShrIns []) := by
    by_cases hreg_nil : fd.regions = []
    · have hnil_eff : effBackHVs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen_eff, hreg_nil]; simp)
      have hnil_abs : absIds = [] := List.eq_nil_of_length_eq_zero (by rw [hlen_abs, hreg_nil]; rfl)
      have hnil_As : As_fin = [] := by dsimp only [As_fin]; rw [hreg_nil, hnil_abs]; rfl
      simp [hreg_nil, hnil_eff, hnil_As, OwnAbsListNested,
        edgesExtraOuts, edgesExtraIns, edgesExtraShrOuts, edgesExtraShrIns]
    · obtain ⟨r0, rs0, hreg⟩ := List.exists_cons_of_ne_nil hreg_nil
      have habs_ne : absIds ≠ [] := fun h => by simp [h, hreg] at hlen_abs
      obtain ⟨aid0, aids0, habs_c⟩ := List.exists_cons_of_ne_nil habs_ne
      have hr0_mem : r0 ∈ fd.regions := by rw [hreg]; exact List.mem_cons_self
      have hA0_mem : RegionAbs.mk aid0 [r0] ((A_in r0).1 ++ (A_out r0).1)
          ((A_in r0).2 ++ (A_out r0).2) [] [] noPureShr ∈ As := by
        rw [hAs_split]; apply List.mem_append_left; dsimp only [As_fin]
        rw [habs_c, hreg]; exact List.Mem.head _
      have hA0_ns : (RegionAbs.mk aid0 [r0] ((A_in r0).1 ++ (A_out r0).1)
          ((A_in r0).2 ++ (A_out r0).2) [] [] noPureShr).isStatic = Bool.false :=
        isStatic_false_of_regions_singleton_ne_call rfl (ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr0_mem)
      have hpure' : ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false →
          !fd.emitBack = Bool.true := fun hp hnp => hpure _ hA0_mem hA0_ns hp hnp
      exact flat_call_in_nested_to_ownAbsList (hlc := hlc) (GF := GF) (Eff := Eff) (E := E)
        (ρ_abs := ρ_abs) (ctx' := ctx') (fracsReq' := fracsReq') (fracsOut' := fracsOut')
        hpure' hnoStaticReg hlen_p hndR hnd_abs hlen_abs hlen_eff
        rfl hnn hnn_ret hwt_args hpin_f hpin_nested hpout_f hpout_nested htm_ret hno_loan_share hb
        hm_info he_info hL_muts hL_shrs hS_old hS_shrs hS_sym_sb hS_sym_in_eq hback_new
        (fun aid haid => by simp [ctx', List.mem_cons_of_mem _ haid])
        (fun aid r hm => overrideAbsFracN_mem (hnd_req_p ▸ hnd_st_abs)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(aid, r), hm, rfl⟩)))
        (fun aid r hm => overrideAbsFracN_mem (hnd_out_p ▸ hnd_st_abs)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(aid, r), hm, rfl⟩)))
        hperm_all hin_shr_info h_in_bsr h_pb_len h_bor_fa h_ext_pm_out h_ext_ps_out hret_pm_in hret_ps_in
        hL_not_in_r hL_in_s
  have h_as_ent :
      ([∗list] p ∈ fd.regions.zip effBackHVs,
        flatCallRegionPred (GF := GF) γt E fd arg_llbcs v_ret_llbc shrRets allShrs p) ⊢
      OwnAbsListNested (GF := GF) γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' As
        (edgesExtraOuts []) (edgesExtraIns []) (edgesExtraShrOuts []) (edgesExtraShrIns []) := by
    rw [hAs_split]
    refine h_as_fin_ent.trans ?_
    by_cases hst_nil : (A_out staticRegion).1 = []
    · simp [hst_nil, mkStaticOutAbs]
    · have hne_st : ((A_out staticRegion).1).isEmpty = Bool.false := by
        cases hlst : (A_out staticRegion).1 with
        | nil => exact absurd hlst hst_nil
        | cons _ _ => rfl
      have hex_st : ∃ A_st : RegionAbs,
          mkStaticOutAbs staticId (A_out staticRegion).1 = [A_st] ∧ A_st.absId = staticId ∧
            A_st.vals = (A_out staticRegion).1 :=
        ⟨{ absId := staticId, regions := [staticRegion], vals := (A_out staticRegion).1, projs := [] },
          by simp [mkStaticOutAbs, hne_st], rfl, rfl⟩
      obtain ⟨A_st, hmk_st, hid_st, _⟩ := hex_st
      have hwf_st := mkStaticOutAbs_staticWF (id := staticId) (hpout_f.staticRegion_spec hretShape).2
        A_st (by rw [hmk_st]; exact List.mem_cons_self)
      have hA_st_mem : A_st ∈ As := by rw [hAs_split, hmk_st]; exact List.mem_append_right _ List.mem_cons_self
      have hback_st : (ρ_abs.getBack staticId).isSome = Bool.true := by
        dsimp only [ρ_abs]; rw [getBack_bindValSyms, ← hid_st]
        exact hρ_backs_static A_st hA_st_mem hwf_st.1
      refine ownAbsListNested_append_mkStaticOutAbs_call hback_st hreq_static hout_static
        (hpout_f.staticRegion_spec hretShape).2 (fun v hv => ?_) rfl rfl rfl rfl
      rcases (hb.out_mem staticRegion v).mp hv with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
      · refine .inr ⟨e.ℓ_out, e.v_in, rfl, fun ℓ' => ?_⟩
        have hsm := hb.shr_match e he
        cases hu : e.isUnfolded
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
          rw [hsm.1]; dsimp only [Val.mkSym]; cases e.τ.hasBorrows <;> rfl
        · simp only [hu, ↓reduceIte] at hsm
          exact (RetUnfoldedValMatch.valProps hsm.2.2.2.2).1 ℓ'
      · exact .inl ⟨m.ℓ_out, m.τ, rfl⟩
  iintro Hint Hown_ret Hshr_rets Hconc Hwp_k
  ihave H_As := h_as_ent $$ Hconc
  ihave Hshr_rets_perm := (rawShrTokBag_perm hperm_rets).mp $$ Hshr_rets
  ihave Hshr_rets_app := (rawShrTokBag_append_ns _ _).mp $$ Hshr_rets_perm
  icases Hshr_rets_app with ⟨Hshrs_full, Hsb_ret⟩
  ihave Hshrs_split := rawShrTokBag_split_ret_pool_ns shrs $$ Hshrs_full
  icases Hshrs_split with ⟨Hhalf₁, Hhalf₂⟩
  ihave Hvf_ret := hret_vf L' S' S_sym' ρ_abs.vars hL_muts
    (fun e he => ⟨hL_shrs e he, hS_shrs e he⟩) hbind_sy hS_sym_sb $$ Hhalf₁
  iapply (call_post_assign_core (L := L) (S := S) (S_sym := S_sym) (uMap := uMap)
    (st := st) (ctx := ctx) (ctx' := ctx') (fracsEnv' := fracsEnv') (loanFracsEnv := loanFracsEnv)
    (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut) (f_pool' := f_pool')
    (ls_pool := ls_pool) (inSymBs := inSymBs) (ρ_n := ρ_n) (vs_ret := vs_ret)
    (hv_ret := hv_ret) (dv_p := dv_p) (newEdges := []) (k := k) (Φ_fail := Φ_fail) (Ψ := Ψ)
    CtxWF hCtxWF' henv hstep_n hρ_backs_prog hρ_backs_sym hρ_backs_anon
    hρ_backs_back_old hρ_peek_dest habs_n_wf habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
    hret_llbc_wf htm_ret hpin' hΩ_fin hu_fin hclean_fin hebor_fin hsbor_fin hproj_fin hwaits_fin
    hpend_fin hslot_fin habs_nr_fin hstatic_fin hL_ext_dom_fin hpout_nested hb hA_in_clean hAs_shape hL_old hS_old hS_not
    hL_shrs hS_shrs hS_sym_not hS_sym_sb hctx_old
    (fun B hB => by
      rw [hAs_split] at hB
      have hB_id : B.absId ∈ staticId :: absIds := by
        rcases List.mem_append.mp hB with hB_fin | hst
        · obtain ⟨⟨id_B, _⟩, hp, rfl⟩ := List.mem_map.mp hB_fin
          exact List.mem_cons_of_mem _ (List.of_mem_zip hp).1
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst
          exact List.mem_cons_self
      have hB_eo : B.edgeOutTys = [] := by
        rcases List.mem_append.mp hB with hB_fin | hst
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hB_fin; rfl
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst; rfl
      refine ⟨by simp [ctx', hB_id], fun cid => ⟨fun hc => by simp [ctx', hB_id] at hc, ?_⟩,
        fun cid => by simp [ctx', hB_id, RegionAbs.edgeOutTysFor, hB_eo],
        by simp [ctx', hB_id, RegionAbs.consumers, hB_eo]⟩
      rintro ⟨C, hC, _, hw⟩
      rw [hAs_split] at hC
      rcases List.mem_append.mp hC with hC_fin | hst
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hC_fin; cases hw
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst; cases hw)
    hwaits_n
    (fun _ _ C hC => by
      rw [hAs_split] at hC
      rcases List.mem_append.mp hC with hC_fin | hst
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hC_fin; rfl
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst; rfl)
    (fun _ h => by cases h) (fun _ h => by cases h)
    hAs_nd hAs_fresh hb.symBs_nodup hsymBs_fresh (hb.valAllSymBs_perm As h_exp_bind_1) hperm_exp_split
    hAs_projs_some hreq_old hout_old hreq_new hfold_As (fun e he => (he_info e he).2)
    (fun x hx => (hin_shr_info x hx).2.1) hAs_ls_iff hL_ext_not_As hfsl_mem hfsl_not hb.shrs_out_nodup
    hL_ext_not_l hL_ext_not_shrs h_exp_fresh h_exp_bind_1 rfl) $$
    Hint H_As Hhalf₂ Hsb_ret Hown_ret Hvf_ret Hwp_k

theorem call_flat_in_nested_post_assign_hook (CtxWF : NestedResCtx GF → Prop) :
    FlatCallPostHook GF Eff CtxWF :=
  fun hCtx_pres hCtxWF => call_flat_in_nested_post_assign CtxWF hCtx_pres hCtxWF

end NestedCallFinal

/-! ## Post-Unwind State Well-Formedness, `ExtSymCtxPin`, & Flat Panic Post-Call Installer -/

section NestedPanicWFAndPin

private theorem foldl_max_ge_np {α : Type _} (f : α → Nat) :
    ∀ (xs : List α) (acc : Nat),
      acc ≤ xs.foldl (fun m x => max m (f x)) acc ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun m y => max m (f y)) acc
  | [], acc => ⟨Nat.le_refl acc, fun _ h => nomatch h⟩
  | x :: xs, acc => by
    have ⟨hacc, hmem⟩ := foldl_max_ge_np f xs (max acc (f x))
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) hacc, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | htl
      · exact Nat.le_trans (Nat.le_max_right _ _) hacc
      · exact hmem y htl⟩

private theorem lookup_congr_env_of_not_insideAbs_np {Ω₁ Ω₂ : State} (henv : Ω₂.env = Ω₁.env) :
    ∀ {h : Hole}, h.insideAbs = Bool.false → Ω₂.lookup h = Ω₁.lookup h
  | .id i, _ => by change Ω₂.env.get? i = Ω₁.env.get? i; rw [henv]
  | .abs _ _, hna => by simp [Hole.insideAbs] at hna
  | .step h₀ δ, hna => by
    have hna₀ : h₀.insideAbs = Bool.false := by simpa [Hole.insideAbs] using hna
    have ih := lookup_congr_env_of_not_insideAbs_np henv hna₀
    cases δ <;> simp only [State.lookup, ih]

private theorem update_congr_env_of_not_insideAbs_np {Ω₁ Ω₁' Ω₂ : State} (henv : Ω₂.env = Ω₁.env) :
    ∀ {h : Hole} {w : Val}, h.insideAbs = Bool.false →
      Ω₁.update h w = some Ω₁' →
      Ω₂.update h w = some { env := Ω₁'.env, abs := Ω₂.abs }
  | .id i, w, _, hupd => by
    simp only [State.update, State.set, Option.some.injEq] at hupd ⊢; rw [← hupd, henv]
  | .abs _ _, _, hna, _ => by simp [Hole.insideAbs] at hna
  | .step h₀ δ, w, hna, hupd => by
    have hna₀ : h₀.insideAbs = Bool.false := by simpa [Hole.insideAbs] using hna
    have hlk := lookup_congr_env_of_not_insideAbs_np henv hna₀
    cases δ <;> simp only [State.update, hlk] at hupd ⊢ <;>
      (split at hupd <;> try contradiction) <;>
      exact update_congr_env_of_not_insideAbs_np henv hna₀ hupd

private theorem resolvePlace_congr_env_of_ne_imm_np {Ω₁ Ω₂ : State} (henv : Ω₂.env = Ω₁.env)
    {k : Cap} {p : Place} {h : Hole} (hres : ResolvePlace Ω₁ k p h) (hk : k ≠ .imm) :
    ResolvePlace Ω₂ k p h := by
  have hrec := @ResolvePlace.rec Ω₁
    (fun k p h _ => k ≠ .imm → ResolvePlace Ω₂ k p h)
    (fun k p h _ => k ≠ .imm → ResolvePlaceIn Ω₂ k p h ∧ h.insideAbs = Bool.false)
    (fun {_ x _} hdom _ => .base (by dsimp only [State.inDom] at hdom ⊢; change (Ω₂.env.get? (.var x)).isSome = _; rw [henv]; exact hdom))
    (fun {_ _ _ _ _} _ hlook ih hk' => let ⟨hin, hna⟩ := ih hk'; .projPairFst hin ((lookup_congr_env_of_not_insideAbs_np henv hna).trans hlook))
    (fun {_ _ _ _ _} _ hlook hfst ih hk' => let ⟨hin, hna⟩ := ih hk'; .projPairSnd hin ((lookup_congr_env_of_not_insideAbs_np henv hna).trans hlook) hfst)
    (fun {_ _ _ _ _} _ hlook ih hk' => let ⟨hin, hna⟩ := ih hk'; .projSumLeft hin ((lookup_congr_env_of_not_insideAbs_np henv hna).trans hlook))
    (fun {_ _ _ _ _} _ hlook ih hk' => let ⟨hin, hna⟩ := ih hk'; .projSumRight hin ((lookup_congr_env_of_not_insideAbs_np henv hna).trans hlook))
    (fun {_ _ _ _ _} hkc _ hlook ih hk' => let ⟨hin, hna⟩ := ih hk'; .derefMutBorrow hkc hin ((lookup_congr_env_of_not_insideAbs_np henv hna).trans hlook))
    (fun _ _ _ _ hk' => False.elim (hk' rfl))
    (fun {_ _ _} hres_sub ih hk' => ⟨.sub (ih hk'), hres_sub.insideAbs_false_of_ne_imm hk'⟩)
    (fun _ _ _ hk' => False.elim (hk' rfl))
  exact hrec hres hk

private theorem atMostOneOf_mono_abs_le_np {cnt : Val → Nat} {Ω_p Ω_s : State}
    (henv : Ω_p.env = Ω_s.env) (hle : absSumCnt cnt Ω_p.abs ≤ absSumCnt cnt Ω_s.abs)
    (hamo : AtMostOneOf cnt Ω_s) : AtMostOneOf cnt Ω_p := by
  have hget : ∀ id v, Ω_p id = some v ↔ Ω_s id = some v := fun id _ => by
    change Ω_p.env.get? id = _ ↔ Ω_s.env.get? id = _; rw [henv]
  exact ⟨fun id v hg => hamo.1 id v ((hget id v).mp hg),
    fun i₁ i₂ v₁ v₂ hne h₁ h₂ hp => hamo.2.1 i₁ i₂ v₁ v₂ hne ((hget i₁ v₁).mp h₁) ((hget i₂ v₂).mp h₂) hp,
    Nat.le_trans hle hamo.2.2.1,
    fun ⟨⟨id, v, hg, hp⟩, ha⟩ => hamo.2.2.2 ⟨⟨id, v, (hget id v).mp hg, hp⟩, Nat.le_trans ha hle⟩⟩

private theorem isZeroOf_mono_abs_le_np {cnt : Val → Nat} {Ω_p Ω_s : State}
    (henv : Ω_p.env = Ω_s.env) (hle : absSumCnt cnt Ω_p.abs ≤ absSumCnt cnt Ω_s.abs)
    (hz : IsZeroOf cnt Ω_s) : IsZeroOf cnt Ω_p :=
  ⟨fun id v hg => hz.1 id v (by change Ω_s.env.get? id = some v; rw [← henv]; exact hg),
   Nat.eq_zero_of_le_zero (by rw [← hz.2]; exact hle)⟩

private theorem isZeroOf_of_sfin_np {cnt : Val → Nat} {Ω_s Ω'_s : State} {v_p v_out : Val} {u : Unnamed}
    (hbal : ∃ id v₀ v₀', Ω_s id = some v₀ ∧ Ω'_s = Ω_s.set id v₀' ∧
      cnt v_p ≤ cnt v₀ ∧ cnt v₀' + cnt v_p = cnt v₀ + cnt v_out)
    (hfresh_s : Ω'_s (.unnamed u) = none) (hz : IsZeroOf cnt (Ω'_s.set (.unnamed u) v_p)) :
    IsZeroOf cnt Ω_s := by
  obtain ⟨id₀, v₀, v₀', hid₀, hset, _, heq⟩ := hbal
  have habs_eq : (Ω'_s.set (.unnamed u) v_p).abs = Ω_s.abs := by rw [State.set_abs, hset, State.set_abs]
  have hne_u : id₀ ≠ .unnamed u := fun e => by subst e; rw [hset, State.set_self] at hfresh_s; nomatch hfresh_s
  have hu_none : Ω_s (.unnamed u) = none := by rw [hset, State.set_ne _ _ (Ne.symm hne_u)] at hfresh_s; exact hfresh_s
  have hv_p0 : cnt v_p = 0 := hz.1 (.unnamed u) v_p (State.set_self _ _ _)
  have hv₀'0 : cnt v₀' = 0 := hz.1 id₀ v₀' (by rw [State.set_ne _ _ hne_u, hset, State.set_self])
  refine ⟨fun id v hg => ?_, habs_eq ▸ hz.2⟩
  by_cases he : id = id₀
  · rw [he, hid₀] at hg; cases hg; omega
  · have hne : id ≠ .unnamed u := fun e => by subst e; rw [hu_none] at hg; nomatch hg
    exact hz.1 id v (by rw [State.set_ne _ _ hne, hset, State.set_ne _ _ he]; exact hg)

private theorem atMostOneOf_of_sfin_np {cnt : Val → Nat} {Ω_s Ω'_s : State} {v_p v_out : Val} {u : Unnamed}
    (hbal : ∃ id v₀ v₀', Ω_s id = some v₀ ∧ Ω'_s = Ω_s.set id v₀' ∧
      cnt v_p ≤ cnt v₀ ∧ cnt v₀' + cnt v_p = cnt v₀ + cnt v_out)
    (hfresh_s : Ω'_s (.unnamed u) = none) (hamo : AtMostOneOf cnt (Ω'_s.set (.unnamed u) v_p)) :
    AtMostOneOf cnt Ω_s := by
  obtain ⟨id₀, v₀, v₀', hid₀, hset, _, heq⟩ := hbal
  have habs_eq : (Ω'_s.set (.unnamed u) v_p).abs = Ω_s.abs := by rw [State.set_abs, hset, State.set_abs]
  have hne_u : id₀ ≠ .unnamed u := fun e => by subst e; rw [hset, State.set_self] at hfresh_s; nomatch hfresh_s
  have hu_none : Ω_s (.unnamed u) = none := by rw [hset, State.set_ne _ _ (Ne.symm hne_u)] at hfresh_s; exact hfresh_s
  have hg_u : (Ω'_s.set (.unnamed u) v_p) (.unnamed u) = some v_p := State.set_self _ _ _
  have hg_id₀ : (Ω'_s.set (.unnamed u) v_p) id₀ = some v₀' := by rw [State.set_ne _ _ hne_u, hset, State.set_self]
  have hvp_le : cnt v_p ≤ 1 := hamo.1 (.unnamed u) v_p hg_u
  have hv₀'_le : cnt v₀' ≤ 1 := hamo.1 id₀ v₀' hg_id₀
  have hsum_le : cnt v₀' + cnt v_p ≤ 1 := by
    by_cases hp : 1 ≤ cnt v₀'
    · have := hamo.2.1 id₀ (.unnamed u) v₀' v_p hne_u hg_id₀ hg_u hp; omega
    · omega
  have hg_other : ∀ i v, i ≠ id₀ → Ω_s i = some v →
      i ≠ .unnamed u ∧ (Ω'_s.set (.unnamed u) v_p) i = some v := fun i v hi hg => by
    have hnu : i ≠ .unnamed u := fun e => by subst e; rw [hu_none] at hg; nomatch hg
    exact ⟨hnu, by rw [State.set_ne _ _ hnu, hset, State.set_ne _ _ hi]; exact hg⟩
  refine ⟨fun i v hg => ?_, fun i₁ i₂ v₁ v₂ hne h₁ h₂ hp₁ => ?_, habs_eq ▸ hamo.2.2.1,
    fun ⟨⟨i, v, hg, hp⟩, ha⟩ => ?_⟩
  · by_cases hi : i = id₀
    · rw [hi, hid₀] at hg; cases hg; omega
    · exact hamo.1 i v (hg_other i v hi hg).2
  · by_cases h1 : i₁ = id₀
    · rw [h1, hid₀] at h₁; cases h₁
      have hne₂ : i₂ ≠ id₀ := fun e => hne (h1.trans e.symm)
      obtain ⟨hnu₂, hg₂⟩ := hg_other i₂ v₂ hne₂ h₂
      by_cases hp' : 1 ≤ cnt v₀'
      · exact hamo.2.1 id₀ i₂ v₀' v₂ hne₂.symm hg_id₀ hg₂ hp'
      · exact hamo.2.1 (.unnamed u) i₂ v_p v₂ (Ne.symm hnu₂) hg_u hg₂ (by omega)
    · obtain ⟨hnu₁, hg₁⟩ := hg_other i₁ v₁ h1 h₁
      by_cases h2 : i₂ = id₀
      · rw [h2, hid₀] at h₂; cases h₂
        have z1 := hamo.2.1 i₁ id₀ v₁ v₀' h1 hg₁ hg_id₀ hp₁
        have z2 := hamo.2.1 i₁ (.unnamed u) v₁ v_p hnu₁ hg₁ hg_u hp₁; omega
      · exact hamo.2.1 i₁ i₂ v₁ v₂ hne hg₁ (hg_other i₂ v₂ h2 h₂).2 hp₁
  · have ha' : 1 ≤ absSumCnt cnt (Ω'_s.set (.unnamed u) v_p).abs := habs_eq.symm ▸ ha
    by_cases hi : i = id₀
    · rw [hi, hid₀] at hg; cases hg
      by_cases hp' : 1 ≤ cnt v₀'
      · exact hamo.2.2.2 ⟨⟨id₀, v₀', hg_id₀, hp'⟩, ha'⟩
      · exact hamo.2.2.2 ⟨⟨.unnamed u, v_p, hg_u, by omega⟩, ha'⟩
    · exact hamo.2.2.2 ⟨⟨i, v, (hg_other i v hi hg).2, hp⟩, ha'⟩

private theorem val_update_preserves_sym_or_lookup_np {v : Val} {vh : ValHole} {u w v' : Val}
    (hl : v.lookup vh = some u) (hu : v.update vh w = some v') :
    (∀ σ, valContainsSymB σ v = Bool.true → valContainsSymB σ v' = Bool.true ∨ valContainsSymB σ u = Bool.true) ∧
    (∀ σ τ, valContainsSymBWithTy v σ τ = Bool.true → valContainsSymBWithTy v' σ τ = Bool.true ∨ valContainsSymBWithTy u σ τ = Bool.true) ∧
    (∀ σ, v.containsSym σ = Bool.true → v'.containsSym σ = Bool.true ∨ u.containsSym σ = Bool.true) := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl
      exact ⟨fun _ h => .inr h, fun _ _ h => .inr h, fun _ h => .inr h⟩
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hl hu <;>
        try (cases hu; done) <;> try (cases hl; done)
      · obtain ⟨v₀', hu₀, rfl⟩ := hu; have h0 := ih₀ hl hu₀
        refine ⟨fun σ hc => ?_, fun σ τ hc => ?_, fun σ hc => ?_⟩
        · simp only [valContainsSymB, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => (h0.1 σ h).imp_left .inl) (fun h => .inl (.inr h))
        · simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => (h0.2.1 σ τ h).imp_left .inl) (fun h => .inl (.inr h))
        · simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => (h0.2.2 σ h).imp_left .inl) (fun h => .inl (.inr h))
      · obtain ⟨v₁', hu₁, rfl⟩ := hu; have h1 := ih₁ hl hu₁
        refine ⟨fun σ hc => ?_, fun σ τ hc => ?_, fun σ hc => ?_⟩
        · simp only [valContainsSymB, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => .inl (.inl h)) (fun h => (h1.1 σ h).imp_left .inr)
        · simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => .inl (.inl h)) (fun h => (h1.2.1 σ τ h).imp_left .inr)
        · simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => .inl (.inl h)) (fun h => (h1.2.2 σ h).imp_left .inr)
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl
      exact ⟨fun _ h => .inr h, fun _ _ h => .inr h, fun _ h => .inr h⟩
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hl hu <;>
        try (cases hu; done) <;> try (cases hl; done)
      obtain ⟨v₀', hu₀, rfl⟩ := hu; have h0 := ih hl hu₀
      exact ⟨fun σ hc => by simpa [valContainsSymB] using h0.1 σ hc,
        fun σ τ hc => by simpa [valContainsSymBWithTy] using h0.2.1 σ τ hc,
        fun σ hc => by simpa [Val.containsSym] using h0.2.2 σ hc⟩
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl
      exact ⟨fun _ h => .inr h, fun _ _ h => .inr h, fun _ h => .inr h⟩
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup, Option.bind] at hl <;> cases hl

private theorem pendingProjSlotWF_pushAbsList_no_pending_np {Ω : State} {As : List RegionAbs}
    (hwf : Ω.PendingProjSlotWF) (hno : ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false) :
    (Ω.pushAbsList As).PendingProjSlotWF where
  inSlotNodup A hA := by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.inSlotNodup A hΩ
    · have heq : A.pendingProjLoansData = [] := by
        unfold RegionAbs.pendingProjLoansData; rw [List.filterMap_eq_nil_iff]
        intro p hp; have := hno A hAs p hp
        cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans,
          AbsProj.isPendingProjBorrows, AbsProj.pendingProjLoansSlotData?]
      rw [heq]; exact .nil
  outSlotNodup A hA := by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.outSlotNodup A hΩ
    · have heq : A.pendingProjBorrowsData = [] := by
        unfold RegionAbs.pendingProjBorrowsData; rw [List.filterMap_eq_nil_iff]
        intro p hp; have := hno A hAs p hp
        cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans,
          AbsProj.isPendingProjBorrows, AbsProj.pendingProjBorrowsSlotData?]
      rw [heq]; exact .nil
  pendRegionsNodup ℓ := by
    simp only [State.pushAbsList, List.flatMap_append]
    have heq : (As.flatMap fun A =>
        (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro A hAs; rw [List.flatMap_eq_nil_iff]; intro p hp
      simp only [List.mem_filter, Bool.and_eq_true] at hp
      have := hno A hAs p hp.1; cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
    rw [heq, List.append_nil]; exact hwf.pendRegionsNodup ℓ
  loanNoRefInRef A hA ℓ τ R hp := by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.loanNoRefInRef A hΩ ℓ τ R hp
    · have := hno A hAs _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this

private theorem projOutput_projs_not_projBorrows_np {Ω : State} {τ : Ty} {v_o : Val}
    {A_o : RegionVar → List Val × List AbsProj} (ho : ProjOutput Ω τ v_o A_o) :
    ∀ ρ q, q ∈ (A_o ρ).2 → q.isProjBorrows = Bool.false := by
  induction ho with
  | symbolic | shared | «mut» => intro _ _ h; nomatch h
  | sharedUnfold _ _ _ _ _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => intro ρ q h; exact (List.mem_append.mp h).elim (ih₀ ρ q) (ih₁ ρ q)
  | symProj =>
    intro _ q h; dsimp only at h; split at h
    · simp only [List.mem_singleton] at h; subst h; rfl
    · nomatch h

private theorem projOutputNested_projs_not_projBorrows_np {Ω : State} {τ : Ty} {v_o : Val}
    {A_o : RegionVar → List Val × List AbsProj} {P_o : RegionVar → List AbsProj}
    (ho : ProjOutputNested Ω τ v_o A_o P_o) :
    (∀ ρ q, q ∈ (A_o ρ).2 → q.isProjBorrows = Bool.false) ∧
    (∀ ρ q, q ∈ P_o ρ → q.isProjBorrows = Bool.false) := by
  induction ho with
  | base hb => exact ⟨projOutput_projs_not_projBorrows_np hb, fun _ _ h => nomatch h⟩
  | pair _ _ _ ih₀ ih₁ =>
    exact ⟨fun ρ q h => (List.mem_append.mp h).elim (ih₀.1 ρ q) (ih₁.1 ρ q),
           fun ρ q h => (List.mem_append.mp h).elim (ih₀.2 ρ q) (ih₁.2 ρ q)⟩
  | refMutNested =>
    refine ⟨fun _ q h => ?_, fun _ q h => ?_⟩ <;> (
      dsimp only at h; split at h
      · simp only [List.mem_singleton] at h; subst h; rfl
      · nomatch h)

/-- State well-formedness & `ExtSymCtxPin` preservation on `Ω_n.pushAbsList As_panic`
    for Stage 1a/1b unwind-edge calls (`InstSigPanic.mk` and `InstSigPanic.mkNested`). -/
theorem callSymbolicNestedPanic_wf_and_pin {Eff : LeanDev.ITree.Effect}
    {Ω₀ Ω_n Ω_abs Ω' : State} {ρ₀ : SemEnv Eff} {fd : FunDecl} {args : List Operand} {argVals : List Val}
    {As_ok As_panic : List RegionAbs} {v_out v_p : Val} {dest : Place} {h : Hole} {u : Unnamed}
    {S_sym_ext S_sym : SymCtx} (hwf₀ : NestedReorgBaseWF Ω₀ ρ₀) (hpin₀ : ExtSymCtxPin S_sym_ext S_sym Ω₀)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst_ok : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As_ok v_out)
    (hinst_panic : InstSigPanic Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As_panic)
    (hndReg : fd.regions.Nodup)
    (hparams_regs : ∀ τ ∈ fd.params.map Prod.snd, ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ fd.regions)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hparams_noRef : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
      ∀ τ ∈ fd.params.map Prod.snd, τ.noRefInRef = Bool.true)
    (habs : Ω_abs = Ω_n.pushAbsList As_ok) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none) :
    let Ω_p := Ω_n.pushAbsList As_panic
    PartialStateWF Ω_p ∧ Ω_p.UniqueLoanShr ∧ Ω_p.LoanShrClean ∧
    Ω_p.EnvBorrowsHaveLoan ∧ Ω_p.SharedLoansBorrowsHaveLoan ∧
    StateProjWF Ω_p ∧ Ω_p.WaitsOnWF ∧ Ω_p.PendingProjWF ∧ Ω_p.PendingProjSlotWF ∧
    (∀ A ∈ Ω_p.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true) ∧
    Ω_p.StaticRegionsWF ∧ ExtSymCtxPin S_sym_ext S_sym Ω_p := by
  intro Ω_p
  let paramTys := fd.params.map Prod.snd
  have hΩ_n := EvalArgs.preserves_partialWF_nl hwf₀.wf hargs
  obtain ⟨hall_n, hu_n, hclean_n, _⟩ :=
    hargs.preserves_loanShr hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr hwf₀.loanShrClean
  obtain ⟨hebor_n, hsbor_n, _, _⟩ := hargs.preserves_borrowsHaveLoan hwf₀.uniqueLoanShr
    hwf₀.envBorrowsHaveLoan hwf₀.sharedLoansBorrowsHaveLoan
  have hwaits_n := EvalArgs.preserves_waitsOnWF_nl hargs hwf₀.waitsOnWF
  have hpend_n := EvalArgs.preserves_pendingProjWF_nl hargs hwf₀.pendingProjWF
  have habs_n_eq : Ω_n.abs = Ω₀.abs := by
    have hop_abs : ∀ {Ω_a Ω_b : State} {op : Operand} {v : Val}, EvalOp .llbcSharp Ω_a op v Ω_b → Ω_b.abs = Ω_a.abs := by
      intro _ _ _ _ hop; induction hop with
      | copy _ _ | const _ => rfl | sumLeft _ ih0 | sumRight _ ih0 => exact ih0 | pair _ _ _ ih0 ih1 => exact ih1.trans ih0
      | move hr _ _ hu => exact State.update_abs_eq_of_not_insideAbs (hr.insideAbs_false_of_ne_imm (by decide)) hu
    have hgo : ∀ {Ω_a Ω_b : State} {ops : List Operand} {vs : List Val}, EvalArgs .llbcSharp Ω_a ops vs Ω_b → Ω_b.abs = Ω_a.abs := by
      intro _ _ _ _ ha; induction ha with | nil _ => rfl | cons hop _ ih => exact ih.trans (hop_abs hop)
    exact hgo hargs
  have hargs_bm : ∀ ℓ, (∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true) →
      ¬ Ω_n.containsLoanShr ℓ ∧ IsZeroOf (Val.countBorrowMut ℓ) Ω_n ∧
      (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1 := by
    intro ℓ ⟨v, hv, hvb⟩
    have hpos : 1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum := by
      have hvp := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hvb
      have hsum_go : ∀ (ys : List Val), v ∈ ys → 1 ≤ (ys.map (Val.countBorrowMut ℓ)).sum := by
        intro ys hmem; induction ys with
        | nil => nomatch hmem
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | htl
          · omega
          · have := ih htl; omega
      exact hsum_go argVals hv
    have hinv := EvalArgs.borrowMut_inv_cw_nl hwf₀.wf hargs ℓ
    rcases hinv.1 with ⟨hz, hle⟩ | ⟨_, hz0⟩
    · exact ⟨fun hs => hinv.2 hpos hs, hz, hle⟩
    · omega
  have hfresh_static : ∀ (ids : List AbsId),
      let sid := max (Ω_n.abs.foldl (fun m A => max m A.absId) 0) (ids.foldl (fun m x => max m x) 0) + 1
      sid ∉ ids ∧ Ω_n.FreshAbsId sid := fun ids =>
    ⟨fun hm => absurd (Nat.le_trans (by simpa using (foldl_max_ge_np id ids 0).2 _ hm) (Nat.le_max_right _ _))
        (Nat.not_succ_le_self _),
     fun ⟨A, hA, hAid⟩ => absurd
        (Nat.le_trans (hAid ▸ (foldl_max_ge_np RegionAbs.absId Ω_n.abs 0).2 A hA) (Nat.le_max_left _ _))
        (Nat.not_succ_le_self _)⟩
  have hsynth_ex :
      ∃ (As_synth_mk : List RegionAbs) (staticId_s : AbsId) (staticVals_s : List Val),
        let As_synth := As_synth_mk ++ mkStaticOutAbs staticId_s staticVals_s
        InstSig Ω_n fd.regions paramTys argVals fd.retTy As_synth v_out ∧
        wellShapedNested2Sig fd.regions paramTys fd.retTy = Bool.true ∧
        (nestedInnerRegionsOf fd.regions paramTys fd.retTy ≠ [] →
          paramTys.all Ty.noNestedMutInSum = Bool.true) ∧
        List.Forall₂ (fun A_p A_s => A_p.absId = A_s.absId ∧
          ∃ vals_extra projs_extra, A_s.vals = A_p.vals ++ vals_extra ∧
            A_s.projs = A_p.projs ++ projs_extra ∧
            (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false)) As_panic As_synth_mk := by
    by_cases hne : nestedInnerRegionsOf fd.regions paramTys fd.retTy = []
    · obtain ⟨absIds, A_in, noPureShr, hlen, hnd, hfresh_ids, htyped, hin, hshrValid,
          hpart, hnoSt, hpShape, hrShape, hAs_p_eq⟩ := InstSigPanic.abs_spec hinst_panic hne
      obtain ⟨_, _, A_out_ok, _, _, _, _, _, _, _, hout_ok, _, hdisjOut_ok, _, hopaqueRet_ok,
          _, _, _, _, _, _⟩ := InstSig.abs_spec hinst_ok hne
      have hself : hasSelfNestedMutTys paramTys fd.retTy = Bool.false := by
        rcases hinst_ok with ⟨_, _, _, _, _, _, _, _, _, _, _, hs, _⟩ | ⟨hne', _⟩
        · exact hs
        · exact False.elim (hne' hne)
      obtain ⟨hstaticDisj_s, hstaticFresh_s⟩ := hfresh_static absIds
      have hws2 : wellShapedNested2Sig fd.regions paramTys fd.retTy = Bool.true := by
        dsimp only [wellShapedNested2Sig]; rw [hne]; rfl
      refine ⟨(absIds.zip fd.regions).map (fun (id, ρ) =>
          { absId := id, regions := [ρ], vals := (A_in ρ).1 ++ (A_out_ok ρ).1,
            projs := (A_in ρ).2 ++ (A_out_ok ρ).2, noPureShr := noPureShr }),
        _, (A_out_ok staticRegion).1,
        InstSig.mk hlen hnd hfresh_ids htyped hin hout_ok hshrValid hdisjOut_ok hpart hopaqueRet_ok
          hne hself noPureShr _ hstaticDisj_s hstaticFresh_s hnoSt hpShape hrShape,
        hws2, (fun hne' => absurd hne hne'), ?_⟩
      rw [hAs_p_eq]
      have hout_npb := projOutput_projs_not_projBorrows_np hout_ok
      have hgo : ∀ (zs : List (AbsId × RegionVar)),
          List.Forall₂ (fun (A_p A_s : RegionAbs) => A_p.absId = A_s.absId ∧
            ∃ vals_extra projs_extra, A_s.vals = A_p.vals ++ vals_extra ∧
              A_s.projs = A_p.projs ++ projs_extra ∧ (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false))
          (zs.map fun (id, ρ) =>
            { absId := id, regions := [ρ], vals := (A_in ρ).1, projs := (A_in ρ).2, noPureShr := noPureShr })
          (zs.map fun (id, ρ) =>
            { absId := id, regions := [ρ], vals := (A_in ρ).1 ++ (A_out_ok ρ).1,
              projs := (A_in ρ).2 ++ (A_out_ok ρ).2, noPureShr := noPureShr }) := by
        intro zs; induction zs with
        | nil => exact .nil
        | cons p zs ih => exact .cons ⟨rfl, (A_out_ok p.2).1, (A_out_ok p.2).2, rfl, rfl, hout_npb p.2⟩ ih
      exact hgo (absIds.zip fd.regions)
    · obtain ⟨absIds, pipeIds, A_in, A_in_dir, A_in_nest, P_in, pipeChildTys, noPureShr,
          hself, hndR_p, hlenA, hlenP, hnd_ids, hfresh_ids, htyped, hin, hA_in_vals,
          hshrValid, hpart, hws2, hord, hnoSt, hpShape, hrShape, hAs_p_eq⟩ :=
        InstSigPanic.abs_nested_spec hinst_panic hne
      obtain ⟨_, _, _, A_out_ok, _, _, _, P_out_ok, _, _, _, _, _, _, _, _, _, _,
          _, _, _, hout_ok, _, hdisjOut_ok, _, hopaqueRet_ok, _, _, _, _, _, _, _, _⟩ :=
        InstSig.abs_nested_spec hinst_ok hne
      obtain ⟨hstaticDisj_s, hstaticFresh_s⟩ := hfresh_static (absIds ++ pipeIds)
      have hnsum_p : paramTys.all Ty.noNestedMutInSum = Bool.true :=
        List.all_eq_true.mpr (wellShapedNested2Sig_params_noNestedMutInSum hne hws2)
      refine ⟨buildNestedAbsList fd.regions (nestedInnerRegionsOf fd.regions paramTys fd.retTy) absIds pipeIds
          (outerRegionsOfInnerTys paramTys fd.retTy) (fun _ => []) (fun ρ => P_in ρ ++ P_out_ok ρ)
          (fun ρ => (A_in ρ).1 ++ (A_out_ok ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out_ok ρ).2)
          pipeChildTys (fun _ _ => []) noPureShr,
        _, (A_out_ok staticRegion).1,
        InstSig.mkNested hne hself hndR_p hlenA hlenP hnd_ids hfresh_ids htyped hin hA_in_vals
          hout_ok hshrValid hdisjOut_ok hpart hopaqueRet_ok hws2 hord
          pipeChildTys (fun _ _ => []) noPureShr _ hstaticDisj_s hstaticFresh_s hnoSt hpShape hrShape,
        hws2, (fun _ => hnsum_p), ?_⟩
      rw [hAs_p_eq]
      obtain ⟨hout_npb_main, hout_npb_pipe⟩ := projOutputNested_projs_not_projBorrows_np hout_ok
      let mkStep : (RegionVar → List AbsProj) → (RegionVar → List Val) → (RegionVar → List AbsProj) →
          RegionVar → List RegionAbs := fun pProjs mVals mProjs ρ =>
        let ni := nestedInnerRegionsOf fd.regions paramTys fd.retTy
        let oo := outerRegionsOfInnerTys paramTys fd.retTy
        let id_main := (lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0
        if ni.contains ρ then
          let id_pipe := (lookupRegionAbsId? (pipeIds.zip ni) ρ).getD 0
          [ { absId := id_pipe, regions := [ρ], vals := [], projs := pProjs ρ,
              waitsOn := (oo ρ).filterMap (lookupRegionAbsId? (absIds.zip fd.regions)),
              edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
            { absId := id_main, regions := [ρ], vals := mVals ρ, projs := mProjs ρ,
              waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr } ]
        else
          [ { absId := id_main, regions := [ρ], vals := mVals ρ, projs := mProjs ρ, waitsOn := [],
              edgeOutTys := (ni.filter (fun r_in => (oo r_in).contains ρ)).filterMap fun r_in =>
                (lookupRegionAbsId? (pipeIds.zip ni) r_in).map fun id_pipe => (id_pipe, ([] : List DataTy)),
              noPureShr := noPureShr } ]
      have hgo : ∀ (rs : List RegionVar), List.Forall₂ (fun (A_p A_s : RegionAbs) =>
          A_p.absId = A_s.absId ∧ ∃ vals_extra projs_extra, A_s.vals = A_p.vals ++ vals_extra ∧
            A_s.projs = A_p.projs ++ projs_extra ∧ (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false))
        (rs.flatMap (mkStep P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)))
        (rs.flatMap (mkStep (fun ρ => P_in ρ ++ P_out_ok ρ) (fun ρ => (A_in ρ).1 ++ (A_out_ok ρ).1)
          (fun ρ => (A_in ρ).2 ++ (A_out_ok ρ).2))) := by
        intro rs; induction rs with
        | nil => exact .nil
        | cons ρ rs ih =>
          simp only [List.flatMap_cons, mkStep]; split
          · exact List.Forall₂.append (.cons ⟨rfl, [], P_out_ok ρ, rfl, rfl, hout_npb_pipe ρ⟩
              (.cons ⟨rfl, (A_out_ok ρ).1, (A_out_ok ρ).2, rfl, rfl, hout_npb_main ρ⟩ .nil)) ih
          · exact List.Forall₂.append (.cons ⟨rfl, (A_out_ok ρ).1, (A_out_ok ρ).2, rfl, rfl, hout_npb_main ρ⟩ .nil) ih
      exact hgo fd.regions
  obtain ⟨As_synth_mk, staticId_s, staticVals_s, hinst_synth, hws2, hnsum, hAs_pair⟩ := hsynth_ex
  let As_synth := As_synth_mk ++ mkStaticOutAbs staticId_s staticVals_s
  let Ω_s := Ω_n.pushAbsList As_synth
  have henv_s_abs : Ω_s.env = Ω_abs.env := by rw [habs]; rfl
  have hnotAbs : h.insideAbs = Bool.false := hres.insideAbs_false_of_ne_imm (by decide)
  have hres_s : ResolvePlace Ω_s .mut dest h := resolvePlace_congr_env_of_ne_imm_np henv_s_abs hres (by decide)
  have hlook_s : Ω_s.lookup h = some v_p := (lookup_congr_env_of_not_insideAbs_np henv_s_abs hnotAbs).trans hlook
  let Ω'_s : State := { env := Ω'.env, abs := Ω_s.abs }
  have hupd_s : Ω_s.update h v_out = some Ω'_s := update_congr_env_of_not_insideAbs_np henv_s_abs hnotAbs hupd
  have hfresh_s : Ω'_s (.unnamed u) = none := hfresh
  have ⟨hΩ_sfin, hu_sfin, hclean_sfin, _, _, hproj_sfin, _, _, _, habs_nr_sfin, _⟩ :=
    callSymbolic_full_wf_nl hwf₀.wf hwf₀.uniqueLoanShr hwf₀.loanShrClean hwf₀.envBorrowsHaveLoan
      hwf₀.sharedLoansBorrowsHaveLoan hwf₀.projWF hwf₀.waitsOnWF hwf₀.pendingProjWF
      hwf₀.pendingProjSlotWF hwf₀.absNoNestedRef hargs hinst_synth hndReg hret_regs
      hws2 hparams_noRef hnsum rfl hres_s hlook_s hupd_s hfresh_s
  have hpin_sfin : ExtSymCtxPin S_sym_ext S_sym (Ω'_s.set (.unnamed u) v_p) :=
    extSymCtxPin_of_callSymbolic_nl hwf₀.wf hargs hinst_synth hnsum rfl hres_s hlook_s hupd_s
      hΩ_sfin.allUniqueAbs hpin₀ (fun _ _ => rfl)
  have hall_s : Ω_s.AllUniqueAbs := hΩ_sfin.allUniqueAbs
  have huniq_s : h.UniqueAbsIn Ω_s := hall_s.uniqueAbsIn h
  have hnotShr : h.insideSharedValue = Bool.false := hres_s.insideSharedValue_false_of_ne_imm (by decide)
  have hsym_s : Ω_s.UniqueSym := fun σ => by
    rw [atMostOneSym_iff]
    exact atMostOneOf_of_sfin_np ((state_update_cnt_balance (valStepAdditive_countSym σ) hlook_s hupd_s huniq_s).1 hnotAbs)
      hfresh_s ((atMostOneSym_iff).mp (hΩ_sfin.uniqueSym σ))
  have hlm_s : Ω_s.UniqueLoanMut := fun ℓ => by
    rw [atMostOneLoanMut_iff]
    exact atMostOneOf_of_sfin_np ((state_update_cnt_balance (valStepAdditive_countLoanMut ℓ) hlook_s hupd_s huniq_s).1 hnotAbs)
      hfresh_s ((atMostOneLoanMut_iff).mp (hΩ_sfin.uniqueLoanMut ℓ))
  have hbm_s : Ω_s.UniqueBorrowMut := fun ℓ => by
    rw [atMostOneBorrowMut_iff]
    exact atMostOneOf_of_sfin_np ((state_update_cnt_balance (valStepAdditive_countBorrowMut ℓ) hlook_s hupd_s huniq_s).1 hnotAbs)
      hfresh_s ((atMostOneBorrowMut_iff).mp (hΩ_sfin.uniqueBorrowMut ℓ))
  have hu_s : Ω_s.UniqueLoanShr := fun ℓ =>
    atMostOneOf_of_sfin_np ((state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook_s hupd_s huniq_s).1 hnotAbs)
      hfresh_s (hu_sfin ℓ)
  have hnoMix_s : Ω_s.NoMixedLoans := fun ℓ hshr => by
    have hshr_sfin : (Ω'_s.set (.unnamed u) v_p).containsLoanShr ℓ :=
      Classical.byContradiction fun hno =>
        isZeroOf_countLoanShr_iff.mp (isZeroOf_of_sfin_np
          ((state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook_s hupd_s huniq_s).1 hnotAbs)
          hfresh_s (isZeroOf_countLoanShr_iff.mpr hno)) hshr
    obtain ⟨hlm_f, hbm_f⟩ := hΩ_sfin.noMixedLoans ℓ hshr_sfin
    have hlm_iff : ∀ Ω_x : State, IsZeroOf (Val.countLoanMut ℓ) Ω_x ↔ ¬ Ω_x.containsLoanMut ℓ :=
      fun _ => isZeroOf_iff_not_exists fun v => by
        induction v with
        | loanMut ℓ' _ => simp only [Val.containsLoanMut, Val.countLoanMut]; cases ℓ == ℓ' <;> cases ℓ' == ℓ <;> simp_all
        | pair _ _ ih₀ ih₁ => simp only [Val.containsLoanMut, Val.countLoanMut, Bool.or_eq_true, ih₀, ih₁]; omega
        | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
        | _ => simp [Val.containsLoanMut, Val.countLoanMut]
    exact ⟨(hlm_iff Ω_s).mp (isZeroOf_of_sfin_np
        ((state_update_cnt_balance (valStepAdditive_countLoanMut ℓ) hlook_s hupd_s huniq_s).1 hnotAbs)
        hfresh_s ((hlm_iff _).mpr hlm_f)),
      isZeroOf_countBorrowMut_iff.mp (isZeroOf_of_sfin_np
        ((state_update_cnt_balance (valStepAdditive_countBorrowMut ℓ) hlook_s hupd_s huniq_s).1 hnotAbs)
        hfresh_s (isZeroOf_countBorrowMut_iff.mpr hbm_f))⟩
  have hshrt_s : Ω_s.SharedLoansTyped := fun ℓ =>
    let ⟨τ_ref, hzl, hzb⟩ := hΩ_sfin.sharedLoansTyped ℓ
    ⟨τ_ref,
      isZeroOf_of_sfin_np ((state_update_badLoanShrTy_balance ℓ τ_ref hlook_s hupd_s huniq_s (.inl hnotShr)).1 hnotAbs) hfresh_s hzl,
      isZeroOf_of_sfin_np ((state_update_hole_balance (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook_s hupd_s huniq_s).1 hnotAbs) hfresh_s hzb⟩
  have hΩ_s : PartialStateWF Ω_s :=
    ⟨hall_s, hnoMix_s, hsym_s, hlm_s, hbm_s,
      ⟨hΩ_n.noStackedLoanShr.1, hΩ_sfin.noStackedLoanShr.2⟩, hΩ_n.envIsEnvVal, hshrt_s⟩
  have hclean_s : Ω_s.LoanShrClean := ⟨hclean_n.1, hclean_sfin.2⟩
  have habs_nr_s : ∀ A ∈ Ω_s.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true := habs_nr_sfin
  have hAs_sub_full : ∀ A_p ∈ Ω_p.abs, ∃ B_s ∈ Ω_s.abs, A_p.absId = B_s.absId ∧
      ∃ ve pe', B_s.vals = A_p.vals ++ ve ∧ B_s.projs = A_p.projs ++ pe' ∧
        (∀ q ∈ pe', q.isProjBorrows = Bool.false) := by
    intro A_p hA_p; rcases List.mem_append.mp hA_p with hΩ | hAp
    · exact ⟨A_p, List.mem_append_left _ hΩ, rfl, [], [], by simp, by simp, fun _ h => nomatch h⟩
    · have hfa_mem_ve : ∀ {xs ys : List RegionAbs},
          List.Forall₂ (fun (A_p A_s : RegionAbs) => A_p.absId = A_s.absId ∧
            ∃ vals_extra projs_extra, A_s.vals = A_p.vals ++ vals_extra ∧
              A_s.projs = A_p.projs ++ projs_extra ∧ (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false)) xs ys →
          ∀ x ∈ xs, ∃ y ∈ ys, x.absId = y.absId ∧ ∃ ve pe',
            y.vals = x.vals ++ ve ∧ y.projs = x.projs ++ pe' ∧ (∀ q ∈ pe', q.isProjBorrows = Bool.false) := by
        intro xs ys hfa; induction hfa with
        | nil => intro _ hx; nomatch hx
        | @cons a b _ _ hab _ ih =>
          intro x hx; rcases List.mem_cons.mp hx with rfl | htl
          · exact ⟨b, .head _, hab⟩
          · obtain ⟨y, hy, hr⟩ := ih x htl; exact ⟨y, .tail _ hy, hr⟩
      obtain ⟨B_s, hBs_mk, hr⟩ := hfa_mem_ve hAs_pair A_p hAp
      exact ⟨B_s, List.mem_append_right _ (List.mem_append_left _ hBs_mk), hr⟩
  have hAs_sub_vals : ∀ A_p ∈ Ω_p.abs, ∃ A_s ∈ Ω_s.abs, A_p.absId = A_s.absId ∧
      (∀ w ∈ A_p.vals, w ∈ A_s.vals) ∧
      ∃ projs_extra, A_s.projs = A_p.projs ++ projs_extra ∧ (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false) :=
    fun A_p hA_p =>
      let ⟨B_s, hBs, hid, ve, pe', hve, hpe', hnpb⟩ := hAs_sub_full A_p hA_p
      ⟨B_s, hBs, hid, (fun w hw => hve ▸ List.mem_append_left _ hw), pe', hpe', hnpb⟩
  have habsSum_le : ∀ (cnt : Val → Nat), absSumCnt cnt Ω_p.abs ≤ absSumCnt cnt Ω_s.abs := fun cnt => by
    have h1 : ∀ {xs ys : List Val}, xs = xs → listSumCnt cnt xs ≤ listSumCnt cnt (xs ++ ys) := by
      intro xs ys _; simp only [listSumCnt, List.map_append, List.sum_append]; omega
    have h2 : ∀ {xs ys : List RegionAbs},
        List.Forall₂ (fun (A_p A_s : RegionAbs) =>
          A_p.absId = A_s.absId ∧
          ∃ vals_extra projs_extra, A_s.vals = A_p.vals ++ vals_extra ∧
            A_s.projs = A_p.projs ++ projs_extra ∧ (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false)) xs ys →
        absSumCnt cnt xs ≤ absSumCnt cnt ys := by
      intro xs ys hfa; induction hfa with
      | nil => exact Nat.le_refl _
      | @cons a b _ _ hab _ ih =>
        obtain ⟨_, ve, _, hve, _, _⟩ := hab
        simp only [absSumCnt, List.map_cons, List.sum_cons]
        have hhd : listSumCnt cnt a.vals ≤ listSumCnt cnt b.vals := by rw [hve]; exact h1 rfl
        dsimp only [absSumCnt] at ih; omega
    have hle_mk := h2 hAs_pair
    dsimp only [Ω_p, Ω_s, As_synth, State.pushAbsList, absSumCnt] at hle_mk ⊢
    simp only [List.map_append, List.sum_append]; omega
  have hall_p : Ω_p.AllUniqueAbs := by
    unfold State.AllUniqueAbs; simp only [Ω_p, State.pushAbsList, List.map_append]
    exact List.nodup_append.mpr ⟨hall_n, InstSigPanic.abs_nodup hinst_panic, fun aid h1 bid h2 heq => by
      subst heq; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp h2
      exact InstSigPanic.freshAbs hinst_panic A hA (List.mem_map.mp h1)⟩
  have hnoMix_p : Ω_p.NoMixedLoans := fun ℓ hshr => by
    have hshr_s : Ω_s.containsLoanShr ℓ := by
      rcases hshr with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
      · exact .inl ⟨id, w, hg, hc⟩
      · obtain ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        exact .inr ⟨A_s, hAs, List.any_eq_true.mpr ⟨w, hsub w hw, hcw⟩⟩
    obtain ⟨hlm_s, hbm_s⟩ := hΩ_s.noMixedLoans ℓ hshr_s
    refine ⟨fun hlm => hlm_s ?_, fun hbm => hbm_s ?_⟩
    · rcases hlm with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
      · exact .inl ⟨id, w, hg, hc⟩
      · obtain ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        exact .inr ⟨A_s, hAs, List.any_eq_true.mpr ⟨w, hsub w hw, hcw⟩⟩
    · rcases hbm with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
      · exact .inl ⟨id, w, hg, hc⟩
      · obtain ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        exact .inr ⟨A_s, hAs, List.any_eq_true.mpr ⟨w, hsub w hw, hcw⟩⟩
  have hsym_p : Ω_p.UniqueSym := fun σ => by
    rw [atMostOneSym_iff]
    exact atMostOneOf_mono_abs_le_np (Ω_s := Ω_s) rfl (habsSum_le _) ((atMostOneSym_iff).mp (hΩ_s.uniqueSym σ))
  have hlm_p : Ω_p.UniqueLoanMut := fun ℓ => by
    rw [atMostOneLoanMut_iff]
    exact atMostOneOf_mono_abs_le_np (Ω_s := Ω_s) rfl (habsSum_le _) ((atMostOneLoanMut_iff).mp (hΩ_s.uniqueLoanMut ℓ))
  have hbm_p : Ω_p.UniqueBorrowMut := fun ℓ => by
    rw [atMostOneBorrowMut_iff]
    exact atMostOneOf_mono_abs_le_np (Ω_s := Ω_s) rfl (habsSum_le _) ((atMostOneBorrowMut_iff).mp (hΩ_s.uniqueBorrowMut ℓ))
  have hnstk_p : Ω_p.NoStackedLoanShr :=
    ⟨hΩ_s.noStackedLoanShr.1, fun A hA w hw =>
      let ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA
      hΩ_s.noStackedLoanShr.2 A_s hAs w (hsub w hw)⟩
  have hshrt_p : Ω_p.SharedLoansTyped := fun ℓ =>
    let ⟨τ_ref, hzl, hzb⟩ := hΩ_s.sharedLoansTyped ℓ
    ⟨τ_ref, isZeroOf_mono_abs_le_np (Ω_s := Ω_s) rfl (habsSum_le _) hzl,
      isZeroOf_mono_abs_le_np (Ω_s := Ω_s) rfl (habsSum_le _) hzb⟩
  have hΩ_p : PartialStateWF Ω_p :=
    ⟨hall_p, hnoMix_p, hsym_p, hlm_p, hbm_p, hnstk_p, hΩ_s.envIsEnvVal, hshrt_p⟩
  have hu_p : Ω_p.UniqueLoanShr := fun ℓ => atMostOneOf_mono_abs_le_np (Ω_s := Ω_s) rfl (habsSum_le _) (hu_s ℓ)
  have hclean_p : Ω_p.LoanShrClean := isZeroOf_mono_abs_le_np (Ω_s := Ω_s) rfl (habsSum_le _) hclean_s
  have habs_nr_p : ∀ A ∈ Ω_p.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true :=
    fun A hA w hw => let ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA; habs_nr_s A_s hAs w (hsub w hw)
  obtain ⟨hebor_p, hsbor_p, _⟩ := hinst_panic.preserves_borrowsHaveLoan hebor_n hsbor_n
  have hacycReg : ∃ rRank : RegionVar → Nat,
      ∀ ρ ∈ nestedInnerRegionsOf fd.regions paramTys fd.retTy,
        ∀ ρ' ∈ outerRegionsOfInnerTys paramTys fd.retTy ρ, ρ' ∈ fd.regions → rRank ρ' < rRank ρ := by
    refine ⟨fun ρ => if (nestedInnerRegionsOf fd.regions paramTys fd.retTy).contains ρ then 1 else 0, ?_⟩
    intro ρ hρ ρ' hρ' _
    have hne_ni : nestedInnerRegionsOf fd.regions paramTys fd.retTy ≠ [] := fun h0 => nomatch (h0 ▸ hρ : ρ ∈ [])
    have hno := (wellShapedNested2Sig_outer_closed hne_ni hws2 hρ ρ' hρ').2
    have hno' : ρ' ∉ nestedInnerRegionsOf fd.regions paramTys fd.retTy := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at hno; nomatch hno
    simp [hρ, hno']
  have hwaits_p : Ω_p.WaitsOnWF := hinst_panic.preserves_waitsOnWF hwaits_n hacycReg
  have hpend_p : Ω_p.PendingProjWF := hinst_panic.preserves_pendingProjWF hpend_n hparams_regs
  have hslot_n : Ω_n.PendingProjSlotWF := hwf₀.pendingProjSlotWF.of_abs_projs_eq (by rw [habs_n_eq])
  have hslot_p : Ω_p.PendingProjSlotWF := by
    by_cases hni : nestedInnerRegionsOf fd.regions paramTys fd.retTy = []
    · obtain ⟨absIds, A_in, noPureShr, _, _, _, _, hin, _, _, _, _, _, hAs_p_eq⟩ := InstSigPanic.abs_spec hinst_panic hni
      refine pendingProjSlotWF_pushAbsList_no_pending_np hslot_n fun A hA p hp => ?_
      rw [hAs_p_eq] at hA; obtain ⟨⟨_, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hA
      obtain ⟨_, _, rfl, _⟩ := ProjInputs.projs_in_abs (hin ρ (List.of_mem_zip hmem).2) p hp; rfl
    · exact hinst_panic.preserves_pendingProjSlotWF hpend_n hslot_n (hparams_noRef hni)
        (fun ℓ => by
          by_cases harg : ∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true
          · exact (hargs_bm ℓ harg).2.2
          · have hz : (argVals.map (Val.countBorrowMut ℓ)).sum = 0 := by
              have hgo0 : ∀ (ys : List Val), (¬ ∃ v ∈ ys, v.containsBorrowMut ℓ = Bool.true) →
                  (ys.map (Val.countBorrowMut ℓ)).sum = 0 := by
                intro ys hno; induction ys with
                | nil => rfl
                | cons v vs ih =>
                  have hv : v.countBorrowMut ℓ = 0 := by
                    cases hc : v.countBorrowMut ℓ with
                    | zero => rfl
                    | succ k => exact False.elim (hno ⟨v, .head _,
                        Val.containsBorrowMut_iff_countBorrowMut_pos.mpr (by rw [hc]; omega)⟩)
                  simp [hv, ih fun ⟨w, hw, hwb⟩ => hno ⟨w, .tail _ hw, hwb⟩]
              exact hgo0 argVals harg
            simpa [listSumCnt] using (by omega : (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1))
        (fun ℓ harg B hB => by
          have hz := (hargs_bm ℓ harg).2.1
          exact Bool.eq_false_iff.mpr fun htrue => by
            obtain ⟨w, hw, hwb⟩ := List.any_eq_true.mp htrue
            have h1 := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hwb
            have h2 : w.countBorrowMut ℓ = 0 := by
              have hgo_l : ∀ (ws : List Val), listSumCnt (Val.countBorrowMut ℓ) ws = 0 → w ∈ ws → w.countBorrowMut ℓ = 0 := by
                intro ws hl0 hmw; induction ws with
                | nil => nomatch hmw
                | cons x xs ihx =>
                  simp only [listSumCnt, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hl0
                  exact (List.mem_cons.mp hmw).elim (fun e => e ▸ hl0.1) (ihx hl0.2)
              have hgo_a : ∀ (Bs : List RegionAbs), absSumCnt (Val.countBorrowMut ℓ) Bs = 0 → B ∈ Bs → w.countBorrowMut ℓ = 0 := by
                intro Bs hb0 hmB; induction Bs with
                | nil => nomatch hmB
                | cons C Cs ih =>
                  simp only [absSumCnt, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hb0
                  rcases List.mem_cons.mp hmB with rfl | htl
                  · exact hgo_l B.vals hb0.1 hw
                  · exact ih hb0.2 htl
              exact hgo_a Ω_n.abs hz.2 hB
            omega)
  have hstatic_p : Ω_p.StaticRegionsWF :=
    hinst_panic.preserves_staticRegionsWF (hargs.preserves_staticRegionsWF hwf₀.staticRegionsWF)
  let Ω_sfin := Ω'_s.set (.unnamed u) v_p
  have habs_sfin : Ω_sfin.abs = Ω_s.abs := rfl
  obtain ⟨id₀, v_r, v_r', _, hid₀_s, hvl_r, hvu_r, hΩ'_s_set⟩ :=
    id_lookup_update_of_insideAbs_false hnotAbs hlook_s hupd_s
  have hid₀_ne_u : id₀ ≠ .unnamed u := fun heq => by
    subst heq; have hf' : (Ω_s.set (.unnamed u) v_r') (.unnamed u) = none := hΩ'_s_set ▸ hfresh_s
    rw [State.set_self] at hf'; nomatch hf'
  have hu_s_none : Ω_s (.unnamed u) = none := by
    have hf' : (Ω_s.set id₀ v_r') (.unnamed u) = none := hΩ'_s_set ▸ hfresh_s
    rw [State.set_ne _ _ (Ne.symm hid₀_ne_u)] at hf'; exact hf'
  have hval_upd_sym := val_update_preserves_sym_or_lookup_np hvl_r hvu_r
  have henv_to_sfin : ∀ id v, Ω_p id = some v →
      (id ≠ id₀ ∧ Ω_sfin id = some v) ∨
      (id = id₀ ∧ v = v_r ∧ Ω_sfin id₀ = some v_r' ∧ Ω_sfin (.unnamed u) = some v_p) := by
    intro id v hg; have hg_s : Ω_s id = some v := hg
    by_cases he : id = id₀
    · subst he; rw [hid₀_s] at hg_s; cases hg_s
      refine .inr ⟨rfl, rfl, ?_, State.set_self _ _ _⟩
      rw [State.set_ne _ _ hid₀_ne_u, hΩ'_s_set, State.set_self]
    · refine .inl ⟨he, ?_⟩
      have hne_u : id ≠ .unnamed u := fun hu => by subst hu; rw [hu_s_none] at hg_s; nomatch hg_s
      rw [State.set_ne _ _ hne_u, hΩ'_s_set, State.set_ne _ _ he]; exact hg_s
  have hsymB_p_to_sfin : ∀ σ, σ ∈ stateValSymBs Ω_p → σ ∈ stateValSymBs Ω_sfin := by
    intro σ hmem; rw [mem_stateValSymBs_iff] at hmem ⊢
    rcases hmem with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · rcases henv_to_sfin id v hg with ⟨_, hgs⟩ | ⟨rfl, rfl, hgr', hgu⟩
      · exact .inl ⟨id, v, hgs, hc⟩
      · exact (hval_upd_sym.1 σ hc).elim (fun hc' => .inl ⟨id, v_r', hgr', hc'⟩) (fun hcu => .inl ⟨.unnamed u, v_p, hgu, hcu⟩)
    · obtain ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA; exact .inr ⟨A_s, habs_sfin ▸ hAs, w, hsub w hw, hc⟩
  have hsymBTy_p_to_sfin : ∀ σ τ, StateSymBType Ω_p σ τ → StateSymBType Ω_sfin σ τ := by
    intro σ τ hst; rcases hst with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · rcases henv_to_sfin id v hg with ⟨_, hgs⟩ | ⟨rfl, rfl, hgr', hgu⟩
      · exact .inl ⟨id, v, hgs, hc⟩
      · exact (hval_upd_sym.2.1 σ τ hc).elim (fun hc' => .inl ⟨id, v_r', hgr', hc'⟩) (fun hcu => .inl ⟨.unnamed u, v_p, hgu, hcu⟩)
    · obtain ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA; exact .inr ⟨A_s, habs_sfin ▸ hAs, w, hsub w hw, hc⟩
  have hvalsSym_p_to_sfin : ∀ σ, Ω_p.containsValsSym σ → Ω_sfin.containsValsSym σ := by
    intro σ hcs; rcases hcs with ⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩
    · rcases henv_to_sfin id v hg with ⟨_, hgs⟩ | ⟨rfl, rfl, hgr', hgu⟩
      · exact .inl ⟨id, v, hgs, hc⟩
      · exact (hval_upd_sym.2.2 σ hc).elim (fun hc' => .inl ⟨id, v_r', hgr', hc'⟩) (fun hcu => .inl ⟨.unnamed u, v_p, hgu, hcu⟩)
    · obtain ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA
      obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
      exact .inr ⟨A_s, habs_sfin ▸ hAs, List.any_eq_true.mpr ⟨w, hsub w hw, hcw⟩⟩
  have hproj_p : StateProjWF Ω_p := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨B_s, hBs, _, ve, pe', hve, hpe', _⟩ := hAs_sub_full A hA
      have hlm_sub : List.Sublist (A.loansMutData.map fun p => (SlotKey.loan p.1, p.2))
          (B_s.loansMutData.map fun p => (SlotKey.loan p.1, p.2)) := by
        dsimp only [RegionAbs.loansMutData]; rw [hve, List.flatMap_append, List.map_append]; exact List.sublist_append_left _ _
      have hpl_sub : A.projLoansData.Sublist B_s.projLoansData := by
        dsimp only [RegionAbs.projLoansData]; rw [hpe', List.filterMap_append]; exact List.sublist_append_left _ _
      exact (hlm_sub.append hpl_sub).nodup (hproj_sfin.inSlotNodup B_s (habs_sfin ▸ hBs))
    · intro A hA
      obtain ⟨B_s, hBs, _, ve, pe', hve, hpe', hnpb'⟩ := hAs_sub_full A hA
      have hpb_eq : B_s.projBorrowsData = A.projBorrowsData := by
        dsimp only [RegionAbs.projBorrowsData]; rw [hpe', List.filterMap_append]
        have hnil : pe'.filterMap AbsProj.projBorrowsSlotData? = [] := by
          rw [List.filterMap_eq_nil_iff]; intro q hq
          have h := hnpb' q hq; cases q <;> simp [AbsProj.isProjBorrows, AbsProj.projBorrowsSlotData?] at h ⊢
        rw [hnil, List.append_nil]
      have hbm_sub : List.Sublist (A.borrowsMutData.map fun p => (SlotKey.loan p.1, p.2))
          (B_s.borrowsMutData.map fun p => (SlotKey.loan p.1, p.2)) := by
        dsimp only [RegionAbs.borrowsMutData]; rw [hve, List.flatMap_append, List.map_append]; exact List.sublist_append_left _ _
      have hout_sub : A.outSlotData.Sublist B_s.outSlotData := by
        dsimp only [RegionAbs.outSlotData]; rw [hpb_eq]; exact hbm_sub.append (List.Sublist.refl _)
      exact hout_sub.nodup (hproj_sfin.outSlotNodup B_s (habs_sfin ▸ hBs))
    · intro A hA σ τ R hpb hmem_p
      obtain ⟨A_s, hAs, _, _, pe, hpe, _⟩ := hAs_sub_vals A hA
      exact hproj_sfin.noProjBorrowsInValSymBs A_s (habs_sfin ▸ hAs) σ τ R (hpe ▸ List.mem_append_left _ hpb) (hsymB_p_to_sfin σ hmem_p)
    · intro A hA σ τ hst τ' R hpl
      obtain ⟨A_s, hAs, _, _, pe, hpe, _⟩ := hAs_sub_vals A hA
      exact hproj_sfin.projLoansEqUpToRegions A_s (habs_sfin ▸ hAs) σ τ (hsymBTy_p_to_sfin σ τ hst) τ' R (hpe ▸ List.mem_append_left _ hpl)
    · intro A hA σ τ hst τ' R hpl
      obtain ⟨A_s, hAs, _, _, pe, hpe, _⟩ := hAs_sub_vals A hA
      exact hproj_sfin.projLoansRefRegionMatch A_s (habs_sfin ▸ hAs) σ τ (hsymBTy_p_to_sfin σ τ hst) τ' R (hpe ▸ List.mem_append_left _ hpl)
    · intro σ τ hst; exact hproj_sfin.noRefInRef σ τ (hsymBTy_p_to_sfin σ τ hst)
    · intro σ
      let f_pl : RegionAbs → List RegionVar := fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions
      have hfa_sub : ∀ {xs ys : List RegionAbs},
          List.Forall₂ (fun (A_p A_s : RegionAbs) => A_p.absId = A_s.absId ∧
            ∃ vals_extra projs_extra, A_s.vals = A_p.vals ++ vals_extra ∧
              A_s.projs = A_p.projs ++ projs_extra ∧ (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false)) xs ys →
          List.Sublist (xs.flatMap f_pl) (ys.flatMap f_pl) := by
        intro xs ys hfa; induction hfa with
        | nil => exact .slnil
        | @cons a b _ _ hab _ ih =>
          obtain ⟨_, _, pe, _, hpe, _⟩ := hab; simp only [List.flatMap_cons]
          have hhd : List.Sublist (f_pl a) (f_pl b) := by
            dsimp only [f_pl]; rw [hpe, List.filter_append, List.flatMap_append]; exact List.sublist_append_left _ _
          exact hhd.append ih
      have hsub_all : List.Sublist (Ω_p.abs.flatMap f_pl) (Ω_sfin.abs.flatMap f_pl) := by
        change List.Sublist ((Ω_n.abs ++ As_panic).flatMap f_pl)
          ((Ω_n.abs ++ (As_synth_mk ++ mkStaticOutAbs staticId_s staticVals_s)).flatMap f_pl)
        simp only [List.flatMap_append]
        exact (List.Sublist.refl _).append ((hfa_sub hAs_pair).trans (List.sublist_append_left _ _))
      exact hsub_all.nodup (hproj_sfin.projLoanRegionsNodup σ)
  have hpin_p : ExtSymCtxPin S_sym_ext S_sym Ω_p := by
    intro σ sr hσ_ext
    obtain ⟨⟨A_pb, hA_pb, τ_pb, R_pb, hmem_pb⟩, _, _, hS_σ⟩ := hpin₀ σ sr hσ_ext
    obtain ⟨_, hno_pl_sfin, hno_vals_sfin, _⟩ := hpin_sfin σ sr hσ_ext
    refine ⟨⟨A_pb, List.mem_append_left _ (habs_n_eq ▸ hA_pb), τ_pb, R_pb, hmem_pb⟩, ?_,
      fun hcv => hno_vals_sfin (hvalsSym_p_to_sfin σ hcv), hS_σ⟩
    intro A hA q hq hpl
    obtain ⟨A_s, hAs, _, _, pe, hpe, _⟩ := hAs_sub_vals A hA
    exact hno_pl_sfin A_s (habs_sfin ▸ hAs) q (hpe ▸ List.mem_append_left _ hq) hpl
  exact ⟨hΩ_p, hu_p, hclean_p, hebor_p, hsbor_p, hproj_p, hwaits_p, hpend_p, hslot_p,
    habs_nr_p, hstatic_p, hpin_p⟩

end NestedPanicWFAndPin

section FlatPanicPostInstall

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_bm_nil_of_hasNonStaticMutBorrows_false_np
    {Ω : State} {r : RegionVar} (hr_ns : r ≠ staticRegion)
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω r v τ vals projs) (hnoMut : τ.hasNonStaticMutBorrows = Bool.false) :
    vals.flatMap Val.activeBorrowsMutData = [] := by
  induction h with
  | ignore | symProj | shared => rfl
  | sharedOpaque => split <;> rfl
  | @sharedNested ℓ' ρ_b _ τ_in _ _ _ _ hunf _ _ hinner _ =>
    have h1 : (if r == ρ_b then [Val.borrowShr ℓ' τ_in] else []).flatMap Val.activeBorrowsMutData = [] := by split <;> rfl
    rw [List.flatMap_append, h1, ProjInput.activeBorrowsMutData_eq_nil_of_hasMutBorrows_false hinner (Ty.canUnfoldShared_hasMutBorrows_false hunf)]; rfl
  | «mut» => simp [Ty.hasNonStaticMutBorrows, bne_iff_ne.mpr hr_ns] at hnoMut
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnoMut
    simp [List.flatMap_append, ih₀ hnoMut.1, ih₁ hnoMut.2]
  | sumLeft _ _ _ ih => simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnoMut; exact ih hnoMut.1
  | sumRight _ _ _ ih => simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnoMut; exact ih hnoMut.2

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_pb_nil_of_hasMutBorrows_false_np
    {Ω : State} {r : RegionVar} {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω r v τ vals projs) (hnoMut : τ.hasMutBorrows = Bool.false) :
    projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | ignore | shared | sharedOpaque => rfl
  | sharedNested _ hunf _ _ _ ih => exact ih (Ty.canUnfoldShared_hasMutBorrows_false hunf)
  | «mut» => simp [Ty.hasMutBorrows] at hnoMut
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnoMut; simp [List.filterMap_append, ih₀ hnoMut.1, ih₁ hnoMut.2]
  | sumLeft _ _ _ ih => simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnoMut; exact ih hnoMut.1
  | sumRight _ _ _ ih => simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnoMut; exact ih hnoMut.2
  | @symProj _ _ τ₀ _ _ _ hhead _ =>
    have hproj_nil := Ty.projMutDataTysAt_eq_nil_of_hasMutBorrows_false r hnoMut
    have hnone : giveBackDataTy? [r] τ₀ = none := by
      cases τ₀ with
      | adt s =>
        dsimp only [Ty.projMutDataTysAt] at hproj_nil
        cases hgb : giveBackDataTy? [r] (.adt s) with | none => rfl | some _ => rw [hgb] at hproj_nil; nomatch hproj_nil
      | sum τa τb =>
        dsimp only [Ty.projMutDataTysAt] at hproj_nil
        cases hgb : giveBackDataTy? [r] (.sum τa τb) with | none => rfl | some _ => rw [hgb] at hproj_nil; nomatch hproj_nil
      | _ => simp [Ty.isSymProjHead] at hhead
    simp [AbsProj.projBorrowsSlotData?, hnone]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_pb_nil_of_hasNonStaticMutBorrows_false_np
    {Ω : State} {r : RegionVar} (hr_ns : r ≠ staticRegion)
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω r v τ vals projs) (hshape : τ.staticShapeOk = Bool.true)
    (hnoMut : τ.hasNonStaticMutBorrows = Bool.false) :
    projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | ignore | shared | sharedOpaque => rfl
  | sharedNested _ hunf _ _ hinner =>
    exact projInput_pb_nil_of_hasMutBorrows_false_np hinner (Ty.canUnfoldShared_hasMutBorrows_false hunf)
  | «mut» => simp [Ty.hasNonStaticMutBorrows, bne_iff_ne.mpr hr_ns] at hnoMut
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnoMut
    simp [List.filterMap_append, ih₀ hshape.1 hnoMut.1, ih₁ hshape.2 hnoMut.2]
  | sumLeft _ _ _ ih =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnoMut; exact ih hshape.1.2 hnoMut.1
  | sumRight _ _ _ ih =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnoMut; exact ih hshape.2 hnoMut.2
  | @symProj _ _ τ₀ _ _ _ hhead _ =>
    have hnc := Ty.containsRegion_static_false_of_isSymProjHead hhead hshape
    have hmut_f : τ₀.hasMutBorrows = Bool.false := by
      rwa [← Ty.hasNonStaticMutBorrows_eq_hasMutBorrows_of_not_containsStatic (by simp [hnc])]
    exact projInput_pb_nil_of_hasMutBorrows_false_np (Ω := Ω) (ProjInput.symProj ‹_› ‹_› ‹_› hhead ‹_›) hmut_f

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem flatCallPanic_borrowMutTys_eq_nil_of_hasNonStaticMut_false {Ω_n : State}
    {fd : FunDecl} {argVals : List Val} {As_panic : List RegionAbs}
    (hinst : InstSigPanic Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As_panic)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (hms : fd.hasNonStaticMutSignature = Bool.false) :
    ∀ A ∈ As_panic, A.borrowMutDataTys = [] := by
  obtain ⟨_, hm, _⟩ := (FunDecl.hasNonStaticMutSignature_eq_false_iff fd).mp hms
  obtain ⟨absIds, A_in, _, _, _, _, _, hin, _, _, hnoStaticReg, hpShape, _, rfl⟩ :=
    InstSigPanic.abs_spec hinst hnested
  intro A hA; obtain ⟨⟨absId, r⟩, hz, rfl⟩ := List.mem_map.mp hA
  have hr : r ∈ fd.regions := (List.of_mem_zip hz).2
  have hr_ns : r ≠ staticRegion := ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr
  have hnoMut : ∀ τ ∈ fd.params.map Prod.snd, τ.hasNonStaticMutBorrows = Bool.false := fun τ hτ => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; simp only [List.any_eq_false] at hm; exact Bool.eq_false_iff.mpr (hm p hp)
  have hgo_bm : ∀ {vs τs vals projs}, ProjInputs Ω_n r vs τs vals projs →
      (∀ τ ∈ τs, τ.hasNonStaticMutBorrows = Bool.false) → vals.flatMap Val.activeBorrowsMutData = [] := by
    intro _ _ _ _ hp hnm; induction hp with
    | nil => rfl
    | cons hh _ ih =>
      simp [List.flatMap_append, projInput_bm_nil_of_hasNonStaticMutBorrows_false_np hr_ns hh (hnm _ (.head _)),
        ih (fun τ hτ => hnm τ (.tail _ hτ))]
  have hgo_pb : ∀ {vs τs vals projs}, ProjInputs Ω_n r vs τs vals projs →
      τs.all Ty.staticShapeOk = Bool.true → (∀ τ ∈ τs, τ.hasNonStaticMutBorrows = Bool.false) →
      projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
    intro _ _ _ _ hp hsh hnm; induction hp with
    | nil => rfl
    | cons hh _ ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hsh
      simp [List.filterMap_append, projInput_pb_nil_of_hasNonStaticMutBorrows_false_np hr_ns hh hsh.1 (hnm _ (.head _)),
        ih hsh.2 (fun τ hτ => hnm τ (.tail _ hτ))]
  simp [RegionAbs.borrowMutDataTys, RegionAbs.outSlotData, RegionAbs.borrowsMutData,
    RegionAbs.projBorrowsData, hgo_bm (hin r hr) hnoMut, hgo_pb (hin r hr) hpShape hnoMut]

private def panicLoansIn (_ : RegionVar) : List (LLBC.Loan × Ty) := []
private def panicProjIn (_ : RegionVar) : List (Ty × LLBC.Val) := []
private def panicShrIn (_ : RegionVar) : List (LLBC.Loan × ShrFrac × LLBC.Val) := []
private def panicBorrowsOut (fd : FunDecl) (arg_llbcs : List LLBC.Val) (r : RegionVar) :
    List (LLBC.Loan × Ty) := llbcBorrowsOutListAt r fd.params arg_llbcs
private def panicProjMutOut (fd : FunDecl) (arg_llbcs : List LLBC.Val) (r : RegionVar) :
    List (Ty × LLBC.Val) := (fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2
private def panicProjShrOut (fd : FunDecl) (arg_llbcs : List LLBC.Val) (r : RegionVar) :
    List (Ty × LLBC.Val) := (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2
private def panicShrOut (allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) (r : RegionVar) :
    List (LLBC.Loan × ShrFrac × LLBC.Val) := shrTokAt r allShrs

def flatPanicRegionPred (γt : LLBC.ThreadId) (E : CoPset) (fd : FunDecl) (arg_llbcs : List LLBC.Val)
    (allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) (p : RegionVar × BackClosure Eff) : IProp GF :=
  if fd.hasProjSig = Bool.true then
    ConcreteAbsInterpProjG (hlc := hlc) (GF := GF) (Eff := Eff) γt E p.1 [] [] []
      (llbcBorrowsOutListAt p.1 fd.params arg_llbcs)
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
      ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
      [] (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)
  else
    ConcreteAbsInterpG (hlc := hlc) (GF := GF) (Eff := Eff) γt E []
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
      [] (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)

private theorem flat_panic_if_hasProjSig_to_projG {γt : LLBC.ThreadId} {E : CoPset}
    {fd : FunDecl} {arg_llbcs : List LLBC.Val}
    {allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} :
    ∀ (rs : List RegionVar) (backHVs : List (BackClosure Eff)),
      ([∗list] p ∈ rs.zip backHVs,
        flatPanicRegionPred (hlc := hlc) (GF := GF) (Eff := Eff) γt E fd arg_llbcs allShrs p) ⊢
      [∗list] p ∈ rs.zip backHVs,
        ConcreteAbsInterpProjG (GF := GF) γt E p.1
          (panicLoansIn p.1) (panicProjIn p.1) (panicProjIn p.1)
          (panicBorrowsOut fd arg_llbcs p.1) (panicProjMutOut fd arg_llbcs p.1)
          (panicProjShrOut fd arg_llbcs p.1) (panicShrIn p.1) (panicShrOut allShrs p.1) p.2 (!fd.emitBack) := by
  have hel : ∀ (r : RegionVar) (vb : BackClosure Eff),
      flatPanicRegionPred (hlc := hlc) (GF := GF) (Eff := Eff) γt E fd arg_llbcs allShrs (r, vb) ⊢
      ConcreteAbsInterpProjG (GF := GF) γt E r (panicLoansIn r) (panicProjIn r) (panicProjIn r)
        (panicBorrowsOut fd arg_llbcs r) (panicProjMutOut fd arg_llbcs r)
        (panicProjShrOut fd arg_llbcs r) (panicShrIn r) (panicShrOut allShrs r) vb (!fd.emitBack) := by
    intro r vb
    dsimp only [flatPanicRegionPred, panicLoansIn, panicProjIn, panicShrIn, panicBorrowsOut,
      panicProjMutOut, panicProjShrOut, panicShrOut]
    by_cases hproj : fd.hasProjSig = Bool.true
    · simp only [hproj, ↓reduceIte]; exact .rfl
    · have hnproj : fd.hasProjSig = Bool.false := Bool.eq_false_iff.mpr hproj
      have hps : (fd.params.any fun p => p.2.hasProjTy) = Bool.false := by
        have h := hnproj; simp only [FunDecl.hasProjSig, Bool.or_eq_false_iff] at h; exact h.2
      have hp_m : ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro q hq
        exact llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false q.2 (Bool.eq_false_iff.mpr fun ht =>
          absurd (List.any_eq_true.mpr ⟨q.1, (List.of_mem_zip hq).1, ht⟩) (by rw [hps]; decide))
      have hp_s : ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro q hq
        exact adtShrSlotsAt_eq_nil_of_hasProjTy_false q.2 (Bool.eq_false_iff.mpr fun ht =>
          absurd (List.any_eq_true.mpr ⟨q.1, (List.of_mem_zip hq).1, ht⟩) (by rw [hps]; decide))
      simp only [hnproj, Bool.false_eq_true, ↓reduceIte]
      rw [hp_m, hp_s, llbcBorrowsOutListAt_eq_flatMap_llbcLoansAt]
      exact (concreteAbsInterpG_iff_projG (GF := GF) γt E r [] _ [] _ vb (!fd.emitBack)).mp
  intro rs; induction rs with
  | nil => intro backHVs; simp only [List.zip_nil_left]; exact BI.Affine.affine.trans (BI.BigSepL.bigSepL_nil).mpr
  | cons r rs ih =>
    intro backHVs; cases backHVs with
    | nil => simp only [List.zip_nil_right]; exact BI.Affine.affine.trans (BI.BigSepL.bigSepL_nil).mpr
    | cons vb vbs =>
      dsimp only [List.zip_cons_cons]; iintro H
      icases (BI.BigSepL.bigSepL_cons).mp $$ H with ⟨H1, Htl⟩
      iapply (BI.BigSepL.bigSepL_cons).mpr; isplitl [H1]; (iapply (hel r vb) $$ H1); (iapply (ih vbs) $$ Htl)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flat_panic_bor_eq_nested (fd : FunDecl) (arg_llbcs : List LLBC.Val)
    (hnn : (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true) (r : RegionVar) :
    llbcBorrowsOutListAt r fd.params arg_llbcs = llbcBorrowsOutListAtNested r fd.params arg_llbcs := by
  have hgo : ∀ (ps : List (Var × Ty)) (vs : List LLBC.Val),
      (∀ p ∈ ps, p.2.hasNestedMut = Bool.false) →
      llbcBorrowsOutListAt r ps vs = llbcBorrowsOutListAtNested r ps vs := by
    intro ps vs hps; induction ps generalizing vs with
    | nil => cases vs <;> rfl
    | cons p ps ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
        have hp0 := hps p (.head _)
        have hhd : llbcBorrowsOutAt r p.2 v = llbcBorrowsOutAtNested r p.2 v := by
          clear ih hps; rcases p with ⟨_, τ⟩; dsimp only at hp0 ⊢
          induction τ generalizing v with
          | pair τ₀ τ₁ ih₀ ih₁ =>
            simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hp0
            cases v with
            | pair v₀ v₁ => simp [llbcBorrowsOutAt, llbcBorrowsOutAtNested, ih₀ v₀ hp0.1, ih₁ v₁ hp0.2]
            | _ => rfl
          | _ => cases v <;> rfl
        simp only [llbcBorrowsOutListAt, llbcBorrowsOutListAtNested, hhd, ih vs fun q hq => hps q (.tail _ hq)]
  exact hgo fd.params arg_llbcs fun p hp => by simpa using List.all_eq_true.mp hnn p.2 (List.mem_map_of_mem hp)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flat_panic_shr_step
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {req_r out_r : FracMap} {Ω_n : State} {fd : FunDecl}
    {argVals : List Val} {arg_llbcs : List LLBC.Val} {r : RegionVar} {projs_r : List AbsProj}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    (hr : r ∈ fd.regions) (hr_ns : r ≠ staticRegion)
    (hpin_r : ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ((A_in : RegionVar → List Val × List AbsProj) r).1 [] projs_r [])
    (hno_pl_in : ∀ p ∈ projs_r, p.isProjLoans = Bool.false)
    (hout_eq : out_r = shrFoldNested (inShrs.filter fun x => x.1 == r))
    (hperm_all : (allShrs.filter (·.1 != staticRegion)).Perm
      (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_shr_info : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (h_nn_adt_r : (fd.params.zip arg_llbcs |>.flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)) =
      (fd.params.zip arg_llbcs |>.flatMap (fun q => adtShrSlotsAt r q.1.2 q.2)))
    (h_ext_ps_out : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r (fd.params.zip arg_llbcs |>.flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)) ⊢
        absProjShrOutputs (GF := GF) γt S_sym projs_in) :
    (∀ ls_in,
      iprop(⌜ls_in.Nodup ∧ (∀ ℓ, (req_r ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ ∗
        shrTokBag (GF := GF) γt L S req_r ls_in ∗ absProjShrInputs γt S_sym projs_r) ⊢
        iprop(rawShrTokBag γt [] ∗ concreteProjShr γt r [])) ∧
    (iprop(rawShrTokBag (GF := GF) γt (shrTokAt r allShrs) ∗
        concreteProjShr γt r ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)) ⊢
      iprop(∃ ls_out, ⌜ls_out.Nodup ∧ (∀ ℓ, (out_r ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
        shrTokBag γt L S out_r ls_out ∗ absProjShrOutputs γt S_sym projs_r)) := by
  refine ⟨fun ls_in => ?_, ?_⟩
  · rw [absProjShrInputs_of_noProjLoans hno_pl_in]; dsimp only [rawShrTokBag, concreteProjShr]
    iintro _; isplitl []; (ipureintro; trivial); (ipureintro; trivial)
  · let inShrs_r := inShrs.filter fun x => x.1 == r
    have hall_perm : (shrTokAt r allShrs).Perm
        ((inShrs_r.map fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ++ shrTokAt r symShrs) := by
      have hp := (hperm_all.filter fun x => x.1 == r).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)
      rw [← shrTokAt_filter_nonStatic_eq hr_ns allShrs]; dsimp only [shrTokAt, inShrs_r]
      refine hp.trans ?_; rw [List.filter_append, List.map_append, List.filter_map, List.map_map]
      simp only [Function.comp_def]; exact .rfl
    have hps_out := h_ext_ps_out r hr _ _ _ _ hpin_r; rw [h_nn_adt_r] at hps_out
    let ls_out := dedupLoansN (inShrs_r.map fun x => x.2.1)
    have hnd_out : ls_out.Nodup := nodup_dedupLoansN _
    have hcov_out : ∀ ℓ, (out_r ℓ).isSome = Bool.true → ℓ ∈ ls_out := fun ℓ hs => by
      rw [hout_eq] at hs; obtain ⟨x, hx, rfl⟩ := (shrFoldNested_isSome_iff inShrs_r ℓ).mp hs
      exact mem_dedupLoansN.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hS_xs : ∀ x ∈ inShrs_r, x.2.1 ∈ ls_out ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s) := fun x hx =>
      ⟨mem_dedupLoansN.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩), (hin_shr_info x (List.mem_filter.mp hx).1).2.2⟩
    have hiff := shrTokBag_shrFoldNested_iff_rawShrTokBag (GF := GF) (γt := γt) (L := L) (S := S)
      (xs := inShrs_r) (ls := ls_out) hnd_out (fun ℓ h => hcov_out ℓ (hout_eq.symm ▸ h)) hS_xs
    iintro ⟨Hraw, Hcp⟩
    ihave Hraw' := (rawShrTokBag_perm hall_perm).mp $$ Hraw
    icases (rawShrTokBag_append_ns _ _).mp $$ Hraw' with ⟨Hin_raw, Hsym_raw⟩
    ihave Hpso := hps_out $$ [Hsym_raw Hcp]; · iframe Hsym_raw Hcp
    ihave Hbag := hiff.mpr $$ Hin_raw
    irevert Hbag; rw [← hout_eq]; iintro Hbag
    iexists ls_out; isplitl []; (ipureintro; exact ⟨hnd_out, hcov_out⟩); iframe Hbag Hpso

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem activeLoanMutTys_eq_nil_np :
    ∀ (v : Val), (∀ ℓ, v.containsLoanMut ℓ = Bool.false) → activeLoanMutTys v = []
  | .loanMut ℓ _, h => by have := h ℓ; simp [Val.containsLoanMut] at this
  | .pair a b, h => by
    simp [activeLoanMutTys,
      activeLoanMutTys_eq_nil_np a (fun ℓ => (Bool.or_eq_false_iff.mp (h ℓ)).1),
      activeLoanMutTys_eq_nil_np b (fun ℓ => (Bool.or_eq_false_iff.mp (h ℓ)).2)]
  | .left v _, h | .right v _, h | .borrowMut _ v, h | .loanShr _ v, h =>
      activeLoanMutTys_eq_nil_np v h
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
  | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => rfl

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flat_panic_hq_region
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ_abs : SemEnv Eff} {fracsReq' fracsOut' : AbsId → FracMap}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {absIds : List AbsId} {A_in : RegionVar → List Val × List AbsProj}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {effBackHVs : List (BackClosure Eff)} {noPureShr : Bool} {absMk : RegionVar → RegionAbs}
    (habsMk : ∀ r, absMk r = RegionAbs.mk 0 [r] (A_in r).1 (A_in r).2 [] [] noPureShr)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hlen_abs : absIds.length = fd.regions.length) (hlen_eff : effBackHVs.length = fd.regions.length)
    (hnn : (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true)
    (hpin_f : ∀ r ∈ fd.regions, ProjInputs Ω_n r argVals (fd.params.map Prod.snd) (A_in r).1 (A_in r).2)
    (hback_new : ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs), ρ_abs.getBack q.1 = some q.2.2)
    (hfracs_req_eq : ∀ aid r, (aid, r) ∈ absIds.zip fd.regions → fracsReq' aid = FracMap.empty)
    (hfracs_out_eq : ∀ aid r, (aid, r) ∈ absIds.zip fd.regions →
      fracsOut' aid = shrFoldNested (inShrs.filter fun x => x.1 == r))
    (hperm_all : (allShrs.filter (·.1 != staticRegion)).Perm
      (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_shr_info : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (h_in_bsr : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ) = Bool.true ↔ ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (h_pb_len : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
        ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))).length)
    (h_bor_fa : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs) (ps_dir.flatMap activeBorrowMutTys))
    (h_ext_pm_out : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      ∀ hvs : List DataVal,
        hvs.length = ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))).length →
        concreteProjMut (GF := GF) γt r
          ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
           (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs_in hvs)
    (h_ext_ps_out : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r (fd.params.zip arg_llbcs |>.flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)) ⊢
        absProjShrOutputs (GF := GF) γt S_sym projs_in) :
    ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs),
      let A : RegionAbs := { absMk q.2.1 with absId := q.1 }
      let r : RegionVar := q.2.1
      ρ_abs.getBack q.1 = some q.2.2 ∧
      (∀ ℓ, (fracsReq' q.1 ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
      (∀ ℓ, (fracsOut' q.1 ℓ).isSome = A.containsTopBorrowShrRes ℓ) ∧
      (∀ hvs, absMutLoanInputs (GF := GF) γt L (regionAbsLoanMutTys A) hvs ⊢
        absMutLoanInputs (GF := GF) γt id (panicLoansIn r) hvs) ∧
      (panicLoansIn r).length = A.numLoansMut ∧
      A.numBorrowsMut = (panicBorrowsOut fd arg_llbcs r).length ∧
      (A.projs.filterMap AbsProj.projLoansSlotData?).length = (panicProjIn r).length ∧
      (A.projs.filterMap AbsProj.projBorrowsSlotData?).length = (panicProjMutOut fd arg_llbcs r).length ∧
      (∀ hvs, hvs.length = A.numBorrowsMut →
        concreteAbsMutOutputs (GF := GF) γt (panicBorrowsOut fd arg_llbcs r) hvs ⊢
          absMutBorrowOutputs γt L (regionAbsBorrowMutTys A) hvs) ∧
      (∀ hvs, hvs.length = (panicProjIn r).length →
        absProjMutInputs (GF := GF) γt S_sym A.projs hvs ⊢ concreteProjMut γt r (panicProjIn r) hvs) ∧
      (∀ hvs, hvs.length = (panicProjMutOut fd arg_llbcs r).length →
        concreteProjMut (GF := GF) γt r (panicProjMutOut fd arg_llbcs r) hvs ⊢
          absProjMutOutputs γt S_sym A.projs hvs) ∧
      (∀ ls_in,
        iprop(⌜ls_in.Nodup ∧ (∀ ℓ, (fracsReq' q.1 ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ ∗
          shrTokBag (GF := GF) γt L S (fracsReq' q.1) ls_in ∗ absProjShrInputs γt S_sym A.projs) ⊢
          iprop(rawShrTokBag γt (panicShrIn r) ∗ concreteProjShr γt r (panicProjIn r))) ∧
      (iprop(rawShrTokBag (GF := GF) γt (panicShrOut allShrs r) ∗
          concreteProjShr γt r (panicProjShrOut fd arg_llbcs r)) ⊢
        iprop(∃ ls_out, ⌜ls_out.Nodup ∧ (∀ ℓ, (fracsOut' q.1 ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
          shrTokBag γt L S (fracsOut' q.1) ls_out ∗ absProjShrOutputs γt S_sym A.projs)) ∧
      (∀ w ∈ A.vals, valNoNestedLoanShr w = Bool.true) := by
  have h_nn_sym_nil := flat_nn_sym_nil fd argVals arg_llbcs hnn
  have h_nn_adt_nil := flat_nn_adt_nil fd arg_llbcs hnn
  have hpin_nested : ∀ r ∈ fd.regions, ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) (A_in r).1 [] (A_in r).2 [] :=
    fun r hr => ProjInputs.to_nested (hpin_f r hr)
  rintro ⟨aid, r, bhv⟩ hq
  have haid_mem : (aid, r) ∈ absIds.zip fd.regions := by
    obtain ⟨i, hi, hge⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zip, hlen_abs, hlen_eff, Nat.min_self] at hi
    have h1 : absIds[i]'(hlen_abs ▸ hi) = aid := by simpa [List.getElem_zip] using congrArg Prod.fst hge
    have h2 : fd.regions[i]'hi = r := by simpa [List.getElem_zip] using congrArg (Prod.fst ∘ Prod.snd) hge
    exact List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip, hlen_abs, hi], by simp [List.getElem_zip, h1, h2]⟩
  have hr : r ∈ fd.regions := (List.of_mem_zip haid_mem).2
  have hr_ns : r ≠ staticRegion := ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr
  have hreq_eq := hfracs_req_eq aid r haid_mem
  have hout_eq := hfracs_out_eq aid r haid_mem
  have hclean_r := (projInputsNested_vals_clean (hpin_nested r hr)).1
  have hno_pl_in : ∀ p ∈ (A_in r).2, p.isProjLoans = Bool.false := fun p hp => by
    obtain ⟨_, _, rfl, _⟩ := ProjInputs.projs_in_abs (hpin_f r hr) p hp; rfl
  let A₀ : RegionAbs := RegionAbs.mk aid [r] (A_in r).1 (A_in r).2 [] [] noPureShr
  have hloans_nil : regionAbsLoanMutTys A₀ = [] := by
    dsimp only [regionAbsLoanMutTys, A₀]
    exact List.flatMap_eq_nil_iff.mpr fun w hw =>
      activeLoanMutTys_eq_nil_np w ((hclean_r w (List.mem_append_left _ hw)).2.2.2)
  have hnumLoans_zero : A₀.numLoansMut = 0 := by rw [← regionAbsLoanMutTys_length, hloans_nil]; rfl
  have hbor_fa_r := h_bor_fa r hr _ _ _ _ (hpin_nested r hr)
  have hnumBors_eq : A₀.numBorrowsMut = (llbcBorrowsOutListAt r fd.params arg_llbcs).length := by
    rw [← regionAbsBorrowMutTys_length, flat_panic_bor_eq_nested fd arg_llbcs hnn r]; exact hbor_fa_r.length_eq.symm
  have hpl_nil : ((A_in r).2.filterMap AbsProj.projLoansSlotData?).length = 0 := by
    rw [List.length_eq_zero_iff, List.filterMap_eq_nil_iff]
    intro p hp; have h := hno_pl_in p hp; cases p <;> simp [AbsProj.isProjLoans] at h <;> rfl
  have hpb_len_r : ((A_in r).2.filterMap AbsProj.projBorrowsSlotData?).length =
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length := by
    have h0 := h_pb_len r hr _ _ _ _ (hpin_nested r hr); rwa [h_nn_sym_nil r, List.append_nil] at h0
  have hbor_ent : ∀ hvs, hvs.length = A₀.numBorrowsMut →
      concreteAbsMutOutputs (GF := GF) γt (llbcBorrowsOutListAt r fd.params arg_llbcs) hvs ⊢
        absMutBorrowOutputs γt L (regionAbsBorrowMutTys A₀) hvs := by
    intro hvs _; rw [flat_panic_bor_eq_nested fd arg_llbcs hnn r]; dsimp only [regionAbsBorrowMutTys, A₀]
    have hgo : ∀ {bs : List (LLBC.Loan × Ty)} {sls : List (Loan × Ty)} (vs : List DataVal),
        List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2) bs sls →
        concreteAbsMutOutputs (GF := GF) γt bs vs ⊢ absMutBorrowOutputs γt L sls vs := by
      intro bs sls vs hfa; induction hfa generalizing vs with
      | nil => cases vs <;> exact .rfl
      | @cons kp sl _ _ hhd _ ih =>
        cases vs with
        | nil => exact .rfl
        | cons v vs => rcases kp with ⟨ℓ_k, τ_k⟩; rcases sl with ⟨ℓ_s, τ_s⟩; dsimp only at hhd; rw [hhd.1, hhd.2]; exact BI.sep_mono .rfl (ih vs)
    exact hgo hvs hbor_fa_r
  have hpm_out_r : ∀ hvs,
      hvs.length = ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
      concreteProjMut (GF := GF) γt r ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs ⊢
        absProjMutOutputs γt S_sym (A_in r).2 hvs := by
    intro hvs hlen; have hex := h_ext_pm_out r hr _ _ _ _ (hpin_nested r hr) hvs
    rw [h_nn_sym_nil r, List.append_nil] at hex; exact hex hlen
  have hfout_dom : ∀ ℓ, (fracsOut' aid ℓ).isSome = A₀.containsTopBorrowShrRes ℓ := fun ℓ => by
    rw [hout_eq]; have hdom := h_in_bsr r hr _ _ _ _ (hpin_nested r hr) ℓ; simp only [List.append_nil] at hdom
    have htop : A₀.containsTopBorrowShrRes ℓ = ((A_in r).1.any (Val.containsBorrowShrRes ℓ)) := by
      dsimp only [RegionAbs.containsTopBorrowShrRes, A₀]; apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
      refine ⟨fun ⟨w, hw, hwt⟩ => ⟨w, hw, Val.containsBorrowShrRes_of_containsTopBorrowShrRes hwt⟩,
        fun ⟨w, hw, hwb⟩ => ⟨w, hw, ?_⟩⟩
      rwa [Val.containsTopBorrowShrRes_eq_containsBorrowShrRes_of_no_loanShr (hclean_r w (List.mem_append_left _ hw)).2.2.1]
    rw [htop]; apply Bool.eq_iff_iff.mpr
    exact ⟨fun hls => let ⟨x, hx, heq⟩ := (shrFoldNested_isSome_iff _ ℓ).mp hls; let hxf := List.mem_filter.mp hx
        hdom.mpr ⟨x, hxf.1, beq_iff_eq.mp hxf.2, heq⟩,
      fun hb_t => let ⟨x, hx, hxr, heq⟩ := hdom.mp hb_t
        heq ▸ (shrFoldNested_isSome_iff _ x.2.1).mpr ⟨x, List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hxr⟩, rfl⟩⟩
  obtain ⟨hshr_in_r, hshr_out_r⟩ := flat_panic_shr_step (GF := GF) (A_in := A_in) (req_r := fracsReq' aid)
    hr hr_ns (hpin_nested r hr) hno_pl_in hout_eq hperm_all hin_shr_info (h_nn_adt_nil r) h_ext_ps_out
  have hval_no_ns : ∀ w ∈ (A_in r).1, valNoNestedLoanShr w = Bool.true := fun w hw => by
    have hno := (hclean_r w (List.mem_append_left _ hw)).2.1
    have hgo : ∀ (v : Val), (∀ ℓ', v.findSharedLoan? ℓ' = none) → valNoNestedLoanShr v = Bool.true := by
      intro v; induction v with
      | loanShr ℓ₀ _ _ => intro h; have := h ℓ₀; simp [Val.findSharedLoan?] at this
      | pair a b iha ihb =>
        intro h
        have ha : ∀ ℓ', a.findSharedLoan? ℓ' = none := fun ℓ' => by
          have h0 := h ℓ'; simp only [Val.findSharedLoan?] at h0; cases hfa : a.findSharedLoan? ℓ' <;> simp [hfa] at h0 ⊢
        have hb : ∀ ℓ', b.findSharedLoan? ℓ' = none := fun ℓ' => by
          have h0 := h ℓ'; simp only [Val.findSharedLoan?] at h0; cases hfa : a.findSharedLoan? ℓ' <;> simp [hfa] at h0; exact h0
        simp [valNoNestedLoanShr, iha ha, ihb hb]
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih => intro h; exact ih fun ℓ' => by simpa [Val.findSharedLoan?] using h ℓ'
      | _ => intro _; rfl
    exact hgo w hno
  rw [habsMk r]; dsimp only
  exact ⟨hback_new (aid, r, bhv) hq, (fun ℓ hl => by rw [hreq_eq] at hl; nomatch hl), hfout_dom,
    (fun hvs => by rw [hloans_nil]; cases hvs <;> exact .rfl),
    hnumLoans_zero.symm, hnumBors_eq, hpl_nil, hpb_len_r, hbor_ent,
    (fun hvs hlen => by cases hvs with
      | nil => dsimp only [panicProjIn, concreteProjMut]; iintro _; ipureintro; trivial
      | cons _ _ => nomatch hlen),
    hpm_out_r, hshr_in_r, hshr_out_r, hval_no_ns⟩

theorem flat_panic_to_ownAbsList
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF} {fracsReq' fracsOut' : AbsId → FracMap}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {As_panic : List RegionAbs} {absIds : List AbsId} {A_in : RegionVar → List Val × List AbsProj}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {effBackHVs : List (BackClosure Eff)} {noPureShr : Bool}
    (hpure : ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → !fd.emitBack = Bool.true)
    (hnoStaticReg : fd.regions.contains staticRegion = Bool.false)
    (hlen_abs : absIds.length = fd.regions.length) (hlen_eff : effBackHVs.length = fd.regions.length)
    (hAs_eq : As_panic = (absIds.zip fd.regions).map fun (id, ρ) =>
      RegionAbs.mk id [ρ] (A_in ρ).1 (A_in ρ).2 [] [] noPureShr)
    (hnn : (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true)
    (hpin_f : ∀ r ∈ fd.regions, ProjInputs Ω_n r argVals (fd.params.map Prod.snd) (A_in r).1 (A_in r).2)
    (hback_new : ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs), ρ_abs.getBack q.1 = some q.2.2)
    (hctx_cons_nil : ∀ aid ∈ absIds, ctx'.consumers aid = [])
    (hfracs_req_eq : ∀ aid r, (aid, r) ∈ absIds.zip fd.regions → fracsReq' aid = FracMap.empty)
    (hfracs_out_eq : ∀ aid r, (aid, r) ∈ absIds.zip fd.regions →
      fracsOut' aid = shrFoldNested (inShrs.filter fun x => x.1 == r))
    (hperm_all : (allShrs.filter (·.1 != staticRegion)).Perm
      (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_shr_info : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (h_in_bsr : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ) = Bool.true ↔ ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (h_pb_len : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
        ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))).length)
    (h_bor_fa : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs) (ps_dir.flatMap activeBorrowMutTys))
    (h_ext_pm_out : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      ∀ hvs : List DataVal,
        hvs.length = ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))).length →
        concreteProjMut (GF := GF) γt r
          ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
           (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs_in hvs)
    (h_ext_ps_out : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r (fd.params.zip arg_llbcs |>.flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)) ⊢
        absProjShrOutputs (GF := GF) γt S_sym projs_in) :
    ([∗list] p ∈ fd.regions.zip effBackHVs,
      flatPanicRegionPred (hlc := hlc) (GF := GF) (Eff := Eff) γt E fd arg_llbcs allShrs p) ⊢
      OwnAbsListNested (GF := GF) γt E L S S_sym ρ_abs ctx' fracsReq' fracsOut' As_panic := by
  have h1 := flat_panic_if_hasProjSig_to_projG (hlc := hlc) (GF := GF) (Eff := Eff) (γt := γt) (E := E)
    (fd := fd) (arg_llbcs := arg_llbcs) (allShrs := allShrs) fd.regions effBackHVs
  obtain ⟨absMk, habsMk⟩ : ∃ absMk : RegionVar → RegionAbs, ∀ r,
      absMk r = RegionAbs.mk 0 [r] (A_in r).1 (A_in r).2 [] [] noPureShr := ⟨_, fun _ => rfl⟩
  have hnop : ∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
      ∀ p ∈ A.projs, p.isPending = Bool.false := fun A hA p hp => by
    obtain ⟨⟨_, r⟩, hp_m, rfl⟩ := List.mem_map.mp hA; rw [habsMk r] at hp
    obtain ⟨_, _, rfl, _⟩ := ProjInputs.projs_in_abs (hpin_f r (List.of_mem_zip hp_m).2) p hp; rfl
  have hnolm : ∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
      ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false := fun A hA p hp => by
    obtain ⟨⟨_, r⟩, hp_m, rfl⟩ := List.mem_map.mp hA; rw [habsMk r] at hp
    obtain ⟨w, hw, hwp⟩ := List.mem_flatMap.mp hp
    have hcm := (projInputsNested_vals_clean (ProjInputs.to_nested (hpin_f r (List.of_mem_zip hp_m).2))).1
      w (List.mem_append_left _ hw) |>.2.2.2
    rw [activeLoanMutTys_eq_nil_np w hcm] at hwp; nomatch hwp
  have hnobm : ∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
      ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false := fun A hA p hp => by
    obtain ⟨⟨_, r⟩, hp_m, rfl⟩ := List.mem_map.mp hA; rw [habsMk r] at hp
    exact (projInputs_borrowMut_facts_nl (hpin_f r (List.of_mem_zip hp_m).2) hnn p.1 p.2 hp).2
  have hcons : ∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
      ctx'.consumers A.absId = [] := fun A hA => by
    obtain ⟨⟨aid, _⟩, hp, rfl⟩ := List.mem_map.mp hA; exact hctx_cons_nil aid (List.of_mem_zip hp).1
  have hwaits : ∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
      A.waitsOn = [] := fun A hA => by obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA; simp [habsMk r]
  have hnotStatic : ∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
      A.isStatic = Bool.false := fun A hA => by
    obtain ⟨⟨aid, r⟩, hz, rfl⟩ := List.mem_map.mp hA
    exact isStatic_false_of_regions_singleton_ne_call
      (show ({ absMk r with absId := aid } : RegionAbs).regions = [r] by rw [habsMk r])
      (ne_staticRegion_of_mem_of_not_contains hnoStaticReg (List.of_mem_zip hz).2)
  have hq_all := flat_panic_hq_region (GF := GF) (Eff := Eff) habsMk hnoStaticReg hlen_abs hlen_eff
    hnn hpin_f hback_new hfracs_req_eq hfracs_out_eq hperm_all hin_shr_info h_in_bsr h_pb_len
    h_bor_fa h_ext_pm_out h_ext_ps_out
  have hAs_mk : ((absIds.zip fd.regions).map fun p => { absMk p.2 with absId := p.1 }) = As_panic := by
    rw [hAs_eq]; apply List.map_congr_left; rintro ⟨aid, r⟩ _; rw [habsMk r]
  cases hnp : noPureShr
  · have hown := concreteAbsInterpProjG_list_to_ownAbsList (hlc := hlc) (GF := GF) (Eff := Eff)
      (γt := γt) (E := E) (L' := L) (S' := S) (S_sym := S_sym) (ρ_abs := ρ_abs)
      (fracsReq' := fracsReq') (fracsOut' := fracsOut')
      (loansInFn := panicLoansIn) (projMutInFn := panicProjIn) (projShrInFn := panicProjIn)
      (borrowsOutFn := panicBorrowsOut fd arg_llbcs) (projMutOutFn := panicProjMutOut fd arg_llbcs)
      (projShrOutFn := panicProjShrOut fd arg_llbcs)
      (shrInFn := panicShrIn) (shrOutFn := panicShrOut allShrs)
      (absMk := absMk) (calleePureShr := !fd.emitBack) (fun h => hpure h hnp) hlen_abs hlen_eff hq_all
    have hlift := OwnAbsListNested.of_ownAbsList (GF := GF) (γt := γt) (M := E)
      (L := L) (S := S) (S_sym := S_sym) (ρ := ρ_abs) (ctx := ctx')
      (fracsReq := fracsReq') (fracsOut := fracsOut') hwaits hnop hnolm hnobm hcons hnotStatic
    rw [← hAs_mk]; exact h1.trans (hown.trans hlift)
  · have hA_np : ∀ A ∈ (absIds.zip fd.regions).map (fun p => { absMk p.2 with absId := p.1 }),
        A.noPureShr = Bool.true := fun A hA => by
      obtain ⟨⟨_, r⟩, _, rfl⟩ := List.mem_map.mp hA; rw [habsMk r]; exact hnp
    have h2 := concreteAbsInterpProjG_list_to_ownAbsListNested_noPureShr (GF := GF)
      (γt := γt) (E := E) (L' := L) (S' := S) (S_sym := S_sym)
      (ρ_abs := ρ_abs) (ctx' := ctx') (fracsReq' := fracsReq') (fracsOut' := fracsOut')
      (loansInFn := panicLoansIn) (projMutInFn := panicProjIn) (projShrInFn := panicProjIn)
      (borrowsOutFn := panicBorrowsOut fd arg_llbcs) (projMutOutFn := panicProjMutOut fd arg_llbcs)
      (projShrOutFn := panicProjShrOut fd arg_llbcs)
      (shrInFn := panicShrIn) (shrOutFn := panicShrOut allShrs)
      (absMk := absMk) (calleePureShr := !fd.emitBack) hlen_abs hlen_eff
      hA_np hcons hwaits hnop hnolm hnobm hnotStatic hq_all
    rw [← hAs_mk]; exact h1.trans h2

end FlatPanicPostInstall

end LeanDev.LLBCSharp.IrisWP