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
private theorem flat_nn_sym_nil (fd : FunDecl) (argVals : List Val) (arg_llbcs : List LLBC.Val)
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
private theorem flat_nn_adt_nil (fd : FunDecl) (arg_llbcs : List LLBC.Val)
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

private theorem llbcBorrowsOutListAt_eq_flatMap_llbcLoansAt (r : RegionVar) :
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

private theorem concreteAbsInterpProjG_list_to_ownAbsListNested_noPureShr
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
    {R : Type} {k : ContITree Eff R} {Φ_panic : IProp GF} {Ψ : R → IProp GF}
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
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (bindValSymsValITree (v_out.expandShrLoans As) hv_ret
          (fun ρ_sym => LeanDev.ITree.ITree.bind
            (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
            fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
          ρ_backs)
        Ψ -∗
      LLBC.Iris.LWP γt
        ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace dest)).store (.val (.val vs_ret))) st E
        (fun w => branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
          (Ω'.set (.unnamed u) v_p) k Φ_panic Ψ w) := by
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
    (hv_ret := hv_ret) (dv_p := dv_p) (newEdges := []) (k := k) (Φ_panic := Φ_panic) (Ψ := Ψ)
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

end LeanDev.LLBCSharp.IrisWP