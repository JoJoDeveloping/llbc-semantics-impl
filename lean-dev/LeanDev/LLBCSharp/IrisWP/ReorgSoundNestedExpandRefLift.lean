import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedExpandLift

/-!
# Nested Reference Symbol-Expansion Reorg Soundness (`expandSymRefMut`, `expandSymRef`)

Companion module to `ReorgSoundNestedExpandLift.lean`, lifting `ReorgITreeM.expandSymRefMut`
and `ReorgITreeM.expandSymRef` directly over `OwnStateNestedBaseFrameAt` / `NestedReorgBaseWF`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open Iris
open Iris.BI
open LeanDev.LLBCSharp

section NestedRefExpandSound

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem ExtSymCtxPin.of_expandSymRefMut' {S_sym_ext S_sym : SymCtx}
    {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar}
    {τ₀ : Ty} {R_reg : List RegionVar} {A_owner : RegionAbs} {pre suf : List AbsProj}
    (hExt : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hfresh₀ : Ω.FreshSym σ₀) (hupd : Ω.update h (.borrowMut ℓ (.sym σ₀ τ₀)) = some Ω₁)
    (habs_nodup : (Ω.abs.map RegionAbs.absId).Nodup)
    (hA_mem : A_owner ∈ Ω.abs) (hAid : A_owner.absId = ownerId)
    (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf) :
    ExtSymCtxPin S_sym_ext S_sym (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)) := by
  intro σ_e sr hs
  obtain ⟨⟨B, hB, τ_b, R_b, hpB⟩, hnl, hnv, hss⟩ := hExt σ_e sr hs
  have hcs := State.containsSym_of_projBorrows' hB hpB
  have hne₀ : σ₀ ≠ σ_e := fun he => hfresh₀ (he ▸ hcs)
  have hprojs₁ := State.abs_map_projs_update' hupd
  have hids₁ := State.abs_map_absId_update hupd
  have hpair_mem : (B.absId, B.projs) ∈ Ω₁.abs.map (fun A => (A.absId, A.projs)) := by
    have hz : Ω₁.abs.map (fun A => (A.absId, A.projs)) =
        (Ω₁.abs.map RegionAbs.absId).zip (Ω₁.abs.map RegionAbs.projs) := by
      induction Ω₁.abs with
      | nil => rfl
      | cons _ _ ih => simp [List.zip_cons_cons, ih]
    have hz₀ : Ω.abs.map (fun A => (A.absId, A.projs)) =
        (Ω.abs.map RegionAbs.absId).zip (Ω.abs.map RegionAbs.projs) := by
      induction Ω.abs with
      | nil => rfl
      | cons _ _ ih => simp [List.zip_cons_cons, ih]
    rw [hz, hids₁, hprojs₁, ← hz₀]; exact List.mem_map_of_mem hB
  obtain ⟨B₁, hB₁, hB₁_eq⟩ := List.mem_map.mp hpair_mem
  obtain ⟨hB₁_id, hB₁_projs⟩ := Prod.mk.inj hB₁_eq
  refine ⟨?_, ?_, ?_, hss⟩
  · refine ⟨_, List.mem_map_of_mem hB₁, τ_b, R_b, ?_⟩
    by_cases hoid : (B₁.absId == ownerId) = Bool.true
    · simp only [hoid, ↓reduceIte]
      have hB_eq : B = A_owner :=
        abs_eq_of_nodup_absId habs_nodup hB hA_mem (hB₁_id.symm.trans ((beq_iff_eq.mp hoid).trans hAid.symm))
      have hpA : AbsProj.projBorrows σ_e τ_b R_b ∈ pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf := by
        rw [← hprojs, ← hB_eq]; exact hpB
      rcases List.mem_append.mp hpA with hl | hsuf
      · rcases List.mem_append.mp hl with hpre | hmid
        · exact List.mem_append_left _ hpre
        · simp at hmid
      · exact List.mem_append_right _ hsuf
    · simp only [hoid, Bool.false_eq_true, ↓reduceIte]; exact hB₁_projs.symm ▸ hpB
  · intro B' hB' p hp hpl hpid
    dsimp only [State.updateAbs] at hB'
    obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
    have hidp : Ω₁.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) := by
      have hz : ∀ xs : List RegionAbs, xs.map (fun A => (A.absId, A.projs)) =
          (xs.map RegionAbs.absId).zip (xs.map RegionAbs.projs) := fun xs => by
        induction xs with | nil => rfl | cons _ _ ih => simp [List.zip_cons_cons, ih]
      rw [hz, hz, hids₁, hprojs₁]
    obtain ⟨C₀, hC₀, hC_eq⟩ :=
      List.mem_map.mp (hidp.symm ▸ List.mem_map_of_mem (f := fun (A : RegionAbs) => (A.absId, A.projs)) hC₁)
    obtain ⟨hC_id, hC_projs⟩ := Prod.mk.inj hC_eq
    by_cases hoid : (C₁.absId == ownerId) = Bool.true
    · simp only [hoid, ↓reduceIte] at hp
      have hpA : p ∈ A_owner.projs := by
        rw [hprojs]; rcases List.mem_append.mp hp with h1 | h1 <;> simp [h1]
      exact hnl A_owner hA_mem p hpA hpl hpid
    · simp only [hoid, Bool.false_eq_true, ↓reduceIte] at hp
      exact hnl C₀ hC₀ p (hC_projs.symm ▸ hp) hpl hpid
  · intro hc
    have hc₁ : Ω₁.containsValsSym σ_e := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', hv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · dsimp only [State.updateAbs] at hB'
        obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
        by_cases hoid : (C₁.absId == ownerId) = Bool.true
        · simp only [hoid, ↓reduceIte, RegionAbs.containsValsSym, List.any_append, List.any_cons,
            List.any_nil, Bool.or_false, Bool.or_eq_true] at hv
          rcases hv with hA_v | hloan_v
          · exfalso; apply hnv; refine .inr ⟨A_owner, hA_mem, ?_⟩
            simp only [RegionAbs.containsValsSym, List.any_eq_true]
            exact List.any_eq_true.mp hA_v
          · simp [Val.containsSym] at hloan_v
        · simp only [hoid, Bool.false_eq_true, ↓reduceIte] at hv
          exact .inr ⟨C₁, hC₁, hv⟩
    rcases EnvStateITree.containsValsSym_of_update hupd hc₁ with hwc | hΩc
    · simp only [Val.containsSym, beq_iff_eq] at hwc; exact hne₀ hwc.symm
    · exact hnv hΩc

private theorem countP_waitsOn_removeAbs_map (f : RegionAbs → RegionAbs)
    (hf_id : ∀ B, (f B).absId = B.absId) (hf_w : ∀ B, (f B).waitsOn = B.waitsOn)
    (aid : AbsId) : ∀ xs : List RegionAbs,
    ((xs.map f).filter (fun C => C.absId != aid)).countP (fun C => C.waitsOn.contains aid) =
      (xs.filter (fun C => C.absId != aid)).countP (fun C => C.waitsOn.contains aid)
  | [] => rfl
  | B :: xs => by
    rw [List.map_cons, List.filter_cons, List.filter_cons, hf_id]
    cases C_ne : (B.absId != aid)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact countP_waitsOn_removeAbs_map f hf_id hf_w aid xs
    · simp only [↓reduceIte, List.countP_cons, hf_w, countP_waitsOn_removeAbs_map f hf_id hf_w aid xs]

/-- Soundness of `Reorg-Expand-SymRefMut` on `OwnStateNestedBaseFrameAt` and `applyReorgExpandSymRefMutITree`. -/
theorem reorg_expandSymRefMut_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF}
    {m : SymMode} {Ω Ω₁ : State} {ρ : SemEnv Eff}
    {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {R_reg : List RegionVar} {A_owner : RegionAbs} {pre suf : List AbsProj}
    {R : Type} {Φ_panic : IProp GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (hnoBor : τ₀.hasBorrows = Bool.false)
    (hfreshLoan : Ω.FreshLoan ℓ) (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowMut ℓ (.sym σ₀ τ₀)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner)
    (huniqOwner : Ω₁.UniqueAbsAt ownerId)
    (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf)
    (hmemReg : r ∈ R_reg)
    (hnoOther : ∀ B ∈ Ω₁.abs, ∀ p ∈ (if B.absId == ownerId then pre ++ suf else B.projs),
      ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ))
    (hnotAbs : h.insideAbs = Bool.false)
    (hctx : UniversalNestedCtxWF ctx) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic
        (applyReorgExpandSymRefMutITree Ω h ownerId ℓ σ σ₀ R_reg τ₀ k ρ) Φ ={M}=∗
      ∃ ρ', ⌜NestedReorgBaseWF (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)) ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ := by
  let w_new := Val.borrowMut ℓ (.sym σ₀ τ₀)
  let Ω' := Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)
  obtain ⟨id₀, v_r, v_r', hr, hget, hvl, hvu, hΩ₁⟩ :=
    id_lookup_update_of_insideAbs_false hnotAbs hlook hupd
  have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
  have hσ_mem : σ ∈ stateValSymBs Ω :=
    mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB])
  have howner_orig : Ω.findAbs? ownerId = some A_owner := by
    simpa [State.findAbs?, hΩ₁, State.set] using howner
  have hA_mem : A_owner ∈ Ω.abs := List.mem_of_find?_eq_some howner_orig
  have hAid : A_owner.absId = ownerId := by
    simpa [State.findAbs?] using List.find?_some howner_orig
  have hw_nls : ∀ ℓ', w_new.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
    simp [w_new, Val.containsLoanShr]
  have hw_nbr : ∀ ℓ', w_new.containsBorrowShrRes ℓ' = Bool.false := fun ℓ' => by
    simp [w_new, Val.containsBorrowShrRes]
  have hw_nls_cnt : ∀ ℓ', w_new.countLoanShr ℓ' = 0 := fun ℓ' =>
    Val.countLoanShr_eq_zero_of_containsLoanShr_false (hw_nls ℓ')
  have hv_r'_eqs :
      (∀ ℓ', v_r'.containsBorrowShrRes ℓ' = v_r.containsBorrowShrRes ℓ') ∧
      (∀ ℓ', v_r'.containsLoanShr ℓ' = v_r.containsLoanShr ℓ') ∧
      (∀ ℓ', v_r'.containsLoanMut ℓ' = v_r.containsLoanMut ℓ') ∧
      (∀ ℓ', ℓ' ≠ ℓ → v_r'.containsLoan ℓ' = v_r.containsLoan ℓ') := by
    obtain ⟨h1, h2, h3, h4⟩ := val_contains_or_of_lookup_update hvl hvu
    refine ⟨fun ℓ' => ?_, fun ℓ' => ?_, fun ℓ' => ?_, fun ℓ' hne => ?_⟩
    · simpa [Val.containsBorrowShrRes, hw_nbr ℓ'] using h1 ℓ' rfl
    · simpa [Val.containsLoanShr, hw_nls ℓ'] using h2 ℓ' rfl
    · simpa [w_new, Val.containsLoanMut] using h3 ℓ' rfl
    · have hwl : w_new.containsLoan ℓ' = Bool.false := by
        simp [w_new, Val.containsLoan, hne]
      rw [h4 ℓ' rfl, hwl, Bool.or_false]
  have hno_ℓ_env : ∀ id' u', Ω.get? id' = some u' → u'.containsLoan ℓ = Bool.false := fun id' u' hg =>
    Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inl ⟨id', u', hg, hc⟩)
  have hno_ℓ_abs : ∀ B ∈ Ω.abs, B.containsLoan ℓ = Bool.false := fun B hB =>
    Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inr ⟨B, hB, hc⟩)
  iintro Hframe Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %edges, %hExt,
      ⟨⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
        %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hchildTys, %hremAbs⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  icases OwnAbsListNested.extract_hasBack $$ Habs with ⟨%hbacks, Habs⟩
  ihave Hprep : iprop(∃ (ℓ_pl : LLBC.Loan) (v_in : LLBC.Val) (hv : DataVal) (r_sym : SymReal),
      ⌜DataValHasTy hv (eraseTyData τ₀) ∧
       ρ.vars.lookup? (.sym σ) = some hv ∧ S_sym σ = some r_sym ∧ r_sym.lv = .borrowMut ℓ_pl v_in⌝ ∗
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      let ρ₁ := ρ.setVar (.sym σ₀) hv
      iprop(∀ (ρ₂ : SemEnv Eff), ⌜ρ₂.vars = ρ₁.vars⌝ -∗
        ([∗map] id' ↦ w' ∈ Ω₁.env, OwnIdEntry γt L' S S_sym ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') ∗
        symRawShrBagOf γt S_sym (stateValSymBs Ω'))) $$ [Henv Hsb]
  · have hsb_erase : (stateValSymBs Ω).Perm (σ :: (stateValSymBs Ω).erase σ) :=
      List.perm_cons_erase hσ_mem
    have hsb_split_ent : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs Ω) ⊢
        (match S_sym σ with | some r => symRawShrTokBag γt r.shrOrig | none => iprop(False)) ∗
        symRawShrBagOf γt S_sym ((stateValSymBs Ω).erase σ) :=
      (symRawShrBagOf_perm hsb_erase).mp
    icases hsb_split_ent $$ Hsb with ⟨_, Hsb_rem⟩
    have hsb_perm' : (stateValSymBs Ω').Perm ((stateValSymBs Ω).erase σ) := by
      have h_u := stateValSymBs_updateAbs_loanMut (ownerId := ownerId) (A_owner := A_owner)
        (ℓ := ℓ) (τ₀ := τ₀) (projs' := pre ++ suf)
        (by simpa [hΩ₁, State.AllUniqueAbs] using hwf.wf.allUniqueAbs) howner
      have h_s := stateValSymBs_set_perm_diff hget hvl hvu
      have h_w : valAllSymBs w_new = [] := by simp [w_new, valAllSymBs]
      have h_o : valAllSymBs (.symB σ (.refMut r τ₀)) = [σ] := rfl
      rw [h_w, h_o, List.append_nil] at h_s
      have h_perm_er : (stateValSymBs (Ω.set id₀ v_r')).Perm ((stateValSymBs Ω).erase σ) := by
        rw [List.perm_iff_count] at h_s hsb_erase ⊢
        intro s; have hc1 := h_s s; have hc3 := hsb_erase s
        simp only [List.count_append, List.count_cons, List.count_nil] at hc1 hc3
        omega
      rw [← hΩ₁] at h_perm_er
      exact h_u.trans h_perm_er
    cases h_inShr : h.insideSharedValue with
    | false =>
      have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
        rw [holeToValHole_insideSharedValue]; exact h_inShr
      icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
        ⟨Hid, Hrest⟩
      icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%hloc, %hvar, %hρ_r, %hno_r⟩, Hpt, Hvf, Hclose_id⟩
      icases (OwnValLoanFrac.lookup_update_acc_sym hvl hvh_ns) $$ Hvf with
        ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_l, %hhl_l, %hfb_e, %hfl_e, _⟩, Hsub, Hclose_vf⟩
      ihave ⟨%hρ_σ, Hsub⟩ : ⌜ρ.vars.lookup? (.sym σ) = some hu⌝ ∗
          OwnValLoanFrac (GF := GF) γt L S ρ.vars fb_u fl_u (.symB σ (.refMut r τ₀)) u_llbc hu S_sym $$ [Hsub]
      · dsimp only [OwnValLoanFrac]
        icases Hsub with ⟨%shrOrig', %hp⟩
        isplitl []; · ipureintro; exact hp.1
        · iexists shrOrig'; ipureintro; exact hp
      icases (OwnValLoanFrac.expandSymRefMut hnoBor) $$ Hsub with
        ⟨%ℓ_pl, %v_in, %shrOrig, ⟨%hu_eq, %hS_σ, %hplain, %hfb_u, %hfl_u⟩, Hmut_vf⟩
      subst hu_eq
      have hwt_hv : DataValHasTy hu (eraseTyData τ₀) := by
        obtain ⟨hv_wt, hget_wt, hty_wt⟩ := hwf.symWT σ (.refMut r τ₀)
          (stateContainsSymWithTy_of_lookup hlook (by simp [valContainsSymWithTy]))
        have heq_hv : hv_wt = hu := by
          have : ρ.vars.lookup? (.sym σ) = some hv_wt := hget_wt
          rw [hρ_σ] at this; cases this; rfl
        subst heq_hv; simpa [eraseTyData] using hty_wt
      iexists ℓ_pl, v_in, hu, (.owned (.borrowMut ℓ_pl v_in) shrOrig)
      isplitl []; · ipureintro; exact ⟨hwt_hv, hρ_σ, hS_σ, rfl⟩
      iintro %ρ₂ %hρ₂_vars
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      have hL'_old_id : ∀ ℓ', v_r.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
        have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id₀ v_r hget] at hc; cases hc
        dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
      have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
          ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
        have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
      have hρ_mut_vars : ρ₂.vars = ρ.vars.set (.sym σ₀) hu := by rw [hρ₂_vars]; rfl
      irevert Hmut_vf; rw [← hρ_mut_vars]; iintro Hmut_vf
      icases Hclose_vf $$ %L' %S %ρ₂.vars %S_sym %w_new %(.borrowMut ℓ_pl v_in) %hu %FracMap.empty %FracMap.empty %v_r'
          %⟨hvu, hL'_old_id, (fun _ _ => rfl), hρ_id_vars, (fun _ _ => rfl)⟩ Hmut_vf with
        ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hvf'⟩
      have hv'_eq : hv' = hv_r := (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h) hhl_l).symm.trans hh_upd')).symm
      subst hv'
      rw [LLBC.Val.update_self_of_lookup hvl_l] at hv_upd'; injection hv_upd' with hveq; subst hveq
      have hfb_id : FracMap.add FracMap.empty fb_ctx = fracsEnv id₀ := by rw [hfb_e, hfb_u, FracMap.empty_add]
      have hfl_id : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id₀ := by rw [hfl_e, hfl_u, FracMap.empty_add]
      ihave Hvf'' : OwnValLoanFrac γt L' S ρ₂.vars (fracsEnv id₀) (loanFracsEnv id₀) v_r' v_llbc hv_r S_sym $$ [Hvf']
      · rw [← hfb_id, ← hfl_id]; iexact Hvf'
      ihave Hid' : OwnIdEntry (GF := GF) γt L' S S_sym ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hpt Hvf'']
      · iapply (OwnIdEntry_equiv id₀ v_r').mpr
        iexists v_llbc, hv_r
        isplitl []
        · ipureintro
          refine ⟨hloc ▸ hvar, fun hn => False.elim (by
            have hnv := valHasNoBorrowMutAndLoans_of_lookup (hno_r (hloc ▸ hn)) hvl
            simp [valHasNoBorrowMutAndLoans] at hnv), fun _ => ?_⟩
          rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hρ_r (val_isBot_false_of_lookup_ne_bot' hvl rfl)]
        · isplitl [Hpt]
          · rw [hloc]; iexact Hpt
          · iexact Hvf''
      ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
          OwnIdEntry (GF := GF) γt L' S S_sym ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
      · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
          by_cases hne_id : id' = id₀
          · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
          · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            have hg' : Ω id' = some w' := by
              show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
            refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
              (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀])).trans ?_
            exact OwnIdEntry.congr_loanMap fun ℓ' hc => by
              have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
              dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl) $$ Hrest
      isplitl [Hid' Hrest']
      · rw [hΩ₁]; dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
        isplitl [Hid']; · iexact Hid'
        · iexact Hrest'
      · iapply (symRawShrBagOf_perm hsb_perm'.symm) $$ Hsb_rem
    | true =>
      obtain ⟨ℓ_shr, w₀, vh_w, hfind_w, hlk_w⟩ :=
        State.exists_findSharedLoanVal?_of_lookup hwf.wf.allUniqueAbs hwf.uniqueLoanShr hlook h_inShr
      obtain ⟨u_pl, hv_s, hSℓ, hnls_w, hvm⟩ := hval ℓ_shr w₀ hfind_w
      obtain ⟨u_llbc, hu, hvm_u⟩ := valMatchesLLBCShr_lookup' hlk_w hvm
      dsimp only [ValMatchesLLBCShr] at hvm_u
      rcases hvm_u with ⟨shrOrig, hρ_σ, hS_σ, hm_u, _, _⟩
      cases hm_u with | @refMut _ _ ℓ_pl v_in _ _ _ _ _ fplain =>
      have hwt_hv : DataValHasTy hu (eraseTyData τ₀) := by
        obtain ⟨hv_wt, hget_wt, hty_wt⟩ := hwf.symWT σ (.refMut r τ₀)
          (stateContainsSymWithTy_of_lookup hlook (by simp [valContainsSymWithTy]))
        have heq_hv : hv_wt = hu := by
          have : ρ.vars.lookup? (.sym σ) = some hv_wt := hget_wt
          rw [hρ_σ] at this; cases this; rfl
        subst heq_hv; simpa [eraseTyData] using hty_wt
      iexists ℓ_pl, v_in, hu, (.shared (.borrowMut ℓ_pl v_in) shrOrig)
      isplitl []; · ipureintro; exact ⟨hwt_hv, hρ_σ, hS_σ, rfl⟩
      iintro %ρ₂ %hρ₂_vars
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      have hvh_s : (holeToValHole h).insideSharedValue = Bool.true := by
        rw [holeToValHole_insideSharedValue]; exact h_inShr
      have hL'_old_id : ∀ ℓ', v_r.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
        have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id₀ v_r hget] at hc; cases hc
        dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
      have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
          ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
        have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
      have hρ_top : v_r.isBot = Bool.false → ρ₂.vars.lookup? (identKey id₀) = ρ.vars.lookup? (identKey id₀) := fun _ => by
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
      have hρ₀ : ρ₂.vars.lookup? (.sym σ₀) = some hu := by
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
      have hid_eq : fracsEnv id₀ = (if id₀ == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id₀) := by
        simp [FracMap.empty_add]
      icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
        ⟨Hid, Hrest⟩
      ihave Hid' : OwnIdEntry (GF := GF) γt L' S S_sym ρ₂.vars uMap bMap fracsEnv loanFracsEnv id₀ v_r' $$ [Hid]
      · iapply (OwnIdEntry.congr_frac
          (fracs := fun id' => if id' == id₀ then FracMap.add FracMap.empty (fracsEnv id₀) else fracsEnv id')
          hid_eq rfl)
        iapply (OwnIdEntry.update_at_shared_hole (P_tok := (emp : IProp GF)) (f_w := FracMap.empty)
          (huw := fun {q_amb a f_b f_l u_llbc hu_p} => by
            iintro ⟨Hsh, _⟩
            have Hsh_rho : OwnShrPayload (GF := GF) γt L S ρ.vars q_amb a f_b f_l (.symB σ (.refMut r τ₀)) u_llbc hu_p S_sym ⊢
                ⌜hu_p = hu⌝ ∗ OwnShrPayload γt L S ρ.vars q_amb a f_b f_l (.symB σ (.refMut r τ₀)) u_llbc hu S_sym := by
              dsimp only [OwnShrPayload]
              iintro ⟨%shr', ⟨%hρ_p, %hp2⟩, Hcells⟩
              have heq_p : hu_p = hu := by rw [hρ_σ] at hρ_p; cases hρ_p; rfl
              subst heq_p
              isplitl []; · ipureintro; rfl
              · iexists shr'; isplitl []; · ipureintro; exact ⟨hρ_p, hp2⟩
                · iexact Hcells
            icases Hsh_rho $$ Hsh with ⟨%heq_p, Hsh⟩
            subst heq_p
            iapply (OwnShrPayload.expandSymRefMut (L' := L') (S_sym' := S_sym) (ρ' := ρ₂.vars)
              hnoBor hS_σ (by simp [L']) hρ₀)
            iexact Hsh)
          hvl hvu hvh_s ((val_isBot_false_of_update_ne_bot' hvu rfl).trans (val_isBot_false_of_lookup_ne_bot' hvl rfl).symm)
          (fun hn => False.elim (by
            have hnv := valHasNoBorrowMutAndLoans_of_lookup hn hvl
            simp [valHasNoBorrowMutAndLoans] at hnv))
          hρ_top hL'_old_id (fun _ _ => rfl) hρ_id_vars (fun _ _ => rfl))
        · isplitl [Hid]; · iexact Hid
          · ipureintro; trivial
      ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
          OwnIdEntry (GF := GF) γt L' S S_sym ρ₂.vars uMap bMap fracsEnv loanFracsEnv id' w') $$ [Hrest]
      · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
          by_cases hne_id : id' = id₀
          · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
          · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            have hg' : Ω id' = some w' := by
              show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
            refine (OwnIdEntry.congr_env (ρ₁ := ρ₂.vars)
              (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀])).trans ?_
            exact OwnIdEntry.congr_loanMap fun ℓ' hc => by
              have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
              dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl) $$ Hrest
      isplitl [Hid' Hrest']
      · rw [hΩ₁]; dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
        isplitl [Hid']; · iexact Hid'
        · iexact Hrest'
      · iapply (symRawShrBagOf_perm hsb_perm'.symm) $$ Hsb_rem
  icases Hprep with ⟨%ℓ_pl, %v_in, %hv, %r_sym,
      ⟨%hwt_hv, %hρ_σ, %hS_σ, %hlv_eq⟩, Hcont⟩
  have hrd : readHoleStateData? Ω ρ.vars h = some hv := by
    have hmap : (Ω.lookup h).map Val.stripLoans = some (.symB σ (.refMut r τ₀)) := by
      simp [hlook, Val.stripLoans]
    simpa [readHoleStateData?, hmap] using hρ_σ
  obtain ⟨f_h, hf_h⟩ := holeToITreeState_isSome_of_readHoleStateData (E := Eff) hrd
  have hfρ := holeToITreeState_eq_ret hf_h hrd
  obtain ⟨backA, hbackA⟩ := Option.isSome_iff_exists.mp (hbacks A_owner hA_mem)
  let A_owner_itree : RegionAbs :=
    { A_owner with
      vals := A_owner.vals ++ [.loanMut ℓ τ₀]
      projs := A_owner.projs.filter fun p => !(p.isProjLoans && (p.symId == σ)) }
  have hprojs_filter : (A_owner.projs.filter fun p => !(p.isProjLoans && (p.symId == σ))) = pre ++ suf := by
    have hno_own : ∀ p ∈ pre ++ suf, !(p.isProjLoans && (p.symId == σ)) = Bool.true := fun p hp => by
      have h1 := hnoOther A_owner (by rw [hΩ₁]; exact hA_mem) p (by simp [hAid, hp])
      by_cases hp1 : p.isProjLoans = Bool.true <;> by_cases hp2 : p.symId = σ <;>
        simp [hp1, hp2] at h1 ⊢
    have hflt : ∀ xs : List AbsProj, (∀ p ∈ xs, !(p.isProjLoans && (p.symId == σ)) = Bool.true) →
        xs.filter (fun p => !(p.isProjLoans && (p.symId == σ))) = xs := fun xs h =>
      List.filter_eq_self.mpr h
    rw [hprojs, List.filter_append, List.filter_append,
      hflt pre (fun p hp => hno_own p (List.mem_append_left _ hp)),
      hflt suf (fun p hp => hno_own p (List.mem_append_right _ hp))]
    simp [AbsProj.isProjLoans, AbsProj.symId]
  have hA_owner_eq : A_owner_itree = { A_owner with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } := by
    dsimp only [A_owner_itree]; rw [hprojs_filter]
  obtain ⟨ρ₂, hρ₂_def⟩ : ∃ ρ₂ : SemEnv Eff, ρ₂ =
      (ρ.setVar (.sym σ₀) hv).setBack ownerId
        (wrapBackExpandRefMut σ R_reg ℓ τ₀ A_owner A_owner_itree backA) := ⟨_, rfl⟩
  have hρ₂_vars : ρ₂.vars = (ρ.setVar (.sym σ₀) hv).vars := by rw [hρ₂_def]; rfl
  have hρ₂_back_self : ρ₂.getBack ownerId = some (wrapBackExpandRefMut σ R_reg ℓ τ₀ A_owner
      { A_owner with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } backA) := by
    rw [hρ₂_def, SemEnv.getBack_setBack]; simp [hA_owner_eq]
  have hρ₂_back_ne : ∀ bId : AbsId, bId ≠ ownerId → ρ₂.getBack bId = ρ.getBack bId := fun bId hne => by
    rw [hρ₂_def, SemEnv.getBack_setBack]; simp [hne]
  have hρ_old_sym : ∀ σ', ¬ Ω.FreshSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hnf => by
    have hne₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
    change ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ')
    rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
  have hρ_old_cs : ∀ σ', Ω.containsSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hc =>
    hρ_old_sym σ' (fun hfr => hfr hc)
  have hρ₀_get : ρ₂.getVar (.sym σ₀) = some hv := by
    change ρ₂.vars.lookup? (.sym σ₀) = some hv
    rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
  have hwf' := hwf.preserves_expandSymRefMut hm hlook hnoBor hfreshLoan hfresh₀ hupd huniq howner
    huniqOwner hprojs hmemReg hnoOther hnotAbs hρ_old_cs ⟨hv, hρ₀_get, hwt_hv⟩
  irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWith]
  rw [wpWith_applyReorgExpandSymRefMutITree _ M Φ_panic Ω h ownerId ℓ σ σ₀ R_reg τ₀ k ρ
    hf_h hfρ howner_orig (hAid ▸ hbackA)]
  rw [← hρ₂_def]
  iintro Hwp
  icases Hcont $$ %ρ₂ %hρ₂_vars with ⟨Henv', Hsb'⟩
  let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
  have hL_old_abs : ∀ B ∈ Ω.abs, ∀ ℓ', B.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun B hB ℓ' hc => by
    have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_abs B hB] at hc; cases hc
    dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
  have huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R_reg) :=
    fun p hp hcon => hnoOther A_owner (by rw [hΩ₁]; exact hA_mem) p (by simp [hAid, hp]) ⟨hcon.1, hcon.2.1⟩
  have hnd_in' : ({ A_owner with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf }).inSlotData.Nodup :=
    hwf'.projWF.inSlotNodup _ (by
      dsimp only [Ω', State.updateAbs]
      exact List.mem_map.mpr ⟨A_owner, by rw [hΩ₁]; exact hA_mem, by simp [hAid]⟩)
  let f_abs : RegionAbs → RegionAbs := fun B =>
    if B.absId == ownerId then { B with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf } else B
  have hf_abs_id : ∀ B : RegionAbs, (f_abs B).absId = B.absId := fun B => by
    dsimp only [f_abs]; split <;> rfl
  ihave Habs' : OwnAbsListNested (GF := GF) γt M L' S S_sym ρ₂ ctx fracsReq fracsOut Ω'.abs
      (edgesExtraOuts edges) (edgesExtraIns edges) $$ [Habs]
  · dsimp only [Ω', State.updateAbs]; rw [hΩ₁]; dsimp only [State.set]
    dsimp only [OwnAbsListNested]
    have h_map_eq : (Ω.abs.map fun A => if A.absId == ownerId then
        { A with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf } else A) =
        Ω.abs.map f_abs := rfl
    rw [h_map_eq, BI.BigSepL.bigSepL_map]
    iapply (BI.BigSepL.bigSepL_mono
      (Φ := fun _ B => OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq B.absId) (fracsOut B.absId)
        B (edgesExtraOuts edges B.absId) (edgesExtraIns edges B.absId))
      (fun {idx B} hgetB => by
        have hB := List.mem_of_getElem? hgetB
        rw [hf_abs_id B]
        by_cases hoid : B.absId = ownerId
        · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB hA_mem (hoid.trans hAid.symm)
          subst B
          have hfeq : f_abs A_owner = { A_owner with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf } := by
            dsimp only [f_abs]; simp [hAid]
          rw [hfeq]
          exact OwnAbsEntryNested.expandSymRefMut hprojs hmemReg hnoBor hS_σ hlv_eq (by simp [L'])
            (hL_old_abs A_owner hA_mem) huniqSlot hnd_in'
            hctx.loanChildSlot_isChildOut
            hbackA (hAid ▸ hρ₂_back_self)
        · have hfeq : f_abs B = B := by dsimp only [f_abs]; simp [beq_false_of_ne hoid]
          rw [hfeq]
          exact (OwnAbsEntryNested.congr_env (hρ₂_back_ne B.absId hoid)).trans
            (OwnAbsEntryNested.congr_loanMap (hL_old_abs B hB)))) $$ Habs
  have hls_eq_states :
      (∀ ℓ', Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ') ∧
      (∀ ℓ', Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ') ∧
      (∀ ℓ', Ω'.containsLoanMut ℓ' ↔ ℓ' = ℓ ∨ Ω.containsLoanMut ℓ') ∧
      (∀ ℓ', Ω'.containsLoan ℓ' ↔ ℓ' = ℓ ∨ Ω.containsLoan ℓ') ∧
      (∀ ℓ', (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) ↔
        (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true)) ∧
      (∀ ℓ', (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ' = Bool.true) ↔
        (∃ B ∈ Ω.abs, B.containsLoanShr ℓ' = Bool.true)) := by
    have henv_eq : ∀ id', Ω'.get? id' = (Ω.set id₀ v_r').get? id' := fun id' => by
      dsimp only [Ω', State.updateAbs, State.get?]; rw [hΩ₁]
    have habs_eq : Ω'.abs = Ω.abs.map fun B =>
        if B.absId == ownerId then { B with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } else B := by
      dsimp only [Ω', State.updateAbs]; rw [hΩ₁]; rfl
    have h_env_pred (p_v : Val → Bool) (hp_eq : ∀ ℓ' : Unit, p_v v_r' = p_v v_r) :
        (∃ id' u', Ω'.get? id' = some u' ∧ p_v u' = Bool.true) ↔
        (∃ id' u', Ω.get? id' = some u' ∧ p_v u' = Bool.true) := by
      constructor
      · rintro ⟨id', u', hg', hc'⟩; rw [henv_eq] at hg'
        by_cases he : id' = id₀
        · subst he; rw [State.set_self] at hg'; cases hg'; exact ⟨id', v_r, hget, by rwa [← hp_eq ()]⟩
        · rw [State.set_ne _ _ he] at hg'; exact ⟨id', u', hg', hc'⟩
      · rintro ⟨id', u', hg, hc⟩
        by_cases he : id' = id₀
        · subst he; rw [hget] at hg; cases hg
          exact ⟨id', v_r', by rw [henv_eq, State.set_self], by rwa [hp_eq ()]⟩
        · exact ⟨id', u', by rw [henv_eq, State.set_ne _ _ he]; exact hg, hc⟩
    have h_abs_same (p_a : RegionAbs → Bool)
        (hp_owner : p_a { A_owner with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } = p_a A_owner) :
        (∃ B' ∈ Ω'.abs, p_a B' = Bool.true) ↔ (∃ B ∈ Ω.abs, p_a B = Bool.true) := by
      rw [habs_eq]; simp only [List.mem_map]; constructor
      · rintro ⟨B', ⟨B, hB, rfl⟩, hc'⟩
        by_cases hoid : B.absId = ownerId
        · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB hA_mem (hoid.trans hAid.symm)
          subst B
          have hbeq : (A_owner.absId == ownerId) = true := by simp [hAid]
          simp only [hbeq, ↓reduceIte] at hc'
          rw [hp_owner] at hc'
          exact ⟨A_owner, hA_mem, hc'⟩
        · simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte] at hc'
          exact ⟨B, hB, hc'⟩
      · rintro ⟨B, hB, hc⟩
        by_cases hoid : B.absId = ownerId
        · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB hA_mem (hoid.trans hAid.symm)
          subst B
          have hbeq : (A_owner.absId == ownerId) = true := by simp [hAid]
          refine ⟨{ A_owner with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf },
            ⟨A_owner, hA_mem, by simp only [hbeq, ↓reduceIte]⟩, ?_⟩
          rwa [hp_owner]
        · exact ⟨B, ⟨B, hB, by simp [beq_false_of_ne hoid]⟩, hc⟩
    have h_env_ls : ∀ ℓ', (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) ↔
        (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) := fun ℓ' =>
      h_env_pred (·.containsLoanShr ℓ') (fun _ => hv_r'_eqs.2.1 ℓ')
    have h_abs_ls : ∀ ℓ', (∃ B' ∈ Ω'.abs, B'.containsLoanShr ℓ' = Bool.true) ↔
        (∃ B ∈ Ω.abs, B.containsLoanShr ℓ' = Bool.true) := fun ℓ' =>
      h_abs_same (·.containsLoanShr ℓ') (by
        simp [RegionAbs.containsLoanShr, List.any_append, Val.containsLoanShr])
    have h_ls : ∀ ℓ', Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ' := fun ℓ' => by
      simp only [State.containsLoanShr, h_env_ls ℓ', h_abs_ls ℓ']
    have h_br : ∀ ℓ', Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ' := fun ℓ' => by
      simp only [State.containsBorrowShrRes, h_env_pred (·.containsBorrowShrRes ℓ') (fun _ => hv_r'_eqs.1 ℓ'),
        h_abs_same (·.containsBorrowShrRes ℓ') (by
          simp [RegionAbs.containsBorrowShrRes, List.any_append, Val.containsBorrowShrRes])]
    have h_lm : ∀ ℓ', Ω'.containsLoanMut ℓ' ↔ ℓ' = ℓ ∨ Ω.containsLoanMut ℓ' := fun ℓ' => by
      by_cases he : ℓ' = ℓ
      · subst he
        simp only [_root_.true_or]
        refine iff_of_true (.inr ⟨{ A_owner with vals := A_owner.vals ++ [.loanMut ℓ' τ₀], projs := pre ++ suf }, ?_, ?_⟩) trivial
        · rw [habs_eq]; exact List.mem_map.mpr ⟨A_owner, hA_mem, by simp [hAid]⟩
        · simp [RegionAbs.containsLoanMut, List.any_append, Val.containsLoanMut]
      · rw [iff_false_intro he, _root_.false_or]
        have he_env : (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanMut ℓ' = Bool.true) ↔
            (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanMut ℓ' = Bool.true) :=
          h_env_pred (·.containsLoanMut ℓ') (fun _ => hv_r'_eqs.2.2.1 ℓ')
        have h_abs_lm : (∃ B' ∈ Ω'.abs, B'.containsLoanMut ℓ' = Bool.true) ↔
            (∃ B ∈ Ω.abs, B.containsLoanMut ℓ' = Bool.true) := by
          refine h_abs_same (·.containsLoanMut ℓ') ?_
          have h_lm_v : (Val.loanMut ℓ τ₀).containsLoanMut ℓ' = Bool.false := by
            simp [Val.containsLoanMut]; exact he
          simp [RegionAbs.containsLoanMut, List.any_append, h_lm_v]
        simp only [State.containsLoanMut, he_env, h_abs_lm]
    have h_ln : ∀ ℓ', Ω'.containsLoan ℓ' ↔ ℓ' = ℓ ∨ Ω.containsLoan ℓ' := fun ℓ' => by
      by_cases he : ℓ' = ℓ
      · subst he
        simp only [_root_.true_or]
        refine iff_of_true (.inr ⟨{ A_owner with vals := A_owner.vals ++ [.loanMut ℓ' τ₀], projs := pre ++ suf }, ?_, ?_⟩) trivial
        · rw [habs_eq]; exact List.mem_map.mpr ⟨A_owner, hA_mem, by simp [hAid]⟩
        · simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, List.any_append, Val.containsLoan]
      · rw [iff_false_intro he, _root_.false_or]
        have he_env : (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoan ℓ' = Bool.true) ↔
            (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoan ℓ' = Bool.true) :=
          h_env_pred (·.containsLoan ℓ') (fun _ => hv_r'_eqs.2.2.2 ℓ' he)
        have h_abs_ln : (∃ B' ∈ Ω'.abs, B'.containsLoan ℓ' = Bool.true) ↔
            (∃ B ∈ Ω.abs, B.containsLoan ℓ' = Bool.true) := by
          refine h_abs_same (·.containsLoan ℓ') ?_
          have hp_pre : (pre ++ suf).any (·.containsLoan ℓ') = A_owner.projs.any (·.containsLoan ℓ') := by
            rw [hprojs, List.append_assoc, List.any_append, List.any_append, List.singleton_append, List.any_cons]
            simp [AbsProj.containsLoan]
          have h_ln_v : (Val.loanMut ℓ τ₀).containsLoan ℓ' = Bool.false := by
            simp [Val.containsLoan]; exact he
          simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
            List.any_append, h_ln_v, hp_pre]
        simp only [State.containsLoan, he_env, h_abs_ln]
    exact ⟨h_ls, h_br, h_lm, h_ln, h_env_ls, h_abs_ls⟩
  have huniq₁ : Ω₁.UniqueLoanShr := fun ℓ' => by
    have h := hwf'.uniqueLoanShr ℓ'
    have habs : absSumCnt (Val.countLoanShr ℓ') Ω'.abs = absSumCnt (Val.countLoanShr ℓ') Ω₁.abs := by
      dsimp only [Ω', State.updateAbs, absSumCnt]
      have hm_eq : (Ω₁.abs.map fun A =>
          listSumCnt (Val.countLoanShr ℓ')
            (if A.absId == ownerId then { A with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } else A).vals) =
          Ω₁.abs.map fun A => listSumCnt (Val.countLoanShr ℓ') A.vals := by
        refine List.map_congr_left fun B hB => ?_
        by_cases hoid : B.absId = ownerId
        · have hB_orig : B ∈ Ω.abs := by rwa [hΩ₁] at hB
          have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB_orig hA_mem (hoid.trans hAid.symm)
          subst B
          have hbeq : (A_owner.absId == ownerId) = true := by simp [hAid]
          simp only [hbeq, ↓reduceIte]
          simp only [listSumCnt_append]
          simp [listSumCnt, Val.countLoanShr]
        · simp [beq_false_of_ne hoid]
      simpa [List.map_map, Function.comp_def] using congrArg List.sum hm_eq
    rcases h with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by rw [← habs]; exact h3, by rw [← habs]; exact h4⟩
  have hfind_rel : ∀ ℓ' w₀, Ω.findSharedLoanVal? ℓ' = some w₀ →
      ∃ w₁, Ω'.findSharedLoanVal? ℓ' = some w₁ ∧
        (w₁ = w₀ ∨ ∃ vh_w, w₀.lookup vh_w = some (.symB σ (.refMut r τ₀)) ∧ w₀.update vh_w w_new = some w₁) := by
    intro ℓ' w₀ hfw
    have hall₁ : Ω₁.AllUniqueAbs := by
      simpa [State.AllUniqueAbs, hΩ₁] using hwf.wf.allUniqueAbs
    dsimp only [Ω']
    rw [State.findSharedLoanVal?_updateAbs_loanMut hall₁ howner]
    exact State.findSharedLoanVal?_update_of_countZero'
      hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
  have hval' : ∀ ℓ' v_shr, Ω'.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u_pl hv_s, S ℓ' = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L' S ρ₂.vars v_shr u_pl hv_s S_sym := by
    intro ℓ' v_shr hf'
    have hall₁ : Ω₁.AllUniqueAbs := by
      simpa [State.AllUniqueAbs, hΩ₁] using hwf.wf.allUniqueAbs
    have hf₁ : Ω₁.findSharedLoanVal? ℓ' = some v_shr := by
      rwa [← State.findSharedLoanVal?_updateAbs_loanMut hall₁ howner ℓ']
    have hc_Ω : Ω.containsLoanShr ℓ' := (hls_eq_states.1 ℓ').mp
      (State.containsLoanShr_of_findSharedLoanVal?_self' hwf'.uniqueLoanShr hf')
    obtain ⟨w, hfw⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ') hc_Ω
    obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_update_of_countZero'
      hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) hw_nls_cnt hfw
    rw [hf₁] at hfw'; cases hfw'
    obtain ⟨u_pl, hv_s, hSℓ, hnls_w, hvm⟩ := hval ℓ' w hfw
    have hL'_w : ∀ ℓ'', w.containsLoan ℓ'' = Bool.true → L ℓ'' = L' ℓ'' := fun ℓ'' hc => by
      have hne_ℓ : ℓ'' ≠ ℓ := fun he => by
        subst he
        exact hfreshLoan (containsLoan_of_findSharedLoanVal? hfw (.inr hc))
      dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
    have hvm' : ValMatchesLLBCShr L' S ρ₂.vars w u_pl hv_s S_sym :=
      ValMatchesLLBCShr.congr_loanMap hL'_w
        (ValMatchesLLBCShr.congr_env
          (fun σ' hc => (hρ_old_sym σ' (state_not_freshSym_of_findSharedLoanVal? hwf.uniqueLoanShr hfw σ' hc)).symm)
          hvm)
    rcases hrel with rfl | ⟨vh_w, hlk_w, hup_w⟩
    · exact ⟨u_pl, hv_s, hSℓ, hnls_w, hvm'⟩
    · refine ⟨u_pl, hv_s, hSℓ, hnls_w, ?_⟩
      have hρ_σ' : ρ₂.vars.lookup? (.sym σ) = some hv :=
        (hρ_old_sym σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' hσ_mem))).trans hρ_σ
      have hS_σ_sh : ∃ shrOrig', S_sym σ = some (.shared (.borrowMut ℓ_pl v_in) shrOrig') := by
        obtain ⟨u_llbc_w, hu_w, hvm_u⟩ := valMatchesLLBCShr_lookup' hlk_w hvm
        dsimp only [ValMatchesLLBCShr] at hvm_u
        rcases hvm_u with ⟨shr', _, hS', _, _, _⟩
        rw [hS_σ] at hS'; cases hS'
        dsimp only [SymReal.lv] at hlv_eq; subst hlv_eq; exact ⟨shr', hS_σ⟩
      obtain ⟨shrOrig', hS_σ'⟩ := hS_σ_sh
      exact ValMatchesLLBCShr.update_at_hole (fun {u_llbc_u hu_u} hvm_u => by
        have h_hu : hu_u = hv := by
          obtain ⟨_, hρ_u, _, _, _, _⟩ := hvm_u
          rw [hρ_σ'] at hρ_u; cases hρ_u; rfl
        subst h_hu
        exact ValMatchesLLBCShr.expandSymRefMut hnoBor hS_σ' (by simp [L'])
          (by simpa [SemEnv.getVar] using hρ₀_get) hvm_u) hlk_w hup_w hvm'
  have hw_eval : EvalValData Ω' ρ₂.vars w_new (some hv) :=
    .borrowMut ℓ (by
      have hmk : EvalValData Ω' ρ₂.vars (.sym σ₀ τ₀) (some hv) := by
        have hlk : ρ₂.vars.lookup? (.sym σ₀) = some hv := by simpa [SemEnv.getVar] using hρ₀_get
        rw [← hlk]; exact .sym σ₀ τ₀
      exact hmk)
  have hagree' : ShrCtxLocalEvalAgree qTargets Ω' ρ₂.vars S :=
    ShrCtxLocalEvalAgree.update_sym_hole hwf.uniqueLoanShr hagree hρ_σ
      (fun σ' hnf => hρ_old_sym σ' hnf) hw_eval hfind_rel
  have hpool_eq : shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
      shrTokBag γt L' S f_pool ls_pool :=
    shrTokBag_congr_loanMap fun ℓ' _ hs => by
      have hne_ℓ : ℓ' ≠ ℓ := fun he => by
        subst he
        obtain ⟨q_p, hfp⟩ := Option.isSome_iff_exists.mp hs
        have hSℓ' := hS ℓ' (by
          cases hx : ((foldEnvFrac Ω.env fracsEnv).add (foldAbsFrac Ω.abs fracsOut) ℓ') with
          | none =>
            dsimp only [FracMap.add] at hx ⊢
            rw [hfp, hx]; rfl
          | some q_rest =>
            dsimp only [FracMap.add] at hx ⊢
            rw [hfp, hx]; rfl)
        obtain ⟨⟨u_pl, hv_s⟩, hS_eq⟩ := Option.isSome_iff_exists.mp hSℓ'
        by_cases hqt_ℓ : qTargets ℓ' = none
        · obtain ⟨w, hfw, _⟩ := hagree ℓ' u_pl hv_s hqt_ℓ hS_eq
          exact hfreshLoan (State.containsLoan_of_containsLoanShr (State.containsLoanShr_of_findSharedLoanVal?_self' hwf.uniqueLoanShr hfw))
        · obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp hqt_ℓ)
          exact hfreshLoan ((State.containsLoan_iff_five Ω ℓ').mpr (.inr (.inl (hqt ℓ' q' hq').1)))
      dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
  ihave Hpool' : shrTokBag (GF := GF) γt L' S f_pool ls_pool $$ [Hpool]
  · iapply hpool_eq $$ Hpool
  imodintro
  iexists ρ₂
  isplitl []; · ipureintro; exact hwf'
  isplitl [Henv' Habs' Hpool' Hsb']
  · dsimp only [OwnStateNestedBaseFrameAt, OwnStateNested]
    iexists L', S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []
    · ipureintro
      exact ExtSymCtxPin.of_expandSymRefMut' hExt hfresh₀ hupd habs_nodup hA_mem hAid hprojs
    iexists edges
    isplitl []
    · ipureintro
      have hmap_ids : Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
        dsimp only [Ω', State.updateAbs]; rw [hΩ₁]; dsimp only [State.set]
        rw [List.map_map]
        exact List.map_congr_left fun B _ => by by_cases he : B.absId = ownerId <;> simp [he]
      have hfold_abs : foldAbsFrac Ω'.abs fracsOut = foldAbsFrac Ω.abs fracsOut :=
        foldAbsFrac_congr_absId hmap_ids fun _ _ => rfl
      have hfold_env : foldEnvFrac Ω'.env fracsEnv = foldEnvFrac Ω.env fracsEnv ∧
          foldEnvFrac Ω'.env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
        have henv_eq : Ω'.env = (Ω.set id₀ v_r').env := by dsimp only [Ω', State.updateAbs]; rw [hΩ₁]
        rw [henv_eq]
        have hfe : (fun id' => if id' == id₀ then fracsEnv id₀ else fracsEnv id') = fracsEnv :=
          funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
        have hfl : (fun id' => if id' == id₀ then loanFracsEnv id₀ else loanFracsEnv id') = loanFracsEnv :=
          funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
        constructor
        · dsimp only [State.set]
          have h1 := foldEnvFrac_set_of_some fracsEnv (fracsEnv id₀) hget (w := v_r')
          rw [hfe] at h1; exact h1.trans (foldEnvFrac_delete fracsEnv hget).symm
        · dsimp only [State.set]
          have h1 := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id₀) hget (w := v_r')
          rw [hfl] at h1; exact h1.trans (foldEnvFrac_delete loanFracsEnv hget).symm
      have habs_nodup' : (Ω'.abs.map RegionAbs.absId).Nodup := by rw [hmap_ids]; exact habs_nodup
      have hsb_nd' : (stateValSymBs Ω').Nodup := by
        have hnd_er : ((stateValSymBs Ω).erase σ).Nodup := hsb_nd.erase σ
        have hperm_er : (stateValSymBs Ω').Perm ((stateValSymBs Ω).erase σ) := by
          have h_u := stateValSymBs_updateAbs_loanMut (ownerId := ownerId) (A_owner := A_owner)
            (ℓ := ℓ) (τ₀ := τ₀) (projs' := pre ++ suf)
            (by simpa [hΩ₁, State.AllUniqueAbs] using hwf.wf.allUniqueAbs) howner
          have h_s := stateValSymBs_set_perm_diff hget hvl hvu
          have h_w : valAllSymBs w_new = [] := by simp [w_new, valAllSymBs]
          have h_o : valAllSymBs (.symB σ (.refMut r τ₀)) = [σ] := rfl
          rw [h_w, h_o, List.append_nil] at h_s
          have h3 := List.perm_cons_erase hσ_mem
          have h_perm_er : (stateValSymBs (Ω.set id₀ v_r')).Perm ((stateValSymBs Ω).erase σ) := by
            rw [List.perm_iff_count] at h_s h3 ⊢
            intro s; have hc1 := h_s s; have hc3 := h3 s
            simp only [List.count_append, List.count_cons, List.count_nil] at hc1 hc3; omega
          rw [← hΩ₁] at h_perm_er
          exact h_u.trans h_perm_er
        exact hperm_er.nodup_iff.mpr hnd_er
      have hsb_dom' : ∀ σ' ∈ stateValSymBs Ω', (S_sym σ').isSome = Bool.true := fun σ' hm' => by
        have hm_Ω : σ' ∈ stateValSymBs Ω := by
          have h_u := stateValSymBs_updateAbs_loanMut (ownerId := ownerId) (A_owner := A_owner)
            (ℓ := ℓ) (τ₀ := τ₀) (projs' := pre ++ suf)
            (by simpa [hΩ₁, State.AllUniqueAbs] using hwf.wf.allUniqueAbs) howner
          have hm1 := h_u.mem_iff.mp hm'
          rw [hΩ₁] at hm1
          have h1 := (stateValSymBs_set_perm_diff hget hvl hvu).mem_iff.mp (List.mem_append.mpr (.inl hm1))
          rcases List.mem_append.mp h1 with hm_Ω | hm_w
          · exact hm_Ω
          · simp [valAllSymBs] at hm_w
        exact hsb_dom σ' hm_Ω
      have hproj_dom' : ∀ B' ∈ Ω'.abs, ∀ p ∈ B'.projs, p.isPending = Bool.false →
          ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
        intro B' hB' p hp hnp
        dsimp only [Ω', State.updateAbs] at hB'
        rw [hΩ₁, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hoid : B.absId = ownerId
        · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB hA_mem (hoid.trans hAid.symm)
          subst B
          simp only [hAid, beq_self_eq_true, ↓reduceIte] at hp
          exact hproj_dom A_owner hA_mem p (by rw [hprojs]; exact List.mem_append.mpr (by
            rcases List.mem_append.mp hp with hp_pre | hp_suf
            · exact .inl (List.mem_append_left _ hp_pre)
            · exact .inr hp_suf)) hnp
        · simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte] at hp
          exact hproj_dom B hB p hp hnp
      have hedges' : HandoffEdgesWF Ω' edges := hedges.of_map fun B hB => by
        dsimp only [Ω', State.updateAbs]
        refine ⟨_, List.mem_map_of_mem (by rw [hΩ₁]; exact hB), ?_, ?_⟩ <;> (split <;> rfl)
      have hchildTys' : ∀ B ∈ Ω'.abs, ctx.childTys B.absId = B.childOutTys := by
        intro B hB
        dsimp only [Ω', State.updateAbs] at hB
        rw [hΩ₁, List.mem_map] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        by_cases hoid : B₀.absId = ownerId
        · simp only [hoid, beq_self_eq_true, ↓reduceIte]; simpa [hoid] using hchildTys B₀ hB₀
        · simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte]; exact hchildTys B₀ hB₀
      have hremAbs' : ∀ B ∈ Ω'.abs,
          (∀ vs, ctx.remAbs B.absId vs ⊢ ctx.remAbs B.absId vs ∗ ctx.remAbs B.absId vs) ∨
          ((Ω'.removeAbs B.absId).abs.countP fun C => C.waitsOn.contains B.absId) ≤ 1 := by
        intro B hB
        dsimp only [Ω', State.updateAbs] at hB
        rw [hΩ₁, List.mem_map] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        have hBid : (if B₀.absId == ownerId then
            { B₀ with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf } else B₀).absId = B₀.absId := by
          split <;> rfl
        have hcnt_eq : ∀ (aid : AbsId) (xs : List RegionAbs),
            (((xs.map (fun C => if C.absId == ownerId then
                { C with vals := A_owner.vals ++ [Val.loanMut ℓ τ₀], projs := pre ++ suf } else C)).filter
              (fun C => C.absId != aid)).countP fun C => C.waitsOn.contains aid) =
              ((xs.filter (fun C => C.absId != aid)).countP fun C => C.waitsOn.contains aid) :=
          fun aid xs => countP_waitsOn_removeAbs_map _ (fun C => by split <;> rfl) (fun C => by split <;> rfl) aid xs
        dsimp only [Ω', State.removeAbs, State.updateAbs]
        rw [hΩ₁, hBid, hcnt_eq]
        exact hremAbs B₀ hB₀
      exact ⟨⟨habs_nodup', hsb_nd', hsb_dom', hproj_dom', hls_nodup, hpool_mem,
        fun ℓ' hc' => hpool_res ℓ' ((hls_eq_states.1 ℓ').mp hc'),
        fun ℓ' h_ex => by
          rw [hfold_env.1, hfold_env.2, hfold_abs]
          exact hshr_env ℓ' ((hls_eq_states.2.2.2.2.1 ℓ').mp h_ex),
        fun ℓ' B' hB' hcl' => by
          rw [hfold_env.1, hfold_abs]
          dsimp only [Ω', State.updateAbs] at hB'
          rw [hΩ₁, List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          by_cases hoid : B.absId = ownerId
          · have hBA : B = A_owner := abs_eq_of_nodup_absId habs_nodup hB hA_mem (hoid.trans hAid.symm)
            subst B
            simp only [hAid, beq_self_eq_true, ↓reduceIte] at hcl' ⊢
            have hcl_A : A_owner.containsLoanShr ℓ' = Bool.true := by
              simpa [RegionAbs.containsLoanShr, List.any_append, Val.containsLoanShr] using hcl'
            rw [← hAid]
            exact hshr_abs ℓ' A_owner hA_mem hcl_A
          · simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte] at hcl' ⊢
            exact hshr_abs ℓ' B hB hcl',
        fun ℓ' q' hqf =>
          ⟨(hls_eq_states.2.1 ℓ').mpr (hqt ℓ' q' hqf).1,
           fun hc => (hqt ℓ' q' hqf).2.1 ((hls_eq_states.1 ℓ').mp hc),
           by rw [hfold_env.1, hfold_abs]; exact (hqt ℓ' q' hqf).2.2⟩,
        fun ℓ' hs => by rw [hfold_env.1, hfold_abs] at hs; exact hS ℓ' hs,
        hval', hagree',
        fun ℓ' ℓ_pl' hLe => by
          have hne_ℓ : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ (hL_ext ℓ' ℓ_pl' hLe).1)
          refine ⟨(hls_eq_states.2.2.2.1 ℓ').mpr (.inr (hL_ext ℓ' ℓ_pl' hLe).1),
            fun hc => (hL_ext ℓ' ℓ_pl' hLe).2.1 ((hls_eq_states.1 ℓ').mp hc),
            fun hc => (hls_eq_states.2.2.1 ℓ').mp hc |>.elim
              (fun he => hne_ℓ he) (hL_ext ℓ' ℓ_pl' hLe).2.2.1,
            by dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; exact (hL_ext ℓ' ℓ_pl' hLe).2.2.2⟩,
        hS_ext, hchildTys', hremAbs'⟩, hedges'⟩
    · irevert Habs' Hsb'
      dsimp only [Ω', State.updateAbs]
      rw [hΩ₁]
      iintro Habs' Hsb'
      iframe Henv' Habs' Hpool' Hsb'
  · iexact Hwp

private inductive RefRegionEquiv : Ty → Ty → Prop where
  | self (τ : Ty) : RefRegionEquiv τ τ
  | ref (r₁ r₂ : RegionVar) (τ₀ : Ty) : RefRegionEquiv (.ref r₁ τ₀) (.ref r₂ τ₀)
  | pair {τ₀ τ₀' τ₁ τ₁' : Ty} : RefRegionEquiv τ₀ τ₀' → RefRegionEquiv τ₁ τ₁' →
      RefRegionEquiv (.pair τ₀ τ₁) (.pair τ₀' τ₁')
  | sum {τ₀ τ₀' τ₁ τ₁' : Ty} : RefRegionEquiv τ₀ τ₀' → RefRegionEquiv τ₁ τ₁' →
      RefRegionEquiv (.sum τ₀ τ₁) (.sum τ₀' τ₁')
  | refMut (r : RegionVar) {τ τ' : Ty} : RefRegionEquiv τ τ' →
      RefRegionEquiv (.refMut r τ) (.refMut r τ')

private theorem RefRegionEquiv.symm {τ₁ τ₂ : Ty} (h : RefRegionEquiv τ₁ τ₂) : RefRegionEquiv τ₂ τ₁ := by
  induction h with
  | self τ => exact .self τ
  | ref r₁ r₂ τ₀ => exact .ref r₂ r₁ τ₀
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sum _ _ ih₀ ih₁ => exact .sum ih₀ ih₁
  | refMut r _ ih => exact .refMut r ih

private theorem RefRegionEquiv.eraseTyData_eq {τ₁ τ₂ : Ty} (h : RefRegionEquiv τ₁ τ₂) :
    eraseTyData τ₁ = eraseTyData τ₂ := by
  induction h <;> simp [eraseTyData, *]

private theorem RefRegionEquiv.sizeof_eq {τ₁ τ₂ : Ty} (h : RefRegionEquiv τ₁ τ₂) :
    τ₁.sizeof = τ₂.sizeof := by
  induction h <;> simp [Ty.sizeof, *]

private theorem RefRegionEquiv.hasBorrows_eq {τ₁ τ₂ : Ty} (h : RefRegionEquiv τ₁ τ₂) :
    τ₁.hasBorrows = τ₂.hasBorrows := by
  induction h <;> simp [Ty.hasBorrows, *]

private theorem RefRegionEquiv.hasRef_eq {τ₁ τ₂ : Ty} (h : RefRegionEquiv τ₁ τ₂) :
    τ₁.hasRef = τ₂.hasRef := by
  induction h <;> simp [Ty.hasRef, *]

private theorem RefRegionEquiv.flatMut_eq {τ₁ τ₂ : Ty} (h : RefRegionEquiv τ₁ τ₂) :
    τ₁.flatMut = τ₂.flatMut := by
  induction h with
  | self _ | ref _ _ _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ => simp [Ty.flatMut, ih₀, ih₁]
  | refMut _ h ih => simp [Ty.flatMut, h.hasBorrows_eq]

private theorem RefRegionEquiv.isNestedMutSlot_eq {τ₁ τ₂ : Ty} (h : RefRegionEquiv τ₁ τ₂) :
    isNestedMutSlot τ₁ = isNestedMutSlot τ₂ := by
  simp [isNestedMutSlot, h.hasBorrows_eq, h.flatMut_eq]

private theorem RefRegionEquiv.symShrLeaves_eq {τ₁ τ₂ : Ty} (h : RefRegionEquiv τ₁ τ₂) :
    ∀ (v : LLBC.Val) (hv : DataVal), symShrLeaves τ₁ v hv = symShrLeaves τ₂ v hv := by
  induction h with
  | self _ => intro _ _; rfl
  | ref _ _ _ => intro v hv; cases v <;> rfl
  | pair _ _ ih₀ ih₁ =>
    intro v hv; cases v <;> cases hv <;> simp [symShrLeaves, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ =>
    intro v hv
    cases v with
    | left v₀ _ => cases hv <;> simp [symShrLeaves, ih₀]
    | right v₁ _ => cases hv <;> simp [symShrLeaves, ih₁]
    | _ => rfl
  | refMut _ h' ih => intro v hv; cases v <;> simp [symShrLeaves, h'.hasRef_eq, ih]

private theorem RefRegionEquiv.ownPlainValTy_mp {τ₁ τ₂ : Ty} (h : RefRegionEquiv τ₁ τ₂) :
    ∀ {v : LLBC.Val} {hv : DataVal}, OwnPlainValTy τ₁ v hv → OwnPlainValTy τ₂ v hv := by
  induction h with
  | self _ => exact id
  | ref _ _ _ => intro v hv hp; cases hp
  | pair _ _ ih₀ ih₁ =>
    intro v hv hp; cases hp with
    | pair h₀ h₁ => exact .pair (ih₀ h₀) (ih₁ h₁)
  | sum h₀ h₁ ih₀ ih₁ =>
    intro v hv hp; cases hp with
    | left h' hsz => exact .left (ih₀ h') (hsz.trans h₁.sizeof_eq)
    | right h' hsz => exact .right (ih₁ h') (hsz.trans h₀.sizeof_eq)
  | refMut _ _ _ => intro v hv hp; cases hp

private theorem RefRegionEquiv.symTyMatchesOwn_mp {τ₁ τ₂ : Ty} (h : RefRegionEquiv τ₁ τ₂) :
    ∀ {v : LLBC.Val} {hv : DataVal}, SymTyMatchesOwn τ₁ v hv → SymTyMatchesOwn τ₂ v hv := by
  induction h with
  | self _ => exact id
  | ref _ _ τ₀ =>
    intro v hv hm; cases hm with
    | ref ht => exact .ref ht
  | pair _ _ ih₀ ih₁ =>
    intro v hv hm; cases hm with
    | pair h₀ h₁ => exact .pair (ih₀ h₀) (ih₁ h₁)
  | sum h₀ h₁ ih₀ ih₁ =>
    intro v hv hm; cases hm with
    | left h' hsz => exact .left (ih₀ h') (hsz.trans h₁.sizeof_eq)
    | right h' hsz => exact .right (ih₁ h') (hsz.trans h₀.sizeof_eq)
  | refMut r h' ih =>
    intro v hv hm; cases hm with
    | refMut his houter hnoshr hsz ht hplain hshr =>
      exact .refMut his houter hnoshr (hsz.trans h'.sizeof_eq) (h'.eraseTyData_eq ▸ ht)
        (fun hnb => h'.ownPlainValTy_mp (hplain (h'.hasBorrows_eq.trans hnb)))
        (fun hhs => ih (hshr (h'.hasRef_eq.trans hhs)))

private theorem absMutBorrowOutputsNested_congr_refChange {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots₁ slots₂ : List (Loan × Ty)} {hvs : List DataVal},
      List.Forall₂ (fun p q => p.1 = q.1 ∧ RefRegionEquiv p.2 q.2) slots₁ slots₂ →
      absMutBorrowOutputsNested (GF := GF) γt L ctx slots₁ hvs ⊢
        absMutBorrowOutputsNested γt L ctx slots₂ hvs
  | [], [], [], .nil => .rfl
  | [], [], _ :: _, .nil => .rfl
  | [], (_ :: _), _, h => by cases h
  | (_ :: _), [], _, h => by cases h
  | (ℓ₁, τ₁) :: _, (ℓ₂, τ₂) :: _, [], _ => .rfl
  | (ℓ₁, τ₁) :: r₁, (ℓ₂, τ₂) :: r₂, hv :: hvs, .cons ⟨hℓ, hτ⟩ hrest => by
    subst hℓ
    dsimp only [absMutBorrowOutputsNested]
    have ih := absMutBorrowOutputsNested_congr_refChange (γt := γt) (L := L)
      (ctx := ctx) (hvs := hvs) hrest
    rw [hτ.isNestedMutSlot_eq]
    by_cases hn : isNestedMutSlot τ₂ = Bool.true
    · simp only [hn, ↓reduceIte]
      refine BI.sep_mono ?_ ih
      iintro ⟨%v_new, %shr_new, Hpt, Hbag, Hres, %hm, %htok⟩
      iexists v_new, shr_new; iframe Hpt Hbag Hres
      ipureintro; exact ⟨hτ.symTyMatchesOwn_mp hm, hτ.symShrLeaves_eq v_new hv ▸ htok⟩
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      refine BI.sep_mono ?_ ih
      iintro ⟨%v_out, Hpt, %hp⟩
      iexists v_out; iframe Hpt
      ipureintro; exact hτ.ownPlainValTy_mp hp

private theorem val_ty_update_refRegionEquiv {u w : Val} (hrew : RefRegionEquiv w.ty u.ty) :
    ∀ {v v' : Val} {vh : ValHole},
      v.lookup vh = some u → v.update vh w = some v' → RefRegionEquiv v'.ty v.ty := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup; exact hrew
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair a b iha ihb =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup; exact hrew
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', heq⟩ := hup
        have ih := iha hlk ha'; subst heq; exact .pair ih (.self b.ty)
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨b', hb', heq⟩ := hup
        have ih := ihb hlk hb'; subst heq; exact .pair (.self a.ty) ih
  | left a _ iha =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup; exact hrew
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', heq⟩ := hup
      have ih := iha hlk ha'; subst heq; exact .sum ih (.self _)
  | right a _ iha =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup; exact hrew
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', heq⟩ := hup
      have ih := iha hlk ha'; subst heq; exact .sum (.self _) ih
  | borrowMut _ a iha =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup; exact hrew
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', heq⟩ := hup
      have ih := iha hlk ha'; subst heq; exact .refMut 0 ih
  | loanShr _ a iha =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup; exact hrew
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', heq⟩ := hup
      have ih := iha hlk ha'; subst heq; exact ih

private theorem val_mutLists_update_refRegionEquiv {u w : Val} (hrew : RefRegionEquiv w.ty u.ty)
    (hu_lm : activeLoanMutTys u = []) (hw_lm : activeLoanMutTys w = [])
    (hu_bm : activeBorrowMutTys u = []) (hw_bm : activeBorrowMutTys w = [])
    (hu_lmd : u.activeLoansMutData = []) (hw_lmd : w.activeLoansMutData = [])
    (hu_bmd : u.activeBorrowsMutData = []) (hw_bmd : w.activeBorrowsMutData = []) :
    ∀ {v v' : Val} {vh : ValHole},
      v.lookup vh = some u → v.update vh w = some v' →
      activeLoanMutTys v' = activeLoanMutTys v ∧
      List.Forall₂ (fun p q => p.1 = q.1 ∧ RefRegionEquiv p.2 q.2)
        (activeBorrowMutTys v') (activeBorrowMutTys v) ∧
      v'.activeLoansMutData = v.activeLoansMutData ∧
      v'.activeBorrowsMutData = v.activeBorrowsMutData := by
  have hrefl : ∀ xs : List (Loan × Ty),
      List.Forall₂ (fun p q => p.1 = q.1 ∧ RefRegionEquiv p.2 q.2) xs xs := fun xs => by
    induction xs with | nil => exact .nil | cons _ _ ih => exact .cons ⟨rfl, .self _⟩ ih
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      rw [hw_bm, hu_bm]
      exact ⟨hw_lm.trans hu_lm.symm, .nil, hw_lmd.trans hu_lmd.symm, hw_bmd.trans hu_bmd.symm⟩
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair a b iha ihb =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      rw [hw_bm, hu_bm]
      exact ⟨hw_lm.trans hu_lm.symm, .nil, hw_lmd.trans hu_lmd.symm, hw_bmd.trans hu_bmd.symm⟩
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', heq⟩ := hup
        obtain ⟨h1, h2, h3, h4⟩ := iha hlk ha'; subst heq
        exact ⟨by simp [activeLoanMutTys, h1],
          List.Forall₂.append h2 (hrefl _),
          by simp [Val.activeLoansMutData, h3], by simp [Val.activeBorrowsMutData, h4]⟩
      · rw [Option.map_eq_some_iff] at hup; obtain ⟨b', hb', heq⟩ := hup
        obtain ⟨h1, h2, h3, h4⟩ := ihb hlk hb'; subst heq
        exact ⟨by simp [activeLoanMutTys, h1],
          List.Forall₂.append (hrefl _) h2,
          by simp [Val.activeLoansMutData, h3], by simp [Val.activeBorrowsMutData, h4]⟩
  | left a _ iha | right a _ iha | loanShr _ a iha =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      rw [hw_bm, hu_bm]
      exact ⟨hw_lm.trans hu_lm.symm, .nil, hw_lmd.trans hu_lmd.symm, hw_bmd.trans hu_bmd.symm⟩
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', heq⟩ := hup
      have ih := iha hlk ha'; subst heq; exact ih
  | borrowMut ℓ' a iha =>
    intro v' vh hlk hup
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlk hup; subst hlk hup
      rw [hw_bm, hu_bm]
      exact ⟨hw_lm.trans hu_lm.symm, .nil, hw_lmd.trans hu_lmd.symm, hw_bmd.trans hu_bmd.symm⟩
    · rw [Val.lookup_prepend] at hlk; rw [Val.update_prepend] at hup
      cases δ₀ <;> simp only [Val.lookup] at hlk hup <;> try contradiction
      rw [Option.map_eq_some_iff] at hup; obtain ⟨a', ha', heq⟩ := hup
      obtain ⟨h1, _, h3, _⟩ := iha hlk ha'
      have htya := val_ty_update_refRegionEquiv hrew hlk ha'
      subst heq
      exact ⟨h1, .cons ⟨rfl, htya⟩ .nil, h3,
        by simp [Val.activeBorrowsMutData, htya.eraseTyData_eq]⟩

private theorem OwnAbsEntryNested.update_insideSharedValue_addBorShr_refChange
    {γt : LLBC.ThreadId} {M : CoPset}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs} {vals' : List Val}
    {ℓ_new : Loan} {q_new : ShrFrac}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hL : ∀ ℓ, A.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hS : ∀ ℓ, A.containsLoan ℓ = Bool.true → S' ℓ = S ℓ)
    (hS_sym : ∀ p ∈ A.projs, p.isPending = Bool.false → S_sym' p.symId = S_sym p.symId)
    (hback : ρ'.getBack A.absId = ρ.getBack A.absId)
    (hmut : regionAbsLoanMutTys { A with vals := vals' } = regionAbsLoanMutTys A)
    (hbor : List.Forall₂ (fun p q => p.1 = q.1 ∧ RefRegionEquiv p.2 q.2)
      (regionAbsBorrowMutTys { A with vals := vals' }) (regionAbsBorrowMutTys A))
    (hbr_old_f : A.containsBorrowShrRes ℓ_new = Bool.false)
    (hbr_new_t : ({ A with vals := vals' } : RegionAbs).containsBorrowShrRes ℓ_new = Bool.true)
    (hbshr : ∀ ℓ', ℓ' ≠ ℓ_new → ({ A with vals := vals' } : RegionAbs).containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ')
    (hlshr : ∀ ℓ', ({ A with vals := vals' } : RegionAbs).containsLoanShr ℓ' = A.containsLoanShr ℓ')
    (htrip : ∀ ℓ_s p ℓ', NestedShrTriple vals' ℓ_s p ℓ' → NestedShrTriple A.vals ℓ_s p ℓ') :
    let f_out' : FracMap := fun ℓ' => if ℓ' == ℓ_new then some q_new else f_out ℓ'
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn ∗
      optShrTok γt L' S' ℓ_new (some q_new) ⊢
      OwnAbsEntryNested γt M L' S' S_sym' ρ' ctx q_req f_out' { A with vals := vals' } extraOuts extraIn := by
  intro f_out'
  let A' : RegionAbs := { A with vals := vals' }
  have hS_sym' : ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ := fun σ hc => by
    simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
    obtain ⟨p, hp, hps⟩ := hc
    have hnp : p.isPending = Bool.false := by
      cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans,
        AbsProj.isPendingProjBorrows, AbsProj.containsSym]
    have heq : p.symId = σ := ((AbsProj.containsSym_iff_symId_of_not_pending hnp).mp hps).symm
    subst heq; exact hS_sym p hp hnp
  have hnlm : A'.numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A', hmut, regionAbsLoanMutTys_length A]
  have hnbm : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', hbor.length_eq, regionAbsBorrowMutTys_length A]
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp [RegionAbs.numOutSlots_eq, hnbm, A']
  have hallOut : A'.allOutSlotData = A.allOutSlotData := by
    have hbm_d : A'.borrowsMutData = A.borrowsMutData := by
      dsimp only [RegionAbs.borrowsMutData, A']
      have h1 : (A'.vals.flatMap Val.activeBorrowsMutData) = (regionAbsBorrowMutTys A').map (fun p => (p.1, eraseTyData p.2)) := by
        dsimp only [regionAbsBorrowMutTys]; rw [List.map_flatMap]; congr 1; funext v
        induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, *]
      have h2 : (A.vals.flatMap Val.activeBorrowsMutData) = (regionAbsBorrowMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
        dsimp only [regionAbsBorrowMutTys]; rw [List.map_flatMap]; congr 1; funext v
        induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, *]
      rw [h1, h2]
      clear h1 h2
      generalize regionAbsBorrowMutTys { A with vals := vals' } = l₁ at hbor
      generalize regionAbsBorrowMutTys A = l₂ at hbor
      induction hbor with
      | nil => rfl
      | cons hd _ ih => simp [List.map_cons, hd.1, hd.2.eraseTyData_eq, ih]
    simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.projBorrowsData,
      RegionAbs.pendingProjBorrowsData, hbm_d, A']
  have hallIn : A'.allInSlotData ctx.childTys = A.allInSlotData ctx.childTys := by
    have hlm_d : A'.loansMutData = A.loansMutData := by
      dsimp only [RegionAbs.loansMutData, A']
      have h1 : (A'.vals.flatMap Val.activeLoansMutData) = (regionAbsLoanMutTys A').map (fun p => (p.1, eraseTyData p.2)) := by
        dsimp only [regionAbsLoanMutTys]; rw [List.map_flatMap]; congr 1; funext v
        induction v <;> simp [Val.activeLoansMutData, activeLoanMutTys, *]
      have h2 : (A.vals.flatMap Val.activeLoansMutData) = (regionAbsLoanMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
        dsimp only [regionAbsLoanMutTys]; rw [List.map_flatMap]; congr 1; funext v
        induction v <;> simp [Val.activeLoansMutData, activeLoanMutTys, *]
      rw [h1, h2, hmut]
    simp [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.projLoansData,
      RegionAbs.pendingProjLoansData, RegionAbs.childOutSlotData, hlm_d, A']
  iintro ⟨HA, Hnew_tok⟩
  ihave HA₁ := (OwnAbsEntryNested.congr_loanMap (GF := GF) (A := A) (L' := L') hL).trans
    ((OwnAbsEntryNested.congr_shrCtx (GF := GF) (A := A) (S' := S') hS).trans
      ((OwnAbsEntryNested.congr_symCtx (GF := GF) (A := A) hS_sym').trans
        (OwnAbsEntryNested.congr_env (GF := GF) (A := A) hback))) $$ HA
  irevert HA₁
  dsimp only [OwnAbsEntryNested]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hlook, %hq, %hdisj, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
  isplitl []
  · iapply (TriplesAddrAgree.mono htrip) $$ Hag
  iexists v_back, rawHeld, appliedTable, iprop(projShrHeld ∗ optShrTok γt L' S' ℓ_new (some q_new)), projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hlook, fun ℓ hs => (hlshr ℓ).symm ▸ hq ℓ hs, hdisj, hex⟩
  isplitl [Hraw]; · iexact Hraw
  isplitl [Hpsh Hnew_tok]; · iframe Hpsh Hnew_tok
  isplitl [Hpmh]; · iexact Hpmh
  isplitl [Hres]; · iexact Hres
  irevert Hinterp; dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  have hfout_ℓ : f_out ℓ_new = none := by
    cases h : f_out ℓ_new with
    | none => rfl
    | some _ => have h1 := hfout ℓ_new; simp [h, hbr_old_f] at h1
  have hdep_eq : (fun ℓ' => if ℓ' == ℓ_new then none else f_out' ℓ') = f_out :=
    funext fun ℓ' => by by_cases he : ℓ' = ℓ_new <;> simp [f_out', he, hfout_ℓ]
  have hfout' : ∀ ℓ, (f_out' ℓ).isSome = A'.containsBorrowShrRes ℓ := fun ℓ => by
    dsimp only [A']
    by_cases he : ℓ = ℓ_new
    · subst he; simp [f_out', hbr_new_t]
    · simp only [f_out', beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, hbshr ℓ he, hfout ℓ]
  isplitl []; · ipureintro; exact hfout'
  have hdep_tok : ∀ (ls_out : List Loan), ls_out.Nodup → (∀ ℓ', (f_out ℓ').isSome = Bool.true → ℓ' ∈ ls_out) →
      (optShrTok (GF := GF) γt L' S' ℓ_new (some q_new) ∗ shrTokBag γt L' S' f_out ls_out) ⊢
        ∃ ls_out', ⌜ls_out'.Nodup ∧ ∀ ℓ', (f_out' ℓ').isSome = Bool.true → ℓ' ∈ ls_out'⌝ ∗
          shrTokBag γt L' S' f_out' ls_out' := by
    intro ls_out hnd_out hcov_out
    have hcov_dep : ∀ ℓ', ℓ' ≠ ℓ_new → (f_out' ℓ').isSome = Bool.true → ℓ' ∈ ls_out := fun ℓ' hne hs =>
      hcov_out ℓ' (by simpa [f_out', hne] using hs)
    iintro ⟨Htok0, Hshr_out⟩
    icases (shrTokBag_deposit_opt γt L' S' ℓ_new (f := f_out') hnd_out hcov_dep) $$ [Htok0 Hshr_out] with
      ⟨%hnc_dep, Hbag'⟩
    · simp only [f_out', beq_self_eq_true, ↓reduceIte]; rw [hdep_eq]; iframe Htok0 Hshr_out
    · iexists _; isplitl []; · ipureintro; exact hnc_dep
      · iexact Hbag'
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnc Hshr Hraw0 ⟨Hpsh0, Htok0⟩ Hpsi Hpend_s Hch_s
    imod Hrel $$ %hp %ls_in %hnc Hshr Hraw0 Hpsh0 Hpsi Hpend_s Hch_s with ⟨%ls_out, ⟨%hnd_out, %hcov_out⟩, Hshr_out, Hpso, Hpend_so⟩
    icases (hdep_tok ls_out hnd_out hcov_out) $$ [Htok0 Hshr_out] with ⟨%ls_out', %hnc', Hbag'⟩
    · iframe Htok0 Hshr_out
    imodintro; iexists ls_out'; isplitl []; · ipureintro; exact hnc'
    iframe Hbag' Hpso Hpend_so
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch Hpm Hres0 HexIn Hshr Hraw0 ⟨Hpsh0, Htok0⟩ Hpsi
    have hlen_eq : (A'.allInSlotData ctx.childTys).length = (A.allInSlotData ctx.childTys).length := by rw [hallIn]
    have hprojL_eq : A'.projLoansData.length = A.projLoansData.length := rfl
    have hpendL_eq : A'.pendingProjLoansData.length = A.pendingProjLoansData.length := rfl
    have hnin_eq : A'.numInSlots = A.numInSlots := by
      simp [RegionAbs.numInSlots_eq, hnlm, A']
    rw [hlen_eq] at hpre
    irevert Hmut Hpmut Hpend Hch HexIn
    rw [hnlm, hmut, hprojL_eq, hpendL_eq, hnin_eq, hallIn]
    iintro Hmut Hpmut Hpend Hch HexIn
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut Hpend Hch Hpm Hres0 HexIn Hshr Hraw0 Hpsh0 Hpsi with
      ⟨%allOuts, %ls_out, ⟨%hret, %hnd_out, %hcov_out⟩, HΨ, Hout, Hpout, Hpend_out, HresLoan, Hrem, Hshr_out, Hpso, Hextra⟩
    icases (hdep_tok ls_out hnd_out hcov_out) $$ [Htok0 Hshr_out] with ⟨%ls_out', %hnc', Hbag'⟩
    · iframe Htok0 Hshr_out
    imodintro; iexists allOuts, ls_out'
    isplitl []; · ipureintro; exact ⟨by rw [hallOut]; exact hret, hnc'⟩
    irevert Hout Hpout Hpend_out Hrem
    rw [hallOut, hnout, hnbm]
    iintro Hout Hpout Hpend_out Hrem
    iframe HΨ Hpout Hpend_out HresLoan Hrem Hbag' Hpso Hextra
    have hbor_rev : List.Forall₂ (fun p q => p.1 = q.1 ∧ RefRegionEquiv p.2 q.2)
        (regionAbsBorrowMutTys A) (regionAbsBorrowMutTys { A with vals := vals' }) := by
      generalize regionAbsBorrowMutTys { A with vals := vals' } = l₁ at hbor
      generalize regionAbsBorrowMutTys A = l₂ at hbor
      induction hbor with
      | nil => exact .nil
      | cons h _ ih => exact .cons ⟨h.1.symm, h.2.symm⟩ ih
    iapply (absMutBorrowOutputsNested_congr_refChange (γt := γt) (L := L') (ctx := ctx) hbor_rev)
    iexact Hout

private theorem shrTokBag_clear_single'
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S : ShrCtx)
    (f : FracMap) (ls : List Loan) (ℓ : Loan)
    (hnd : ls.Nodup) (hcov : ∀ ℓ', (f ℓ').isSome = Bool.true → ℓ' ∈ ls) :
    shrTokBag (GF := GF) γt L S f ls ⊢
      shrTokBag γt L S (fun ℓ' => if ℓ' == ℓ then none else f ℓ') ls := by
  cases hf : f ℓ with
  | none =>
    have hfun : (fun ℓ' => if ℓ' == ℓ then none else f ℓ') = f := funext fun ℓ' => by
      by_cases he : ℓ' = ℓ
      · subst he; simp [hf]
      · simp [beq_false_of_ne he]
    rw [hfun]
  | some q =>
    have hmem : ℓ ∈ ls := hcov ℓ (by simp [hf])
    iintro H
    icases (shrTokBag_extract_single (GF := GF) γt L S hf hmem hnd).mp $$ H with ⟨_, Hrest⟩
    iexact Hrest

private theorem shrCtxLocalEvalAgree_put' {qTargets : FracMap} {Ω : State} {ρ : DataEnv}
    {S : ShrCtx} {ℓ : Loan} {u_pl : LLBC.Val} {hv : DataVal} {w : Val}
    (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ S)
    (hfind : Ω.findSharedLoanVal? ℓ = some w)
    (heval : EvalValData Ω ρ w (some hv)) :
    ShrCtxLocalEvalAgree qTargets Ω ρ (S.put ℓ (some (u_pl, hv))) := by
  intro ℓ' u' hv' hq hS
  by_cases he : ℓ' = ℓ
  · subst he
    rw [ShrCtx.put_self] at hS
    injection hS with hp
    have heq_hv : hv = hv' := (Prod.mk.inj hp).2
    subst heq_hv
    exact ⟨w, hfind, heval⟩
  · rw [ShrCtx.put_ne _ _ he] at hS
    exact hagree ℓ' u' hv' hq hS

private theorem OwnIdEntry.congr_all' {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx} {ρ ρ' : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs fracs' loanFracs : Ident → FracMap} {id : Ident} {w : Val}
    (hf : fracs' id = fracs id)
    (hid : w.isBot = Bool.false → ρ'.lookup? (identKey id) = ρ.lookup? (identKey id))
    (hρ : ∀ σ, w.containsSym σ = Bool.true → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))
    (hSs : ∀ σ, w.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hL : ∀ ℓ, w.containsLoan ℓ = Bool.true → L' ℓ = L ℓ)
    (hS : ∀ ℓ, w.containsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id w ⊢
      OwnIdEntry γt L' S' S_sym' ρ' uMap bMap fracs' loanFracs id w :=
  (OwnIdEntry.congr_frac (fracs := fracs) (fracs' := fracs') hf rfl).trans
    ((OwnIdEntry.congr_env hid (fun σ hc => (hρ σ hc).symm)).trans
      ((OwnIdEntry.congr_symCtx (fun σ hc => (hSs σ hc).symm)).trans
        ((OwnIdEntry.congr_loanMap hL).trans (OwnIdEntry.congr_shrCtx hS))))

private theorem wrapBackExpandRef_congr_vals'
    {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {A A' : RegionAbs}
    (hmut : A'.loansMutData = A.loansMutData) (hprojs : A'.projs = A.projs)
    (backA : BackClosure Eff) :
    wrapBackExpandRef σ σ₀ r τ₀ A' backA = wrapBackExpandRef σ σ₀ r τ₀ A backA := by
  have hin : A'.inSlotData = A.inSlotData := by
    simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, hmut, hprojs]
  have hmut_exp : (A'.expandSymRef σ σ₀ r τ₀).loansMutData = (A.expandSymRef σ σ₀ r τ₀).loansMutData := hmut
  have hprojs_exp : (A'.expandSymRef σ σ₀ r τ₀).projs = (A.expandSymRef σ σ₀ r τ₀).projs := by
    simp only [RegionAbs.expandSymRef, hprojs]
  have hin_exp : (A'.expandSymRef σ σ₀ r τ₀).inSlotData = (A.expandSymRef σ σ₀ r τ₀).inSlotData := by
    simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, hmut_exp, hprojs_exp]
  dsimp only [wrapBackExpandRef]
  rw [hin, hin_exp]

private theorem absProjShrInputs_expandSymRef_nonOwner' {γt : LLBC.ThreadId}
    {S_sym S_sym' : SymCtx} {ps : List AbsProj}
    {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (hS_some : (S_sym σ).isSome = Bool.true)
    (hno_own : ∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId = σ →
      ∃ ρ₁ τ₁ R₁, p = .projLoans σ (.ref ρ₁ τ₁) R₁ ∧ R₁.contains ρ₁ = Bool.false ∧
        τ₁.hasRef = Bool.false)
    (hS_other : ∀ p ∈ ps, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym p.symId) :
    absProjShrInputs (GF := GF) γt S_sym' (ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)) ⊢
      absProjShrInputs γt S_sym ps := by
  induction ps with
  | nil => exact .rfl
  | cons p ps ih =>
    have ih' := ih (fun q hq => hno_own q (List.mem_cons_of_mem _ hq))
      (fun q hq => hS_other q (List.mem_cons_of_mem _ hq))
    rw [List.flatMap_cons]
    iintro H
    icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H with ⟨Hhd, Htl⟩
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [absProjShrInputs]
      iapply ih' $$ Htl
    | projLoans σ' τ' R' =>
      dsimp only [absProjShrInputs]
      by_cases heq : σ' = σ
      · subst heq
        obtain ⟨ρ₁, τ₁, R₁, hpeq, hR₁, hns₁⟩ := hno_own (.projLoans σ' τ' R') List.mem_cons_self rfl rfl
        cases hpeq
        isplitl []
        · dsimp only [projShrAtom]
          cases hS : S_sym σ' with
          | none => simp [hS] at hS_some
          | some _ =>
            dsimp only; rw [ProjResShr_ref]
            simp only [hns₁, Bool.false_eq_true, ↓reduceIte, hR₁]; ipureintro; trivial
        · iapply ih' $$ Htl
      · have hstep : AbsProj.expandSymRef σ σ₀ r τ₀ (.projLoans σ' τ' R') = [.projLoans σ' τ' R'] := by
          cases τ' <;> simp [AbsProj.expandSymRef, beq_false_of_ne heq]
        irevert Hhd; rw [hstep]; dsimp only [absProjShrInputs]; iintro Hhd
        icases Hhd with ⟨Hatom, _⟩
        isplitl [Hatom]
        · dsimp only [projShrAtom]
          have hS := hS_other (.projLoans σ' τ' R') List.mem_cons_self rfl heq
          dsimp only [AbsProj.symId] at hS
          rw [← hS]; iexact Hatom
        · iapply ih' $$ Htl

private theorem ExtSymCtxPin.of_expandSymRef' {S_sym_ext S_sym S_sym' : SymCtx}
    {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (hExt : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hfresh₀ : Ω.FreshSym σ₀) (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (hS : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ') :
    ExtSymCtxPin S_sym_ext S_sym' (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) := by
  intro σ_e sr hs
  obtain ⟨⟨B, hB, τ_b, R_b, hpB⟩, hnl, hnv, hss⟩ := hExt σ_e sr hs
  have hcs := State.containsSym_of_projBorrows' hB hpB
  have hne₀ : σ₀ ≠ σ_e := fun he => hfresh₀ (he ▸ hcs)
  have hprojs₁ := State.abs_map_projs_update' hupd
  have hmk_sym : ∀ {x}, (Val.loanShr ℓ (.mkSym σ₀ τ₀)).containsSym x = Bool.true → x = σ₀ := fun {x} hx => by
    cases hb : τ₀.hasBorrows <;> (simp [Val.mkSym, hb, Val.containsSym] at hx; try exact hx)
  refine ⟨?_, ?_, ?_, (hS σ_e fun hfr => hfr hcs).trans hss⟩
  · obtain ⟨B₁, hB₁, hpeq₁⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hB)
    refine ⟨_, List.mem_map_of_mem hB₁, τ_b, R_b, ?_⟩
    have hp_exp : AbsProj.projBorrows σ_e τ_b R_b ∈ (B₁.expandSymRef σ σ₀ r τ₀).projs :=
      List.mem_flatMap.mpr ⟨.projBorrows σ_e τ_b R_b, hpeq₁ ▸ hpB, by simp [AbsProj.expandSymRef]⟩
    split <;> exact hp_exp
  · intro B' hB' p hp hpl hpid
    dsimp only [State.expandSymRefProjs] at hB'
    obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
    have hp_exp : p ∈ (C₁.expandSymRef σ σ₀ r τ₀).projs := by
      split at hp <;> exact hp
    obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp_exp
    obtain ⟨C₀, hC₀, hpeq₀⟩ := List.mem_map.mp (hprojs₁.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hC₁)
    cases q with
    | projLoans s t R_q =>
      cases t with
      | ref r' t' =>
        dsimp only [AbsProj.expandSymRef] at hpq
        split at hpq
        · split at hpq
          · simp only [List.mem_singleton] at hpq; subst hpq; exact hne₀ hpid
          · cases hpq
        · simp only [List.mem_singleton] at hpq; subst hpq
          exact hnl C₀ hC₀ (.projLoans s (.ref r' t') R_q) (hpeq₀ ▸ hq) rfl hpid
      | _ =>
        simp only [AbsProj.expandSymRef, List.mem_singleton] at hpq; subst hpq
        exact hnl C₀ hC₀ (.projLoans s _ _) (hpeq₀ ▸ hq) rfl hpid
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [AbsProj.expandSymRef, List.mem_singleton] at hpq; subst hpq; cases hpl
  · intro hc
    have hc₁ : Ω₁.containsValsSym σ_e := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', hv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · dsimp only [State.expandSymRefProjs] at hB'
        obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB'
        by_cases hoid : (C₁.absId == ownerId) = Bool.true
        · simp only [hoid, ↓reduceIte, RegionAbs.containsValsSym, List.any_append, List.any_cons,
            List.any_nil, Bool.or_false, Bool.or_eq_true] at hv
          rcases hv with hC | hnew
          · exact .inr ⟨C₁, hC₁, hC⟩
          · simp only [Val.containsSym] at hnew; exact absurd (hmk_sym hnew) hne₀.symm
        · simp only [hoid, Bool.false_eq_true, ↓reduceIte] at hv
          exact .inr ⟨C₁, hC₁, hv⟩
    rcases EnvStateITree.containsValsSym_of_update hupd hc₁ with hwc | hΩc
    · simp [Val.containsSym] at hwc
    · exact hnv hΩc

private theorem foldAbsFrac_eval_single' {abs : List RegionAbs} (fracs : AbsId → FracMap)
    {A : RegionAbs} {ℓ : Loan} (hmem : A ∈ abs) (hnd : (abs.map RegionAbs.absId).Nodup)
    (hother : ∀ B ∈ abs, B.absId ≠ A.absId → fracs B.absId ℓ = none) :
    foldAbsFrac abs fracs ℓ = fracs A.absId ℓ := by
  induction abs with
  | nil => cases hmem
  | cons B Bs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp only [foldAbsFrac]
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have htail : foldAbsFrac Bs fracs ℓ = none :=
        foldAbsFrac_eval_none fun C hC => hother C (.tail _ hC)
          fun he => hnd.1 (he ▸ List.mem_map_of_mem hC)
      dsimp only [FracMap.add]
      change optQpAdd (fracs A.absId ℓ) (foldAbsFrac Bs fracs ℓ) = fracs A.absId ℓ
      rw [htail]; cases fracs A.absId ℓ <;> rfl
    · have hne : B.absId ≠ A.absId := fun he => hnd.1 (he ▸ List.mem_map_of_mem htl)
      have hB : fracs B.absId ℓ = none := hother B List.mem_cons_self hne
      have ih' := ih htl hnd.2 fun C hC hc => hother C (.tail _ hC) hc
      dsimp only [FracMap.add]
      change optQpAdd (fracs B.absId ℓ) (foldAbsFrac Bs fracs ℓ) = fracs A.absId ℓ
      rw [hB, ih']; cases fracs A.absId ℓ <;> rfl

private theorem foldAbsFrac_congr_absId_at' {As Bs : List RegionAbs} {f g : AbsId → FracMap} {ℓ : Loan}
    (hids : As.map RegionAbs.absId = Bs.map RegionAbs.absId)
    (hfg : ∀ A ∈ As, f A.absId ℓ = g A.absId ℓ) :
    foldAbsFrac As f ℓ = foldAbsFrac Bs g ℓ := by
  induction As generalizing Bs with
  | nil => cases Bs with | nil => rfl | cons _ _ => simp at hids
  | cons A As ih =>
    cases Bs with
    | nil => simp at hids
    | cons B Bs =>
      simp only [List.map_cons, List.cons.injEq] at hids
      dsimp only [foldAbsFrac]
      rw [List.foldr_cons, List.foldr_cons]
      dsimp only [FracMap.add]
      change optQpAdd (f A.absId ℓ) (foldAbsFrac As f ℓ) = optQpAdd (g B.absId ℓ) (foldAbsFrac Bs g ℓ)
      rw [← hids.1, hfg A List.mem_cons_self, ih hids.2 fun C hC => hfg C (List.mem_cons_of_mem _ hC)]

private theorem flatMap_list_set_forall₂ {α β : Type} {R : β → β → Prop}
    (hR_refl : ∀ x, R x x) {f : α → List β} {xs : List α} {idx : Nat} {x x' : α}
    (hidx : xs[idx]? = some x) (hf : List.Forall₂ R (f x') (f x)) :
    List.Forall₂ R ((xs.set idx x').flatMap f) (xs.flatMap f) := by
  have hrefl : ∀ ls : List β, List.Forall₂ R ls ls := fun ls => by
    induction ls with | nil => exact .nil | cons _ _ ih => exact .cons (hR_refl _) ih
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons y ys ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx; subst hidx
      simp only [List.set_cons_zero, List.flatMap_cons]
      exact List.Forall₂.append hf (hrefl _)
    | succ n =>
      simp only [List.getElem?_cons_succ] at hidx
      simp only [List.set_cons_succ, List.flatMap_cons]
      exact List.Forall₂.append (hrefl _) (ih hidx)

private theorem expandSymRef_env_pred_iff' {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (p_v : Val → Bool)
    (hp_m : ∀ {v₀ v₀' : Val} {vh : ValHole}, v₀.lookup vh = some (.symB σ (.ref r τ₀)) →
      v₀.update vh (.borrowShr ℓ τ₀) = some v₀' → p_v v₀' = p_v v₀) :
    (∃ id' u', (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).get? id' = some u' ∧ p_v u' = Bool.true) ↔
    (∃ id' u', Ω.get? id' = some u' ∧ p_v u' = Bool.true) := by
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    have henv : (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).env = (Ω.set id₀ v_r').env := by
      dsimp only [State.expandSymRefProjs]; rw [hΩ₁]
    have henv_get : ∀ id', (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).get? id' = (Ω.set id₀ v_r').get? id' := fun id' => by
      dsimp only [State.get?]; rw [henv]
    have hp_eq := hp_m hvl hvu
    constructor
    · rintro ⟨id', u', hg', hc'⟩; rw [henv_get] at hg'
      by_cases he : id' = id₀
      · subst he; rw [State.set_self] at hg'; cases hg'; exact ⟨id', v_r, hget, hp_eq ▸ hc'⟩
      · rw [State.set_ne _ _ he] at hg'; exact ⟨id', u', hg', hc'⟩
    · rintro ⟨id', u', hg, hc⟩; simp only [henv_get]
      by_cases he : id' = id₀
      · subst he; rw [hget] at hg; cases hg; exact ⟨id', v_r', State.set_self .., hp_eq.symm ▸ hc⟩
      · exact ⟨id', u', by rw [State.set_ne _ _ he]; exact hg, hc⟩
  | true =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
    have henv : (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).env = Ω.env := by
      dsimp only [State.expandSymRefProjs]; rw [hΩ₁]; rfl
    simp only [State.get?, henv]

private theorem expandSymRef_abs_pred_iff' {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (habs_nodup : (Ω.abs.map RegionAbs.absId).Nodup)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (p_v : Val → Bool)
    (hp_m : ∀ {v₀ v₀' : Val} {vh : ValHole}, v₀.lookup vh = some (.symB σ (.ref r τ₀)) →
      v₀.update vh (.borrowShr ℓ τ₀) = some v₀' → p_v v₀' = p_v v₀)
    (hp_extra : p_v (.loanShr ℓ (.mkSym σ₀ τ₀)) = Bool.false) :
    (∃ B' ∈ (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).abs, B'.vals.any p_v = Bool.true) ↔
    (∃ B ∈ Ω.abs, B.vals.any p_v = Bool.true) := by
  have h_step1 : (∃ B₁ ∈ Ω₁.abs, B₁.vals.any p_v = Bool.true) ↔ (∃ B ∈ Ω.abs, B.vals.any p_v = Bool.true) := by
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      rw [hΩ₁]; rfl
    | true =>
      obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      have hA_h : A_h ∈ Ω.abs := List.mem_of_find?_eq_some hfA
      have hAid_h : A_h.absId = absId := by simpa [State.findAbs?] using List.find?_some hfA
      have hp_eq := hp_m hvl hvu
      rw [hΩ₁]; dsimp only [State.updateAbsVals]; simp only [List.mem_map]
      constructor
      · rintro ⟨B₁, ⟨B, hB, rfl⟩, hc⟩
        by_cases he : B.absId = absId
        · have hBA : B = A_h := abs_eq_of_nodup_absId habs_nodup hB hA_h (he.trans hAid_h.symm); subst B
          simp only [hAid_h, beq_self_eq_true, ↓reduceIte, List.any_eq_true] at hc
          obtain ⟨z, hz, hpz⟩ := hc; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          by_cases hj : j = idx
          · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
            exact ⟨A_h, hA_h, List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, hp_eq ▸ hpz⟩⟩
          · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
            exact ⟨A_h, hA_h, List.any_eq_true.mpr ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hpz⟩⟩
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hc; exact ⟨B, hB, hc⟩
      · rintro ⟨B, hB, hc⟩
        by_cases he : B.absId = absId
        · have hBA : B = A_h := abs_eq_of_nodup_absId habs_nodup hB hA_h (he.trans hAid_h.symm); subst B
          simp only [List.any_eq_true] at hc; obtain ⟨z, hz, hpz⟩ := hc
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          refine ⟨{ A_h with vals := A_h.vals.set idx v_r' }, ⟨A_h, hA_h, by simp [hAid_h]⟩, ?_⟩
          simp only [List.any_eq_true]
          by_cases hj : j = idx
          · subst hj; have hzv : z = v_r := by
              have hg := List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩; rw [hidx] at hg; cases hg; rfl
            subst hzv; exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩, hp_eq.symm ▸ hpz⟩
          · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hpz⟩
        · exact ⟨B, ⟨B, hB, by simp [beq_false_of_ne he]⟩, hc⟩
  rw [← h_step1]
  dsimp only [State.expandSymRefProjs]; simp only [List.mem_map]
  constructor
  · rintro ⟨B', ⟨B, hB, rfl⟩, hc⟩
    by_cases hoid : B.absId = ownerId
    · simp only [beq_iff_eq.mpr hoid, ↓reduceIte, RegionAbs.expandSymRef, List.any_append,
        List.any_cons, List.any_nil, hp_extra, Bool.or_false] at hc; exact ⟨B, hB, hc⟩
    · simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte, RegionAbs.expandSymRef] at hc; exact ⟨B, hB, hc⟩
  · rintro ⟨B, hB, hc⟩
    by_cases hoid : B.absId = ownerId
    · refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      simp only [beq_iff_eq.mpr hoid, ↓reduceIte, RegionAbs.expandSymRef, List.any_append,
        List.any_cons, List.any_nil, hp_extra, Bool.or_false]; exact hc
    · exact ⟨_, ⟨B, hB, rfl⟩, by simp only [beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte, RegionAbs.expandSymRef]; exact hc⟩

private theorem absProjList_expandSymRef_any_containsLoan'
    (ps : List AbsProj) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) (ℓ' : Loan) :
    ((ps.flatMap (AbsProj.expandSymRef σ σ₀ r τ₀)).any (·.containsLoan ℓ')) =
    ps.any (·.containsLoan ℓ') := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, List.any_append, List.any_cons, ih]
    congr 1
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp [AbsProj.expandSymRef]
    | projLoans _ t _ =>
      cases t with
      | ref _ _ => dsimp only [AbsProj.expandSymRef]; split <;> (try split) <;> simp [AbsProj.containsLoan]
      | _ => simp [AbsProj.expandSymRef]

private theorem expandSymRef_hls_eq_states' {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (habs_nodup : (Ω.abs.map RegionAbs.absId).Nodup)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (hprojs₁ : Ω₁.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs) :
    let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
    (∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ')) ∧
    (∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ')) ∧
    (∀ ℓ', Ω'.containsLoanMut ℓ' ↔ Ω.containsLoanMut ℓ') ∧
    (∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoan ℓ' ↔ Ω.containsLoan ℓ')) ∧
    (∀ ℓ', (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) ↔
      (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true)) := by
  intro Ω'
  have h_env_pred := expandSymRef_env_pred_iff' (ownerId := ownerId) (σ₀ := σ₀) (r := r) hlook hupd
  have h_abs_pred := expandSymRef_abs_pred_iff' (ownerId := ownerId) (σ₀ := σ₀) (r := r) habs_nodup hlook hupd
  have h_env_ls : ∀ ℓ', (∃ id' u', Ω'.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) ↔
      (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) := fun ℓ' =>
    h_env_pred (·.containsLoanShr ℓ') fun hvl hvu => by
      obtain ⟨_, h2, _, _⟩ := val_contains_or_of_lookup_update hvl hvu
      simpa [Val.containsLoanShr] using h2 ℓ' rfl
  have h_ls : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ') := fun ℓ' hne => by
    have h_abs := h_abs_pred (·.containsLoanShr ℓ')
      (fun hvl hvu => by obtain ⟨_, h2, _, _⟩ := val_contains_or_of_lookup_update hvl hvu; simpa [Val.containsLoanShr] using h2 ℓ' rfl)
      (by have hmk : (Val.mkSym σ₀ τ₀).containsLoanShr ℓ' = Bool.false := by cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, Val.containsLoanShr]
          simp [Val.containsLoanShr, beq_false_of_ne hne, hmk])
    dsimp only [Ω'] at h_env_ls ⊢
    simp only [State.containsLoanShr, RegionAbs.containsLoanShr, h_env_ls ℓ', h_abs]
  have h_br : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ') := fun ℓ' hne => by
    have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
    have h_env := h_env_pred (·.containsBorrowShrRes ℓ') fun hvl hvu => by
      obtain ⟨h1, _, _, _⟩ := val_contains_or_of_lookup_update hvl hvu
      simpa [Val.containsBorrowShrRes, hbeq] using h1 ℓ' rfl
    have h_abs := h_abs_pred (·.containsBorrowShrRes ℓ')
      (fun hvl hvu => by obtain ⟨h1, _, _, _⟩ := val_contains_or_of_lookup_update hvl hvu; simpa [Val.containsBorrowShrRes, hbeq] using h1 ℓ' rfl)
      (by have hmk : (Val.mkSym σ₀ τ₀).containsBorrowShrRes ℓ' = Bool.false := by cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, Val.containsBorrowShrRes]
          simp [Val.containsBorrowShrRes, hmk])
    dsimp only [Ω']
    simp only [State.containsBorrowShrRes, RegionAbs.containsBorrowShrRes, h_env, h_abs]
  have h_lm : ∀ ℓ', Ω'.containsLoanMut ℓ' ↔ Ω.containsLoanMut ℓ' := fun ℓ' => by
    have h_env := h_env_pred (·.containsLoanMut ℓ') fun hvl hvu => by
      obtain ⟨_, _, h3, _⟩ := val_contains_or_of_lookup_update hvl hvu; simpa [Val.containsLoanMut] using h3 ℓ' rfl
    have h_abs := h_abs_pred (·.containsLoanMut ℓ')
      (fun hvl hvu => by obtain ⟨_, _, h3, _⟩ := val_contains_or_of_lookup_update hvl hvu; simpa [Val.containsLoanMut] using h3 ℓ' rfl)
      (by have hmk : (Val.mkSym σ₀ τ₀).containsLoanMut ℓ' = Bool.false := by cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, Val.containsLoanMut]
          simp [Val.containsLoanMut, hmk])
    dsimp only [Ω']
    simp only [State.containsLoanMut, RegionAbs.containsLoanMut, h_env, h_abs]
  have h_ln : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoan ℓ' ↔ Ω.containsLoan ℓ') := fun ℓ' hne => by
    have hbeq₁ : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
    have h_env := h_env_pred (·.containsLoan ℓ') fun hvl hvu => by
      obtain ⟨_, _, _, h4⟩ := val_contains_or_of_lookup_update hvl hvu; simpa [Val.containsLoan, hbeq₁] using h4 ℓ' rfl
    have h_abs_v := h_abs_pred (·.containsLoan ℓ')
      (fun hvl hvu => by obtain ⟨_, _, _, h4⟩ := val_contains_or_of_lookup_update hvl hvu; simpa [Val.containsLoan, hbeq₁] using h4 ℓ' rfl)
      (by have hmk : (Val.mkSym σ₀ τ₀).containsLoan ℓ' = Bool.false := by cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, Val.containsLoan]
          simp [Val.containsLoan, hbeq₁, hmk])
    have h_abs_k : (∃ B' ∈ Ω'.abs, B'.containsProjsLoan ℓ' = Bool.true) ↔
        (∃ B ∈ Ω.abs, B.containsProjsLoan ℓ' = Bool.true) := by
      have hprojs' : Ω'.abs.map RegionAbs.projs = Ω.abs.map fun B => (B.expandSymRef σ σ₀ r τ₀).projs := by
        dsimp only [Ω', State.expandSymRefProjs]; rw [List.map_map]
        have h1 : ∀ {As Bs : List RegionAbs}, As.map RegionAbs.projs = Bs.map RegionAbs.projs →
            (As.map (RegionAbs.projs ∘ fun A =>
              let A' := A.expandSymRef σ σ₀ r τ₀
              if A.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A')) =
            Bs.map fun B => (B.expandSymRef σ σ₀ r τ₀).projs := by
          intro As Bs heq; induction As generalizing Bs with
          | nil => cases Bs with | nil => rfl | cons _ _ => simp at heq
          | cons a xs ih => cases Bs with | nil => simp at heq | cons b bs =>
            simp only [List.map_cons, List.cons.injEq] at heq ⊢
            refine ⟨?_, ih heq.2⟩; dsimp only [Function.comp_def, RegionAbs.expandSymRef]; split <;> simp [heq.1]
        exact h1 hprojs₁
      suffices hgen : ∀ (As Bs : List RegionAbs),
          As.map RegionAbs.projs = (Bs.map fun B => (B.expandSymRef σ σ₀ r τ₀).projs) →
          ((∃ A ∈ As, A.containsProjsLoan ℓ' = Bool.true) ↔ (∃ B ∈ Bs, B.containsProjsLoan ℓ' = Bool.true)) from
        hgen Ω'.abs Ω.abs hprojs'
      intro As Bs heq; induction As generalizing Bs with
      | nil => cases Bs with | nil => simp | cons _ _ => simp at heq
      | cons a xs ih => cases Bs with | nil => simp at heq | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at heq
        have ih' := ih bs heq.2
        have ha_eq : a.containsProjsLoan ℓ' = b.containsProjsLoan ℓ' := by
          simp only [RegionAbs.containsProjsLoan, heq.1, RegionAbs.expandSymRef, absProjList_expandSymRef_any_containsLoan']
        constructor
        · rintro ⟨x, hx, hc⟩; rcases List.mem_cons.mp hx with rfl | htl
          · exact ⟨b, .head _, ha_eq ▸ hc⟩
          · obtain ⟨y, hy, hcy⟩ := ih'.mp ⟨x, htl, hc⟩; exact ⟨y, .tail _ hy, hcy⟩
        · rintro ⟨x, hx, hc⟩; rcases List.mem_cons.mp hx with rfl | htl
          · exact ⟨a, .head _, ha_eq.symm ▸ hc⟩
          · obtain ⟨y, hy, hcy⟩ := ih'.mpr ⟨x, htl, hc⟩; exact ⟨y, .tail _ hy, hcy⟩
    have h_abs_ln : (∃ B' ∈ Ω'.abs, B'.containsLoan ℓ' = Bool.true) ↔
        (∃ B ∈ Ω.abs, B.containsLoan ℓ' = Bool.true) := by
      simp only [RegionAbs.containsLoan, Bool.or_eq_true, RegionAbs.containsValsLoan]
      constructor
      · rintro ⟨B', hB', hc | hc⟩
        · obtain ⟨B, hB, hcB⟩ := h_abs_v.mp ⟨B', hB', hc⟩; exact ⟨B, hB, .inl hcB⟩
        · obtain ⟨B, hB, hcB⟩ := h_abs_k.mp ⟨B', hB', hc⟩; exact ⟨B, hB, .inr hcB⟩
      · rintro ⟨B, hB, hc | hc⟩
        · obtain ⟨B', hB', hcB'⟩ := h_abs_v.mpr ⟨B, hB, hc⟩; exact ⟨B', hB', .inl hcB'⟩
        · obtain ⟨B', hB', hcB'⟩ := h_abs_k.mpr ⟨B, hB, hc⟩; exact ⟨B', hB', .inr hcB'⟩
    dsimp only [Ω'] at h_abs_ln ⊢
    simp only [State.containsLoan, h_env, h_abs_ln]
  exact ⟨h_ls, h_br, h_lm, h_ln, h_env_ls⟩

private theorem expandSymRef_uniqueLoanShr_mid' {Ω₁ : State} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {A_owner : RegionAbs}
    (hall₁ : Ω₁.AllUniqueAbs) (hA_own_mem₁ : A_owner ∈ Ω₁.abs) (hAid : A_owner.absId = ownerId)
    (huniq' : (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).UniqueLoanShr) :
    Ω₁.UniqueLoanShr := fun ℓ' => by
  let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
  have h := huniq' ℓ'
  have h_abs_diff : absSumCnt (Val.countLoanShr ℓ') Ω'.abs =
      absSumCnt (Val.countLoanShr ℓ') Ω₁.abs + (if ℓ' = ℓ then 1 else 0) := by
    dsimp only [Ω', State.expandSymRefProjs, absSumCnt]
    have h_no_cnt : (Val.mkSym σ₀ τ₀).countLoanShr ℓ' = 0 := by
      cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, Val.countLoanShr]
    suffices hgen : ∀ (As : List RegionAbs), (As.map RegionAbs.absId).Nodup → A_owner ∈ As →
        (As.map fun A => listSumCnt (Val.countLoanShr ℓ')
          (if A.absId == ownerId then A.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] else A.vals)).sum =
        (As.map fun A => listSumCnt (Val.countLoanShr ℓ') A.vals).sum + (if ℓ' = ℓ then 1 else 0) by
      rw [List.map_map]
      have hstep : (Ω₁.abs.map ((fun A => listSumCnt (Val.countLoanShr ℓ') A.vals) ∘ fun A =>
          let A' := A.expandSymRef σ σ₀ r τ₀
          if A.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A')) =
          Ω₁.abs.map fun A => listSumCnt (Val.countLoanShr ℓ')
            (if A.absId == ownerId then A.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] else A.vals) :=
        List.map_congr_left fun C _ => by dsimp only [Function.comp_def, RegionAbs.expandSymRef]; split <;> rfl
      rw [hstep]; exact hgen Ω₁.abs hall₁ hA_own_mem₁
    intro As hnd hm; induction As with
    | nil => cases hm
    | cons B Bs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | htl
      · simp only [List.map_cons, hAid, beq_self_eq_true, ↓reduceIte, List.sum_cons]
        have htail' : (Bs.map fun A => listSumCnt (Val.countLoanShr ℓ')
            (if A.absId == ownerId then A.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] else A.vals)).sum =
            (Bs.map fun A => listSumCnt (Val.countLoanShr ℓ') A.vals).sum := by
          congr 1; refine List.map_congr_left fun C hC => ?_
          have hne : C.absId ≠ ownerId := fun he => by rw [← hAid] at he; exact hnd.1 (he ▸ List.mem_map_of_mem hC)
          simp [beq_false_of_ne hne]
        rw [htail']
        have h_extra : (Val.loanShr ℓ (.mkSym σ₀ τ₀)).countLoanShr ℓ' = if ℓ' = ℓ then 1 else 0 := by
          by_cases he : ℓ' = ℓ
          · subst he; simp [Val.countLoanShr, h_no_cnt]
          · simp [Val.countLoanShr, beq_false_of_ne he, h_no_cnt, he]
        have h_singleton : listSumCnt (Val.countLoanShr ℓ') [.loanShr ℓ (.mkSym σ₀ τ₀)] = if ℓ' = ℓ then 1 else 0 := by
          dsimp only [listSumCnt]; rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; exact h_extra
        rw [listSumCnt_append, h_singleton]; by_cases he : ℓ' = ℓ <;> simp [he] <;> omega
      · have hne : B.absId ≠ ownerId := fun he => by rw [← hAid] at he; exact hnd.1 (he ▸ List.mem_map_of_mem htl)
        simp only [List.map_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
        rw [ih hnd.2 htl]; omega
  rcases h with ⟨h1', h2', h3', h4'⟩
  rw [h_abs_diff] at h3' h4'
  exact ⟨fun id v hg => h1' id v hg, fun id₁ id₂ v₁ v₂ hne hg₁ hg₂ hc => h2' id₁ id₂ v₁ v₂ hne hg₁ hg₂ hc,
    by omega, fun ⟨hex, hpos⟩ => h4' ⟨hex, by omega⟩⟩

private theorem expandSymRef_symBs_nodup_dom' {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {A_owner : RegionAbs}
    {S_sym S_sym' : SymCtx}
    (hall : Ω.AllUniqueAbs) (hall₁ : Ω₁.AllUniqueAbs)
    (hsb_nd : (stateValSymBs Ω).Nodup)
    (hsb_dom : ∀ σ' ∈ stateValSymBs Ω, (S_sym σ').isSome = Bool.true)
    (hproj_dom : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hprojWF : StateProjWF Ω) (hsymB : StateSymBType Ω σ (.ref r τ₀))
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (howner : Ω₁.findAbs? ownerId = some A_owner)
    (hprojs₁ : Ω₁.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs)
    (hS'_self : ∃ sr₀, S_sym' σ₀ = some sr₀ ∧ (τ₀.hasShrBorrows = Bool.false → ShrSpineOK τ₀ sr₀.lv = Bool.true))
    (hS'_ne : ∀ σ', σ' ≠ σ₀ → S_sym' σ' = S_sym σ') :
    let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
    (stateValSymBs Ω').Nodup ∧
    (∀ σ' ∈ stateValSymBs Ω', (S_sym' σ').isSome = Bool.true) ∧
    (∀ B' ∈ Ω'.abs, ∀ p ∈ B'.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) := by
  intro Ω'
  have hσ_mem : σ ∈ stateValSymBs Ω := mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB])
  have hsb_nd' : (stateValSymBs Ω').Nodup := by
    have hperm_symBs : (stateValSymBs Ω').Perm (valAllSymBs (.mkSym σ₀ τ₀) ++ (stateValSymBs Ω).erase σ) := by
      have h_e := stateValSymBs_expandSymRefProjs hall₁ howner (ℓ := ℓ) (σ := σ) (σ₀ := σ₀) (r := r) (τ₀ := τ₀)
      have h_o : valAllSymBs (.symB σ (.ref r τ₀)) = [σ] := rfl
      have h_w : valAllSymBs (.borrowShr ℓ τ₀) = [] := rfl
      have hsb_erase := List.perm_cons_erase hσ_mem
      have hd : ∀ {Ωx : State},
          (stateValSymBs Ωx ++ valAllSymBs (.symB σ (.ref r τ₀))).Perm
            (stateValSymBs Ω ++ valAllSymBs (.borrowShr ℓ τ₀)) →
          (stateValSymBs Ωx).Perm ((stateValSymBs Ω).erase σ) := by
        intro Ωx h_s
        rw [h_w, h_o, List.append_nil] at h_s
        rw [List.perm_iff_count]; intro s
        have hc_s := List.perm_iff_count.mp h_s s
        have hc_3 := List.perm_iff_count.mp hsb_erase s
        simp only [List.count_append, List.count_cons, List.count_nil] at hc_s hc_3 ⊢; omega
      have hfin : (stateValSymBs Ω₁).Perm ((stateValSymBs Ω).erase σ) →
          (stateValSymBs Ω').Perm (valAllSymBs (.mkSym σ₀ τ₀) ++ (stateValSymBs Ω).erase σ) := fun h1 => by
        rw [List.perm_iff_count]; intro s
        have hc_e := List.perm_iff_count.mp h_e s; have hc_1 := List.perm_iff_count.mp h1 s
        simp only [Ω', List.count_append] at hc_e ⊢; omega
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨_, _, _, _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        have h_s := stateValSymBs_set_perm_diff hget hvl hvu; rw [← hΩ₁] at h_s; exact hfin (hd h_s)
      | true =>
        obtain ⟨_, _, _, _, _, _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
        have h_s := stateValSymBs_updateAbsVals_perm_diff hall hfA hidx hvl hvu; rw [← hΩ₁] at h_s; exact hfin (hd h_s)
    have hnd_er : (valAllSymBs (.mkSym σ₀ τ₀) ++ (stateValSymBs Ω).erase σ).Nodup := by
      cases hb : τ₀.hasBorrows <;> simp only [Val.mkSym, hb, ↓reduceIte, Bool.false_eq_true, valAllSymBs, List.nil_append, List.singleton_append]
      · exact hsb_nd.erase σ
      · exact List.nodup_cons.mpr ⟨fun hm => hfresh₀ (stateContainsSym_of_mem_stateValSymBs' (List.mem_of_mem_erase hm)), hsb_nd.erase σ⟩
    exact hperm_symBs.nodup_iff.mpr hnd_er
  have hsb_dom' : ∀ σ' ∈ stateValSymBs Ω', (S_sym' σ').isSome = Bool.true := fun σ' hm' => by
    by_cases he : σ' = σ₀
    · subst he; obtain ⟨sr₀, hsr₀, _⟩ := hS'_self; simp [hsr₀]
    · rw [hS'_ne σ' he]
      have h_e := stateValSymBs_expandSymRefProjs hall₁ howner (ℓ := ℓ) (σ := σ) (σ₀ := σ₀) (r := r) (τ₀ := τ₀)
      have hm1 : σ' ∈ stateValSymBs Ω₁ := by
        rcases List.mem_append.mp (h_e.mem_iff.mp hm') with h1 | h2
        · exact h1
        · exfalso; cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, valAllSymBs] at h2; exact he h2
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨_, _, _, _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        rw [hΩ₁] at hm1
        rcases List.mem_append.mp ((stateValSymBs_set_perm_diff hget hvl hvu).mem_iff.mp (List.mem_append.mpr (.inl hm1))) with h0 | hw
        · exact hsb_dom σ' h0
        · simp [valAllSymBs] at hw
      | true =>
        obtain ⟨_, _, _, _, _, _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
        rw [hΩ₁] at hm1
        rcases List.mem_append.mp ((stateValSymBs_updateAbsVals_perm_diff hall hfA hidx hvl hvu).mem_iff.mp (List.mem_append.mpr (.inl hm1))) with h0 | hw
        · exact hsb_dom σ' h0
        · simp [valAllSymBs] at hw
  have hproj_dom' : ∀ B' ∈ Ω'.abs, ∀ p ∈ B'.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro B' hB' p hp hnp
    dsimp only [Ω', State.expandSymRefProjs] at hB'
    obtain ⟨B, hB, hBeq⟩ := List.mem_map.mp hB'
    have hp_exp : p ∈ (B.expandSymRef σ σ₀ r τ₀).projs := by split at hBeq <;> (rw [← hBeq] at hp; exact hp)
    obtain ⟨q_p, hqp, hpq⟩ := List.mem_flatMap.mp hp_exp
    obtain ⟨B₀, hB₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hB)
    have hqp₀ : q_p ∈ B₀.projs := hpeq ▸ hqp
    have hq_ne_σ₀ : ∀ (hq_np : q_p.isPending = Bool.false), q_p.symId ≠ σ₀ := fun hq_np he_s =>
      hfresh₀ (Or.inr ⟨B₀, hB₀, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨q_p, hqp₀, (AbsProj.containsSym_iff_symId_of_not_pending hq_np).mpr he_s.symm⟩⟩)
    cases q_p with
    | projLoans s t R_p =>
      dsimp only [AbsProj.expandSymRef] at hpq
      cases t with
      | ref r_p τ_p =>
        dsimp only at hpq; split at hpq
        · rename_i hs_eq
          simp only [beq_iff_eq] at hs_eq; subst hs_eq
          split at hpq
          · simp only [List.mem_singleton] at hpq; subst hpq
            have heq_r := hprojWF.projLoansEqUpToRegions B₀ hB₀ s (.ref r τ₀) hsymB (.ref r_p τ_p) R_p hqp₀
            cases heq_r with | ref _ _ heq_τ =>
            obtain ⟨sr₀, hsr₀, hsp₀⟩ := hS'_self
            refine ⟨sr₀, hsr₀, fun hno => ?_⟩
            simp only [AbsProj.ty] at hno ⊢
            rw [shrSpineOK_eq_of_eqUpToRegions heq_τ]
            exact hsp₀ (by rw [← hasShrBorrows_eq_of_eqUpToRegions heq_τ]; exact hno)
          · cases hpq
        · simp only [List.mem_singleton] at hpq; subst hpq
          rw [hS'_ne _ (hq_ne_σ₀ rfl)]; exact hproj_dom B₀ hB₀ (.projLoans s (.ref r_p τ_p) R_p) hqp₀ rfl
      | _ =>
        simp only [List.mem_singleton] at hpq; subst hpq
        rw [hS'_ne _ (hq_ne_σ₀ rfl)]; exact hproj_dom B₀ hB₀ _ hqp₀ rfl
    | projBorrows _ _ _ =>
      simp only [AbsProj.expandSymRef, List.mem_singleton] at hpq; subst hpq
      rw [hS'_ne _ (hq_ne_σ₀ rfl)]; exact hproj_dom B₀ hB₀ _ hqp₀ rfl
    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp only [AbsProj.expandSymRef, List.mem_singleton] at hpq; subst hpq; cases hnp
  exact ⟨hsb_nd', hsb_dom', hproj_dom'⟩

private theorem expandSymRef_foldLoan_eq' {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} (loanFracsEnv : Ident → FracMap)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁) :
    foldEnvFrac (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).env loanFracsEnv =
      foldEnvFrac Ω.env loanFracsEnv := by
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, _, v_r', _, hget, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    have henv : (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).env = (Ω.set id₀ v_r').env := by
      dsimp only [State.expandSymRefProjs]; rw [hΩ₁]
    rw [henv]
    have hfl : (fun id' => if id' == id₀ then loanFracsEnv id₀ else loanFracsEnv id') = loanFracsEnv :=
      funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
    dsimp only [State.set]
    have h1 := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id₀) hget (w := v_r')
    rw [hfl] at h1; exact h1.trans (foldEnvFrac_delete loanFracsEnv hget).symm
  | true =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
    have henv : (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).env = Ω.env := by
      dsimp only [State.expandSymRefProjs]; rw [hΩ₁]; rfl
    rw [henv]

private theorem expandSymRef_mem_ls_orig' {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (habs_nodup : (Ω.abs.map RegionAbs.absId).Nodup)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁) :
    ∀ {ℓ₀} {B : RegionAbs}, ℓ₀ ≠ ℓ → B ∈ Ω₁.abs →
      (let A' := B.expandSymRef σ σ₀ r τ₀
       (if B.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A').containsLoanShr ℓ₀ = Bool.true) →
      ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧ B₀.containsLoanShr ℓ₀ = Bool.true := by
  intro ℓ₀ B hne_ℓ hB hcl₀
  have hno_extra : (Val.loanShr ℓ (.mkSym σ₀ τ₀)).containsLoanShr ℓ₀ = Bool.false := by
    have hmk : (Val.mkSym σ₀ τ₀).containsLoanShr ℓ₀ = Bool.false := by
      cases hb : τ₀.hasBorrows <;> simp [Val.mkSym, hb, Val.containsLoanShr]
    simp [Val.containsLoanShr, beq_false_of_ne hne_ℓ, hmk]
  have hcl_B : B.containsLoanShr ℓ₀ = Bool.true := by
    by_cases hoid : B.absId = ownerId
    · simpa [beq_iff_eq.mpr hoid, RegionAbs.expandSymRef, RegionAbs.containsLoanShr, List.any_append, hno_extra] using hcl₀
    · simpa [beq_false_of_ne hoid, RegionAbs.expandSymRef, RegionAbs.containsLoanShr] using hcl₀
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    rw [hΩ₁] at hB; exact ⟨B, hB, rfl, hcl_B⟩
  | true =>
    obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hA_h : A_h ∈ Ω.abs := List.mem_of_find?_eq_some hfA
    have hAid_h : A_h.absId = absId := by simpa [State.findAbs?] using List.find?_some hfA
    rw [hΩ₁, State.updateAbsVals, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    by_cases he : B₀.absId = absId
    · have hBA : B₀ = A_h := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (he.trans hAid_h.symm); subst B₀
      simp only [hAid_h, beq_self_eq_true, ↓reduceIte] at hcl_B ⊢
      refine ⟨A_h, hA_h, hAid_h, ?_⟩
      simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcl_B ⊢
      obtain ⟨z, hz, hzc⟩ := hcl_B; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
      by_cases hj : j = idx
      · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
        obtain ⟨_, h2, _, _⟩ := val_contains_or_of_lookup_update hvl hvu
        have := h2 ℓ₀ rfl; simp only [Val.containsLoanShr] at this
        exact ⟨v_r, List.mem_of_getElem? hidx, by rw [this, Bool.or_false] at hzc; exact hzc⟩
      · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
        exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hzc⟩
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hcl_B ⊢; exact ⟨B₀, hB₀, rfl, hcl_B⟩

private theorem expandSymRef_abs_not_owner_no_loanShr' {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (habs_nodup : (Ω.abs.map RegionAbs.absId).Nodup)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (hno_B : ∀ B₀ ∈ Ω.abs, B₀.containsLoanShr ℓ = Bool.false)
    {B' : RegionAbs}
    (hB' : B' ∈ (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).abs)
    (hcl' : B'.containsLoanShr ℓ = Bool.true) :
    B'.absId = ownerId := by
  dsimp only [State.expandSymRefProjs] at hB'
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
  by_cases hoid : B.absId == ownerId
  · simpa [hoid, RegionAbs.expandSymRef] using beq_iff_eq.mp hoid
  · exfalso
    simp only [hoid, Bool.false_eq_true, ↓reduceIte, RegionAbs.expandSymRef, RegionAbs.containsLoanShr] at hcl'
    have hcl_B : B.containsLoanShr ℓ = Bool.true := hcl'
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      rw [hΩ₁] at hB; rw [hno_B B hB] at hcl_B; cases hcl_B
    | true =>
      obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      rw [hΩ₁, State.updateAbsVals, List.mem_map] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := hB
      by_cases hid : B₀.absId = absId
      · simp only [beq_iff_eq.mpr hid, ↓reduceIte, RegionAbs.containsLoanShr, List.any_eq_true] at hcl_B
        obtain ⟨z, hz, hzc⟩ := hcl_B; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
        have hA_h := List.mem_of_find?_eq_some hfA
        have hAid_h : A_h.absId = absId := by simpa [State.findAbs?] using List.find?_some hfA
        have hBA : B₀ = A_h := abs_eq_of_nodup_absId habs_nodup hB₀ hA_h (hid.trans hAid_h.symm); subst B₀
        by_cases hj : j = idx
        · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
          obtain ⟨_, h2, _, _⟩ := val_contains_or_of_lookup_update hvl hvu
          have := h2 ℓ rfl; simp only [Val.containsLoanShr] at this
          have hv_f : v_r.containsLoanShr ℓ = Bool.false :=
            Bool.eq_false_iff.mpr (List.any_eq_false.mp
              (by simpa [RegionAbs.containsLoanShr] using hno_B A_h hB₀) v_r (List.mem_of_getElem? hidx))
          rw [this, hv_f] at hzc; cases hzc
        · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
          have hz_f : z.containsLoanShr ℓ = Bool.false :=
            Bool.eq_false_iff.mpr (List.any_eq_false.mp
              (by simpa [RegionAbs.containsLoanShr] using hno_B A_h hB₀) z
              (List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩))
          rw [hz_f] at hzc; cases hzc
      · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hcl_B
        rw [hno_B B₀ hB₀] at hcl_B; cases hcl_B

private theorem hasRef_eq_false_of_flatMut_noTopRef :
    ∀ {τ : Ty}, τ.flatMut = Bool.true → tyHasTopRef τ = Bool.false → τ.hasRef = Bool.false := by
  intro τ hfl htop
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | ref _ _ => simp [tyHasTopRef] at htop
  | refMut _ τ_in =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hfl
    simp only [Ty.hasRef]; exact Ty.hasRef_eq_false_of_hasBorrows_false hfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hfl
    simp only [tyHasTopRef, Bool.or_eq_false_iff] at htop
    simp [Ty.hasRef, ih₀ hfl.1 htop.1, ih₁ hfl.2 htop.2]

private theorem symShrLeaves_eq_nil_of_hasRef_false :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      τ.hasRef = Bool.false → symShrLeaves τ v hv = [] := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    intro v hv _; cases v <;> cases hv <;> rfl
  | ref _ _ => intro _ _ h; simp [Ty.hasRef] at h
  | refMut _ τ_in =>
    intro v hv h
    simp only [Ty.hasRef] at h
    cases v <;> simp [symShrLeaves, h]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hv h
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> simp [symShrLeaves, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro v hv h
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> simp [symShrLeaves, ih₀ h.1, ih₁ h.2]

private theorem expandSymRef_val_matches_shr' {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {A_owner : RegionAbs}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {vars₀ vars₂ : DataEnv} {u_pl : LLBC.Val} {hv : DataVal} {ℓ_pl : LLBC.Loan}
    {r_sym : SymReal}
    (hwf_all : Ω.AllUniqueAbs) (hwf_uls : Ω.UniqueLoanShr)
    (hwf'_uls : (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).UniqueLoanShr)
    (huniq₁ : Ω₁.UniqueLoanShr) (hall₁ : Ω₁.AllUniqueAbs) (howner : Ω₁.findAbs? ownerId = some A_owner)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (hfreshLoan : Ω.FreshLoan ℓ) (hfresh₀ : Ω.FreshSym σ₀)
    (hnoRef : τ₀.hasRef = Bool.false)
    (hσ_mem : σ ∈ stateValSymBs Ω) (hne₀_σ : σ₀ ≠ σ)
    (hls_eq : ∀ ℓ', ℓ' ≠ ℓ → ((Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ'))
    (hval : ∀ ℓ' v_shr, Ω.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u_pl' hv_s, S ℓ' = some (u_pl', hv_s) ∧ u_pl'.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S vars₀ v_shr u_pl' hv_s S_sym)
    (hmatch_u : SymTyMatchesShr τ₀ u_pl hv) (hsz_u : u_pl.sizeof = τ₀.sizeof)
    (hρ₀_vars : vars₂.lookup? (.sym σ₀) = some hv)
    (hρ_σ : vars₀.lookup? (.sym σ) = some hv)
    (hρ_old_sym : ∀ σ', ¬Ω.FreshSym σ' → vars₂.lookup? (.sym σ') = vars₀.lookup? (.sym σ'))
    (hS_σ : S_sym σ = some r_sym) (hlv_eq : r_sym.lv = .borrowShr ℓ_pl)
    (hL'_self : L' ℓ = ℓ_pl) (hL'_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ')
    (hS'_self : S' ℓ = some (u_pl, hv)) (hS'_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ')
    (hS_sym'_self : S_sym' σ₀ = some (.shared u_pl []))
    (hS_sym'_ne : ∀ σ', σ' ≠ σ₀ → S_sym' σ' = S_sym σ') :
    let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
    ∀ ℓ' v_shr, Ω'.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u_pl' hv_s, S' ℓ' = some (u_pl', hv_s) ∧ u_pl'.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L' S' vars₂ v_shr u_pl' hv_s S_sym' := by
  intro Ω' ℓ' v_shr hf'
  by_cases he : ℓ' = ℓ
  · subst he
    rw [State.findSharedLoanVal?_expandSymRefProjs_self hwf'_uls howner] at hf'
    cases hf'
    refine ⟨u_pl, hv, hS'_self, hmatch_u.hasNoLoanShr, ?_⟩
    cases hb : τ₀.hasBorrows <;> simp only [Val.mkSym, hb, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨hρ₀_vars, hmatch_u.shrPlainValTy_of_hasBorrows_false hb, hsz_u⟩
    · refine ⟨[], hρ₀_vars, hS_sym'_self, hmatch_u, ?_, hsz_u⟩
      rw [symShrLeaves_eq_nil_of_hasRef_false hnoRef]; exact SymShrTokMatch_nil_nil ▸ trivial
  · have hf₁ : Ω₁.findSharedLoanVal? ℓ' = some v_shr := by
      dsimp only [Ω'] at hf'; rwa [State.findSharedLoanVal?_expandSymRefProjs_ne hall₁ howner he] at hf'
    have hc_Ω : Ω.containsLoanShr ℓ' := (hls_eq ℓ' he).mp
      (State.containsLoanShr_of_findSharedLoanVal?_self' hwf'_uls hf')
    obtain ⟨w, hfw⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf_uls ℓ') hc_Ω
    obtain ⟨w', hfw', hrel⟩ := State.findSharedLoanVal?_update_of_countZero'
      hwf_all hwf_uls huniq₁ hlook hupd (fun _ => rfl) (fun _ => rfl) hfw
    rw [hf₁] at hfw'; cases hfw'
    obtain ⟨u_pl', hv_s, hSℓ, hnls_w, hvm⟩ := hval ℓ' w hfw
    have hL'_w : ∀ ℓ'', w.containsLoan ℓ'' = Bool.true → L ℓ'' = L' ℓ'' := fun ℓ'' hc => by
      have hne_ℓ : ℓ'' ≠ ℓ := fun heq => by subst heq; exact hfreshLoan (containsLoan_of_findSharedLoanVal? hfw (.inr hc))
      exact (hL'_ne ℓ'' hne_ℓ).symm
    have hS'_w : ∀ ℓ'', w.containsLoan ℓ'' = Bool.true → S ℓ'' = S' ℓ'' := fun ℓ'' hc => by
      have hne_ℓ : ℓ'' ≠ ℓ := fun heq => by subst heq; exact hfreshLoan (containsLoan_of_findSharedLoanVal? hfw (.inr hc))
      exact (hS'_ne ℓ'' hne_ℓ).symm
    have hS_sym_w : ∀ σ', w.containsSym σ' = Bool.true → S_sym σ' = S_sym' σ' := fun σ' hc => by
      have hne₀ : σ' ≠ σ₀ := fun heq => state_not_freshSym_of_findSharedLoanVal? hwf_uls hfw σ' hc (heq ▸ hfresh₀)
      exact (hS_sym'_ne σ' hne₀).symm
    have hvm' : ValMatchesLLBCShr L' S' vars₂ w u_pl' hv_s S_sym' :=
      ValMatchesLLBCShr.congr_symCtx (fun σ' hc => hS_sym_w σ' (valContainsSym_of_valContainsSymB hc))
        (ValMatchesLLBCShr.congr_shrCtx hS'_w
          (ValMatchesLLBCShr.congr_loanMap hL'_w
            (ValMatchesLLBCShr.congr_env
              (fun σ' hc => (hρ_old_sym σ' (state_not_freshSym_of_findSharedLoanVal? hwf_uls hfw σ' hc)).symm)
              hvm)))
    refine ⟨u_pl', hv_s, by rw [hS'_ne ℓ' he]; exact hSℓ, hnls_w, ?_⟩
    rcases hrel with rfl | ⟨vh_w, hlk_w, hup_w⟩
    · exact hvm'
    · have hρ_σ' : vars₂.lookup? (.sym σ) = some hv :=
        (hρ_old_sym σ (fun hfr => hfr (stateContainsSym_of_mem_stateValSymBs' hσ_mem))).trans hρ_σ
      have hS_σ_sh : ∃ shrOrig', S_sym' σ = some (.shared (.borrowShr ℓ_pl) shrOrig') := by
        obtain ⟨u_llbc_w, hu_w, hvm_u⟩ := valMatchesLLBCShr_lookup' hlk_w hvm
        dsimp only [ValMatchesLLBCShr] at hvm_u
        rcases hvm_u with ⟨shr', _, hS', _, _, _⟩
        rw [hS_σ] at hS'; cases hS'
        dsimp only [SymReal.lv] at hlv_eq; subst hlv_eq
        exact ⟨shr', by rw [hS_sym'_ne σ hne₀_σ.symm, hS_σ]⟩
      obtain ⟨shrOrig', hS_σ'⟩ := hS_σ_sh
      exact ValMatchesLLBCShr.update_at_hole (fun {u_llbc_u hu_u} hvm_u => by
        have h_hu : hu_u = hv := by
          obtain ⟨_, hρ_u, _, _, _, _⟩ := hvm_u; rw [hρ_σ'] at hρ_u; cases hρ_u; rfl
        subst h_hu
        exact ValMatchesLLBCShr.expandSymRef hρ_σ' hS_σ' hL'_self hS'_self hvm_u) hlk_w hup_w hvm'

private theorem foldEnvFrac_congr_env' {env : Env} {f₁ f₂ : Ident → FracMap}
    (h : ∀ id w, Iris.Std.get? env id = some w → f₁ id = f₂ id) :
    foldEnvFrac env f₁ = foldEnvFrac env f₂ := by
  dsimp only [foldEnvFrac]
  have hm : ∀ p ∈ Iris.Std.FiniteMap.toList env, f₁ p.1 = f₂ p.1 := fun ⟨id, w⟩ hmem =>
    h id w (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF).mp hmem)
  suffices ∀ ps : List (Ident × Val), (∀ p ∈ ps, f₁ p.1 = f₂ p.1) →
      List.foldr (fun p acc => (f₁ p.1).add acc) FracMap.empty ps =
      List.foldr (fun p acc => (f₂ p.1).add acc) FracMap.empty ps from this _ hm
  intro ps hps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldr_cons, hps p List.mem_cons_self, ih fun q hq => hps q (List.mem_cons_of_mem _ hq)]

/-- Soundness of `Reorg-Expand-SymRef` on `OwnStateNestedBaseFrameAt` and `applyReorgExpandSymRefITree`. -/
theorem reorg_expandSymRef_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF}
    {m : SymMode} {Ω Ω₁ : State} {ρ : SemEnv Eff}
    {h : Hole} {ownerId : AbsId} {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {A_owner : RegionAbs}
    {R : Type} {Φ_panic : IProp GF} {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hflat : τ₀.flatMut = Bool.true)
    (hnoMut : τ₀.hasMutBorrowsIn τ₀.allRegions = Bool.false)
    (hfreshLoan : Ω.FreshLoan ℓ) (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner)
    (huniqOwner : Ω₁.UniqueAbsAt ownerId)
    (hhasOwn : (A_owner.projs.any fun p => p.isProjLoans && (p.symId == σ) && (r ∈ p.regions)) = Bool.true)
    (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic
        (applyReorgExpandSymRefITree Ω h σ σ₀ r τ₀ k ρ) Φ ={M}=∗
      ∃ ρ', ⌜NestedReorgBaseWF (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k ρ') Φ := by
  let w_new := Val.borrowShr ℓ τ₀
  let Ω' := Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀
  have hσ_mem : σ ∈ stateValSymBs Ω := mem_stateValSymBs_of_lookup hlook (by simp [valContainsSymB])
  have hne₀_σ : σ₀ ≠ σ := fun he => hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs' hσ_mem)
  have hsb_wty : stateContainsSymBWithTy Ω σ (.ref r τ₀) :=
    stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy])
  have hsymB_τ : StateSymBType Ω σ (.ref r τ₀) := hsb_wty
  have hsy_τ : stateContainsSymWithTy Ω σ (.ref r τ₀) :=
    stateContainsSymWithTy_of_lookup hlook (by simp [valContainsSymWithTy])
  have hnr_ref := hwf.projWF.noRefInRef σ (.ref r τ₀) hsymB_τ
  simp only [tyNoRefInRef, Bool.and_eq_true] at hnr_ref
  have htop : tyHasTopRef τ₀ = Bool.false := by cases h : tyHasTopRef τ₀ <;> simp_all
  have hnoRef : τ₀.hasRef = Bool.false := hasRef_eq_false_of_flatMut_noTopRef hflat htop
  have hgb_τ₀ : ∀ τ' R', EqUpToRegions τ' τ₀ → giveBackDataTy? R' τ' = none :=
    fun _ R' heq => giveBackDataTy?_none_of_not_hasMutBorrowsIn hnoMut heq R'
  have hno_ℓ_env : ∀ id' u', Ω.get? id' = some u' → u'.containsLoan ℓ = Bool.false := fun id' u' hg =>
    Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inl ⟨id', u', hg, hc⟩)
  have hno_ℓ_abs : ∀ B ∈ Ω.abs, B.containsLoan ℓ = Bool.false := fun B hB =>
    Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inr ⟨B, hB, hc⟩)
  have hno_ℓ_nbr_env : ∀ id' u', Ω.get? id' = some u' → u'.containsBorrowShrRes ℓ = Bool.false :=
    fun id' u' hg => Bool.eq_false_iff.mpr fun hc =>
      hfreshLoan ((State.containsLoan_iff_five Ω ℓ).mpr (.inr (.inl (.inl ⟨id', u', hg, hc⟩))))
  have hno_ℓ_nbr_abs : ∀ B ∈ Ω.abs, B.containsBorrowShrRes ℓ = Bool.false := fun B hB =>
    Bool.eq_false_iff.mpr fun hc =>
      hfreshLoan ((State.containsLoan_iff_five Ω ℓ).mpr (.inr (.inl (.inr ⟨B, hB, hc⟩))))
  have hno_ℓ_ls_env : ∀ id' u', Ω.get? id' = some u' → u'.containsLoanShr ℓ = Bool.false :=
    fun id' u' hg => Bool.eq_false_iff.mpr fun hc =>
      hfreshLoan (State.containsLoan_of_containsLoanShr (.inl ⟨id', u', hg, hc⟩))
  have hno_ℓ_ls_abs : ∀ B ∈ Ω.abs, B.containsLoanShr ℓ = Bool.false := fun B hB =>
    Bool.eq_false_iff.mpr fun hc =>
      hfreshLoan (State.containsLoan_of_containsLoanShr (.inr ⟨B, hB, hc⟩))
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hwf.wf.allUniqueAbs
  have hA_own_mem₁ : A_owner ∈ Ω₁.abs := List.mem_of_find?_eq_some howner
  have hAid : A_owner.absId = ownerId := by simpa [State.findAbs?] using List.find?_some howner
  iintro Hframe Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %edges, %hExt,
      ⟨⟨%habs_nodup, %hsb_nd, %hsb_dom, %hproj_dom, %hls_nodup, %hpool_mem, %hpool_res, %hshr_env, %hshr_abs,
        %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hchildTys, %hremAbs⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  icases OwnAbsListNested.extract_hasBack $$ Habs with ⟨%hbacks, Habs⟩
  icases OwnAbsListNested.extract_qReq_dom $$ Habs with ⟨%hq_dom, Habs⟩
  icases (OwnIdEntry.bigSepM_frac_eq_none fun id' u' hg =>
    (valContainsBorrowShrRes_eq_containsBorrowShrRes ℓ u').trans (hno_ℓ_nbr_env id' u' hg)) $$ Henv with
    ⟨%hfracEnv_none, Henv⟩
  icases (OwnAbsListNested.bigSepL_frac_eq_none hno_ℓ_nbr_abs) $$ Habs with ⟨%hfracOut_none, Habs⟩
  have hq_req_none : ∀ B ∈ Ω.abs, fracsReq B.absId ℓ = none := fun B hB => by
    cases hf : fracsReq B.absId ℓ with
    | none => rfl
    | some _ => have hls := hq_dom B hB ℓ (by simp [hf]); rw [hno_ℓ_ls_abs B hB] at hls; cases hls
  ihave Hprep : iprop(∃ (ℓ_pl : LLBC.Loan) (q : PosFrac) (u_pl : LLBC.Val) (hv : DataVal) (r_sym : SymReal)
      (fracsEnv' : Ident → FracMap),
      ⌜SymTyMatchesShr τ₀ u_pl hv ∧ u_pl.sizeof = τ₀.sizeof ∧
       DataValHasTy hv (eraseTyData τ₀) ∧
       ρ.vars.lookup? (.sym σ) = some hv ∧ S_sym σ = some r_sym ∧
       r_sym.lv = .borrowShr ℓ_pl ∧ r_sym.shrOrig = [(ℓ_pl, q, u_pl)] ∧
       (∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω₁.env fracsEnv' ℓ' = foldEnvFrac Ω.env fracsEnv ℓ') ∧
       (if h.insideAbs then foldEnvFrac Ω₁.env fracsEnv' ℓ = none
        else foldEnvFrac Ω₁.env fracsEnv' ℓ = some q.half.toShrFrac)⌝ ∗
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      let S' : ShrCtx := S.put ℓ (some (u_pl, hv))
      let S_sym' : SymCtx := S_sym.put σ₀ (.shared u_pl [])
      let ρ₁ := ρ.setVar (.sym σ₀) hv
      iprop(optShrTok γt L' S' ℓ (some q.half.toShrFrac) ∗
        (if h.insideAbs then optShrTok γt L' S' ℓ (some q.half.toShrFrac) else iprop(emp)) ∗
        iprop(∀ (ρ₂ : SemEnv Eff), ⌜ρ₂.vars = ρ₁.vars⌝ -∗
          ([∗map] id' ↦ w' ∈ Ω₁.env, OwnIdEntry γt L' S' S_sym' ρ₂.vars uMap bMap fracsEnv' loanFracsEnv id' w') ∗
          symRawShrBagOf γt S_sym' (stateValSymBs Ω')))) $$ [Henv Hsb]
  · have hsb_erase : (stateValSymBs Ω).Perm (σ :: (stateValSymBs Ω).erase σ) := List.perm_cons_erase hσ_mem
    have hsb_split_ent : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs Ω) ⊢
        (match S_sym σ with | some r => symRawShrTokBag γt r.shrOrig | none => iprop(False)) ∗
        symRawShrBagOf γt S_sym ((stateValSymBs Ω).erase σ) :=
      (symRawShrBagOf_perm hsb_erase).mp
    icases hsb_split_ent $$ Hsb with ⟨Hraw, Hsb_rem⟩
    have hperm_symBs : (stateValSymBs Ω').Perm (valAllSymBs (.mkSym σ₀ τ₀) ++ (stateValSymBs Ω).erase σ) := by
      have h_e := stateValSymBs_expandSymRefProjs hall₁ howner (ℓ := ℓ) (σ := σ) (σ₀ := σ₀) (r := r) (τ₀ := τ₀)
      have h_o : valAllSymBs (.symB σ (.ref r τ₀)) = [σ] := rfl
      have h_w : valAllSymBs (.borrowShr ℓ τ₀) = [] := rfl
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨id₀, _, _, _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        have h_s := stateValSymBs_set_perm_diff hget hvl hvu
        rw [h_w, h_o, List.append_nil, ← hΩ₁] at h_s
        rw [List.perm_iff_count]; intro s
        have hc_e := List.perm_iff_count.mp h_e s; have hc_s := List.perm_iff_count.mp h_s s; have hc_3 := List.perm_iff_count.mp hsb_erase s
        simp only [Ω', List.count_append, List.count_cons, List.count_nil] at hc_e hc_s hc_3 ⊢; omega
      | true =>
        obtain ⟨_, _, _, _, _, _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
        have h_s := stateValSymBs_updateAbsVals_perm_diff hwf.wf.allUniqueAbs hfA hidx hvl hvu
        rw [h_w, h_o, List.append_nil, ← hΩ₁] at h_s
        rw [List.perm_iff_count]; intro s
        have hc_e := List.perm_iff_count.mp h_e s; have hc_s := List.perm_iff_count.mp h_s s; have hc_3 := List.perm_iff_count.mp hsb_erase s
        simp only [Ω', List.count_append, List.count_cons, List.count_nil] at hc_e hc_s hc_3 ⊢; omega
    have hS_old_erase : ∀ s ∈ (stateValSymBs Ω).erase σ,
        ∀ u_pl, (S_sym.put σ₀ (.shared u_pl [])) s = S_sym s := fun s hs u_pl => by
      have hne₀ : s ≠ σ₀ := fun he => hfresh₀ (he ▸ stateContainsSym_of_mem_stateValSymBs' (List.mem_of_mem_erase hs))
      exact SymCtx.put_ne _ hne₀ _
    have mk_sb_new : ∀ u_pl, (emp : IProp GF) ⊢ symRawShrBagOf γt (S_sym.put σ₀ (.shared u_pl [])) (valAllSymBs (.mkSym σ₀ τ₀)) := by
      intro u_pl
      cases hb : τ₀.hasBorrows <;>
        simp only [Val.mkSym, hb, Bool.false_eq_true, ↓reduceIte, valAllSymBs, symRawShrBagOf, SymCtx.put_self]
      · exact .rfl
      · exact BI.sep_emp.mpr
    cases h_inShr : h.insideSharedValue with
    | false =>
      have hna : h.insideAbs = Bool.false := by
        cases hia : h.insideAbs
        · rfl
        · have := habsShr hia; rw [h_inShr] at this; cases this
      have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
        rw [holeToValHole_insideSharedValue]; exact h_inShr
      obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
      have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
      icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
        ⟨Hid, Hrest⟩
      icases OwnIdEntry.open_raw $$ Hid with ⟨%v_llbc, %hv_r, %loc?, ⟨%hloc, %hvar, %hρ_r, %hno_r⟩, Hpt, Hvf, _⟩
      icases (OwnValLoanFrac.lookup_update_acc_sym hvl hvh_ns) $$ Hvf with
        ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_l, %hhl_l, %hfb_e, %hfl_e, _⟩, Hsub, Hclose_vf⟩
      ihave ⟨⟨%shrOrig, %hρ_σ, %hS_σ⟩, Hsub⟩ :
          ⌜∃ shrOrig, ρ.vars.lookup? (.sym σ) = some hu ∧ S_sym σ = some (.owned u_llbc shrOrig)⌝ ∗
          OwnValLoanFrac (GF := GF) γt L S ρ.vars fb_u fl_u (.symB σ (.ref r τ₀)) u_llbc hu S_sym $$ [Hsub]
      · dsimp only [OwnValLoanFrac]
        icases Hsub with ⟨%shr', %hp⟩
        isplitl []; · ipureintro; exact ⟨shr', hp.1, hp.2.1⟩
        · iexists shr'; ipureintro; exact hp
      ihave Hraw' : symRawShrTokBag (GF := GF) γt shrOrig $$ [Hraw]
      · rw [hS_σ]; dsimp only [SymReal.shrOrig]; iexact Hraw
      ihave Hraw_sub : OwnValLoanFrac (GF := GF) γt L S ρ.vars fb_u fl_u (.symB σ (.ref r τ₀)) u_llbc hu S_sym ∗
          symRawShrTokBag γt shrOrig $$ [Hsub Hraw']
      · iframe Hsub Hraw'
      icases (OwnValLoanFrac.expandSymRef_with_raw (ℓ := ℓ) hS_σ) $$ Hraw_sub with
        ⟨%ℓ_pl, %q, %u_pl, %shr_rest,
          ⟨%hu_eq, %hshr_eq, %hmatch_u, %hsz_u, %_, %hflat_rest, %hfb_u, %hfl_u⟩,
          Htok_pool, Hbor_vf, _⟩
      have hnil_rest := hflat_rest hnoRef
      subst hnil_rest
      subst hu_eq
      have hwt_hv : DataValHasTy hu (eraseTyData τ₀) := by
        obtain ⟨hv_wt, hget_wt, hty_wt⟩ := hwf.symWT σ (.ref r τ₀) hsy_τ
        have heq_hv : hv_wt = hu := by have : ρ.vars.lookup? (.sym σ) = some hv_wt := hget_wt; rw [hρ_σ] at this; cases this; rfl
        subst heq_hv; simpa [eraseTyData] using hty_wt
      let fracsEnv' : Ident → FracMap := fun id' =>
        if id' == id₀ then FracMap.add (FracMap.single ℓ q.half.toShrFrac) (fracsEnv id₀) else fracsEnv id'
      have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω₁.env fracsEnv' ℓ' = foldEnvFrac Ω.env fracsEnv ℓ' := fun ℓ' hne => by
        have hfe : (fun id' => if id' == id₀ then fracsEnv' id₀ else fracsEnv' id') = fracsEnv' :=
          funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
        have hsame_v : fracsEnv' id₀ ℓ' = fracsEnv id₀ ℓ' := by
          simp [fracsEnv', FracMap.add, FracMap.single, beq_false_of_ne hne, optQpAdd]
        have hother_id : ∀ id', id' ≠ id₀ → fracsEnv' id' = fracsEnv id' := fun id' hne_id => by
          funext ℓ''; dsimp only [fracsEnv']; rw [beq_false_of_ne hne_id]; rfl
        rw [hΩ₁]; dsimp only [State.set]
        have h1 := foldEnvFrac_set_of_some fracsEnv' (fracsEnv' id₀) hget (w := v_r')
        rw [hfe] at h1; rw [h1, foldEnvFrac_delete fracsEnv hget]
        dsimp only [FracMap.add]
        have hdel : foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv' ℓ' =
            foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv ℓ' :=
          congrArg (fun m => m ℓ') (foldEnvFrac_congr_env' fun id' w_del hg => by
            have hne_id : id' ≠ id₀ := fun he => by
              subst he; change Iris.Std.get? (Iris.Std.delete Ω.env id') id' = some w_del at hg
              rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg; simp at hg
            exact hother_id id' hne_id)
        change optQpAdd (fracsEnv' id₀ ℓ') (foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv' ℓ') =
          optQpAdd (fracsEnv id₀ ℓ') (foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv ℓ')
        rw [hsame_v, hdel]
      have hfold_eq : foldEnvFrac Ω₁.env fracsEnv' ℓ = some q.half.toShrFrac := by
        have hget₁ : Ω₁.env.get? id₀ = some v_r' := by change Ω₁.get? id₀ = some v_r'; rw [hΩ₁]; exact State.set_self ..
        have hother₁ : ∀ id' w', id' ≠ id₀ → Ω₁.env.get? id' = some w' → fracsEnv' id' ℓ = none := by
          intro id' w' hne_id hg'; change Ω₁.get? id' = some w' at hg'
          rw [hΩ₁, State.set_ne _ _ hne_id] at hg'
          simp only [fracsEnv', beq_false_of_ne hne_id, Bool.false_eq_true, ↓reduceIte]
          exact hfracEnv_none id' w' hg'
        rw [foldEnvFrac_eval_single fracsEnv' hget₁ hother₁]
        have hnone₀ := hfracEnv_none id₀ v_r hget
        simp [fracsEnv', FracMap.add, FracMap.single, hnone₀, optQpAdd]
      iexists ℓ_pl, q, u_pl, hu, (.owned (.borrowShr ℓ_pl) shrOrig), fracsEnv'
      isplitl []; · ipureintro; refine ⟨hmatch_u, hsz_u, hwt_hv, hρ_σ, hS_σ, rfl, hshr_eq, hfold_ne, ?_⟩; simp [hna, hfold_eq]
      isplitl [Htok_pool]; · iexact Htok_pool
      isplitl []; · simp [hna]; ipureintro; trivial
      iintro %ρ₂ %hρ₂_vars
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      let S' : ShrCtx := S.put ℓ (some (u_pl, hu))
      let S_sym' : SymCtx := S_sym.put σ₀ (.shared u_pl [])
      have hL'_old_id : ∀ ℓ', v_r.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
        have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id₀ v_r hget] at hc; cases hc
        dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
      have hS'_old_id : ∀ ℓ', v_r.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' := fun ℓ' hc => by
        have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id₀ v_r hget] at hc; cases hc
        exact ShrCtx.put_ne _ _ hne_ℓ
      have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
          ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
        have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
      have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc => by
        have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
        exact SymCtx.put_ne _ hne₀ _
      ihave Hbor_vf' : OwnValLoanFrac γt L' S' ρ₂.vars (FracMap.single ℓ q.half.toShrFrac) FracMap.empty
          (.borrowShr ℓ τ₀) (.borrowShr ℓ_pl) hu S_sym' $$ [Hbor_vf]
      · refine (OwnValLoanFrac.congr_symCtx (S_sym₁ := S_sym') fun _ hc => by simp [Val.containsSym] at hc).trans ?_
        exact OwnValLoanFrac.congr_env fun _ hc => by simp [Val.containsSym] at hc
      icases Hclose_vf $$ %L' %S' %ρ₂.vars %S_sym' %w_new %(.borrowShr ℓ_pl) %hu
          %(FracMap.single ℓ q.half.toShrFrac) %FracMap.empty %v_r'
          %⟨hvu, hL'_old_id, hS'_old_id, hρ_id_vars, hS_id_sym⟩ Hbor_vf' with
        ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hvf'⟩
      have hv'_eq : hv' = hv_r := (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h) hhl_l).symm.trans hh_upd')).symm
      subst hv'
      rw [LLBC.Val.update_self_of_lookup hvl_l] at hv_upd'; injection hv_upd' with hveq; subst hveq
      have hfb_id : FracMap.add (FracMap.single ℓ q.half.toShrFrac) fb_ctx = fracsEnv' id₀ := by
        have : fracsEnv id₀ = fb_ctx := by rw [hfb_e, hfb_u, FracMap.empty_add]
        simp [fracsEnv', this]
      have hfl_id : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id₀ := by rw [hfl_e, hfl_u, FracMap.empty_add]
      ihave Hvf'' : OwnValLoanFrac γt L' S' ρ₂.vars (fracsEnv' id₀) (loanFracsEnv id₀) v_r' v_llbc hv_r S_sym' $$ [Hvf']
      · rw [← hfb_id, ← hfl_id]; iexact Hvf'
      ihave Hid' : OwnIdEntry (GF := GF) γt L' S' S_sym' ρ₂.vars uMap bMap fracsEnv' loanFracsEnv id₀ v_r' $$ [Hpt Hvf'']
      · iapply (OwnIdEntry_equiv id₀ v_r').mpr
        iexists v_llbc, hv_r
        isplitl []
        · ipureintro
          refine ⟨hloc ▸ hvar, fun hn => False.elim (by
            have hnv := valHasNoBorrowMutAndLoans_of_lookup (hno_r (hloc ▸ hn)) hvl
            simp [valHasNoBorrowMutAndLoans] at hnv), fun _ => ?_⟩
          rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hρ_r (val_isBot_false_of_lookup_ne_bot' hvl rfl)]
        · isplitl [Hpt]; · rw [hloc]; iexact Hpt
          · iexact Hvf''
      ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
          OwnIdEntry (GF := GF) γt L' S' S_sym' ρ₂.vars uMap bMap fracsEnv' loanFracsEnv id' w') $$ [Hrest]
      · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
          by_cases hne_id : id' = id₀
          · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
          · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            have hg' : Ω id' = some w' := by show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
            have hfe_ne : fracsEnv id' = fracsEnv' id' := by dsimp only [fracsEnv']; rw [beq_false_of_ne hne_id]; rfl
            exact OwnIdEntry.congr_all' hfe_ne.symm
              (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                exact SymCtx.put_ne _ hne₀ _)
              (fun ℓ' hc => by
                have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
                dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl)
              (fun ℓ' hc => by
                have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
                exact ShrCtx.put_ne _ _ hne_ℓ)) $$ Hrest
      isplitl [Hid' Hrest']
      · rw [hΩ₁]; dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
        isplitl [Hid']; · iexact Hid'
        · iexact Hrest'
      · iapply (symRawShrBagOf_perm hperm_symBs.symm)
        iapply (symRawShrBagOf_append _ _).mpr
        isplitl []; · iapply (mk_sb_new u_pl); ipureintro; trivial
        · iapply (symRawShrBagOf_congr_symCtx (γt := γt) fun s hs => hS_old_erase s hs u_pl); iexact Hsb_rem
    | true =>
      obtain ⟨ℓ_shr, w₀, vh_w, hfind_w, hlk_w⟩ :=
        State.exists_findSharedLoanVal?_of_lookup hwf.wf.allUniqueAbs hwf.uniqueLoanShr hlook h_inShr
      obtain ⟨_, _, _, _, hvm⟩ := hval ℓ_shr w₀ hfind_w
      obtain ⟨_, hu, hvm_u⟩ := valMatchesLLBCShr_lookup' hlk_w hvm
      dsimp only [ValMatchesLLBCShr] at hvm_u
      rcases hvm_u with ⟨shrOrig, hρ_σ, hS_σ, hm_u, htok_u, _⟩
      cases hm_u with | @ref _ _ ℓ_pl _ _ =>
      simp only [symShrLeaves] at htok_u
      have hshr_ex : ∃ q u_pl, shrOrig = [(ℓ_pl, q, u_pl)] ∧ SymTyMatchesShr τ₀ u_pl hu ∧ u_pl.sizeof = τ₀.sizeof := by
        cases shrOrig with
        | nil => simp only [SymShrTokMatch_nil_cons] at htok_u
        | cons p rest =>
          rcases p with ⟨ℓ_p, q_p, u_p⟩
          simp only [SymShrTokMatch_cons_cons, hnoRef, Bool.false_eq_true, ↓reduceIte,
            SymShrTokMatch.nil_iff] at htok_u
          rcases htok_u with ⟨rfl, hm, hsz, rfl⟩
          exact ⟨q_p, u_p, rfl, hm, hsz⟩
      obtain ⟨q, u_pl, hshr_eq, hmatch_u, hsz_u⟩ := hshr_ex
      have hwt_hv : DataValHasTy hu (eraseTyData τ₀) := by
        obtain ⟨hv_wt, hget_wt, hty_wt⟩ := hwf.symWT σ (.ref r τ₀) hsy_τ
        have heq_hv : hv_wt = hu := by have : ρ.vars.lookup? (.sym σ) = some hv_wt := hget_wt; rw [hρ_σ] at this; cases this; rfl
        subst heq_hv; simpa [eraseTyData] using hty_wt
      ihave Hraw' : symRawShrTokBag (GF := GF) γt [(ℓ_pl, q, u_pl)] $$ [Hraw]
      · rw [hS_σ]; dsimp only [SymReal.shrOrig]; rw [hshr_eq]; iexact Hraw
      dsimp only [symRawShrTokBag, symRawShrTok]
      icases Hraw' with ⟨⟨%a_pl, Htok_s, #Haddr⟩, _⟩
      icases (shrLoanTokFrac_half (GF := GF)).mp $$ Htok_s with ⟨Htok_1, Htok_2⟩
      have hhalf : q.toShrFrac.half = q.half.toShrFrac := Subtype.ext rfl
      ihave Htok_1' : shrLoanTokFrac (GF := GF) γt ℓ_pl q.half.toShrFrac u_pl $$ [Htok_1]
      · rw [← hhalf]; iexact Htok_1
      ihave Htok_2' : shrLoanTokFrac (GF := GF) γt ℓ_pl q.half.toShrFrac u_pl $$ [Htok_2]
      · rw [← hhalf]; iexact Htok_2
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      let S' : ShrCtx := S.put ℓ (some (u_pl, hu))
      let S_sym' : SymCtx := S_sym.put σ₀ (.shared u_pl [])
      have hL'_self : L' ℓ = ℓ_pl := by simp [L']
      have hS'_self : S' ℓ = some (u_pl, hu) := ShrCtx.put_self _ _ _
      ihave Htok_pool : optShrTok (GF := GF) γt L' S' ℓ (some q.half.toShrFrac) $$ [Htok_1']
      · dsimp only [optShrTok]; iexists a_pl, u_pl, hu; rw [hL'_self]; iframe Htok_1' Haddr; ipureintro; exact hS'_self
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        have hget_m : Iris.Std.get? Ω.env id₀ = some v_r := hget
        let fracsEnv' : Ident → FracMap := fun id' =>
          if id' == id₀ then FracMap.add (FracMap.single ℓ q.half.toShrFrac) (fracsEnv id₀) else fracsEnv id'
        have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω₁.env fracsEnv' ℓ' = foldEnvFrac Ω.env fracsEnv ℓ' := fun ℓ' hne => by
          have hfe : (fun id' => if id' == id₀ then fracsEnv' id₀ else fracsEnv' id') = fracsEnv' :=
            funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
          have hsame_v : fracsEnv' id₀ ℓ' = fracsEnv id₀ ℓ' := by
            simp [fracsEnv', FracMap.add, FracMap.single, beq_false_of_ne hne, optQpAdd]
          have hother_id : ∀ id', id' ≠ id₀ → fracsEnv' id' = fracsEnv id' := fun id' hne_id => by
            funext ℓ''; dsimp only [fracsEnv']; rw [beq_false_of_ne hne_id]; rfl
          rw [hΩ₁]; dsimp only [State.set]
          have h1 := foldEnvFrac_set_of_some fracsEnv' (fracsEnv' id₀) hget (w := v_r')
          rw [hfe] at h1; rw [h1, foldEnvFrac_delete fracsEnv hget]
          dsimp only [FracMap.add]
          have hdel : foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv' ℓ' =
              foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv ℓ' :=
            congrArg (fun m => m ℓ') (foldEnvFrac_congr_env' fun id' w_del hg => by
              have hne_id : id' ≠ id₀ := fun he => by
                subst he; change Iris.Std.get? (Iris.Std.delete Ω.env id') id' = some w_del at hg
                rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg; simp at hg
              exact hother_id id' hne_id)
          change optQpAdd (fracsEnv' id₀ ℓ') (foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv' ℓ') =
            optQpAdd (fracsEnv id₀ ℓ') (foldEnvFrac (Iris.Std.delete Ω.env id₀) fracsEnv ℓ')
          rw [hsame_v, hdel]
        have hfold_eq : foldEnvFrac Ω₁.env fracsEnv' ℓ = some q.half.toShrFrac := by
          have hget₁ : Ω₁.env.get? id₀ = some v_r' := by change Ω₁.get? id₀ = some v_r'; rw [hΩ₁]; exact State.set_self ..
          have hother₁ : ∀ id' w', id' ≠ id₀ → Ω₁.env.get? id' = some w' → fracsEnv' id' ℓ = none := by
            intro id' w' hne_id hg'; change Ω₁.get? id' = some w' at hg'
            rw [hΩ₁, State.set_ne _ _ hne_id] at hg'
            simp only [fracsEnv', beq_false_of_ne hne_id, Bool.false_eq_true, ↓reduceIte]
            exact hfracEnv_none id' w' hg'
          rw [foldEnvFrac_eval_single fracsEnv' hget₁ hother₁]
          have hnone₀ := hfracEnv_none id₀ v_r hget
          simp [fracsEnv', FracMap.add, FracMap.single, hnone₀, optQpAdd]
        iexists ℓ_pl, q, u_pl, hu, (.shared (.borrowShr ℓ_pl) shrOrig), fracsEnv'
        isplitl []; · ipureintro; refine ⟨hmatch_u, hsz_u, hwt_hv, hρ_σ, hS_σ, rfl, hshr_eq, hfold_ne, ?_⟩; simp [hfold_eq]
        isplitl [Htok_pool]; · iexact Htok_pool
        isplitl []; · simp; ipureintro; trivial
        iintro %ρ₂ %hρ₂_vars
        have hvh_s : (holeToValHole h).insideSharedValue = Bool.true := by
          rw [holeToValHole_insideSharedValue]; exact h_inShr
        have hL'_old_id : ∀ ℓ', v_r.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
          have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id₀ v_r hget] at hc; cases hc
          dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
        have hS'_old_id : ∀ ℓ', v_r.containsLoanShr ℓ' = Bool.true ∨ valContainsBorrowShrRes ℓ' v_r = Bool.true →
            S' ℓ' = S ℓ' := fun ℓ' hc => by
          have hne_ℓ : ℓ' ≠ ℓ := fun he => by
            subst he; rcases hc with hc | hc
            · rw [hno_ℓ_ls_env id₀ v_r hget] at hc; cases hc
            · rw [valContainsBorrowShrRes_eq_containsBorrowShrRes, hno_ℓ_nbr_env id₀ v_r hget] at hc; cases hc
          exact ShrCtx.put_ne _ _ hne_ℓ
        have hρ_id_vars : ∀ σ', v_r.containsSym σ' = Bool.true →
            ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hc => by
          have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀]
        have hS_id_sym : ∀ σ', v_r.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' := fun σ' hc => by
          have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id₀, v_r, hget, he ▸ hc⟩)
          exact SymCtx.put_ne _ hne₀ _
        have hρ_top : v_r.isBot = Bool.false → ρ₂.vars.lookup? (identKey id₀) = ρ.vars.lookup? (identKey id₀) := fun _ => by
          rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set]
        have hid_eq : fracsEnv' id₀ = (if id₀ == id₀ then FracMap.add (FracMap.single ℓ q.half.toShrFrac) (fracsEnv id₀) else fracsEnv id₀) := by
          simp [fracsEnv']
        icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r) hget_m).mp $$ Henv with
          ⟨Hid, Hrest⟩
        ihave Hid' : OwnIdEntry (GF := GF) γt L' S' S_sym' ρ₂.vars uMap bMap fracsEnv' loanFracsEnv id₀ v_r' $$ [Hid Htok_2']
        · iapply (OwnIdEntry.congr_frac (fracs := fun id' =>
              if id' == id₀ then FracMap.add (FracMap.single ℓ q.half.toShrFrac) (fracsEnv id₀) else fracsEnv id')
            hid_eq rfl)
          iapply (OwnIdEntry.update_at_shared_hole
            (P_tok := iprop(shrLoanTokFrac γt ℓ_pl q.half.toShrFrac u_pl ∗ (ℓ_pl ↦addr a_pl)))
            (f_w := FracMap.single ℓ q.half.toShrFrac)
            (huw := fun {q_amb a f_b f_l u_llbc_p hu_p} => by
              iintro ⟨Hsh, Htok⟩
              have Hsh_rho : OwnShrPayload (GF := GF) γt L S ρ.vars q_amb a f_b f_l (.symB σ (.ref r τ₀)) u_llbc_p hu_p S_sym ⊢
                  ⌜hu_p = hu⌝ ∗ OwnShrPayload γt L S ρ.vars q_amb a f_b f_l (.symB σ (.ref r τ₀)) u_llbc_p hu S_sym := by
                dsimp only [OwnShrPayload]
                iintro ⟨%shr', ⟨%hρ_p, %hp2⟩, Hcells⟩
                have heq_p : hu_p = hu := by rw [hρ_σ] at hρ_p; cases hρ_p; rfl
                subst heq_p; isplitl []; · ipureintro; rfl
                · iexists shr'; isplitl []; · ipureintro; exact ⟨hρ_p, hp2⟩
                  · iexact Hcells
              icases Hsh_rho $$ Hsh with ⟨%heq_p, Hsh⟩; subst heq_p
              iapply (OwnShrPayload.expandSymRef (L' := L') (S' := S') (S_sym' := S_sym') (ρ' := ρ₂.vars)
                (ℓ_pl := ℓ_pl) (q_bor := q.half) (u_pl := u_pl) (a_pl := a_pl) hS_σ hL'_self hS'_self)
              iframe Hsh Htok)
            hvl hvu hvh_s ((val_isBot_false_of_update_ne_bot' hvu rfl).trans (val_isBot_false_of_lookup_ne_bot' hvl rfl).symm)
            (fun hn => False.elim (by
              have hnv := valHasNoBorrowMutAndLoans_of_lookup hn hvl
              simp [valHasNoBorrowMutAndLoans] at hnv))
            hρ_top hL'_old_id hS'_old_id hρ_id_vars hS_id_sym)
          isplitl [Hid]; · iexact Hid
          · iframe Htok_2' Haddr
        ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
            OwnIdEntry (GF := GF) γt L' S' S_sym' ρ₂.vars uMap bMap fracsEnv' loanFracsEnv id' w') $$ [Hrest]
        · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
            by_cases hne_id : id' = id₀
            · subst hne_id; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
            · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
              have hg' : Ω id' = some w' := by show Iris.Std.get? Ω.env id' = some w'; simpa [Ne.symm hne_id] using hg
              have hfe_ne : fracsEnv id' = fracsEnv' id' := by dsimp only [fracsEnv']; rw [beq_false_of_ne hne_id]; rfl
              exact OwnIdEntry.congr_all' hfe_ne.symm
                (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
                (fun σ' hc => by
                  have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                  rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀])
                (fun σ' hc => by
                  have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                  exact SymCtx.put_ne _ hne₀ _)
                (fun ℓ' hc => by
                  have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
                  dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl)
                (fun ℓ' hc => by
                  have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
                  exact ShrCtx.put_ne _ _ hne_ℓ)) $$ Hrest
        isplitl [Hid' Hrest']
        · rw [hΩ₁]; dsimp only [State.set]
          iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2
          isplitl [Hid']; · iexact Hid'
          · iexact Hrest'
        · iapply (symRawShrBagOf_perm hperm_symBs.symm)
          iapply (symRawShrBagOf_append _ _).mpr
          isplitl []; · iapply (mk_sb_new u_pl); ipureintro; trivial
          · iapply (symRawShrBagOf_congr_symCtx (γt := γt) fun s hs => hS_old_erase s hs u_pl); iexact Hsb_rem
      | true =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
        have henv_eq₁ : Ω₁.env = Ω.env := by rw [hΩ₁]; rfl
        have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω₁.env fracsEnv ℓ' = foldEnvFrac Ω.env fracsEnv ℓ' := fun _ _ => by rw [henv_eq₁]
        have hfold_none : foldEnvFrac Ω₁.env fracsEnv ℓ = none := by rw [henv_eq₁]; exact foldEnvFrac_eval_none hfracEnv_none
        ihave Htok_abs : optShrTok (GF := GF) γt L' S' ℓ (some q.half.toShrFrac) $$ [Htok_2']
        · dsimp only [optShrTok]; iexists a_pl, u_pl, hu; rw [hL'_self]; iframe Htok_2' Haddr; ipureintro; exact hS'_self
        iexists ℓ_pl, q, u_pl, hu, (.shared (.borrowShr ℓ_pl) shrOrig), fracsEnv
        isplitl []; · ipureintro; refine ⟨hmatch_u, hsz_u, hwt_hv, hρ_σ, hS_σ, rfl, hshr_eq, hfold_ne, ?_⟩; simp [hfold_none]
        isplitl [Htok_pool]; · iexact Htok_pool
        isplitl [Htok_abs]; · simp only [↓reduceIte]; iexact Htok_abs
        iintro %ρ₂ %hρ₂_vars
        isplitl [Henv]
        · rw [henv_eq₁]
          iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
            have hg' : Ω id' = some w' := hg
            exact OwnIdEntry.congr_all' rfl
              (fun _ => by rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                rw [hρ₂_vars]; simp [SemEnv.setVar, DataEnv.lookup?_set, hne₀])
              (fun σ' hc => by
                have hne₀ : σ' ≠ σ₀ := fun he => hfresh₀ (Or.inl ⟨id', w', hg', he ▸ hc⟩)
                exact SymCtx.put_ne _ hne₀ _)
              (fun ℓ' hc => by
                have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
                simp [beq_false_of_ne hne_ℓ])
              (fun ℓ' hc => by
                have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_env id' w' hg'] at hc; cases hc
                exact ShrCtx.put_ne _ _ hne_ℓ)) $$ Henv
        · iapply (symRawShrBagOf_perm hperm_symBs.symm)
          iapply (symRawShrBagOf_append _ _).mpr
          isplitl []; · iapply (mk_sb_new u_pl); ipureintro; trivial
          · iapply (symRawShrBagOf_congr_symCtx (γt := γt) fun s hs => hS_old_erase s hs u_pl); iexact Hsb_rem
  icases Hprep with ⟨%ℓ_pl, %q, %u_pl, %hv, %r_sym, %fracsEnv',
      ⟨%hmatch_u, %hsz_u, %hwt_hv, %hρ_σ, %hS_σ, %hlv_eq, %hshr_eq, %hfold_env_ne, %hfold_env_ℓ⟩,
      Htok_pool, Htok_abs, Hcont⟩
  have hrd : readHoleStateData? Ω ρ.vars h = some hv := by
    have hmap : (Ω.lookup h).map Val.stripLoans = some (.symB σ (.ref r τ₀)) := by simp [hlook, Val.stripLoans]
    simpa [readHoleStateData?, hmap] using hρ_σ
  obtain ⟨f_h, hf_h⟩ := holeToITreeState_isSome_of_readHoleStateData (E := Eff) hrd
  have hfρ := holeToITreeState_eq_ret hf_h hrd
  let ρ₁ := ρ.setVar (.sym σ₀) hv
  obtain ⟨ρ₂, hwrap⟩ := applyAbsBackWrap?_exists_of_all_backs σ
    (wrapBackExpandRef σ σ₀ r τ₀) Ω.abs ρ₁ (fun B hB => hbacks B hB)
  have hρ₂_vars : ρ₂.vars = ρ₁.vars := applyAbsBackWrap?_vars hwrap
  have hρ₂_back : ∀ B ∈ Ω.abs, ρ₂.getBack B.absId =
      if B.projs.any (fun p => p.isProjLoans && (p.symId == σ))
      then match ρ.getBack B.absId with
        | some backB => some (wrapBackExpandRef σ σ₀ r τ₀ B backB)
        | none => none
      else ρ.getBack B.absId := fun B hB => by
    by_cases hany : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
    · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B hB)
      have hbk1 : ρ₁.getBack B.absId = some backB := hbk
      simp only [hany, ↓reduceIte, hbk]
      exact getBack_applyAbsBackWrap?_of_nodup hwrap habs_nodup hB hany hbk1
    · have hany_f : B.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false := Bool.eq_false_iff.mpr hany
      simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
      exact getBack_applyAbsBackWrap?_of_no_projLoans hwrap fun A hA he => by
        have hEq := abs_eq_of_nodup_absId habs_nodup hA hB he; subst hEq; exact hany_f
  have hρ_old_sym : ∀ σ', ¬ Ω.FreshSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hnf => by
    have hne₀ : σ' ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
    change ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ')
    rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set, hne₀]
  have hρ_old_cs : ∀ σ', Ω.containsSym σ' → ρ₂.getVar (.sym σ') = ρ.getVar (.sym σ') := fun σ' hc =>
    hρ_old_sym σ' (fun hfr => hfr hc)
  have hρ₀_get : ρ₂.getVar (.sym σ₀) = some hv := by
    change ρ₂.vars.lookup? (.sym σ₀) = some hv; rw [hρ₂_vars]; simp [ρ₁, SemEnv.setVar, DataEnv.lookup?_set]
  have hρ₀_vars : ρ₂.vars.lookup? (.sym σ₀) = some hv := hρ₀_get
  have hwf' := hwf.preserves_expandSymRef hm hlook hflat hnoMut hfreshLoan hfresh₀ hupd huniq
    howner huniqOwner hhasOwn habsShr hρ_old_cs ⟨hv, hρ₀_get, hwt_hv⟩
  irevert Hwp; dsimp only [LeanDev.ITree.Iris.wpMWith]
  rw [wpWith_applyReorgExpandSymRefITree _ M Φ_panic Ω h σ σ₀ r τ₀ k ρ hf_h hfρ hwrap]
  iintro Hwp
  icases Hcont $$ %ρ₂ %hρ₂_vars with ⟨Henv', Hsb'⟩
  let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
  let S' : ShrCtx := S.put ℓ (some (u_pl, hv))
  let S_sym' : SymCtx := S_sym.put σ₀ (.shared u_pl [])
  have hL'_self : L' ℓ = ℓ_pl := by simp [L']
  have hS'_self : S' ℓ = some (u_pl, hv) := ShrCtx.put_self _ _ _
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else f_pool ℓ'
  let ls_pool' : List Loan := if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool
  have hpool_eq_no : (fun ℓ' => if ℓ' == ℓ then none else f_pool' ℓ') =
      (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ') := funext fun ℓ' => by
    by_cases he : ℓ' = ℓ
    · subst he; simp
    · dsimp only [f_pool']; rw [beq_false_of_ne he]; simp
  ihave Hpool_no : shrTokBag (GF := GF) γt L' S' (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ') ls_pool $$ [Hpool]
  · ihave Hpool_c := (shrTokBag_clear_single' (GF := GF) γt L S f_pool ls_pool ℓ hls_nodup hpool_mem) $$ Hpool
    have hpool_ne : ∀ ℓ', (if ℓ' == ℓ then none else f_pool ℓ').isSome = Bool.true → ℓ' ≠ ℓ := fun ℓ' hs he => by
      subst he; simp at hs
    iapply (shrTokBag_congr_shrCtx (L := L') (S₀ := S) (S₁ := S') fun ℓ' _ hs => (ShrCtx.put_ne _ _ (hpool_ne ℓ' hs)).symm)
    iapply (shrTokBag_congr_loanMap (S := S) (L₀ := L) (L₁ := L') fun ℓ' _ hs => by
      dsimp only [L']; rw [beq_false_of_ne (hpool_ne ℓ' hs)]; rfl)
    iexact Hpool_c
  ihave Hpool_res' : ⌜ls_pool'.Nodup ∧ ∀ ℓ', (f_pool' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool'⌝ ∗
      shrTokBag (GF := GF) γt L' S' f_pool' ls_pool' $$ [Htok_pool Hpool_no]
  · iapply (shrTokBag_deposit_opt (GF := GF) γt L' S' (f := f_pool') (ls := ls_pool) ℓ hls_nodup
      fun ℓ' hne hs => hpool_mem ℓ' (by dsimp only [f_pool'] at hs; rw [beq_false_of_ne hne] at hs; exact hs))
    rw [hpool_eq_no]
    have hfp'_self : f_pool' ℓ = some q.half.toShrFrac := by simp [f_pool']
    rw [hfp'_self]; iframe Htok_pool Hpool_no
  icases Hpool_res' with ⟨⟨%hls_nodup', %hpool_mem'⟩, Hpool'⟩
  let fracsReq' : AbsId → FracMap := fun aid =>
    if aid == ownerId then (fun ℓ' => if ℓ' == ℓ then some q.toShrFrac else fracsReq aid ℓ') else fracsReq aid
  have hS_other_abs : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym p.symId :=
    fun B hB p hp hnp _ => by
      have hne₀ : p.symId ≠ σ₀ := fun he => hfresh₀ (.inr ⟨B, hB, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨p, hp, (AbsProj.containsSym_iff_symId_of_not_pending hnp).mpr he.symm⟩⟩)
      exact SymCtx.put_ne _ hne₀ _
  have habs_nodup₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := by rw [State.abs_map_absId_update hupd]; exact habs_nodup
  have hprojs₁ : Ω₁.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := State.abs_map_projs_update' hupd
  have hrefs₁ : ∀ B ∈ Ω₁.abs, ∀ τ' R_p, AbsProj.projLoans σ τ' R_p ∈ B.projs →
      EqUpToRegions τ' (.ref r τ₀) := fun B hB τ' R_p hp => by
    obtain ⟨B₀, hB₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hB)
    exact hwf.projWF.projLoansEqUpToRegions B₀ hB₀ σ (.ref r τ₀) hsymB_τ τ' R_p (hpeq ▸ hp)
  have hnd_pl₁ : (Ω₁.abs.flatMap fun A =>
      (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Nodup := by
    have hmap_f : (Ω₁.abs.map fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
        (Ω.abs.map fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
      clear howner hA_own_mem₁ hAid
      have hcongr : ∀ {xs ys : List RegionAbs}, xs.map RegionAbs.projs = ys.map RegionAbs.projs →
          (xs.map fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
          (ys.map fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
        intro xs ys heq; induction xs generalizing ys with
        | nil => cases ys with | nil => rfl | cons _ _ => simp at heq
        | cons x xs ih => cases ys with | nil => simp at heq | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at heq; simp only [List.map_cons, heq.1, ih heq.2]
      exact hcongr hprojs₁
    rw [List.flatMap_def]; rw [hmap_f, ← List.flatMap_def]; exact hwf.projWF.projLoanRegionsNodup σ
  have howner_projs_decom : ∃ pre suf ρ_p τ₀' R_own,
      A_owner.projs = pre ++ [.projLoans σ (.ref ρ_p τ₀') R_own] ++ suf ∧
      R_own.contains ρ_p = Bool.true ∧ EqUpToRegions τ₀' τ₀ ∧
      ∀ p ∈ pre ++ suf, p.isProjLoans = Bool.true → p.symId = σ →
        ∃ ρ₁ τ₁ R₁, p = .projLoans σ (.ref ρ₁ τ₁) R₁ ∧ R₁.contains ρ₁ = Bool.false ∧ EqUpToRegions τ₁ τ₀ := by
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhasOwn
    obtain ⟨p_own, hp_own, ⟨hpl_own, hsym_own⟩, hr_own⟩ := hhasOwn
    have hsplit : ∀ {α : Type} {x : α} {xs : List α}, x ∈ xs → ∃ pre suf, xs = pre ++ x :: suf := by
      intro α x xs hx; induction xs with
      | nil => cases hx
      | cons y ys ih =>
        rcases List.mem_cons.mp hx with rfl | hys
        · exact ⟨[], ys, rfl⟩
        · obtain ⟨pre, suf, rfl⟩ := ih hys; exact ⟨y :: pre, suf, rfl⟩
    obtain ⟨pre, suf, hprojs⟩ := hsplit hp_own
    have hprojs' : A_owner.projs = pre ++ [p_own] ++ suf := by simpa [List.append_assoc] using hprojs
    cases p_own with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpl_own
    | projLoans σ' τ' R_own =>
      dsimp only [AbsProj.symId] at hsym_own; subst σ'
      dsimp only [AbsProj.regions] at hr_own
      have heq_own := hrefs₁ A_owner hA_own_mem₁ τ' R_own hp_own
      cases τ' with
      | ref ρ_p τ₀' =>
        cases heq_own with | ref _ _ heq_τ₀' =>
        obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA_own_mem₁)
        have hrm := hwf.projWF.projLoansRefRegionMatch A₀ hA₀ σ (.ref r τ₀) hsymB_τ (.ref ρ_p τ₀') R_own (hpeq ▸ hp_own)
        dsimp only [tyRefRegionsMatch] at hrm
        have hmem_ρp : R_own.contains ρ_p = Bool.true := List.contains_iff_mem.mpr (hrm.1.mp hr_own)
        refine ⟨pre, suf, ρ_p, τ₀', R_own, hprojs', hmem_ρp, heq_τ₀', fun p hp hpl hsym => ?_⟩
        have hp_mem : p ∈ A_owner.projs := by
          rw [hprojs']; exact List.mem_append.mpr (by
            rcases List.mem_append.mp hp with hp' | hp'
            · exact .inl (List.mem_append_left _ hp')
            · exact .inr hp')
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpl
        | projLoans σ₁' τ₁' R₁ =>
          dsimp only [AbsProj.symId] at hsym; subst σ₁'
          have heq_p := hrefs₁ A_owner hA_own_mem₁ τ₁' R₁ hp_mem
          cases τ₁' with
          | ref ρ₁ τ₁ =>
            cases heq_p with | ref _ _ heq_τ₁ =>
            have hnr : r ∉ R₁ := projLoans_mem_regions_false_of_other_elem hnd_pl₁ hA_own_mem₁ hprojs'
              rfl rfl hr_own hp hpl rfl
            have hrm₁ := hwf.projWF.projLoansRefRegionMatch A₀ hA₀ σ (.ref r τ₀) hsymB_τ (.ref ρ₁ τ₁) R₁ (hpeq ▸ hp_mem)
            dsimp only [tyRefRegionsMatch] at hrm₁
            have hnc : R₁.contains ρ₁ = Bool.false :=
              Bool.eq_false_iff.mpr fun hc => hnr (hrm₁.1.mpr (List.contains_iff_mem.mp hc))
            exact ⟨ρ₁, τ₁, R₁, rfl, hnc, heq_τ₁⟩
          | _ => cases heq_p
      | _ => cases heq_own
  obtain ⟨pre, suf, ρ_p, τ₀', R_own, hprojs_own, hmem_ρp, heq_τ₀', hno_other_own⟩ := howner_projs_decom
  have hmap_ids : Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
    dsimp only [Ω', State.expandSymRefProjs]; rw [List.map_map]
    have hcongr : (Ω₁.abs.map (RegionAbs.absId ∘ fun A =>
        let A' := A.expandSymRef σ σ₀ r τ₀
        if A.absId == ownerId then { A' with vals := A'.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else A')) =
        Ω₁.abs.map RegionAbs.absId :=
      List.map_congr_left fun B _ => by dsimp only [Function.comp_def, RegionAbs.expandSymRef]; split <;> rfl
    rw [hcongr, State.abs_map_absId_update hupd]
  have hpsi_rel_nonOwner : ∀ {B : RegionAbs}, B ∈ Ω₁.abs → B.absId ≠ ownerId →
      (∀ p ∈ B.projs, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym p.symId) →
      ∀ projShrHeld : IProp GF,
        absProjShrInputs (GF := GF) γt S_sym' (B.expandSymRef σ σ₀ r τ₀).projs ∗ projShrHeld ⊢
          absProjShrInputs γt S_sym B.projs ∗ projShrHeld := by
    intro B hB₁ hoid hS_other projShrHeld
    have hp_own_mem : AbsProj.projLoans σ (.ref ρ_p τ₀') R_own ∈ A_owner.projs := by rw [hprojs_own]; simp
    obtain ⟨A₀, hA₀, hApeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA_own_mem₁)
    have hrm_own := hwf.projWF.projLoansRefRegionMatch A₀ hA₀ σ (.ref r τ₀) hsymB_τ (.ref ρ_p τ₀') R_own (hApeq ▸ hp_own_mem)
    dsimp only [tyRefRegionsMatch] at hrm_own
    have hr_own_mem : r ∈ (AbsProj.projLoans σ (.ref ρ_p τ₀') R_own).regions :=
      hrm_own.1.mpr (List.contains_iff_mem.mp hmem_ρp)
    have hno_own : ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId = σ →
        ∃ ρ₁ τ₁ R₁, p = .projLoans σ (.ref ρ₁ τ₁) R₁ ∧ R₁.contains ρ₁ = Bool.false ∧
          τ₁.hasRef = Bool.false := by
      intro p hp hpl hsym
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpl
      | projLoans σ₁' τ₁' R₁ =>
        dsimp only [AbsProj.symId] at hsym; subst σ₁'
        have heq_p := hrefs₁ B hB₁ τ₁' R₁ hp
        cases heq_p with
        | ref ρ₁ _ heq₁ =>
          rename_i τ₁
          have hnr : r ∉ R₁ := projLoans_mem_regions_false_of_other_abs hnd_pl₁ habs_nodup₁
            hA_own_mem₁ hB₁ (by rw [hAid]; exact hoid) hp_own_mem rfl rfl hr_own_mem hp hpl rfl
          obtain ⟨B₀, hB₀, hBpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hB₁)
          have hrm_B := hwf.projWF.projLoansRefRegionMatch B₀ hB₀ σ (.ref r τ₀) hsymB_τ (.ref ρ₁ τ₁) R₁ (hBpeq ▸ hp)
          dsimp only [tyRefRegionsMatch] at hrm_B
          have hnc : R₁.contains ρ₁ = Bool.false := Bool.eq_false_iff.mpr fun hc => hnr (hrm_B.1.mpr (List.contains_iff_mem.mp hc))
          exact ⟨ρ₁, τ₁, R₁, rfl, hnc, (Ty.hasRef_eq_of_eqUpToRegions heq₁).trans hnoRef⟩
    dsimp only [RegionAbs.expandSymRef]
    exact BI.sep_mono (absProjShrInputs_expandSymRef_nonOwner' (by simp [hS_σ]) hno_own hS_other) .rfl
  have habs_expand_step : ∀ {B₀ B_mid : RegionAbs} {f_outB : FracMap} {L_in : Loan → LLBC.Loan} {S_in : ShrCtx},
      B₀ ∈ Ω.abs → B_mid ∈ Ω₁.abs →
      B_mid.absId = B₀.absId → B_mid.projs = B₀.projs →
      B_mid.waitsOn = B₀.waitsOn → B_mid.loansMutData = B₀.loansMutData →
      (∀ ℓ', B_mid.containsLoan ℓ' = Bool.true → L' ℓ' = L_in ℓ' ∧ S' ℓ' = S_in ℓ') →
      let f_absB :=
        let B' := B_mid.expandSymRef σ σ₀ r τ₀
        if B_mid.absId == ownerId then { B' with vals := B'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else B'
      OwnAbsEntryNested (GF := GF) γt M L_in S_in S_sym ρ ctx (fracsReq B₀.absId) f_outB B_mid
          (edgesExtraOuts edges B₀.absId) (edgesExtraIns edges B₀.absId) ⊢
        OwnAbsEntryNested γt M L' S' S_sym' ρ₂ ctx (fracsReq' B₀.absId) f_outB f_absB
          (edgesExtraOuts edges B₀.absId) (edgesExtraIns edges B₀.absId) := by
    intro B₀ B_mid f_outB L_in S_in hB₀ hB₁ hid_eq hpr_eq hwaits_eq hlmd_eq hLS_old f_absB
    have hno_pb : ∀ τ' R_p, AbsProj.projBorrows σ τ' R_p ∈ B_mid.projs → False := fun τ' R_p hp =>
      hwf.projWF.noProjBorrowsInValSymBs B₀ hB₀ σ τ' R_p (hpr_eq ▸ hp) hσ_mem
    have hS_other : ∀ p ∈ B_mid.projs, p.isPending = Bool.false → p.symId ≠ σ → S_sym' p.symId = S_sym p.symId :=
      fun p hp hnp hne => hS_other_abs B₀ hB₀ p (hpr_eq ▸ hp) hnp hne
    have hcongr_in : OwnAbsEntryNested (GF := GF) γt M L_in S_in S_sym ρ ctx (fracsReq B₀.absId) f_outB B_mid
          (edgesExtraOuts edges B₀.absId) (edgesExtraIns edges B₀.absId) ⊢
        OwnAbsEntryNested γt M L' S' S_sym ρ ctx (fracsReq B_mid.absId) f_outB B_mid
          (edgesExtraOuts edges B_mid.absId) (edgesExtraIns edges B_mid.absId) := by
      rw [hid_eq]
      exact (OwnAbsEntryNested.congr_loanMap fun ℓ' hc => (hLS_old ℓ' hc).1).trans
        (OwnAbsEntryNested.congr_shrCtx fun ℓ' hc => (hLS_old ℓ' hc).2)
    iintro HB
    ihave Hmid := hcongr_in $$ HB
    by_cases hoid : B₀.absId = ownerId
    · have hBA : B_mid = A_owner := abs_eq_of_nodup_absId habs_nodup₁ hB₁ hA_own_mem₁ (hid_eq.trans hoid |>.trans hAid.symm)
      have hfeq : f_absB = { B_mid.expandSymRef σ σ₀ r τ₀ with vals := B_mid.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } := by
        dsimp only [f_absB, RegionAbs.expandSymRef]
        simp only [hid_eq, hoid, beq_self_eq_true, ↓reduceIte]
      have hreq_eq : fracsReq' B₀.absId = fun ℓ' => if ℓ' == ℓ then some q.toShrFrac else fracsReq B_mid.absId ℓ' := by
        funext ℓ'; simp [fracsReq', hoid, hid_eq]
      have hA' : f_absB ∈ Ω'.abs := by
        dsimp only [Ω', State.expandSymRefProjs, f_absB]; exact List.mem_map.mpr ⟨B_mid, hB₁, rfl⟩
      obtain ⟨backA, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B₀ hB₀)
      have hany : B₀.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true := by
        have hp_eq : B₀.projs = A_owner.projs := by rw [← hpr_eq, hBA]
        rw [hp_eq]
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hhasOwn ⊢
        obtain ⟨p, hp, h1, _⟩ := hhasOwn; exact ⟨p, hp, h1⟩
      have hbk' : ρ₂.getBack B_mid.absId = some (wrapBackExpandRef σ σ₀ r τ₀ B_mid backA) := by
        have hb2 := hρ₂_back B₀ hB₀; simp only [hany, ↓reduceIte, hbk] at hb2
        rw [hid_eq]; rw [wrapBackExpandRef_congr_vals' hlmd_eq hpr_eq backA]; exact hb2
      rw [hfeq, hreq_eq, ← hid_eq]
      iapply (OwnAbsEntryNested.expandSymRef_owner_any (GF := GF) (L' := L') (S' := S')
        (S_sym := S_sym) (S_sym' := S_sym') (ρ := ρ) (ρ' := ρ₂) (ctx := ctx)
        (q_req := fracsReq B_mid.absId) (f_out := f_outB) (A := B_mid)
        (extraOuts := edgesExtraOuts edges B_mid.absId) (extraIn := edgesExtraIns edges B_mid.absId)
        hL'_self hS'_self (fun _ _ => rfl) (fun _ _ => rfl) hS_σ hlv_eq hshr_eq
        (hBA.symm ▸ hprojs_own) hmem_ρp hno_other_own heq_τ₀' hnoRef hno_pb hS_other hgb_τ₀
        (by simpa [hfeq, RegionAbs.expandSymRef] using hwf'.projWF.inSlotNodup _ hA')
        (by rw [hid_eq]; exact hq_req_none B₀ hB₀) (hid_eq ▸ hbk) hbk') $$ Hmid
    · have hfeq : f_absB = B_mid.expandSymRef σ σ₀ r τ₀ := by
        dsimp only [f_absB]; simp [hid_eq, beq_false_of_ne hoid]
      have hreq_eq : fracsReq' B₀.absId = fracsReq B_mid.absId := by
        simp only [fracsReq', beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte, hid_eq]
      rw [hfeq, hreq_eq, ← hid_eq]
      by_cases hany : B_mid.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true
      · obtain ⟨backB, hbk⟩ := Option.isSome_iff_exists.mp (hbacks B₀ hB₀)
        have hany₀ : B₀.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.true := hpr_eq ▸ hany
        have hbk' : ρ₂.getBack B_mid.absId = some (wrapBackExpandRef σ σ₀ r τ₀ B_mid backB) := by
          have hb2 := hρ₂_back B₀ hB₀; simp only [hany₀, ↓reduceIte, hbk] at hb2
          rw [hid_eq]; rw [wrapBackExpandRef_congr_vals' hlmd_eq hpr_eq backB]; exact hb2
        have hB' : B_mid.expandSymRef σ σ₀ r τ₀ ∈ Ω'.abs := by
          dsimp only [Ω', State.expandSymRefProjs]
          exact List.mem_map.mpr ⟨B_mid, hB₁, by simp [hid_eq, beq_false_of_ne hoid]⟩
        iapply (OwnAbsEntryNested.expandSymRef hno_pb hS_other
          (fun τ' R_p hp => hrefs₁ B_mid hB₁ τ' R_p hp)
          (hwf'.projWF.inSlotNodup _ hB') hgb_τ₀ (hpsi_rel_nonOwner hB₁ (hid_eq ▸ hoid) hS_other)
          (hid_eq ▸ hbk) hbk') $$ Hmid
      · have hany_f : B_mid.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false :=
          Bool.eq_false_iff.mpr hany
        rw [RegionAbs.expandSymRef_eq_self_of_no_projLoans B_mid σ σ₀ r τ₀ hany_f]
        have hbk_eq : ρ₂.getBack B_mid.absId = ρ.getBack B_mid.absId := by
          have hb2 := hρ₂_back B₀ hB₀
          have hany₀ : B₀.projs.any (fun p => p.isProjLoans && (p.symId == σ)) = Bool.false := hpr_eq ▸ hany_f
          simp only [hany₀, Bool.false_eq_true, ↓reduceIte] at hb2; rw [hid_eq]; exact hb2
        iapply ((OwnAbsEntryNested.congr_env hbk_eq).trans (OwnAbsEntryNested.congr_symCtx fun σ' hc => by
          simp only [RegionAbs.containsProjsSym, List.any_eq_true] at hc
          obtain ⟨p, hp, hps⟩ := hc
          have hnp : p.isPending = Bool.false := by
            cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans,
              AbsProj.isPendingProjBorrows, AbsProj.containsSym]
          have hps_id : p.symId = σ' := ((AbsProj.containsSym_iff_symId_of_not_pending hnp).mp hps).symm
          subst hps_id
          have hne_σ : p.symId ≠ σ := fun he => by
            cases p with
            | projLoans s t r' =>
              simp only [AbsProj.symId] at he
              have hfl := List.any_eq_false.mp hany_f (.projLoans s t r') hp
              simp [AbsProj.isProjLoans, AbsProj.symId, he] at hfl
            | projBorrows s t r' => exact hno_pb t r' (he ▸ hp)
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hnp
          exact hS_other p hp hnp hne_σ)) $$ Hmid
  ihave Habs_res : iprop(∃ (fracsOut' : AbsId → FracMap),
      ⌜(∀ ℓ', ℓ' ≠ ℓ → foldAbsFrac Ω'.abs fracsOut' ℓ' = foldAbsFrac Ω.abs fracsOut ℓ') ∧
       (if h.insideAbs then foldAbsFrac Ω'.abs fracsOut' ℓ = some q.half.toShrFrac
        else foldAbsFrac Ω'.abs fracsOut' ℓ = none)⌝ ∗
      OwnAbsListNested (GF := GF) γt M L' S' S_sym' ρ₂ ctx fracsReq' fracsOut' Ω'.abs
        (edgesExtraOuts edges) (edgesExtraIns edges)) $$ [Habs Htok_abs]
  · cases hia : h.insideAbs with
    | false =>
      have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ → foldAbsFrac Ω'.abs fracsOut ℓ' = foldAbsFrac Ω.abs fracsOut ℓ' := fun ℓ' _ =>
        congrArg (fun m => m ℓ') (foldAbsFrac_congr_absId hmap_ids fun _ _ => rfl)
      have hfold_none : foldAbsFrac Ω'.abs fracsOut ℓ = none := by
        rw [congrArg (fun m => m ℓ) (foldAbsFrac_congr_absId hmap_ids fun _ _ => rfl)]
        exact foldAbsFrac_eval_none hfracOut_none
      obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      iexists fracsOut
      isplitl []; · ipureintro; refine ⟨hfold_ne, ?_⟩; simp only [Bool.false_eq_true, ↓reduceIte, hfold_none]
      · dsimp only [Ω', State.expandSymRefProjs]; rw [hΩ₁]; dsimp only [State.set, OwnAbsListNested]
        let f_abs : RegionAbs → RegionAbs := fun B =>
          let B' := B.expandSymRef σ σ₀ r τ₀
          if B.absId == ownerId then { B' with vals := B'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else B'
        have h_map_eq : (Ω.abs.map fun A =>
            let A' := A.expandSymRef σ σ₀ r τ₀
            if A.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A') =
            Ω.abs.map f_abs := rfl
        rw [h_map_eq, BI.BigSepL.bigSepL_map]
        have hmono := BI.BigSepL.bigSepL_mono
          (l := Ω.abs)
          (Φ := fun _ B => OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq B.absId) (fracsOut B.absId)
            B (edgesExtraOuts edges B.absId) (edgesExtraIns edges B.absId))
          (Ψ := fun _ B => OwnAbsEntryNested (GF := GF) γt M L' S' S_sym' ρ₂ ctx
            (fracsReq' (f_abs B).absId) (fracsOut (f_abs B).absId) (f_abs B)
            (edgesExtraOuts edges (f_abs B).absId) (edgesExtraIns edges (f_abs B).absId))
          (fun {idx B} hgetB => by
            have hB := List.mem_of_getElem? hgetB
            have hB₁ : B ∈ Ω₁.abs := by rw [hΩ₁]; exact hB
            have hf_id_B : (f_abs B).absId = B.absId := by
              dsimp only [f_abs, RegionAbs.expandSymRef]; split <;> rfl
            rw [hf_id_B]
            exact habs_expand_step (f_outB := fracsOut B.absId) (L_in := L) (S_in := S)
              hB hB₁ rfl rfl rfl rfl (fun ℓ' hc => by
                have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_abs B hB] at hc; cases hc
                exact ⟨by dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl, ShrCtx.put_ne _ _ hne_ℓ⟩))
        iapply hmono $$ Habs
    | true =>
      obtain ⟨absId, idx, A_h, v_r, v_r', _, hfA, hidx, _, hvl, hvu, hΩ₁⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      have hA_h : A_h ∈ Ω.abs := List.mem_of_find?_eq_some hfA
      have hAid_h : A_h.absId = absId := by simpa [State.findAbs?] using List.find?_some hfA
      obtain ⟨hlm_v, hbm_v, hlmd_v, hbmd_v⟩ :=
        val_mutLists_update_refRegionEquiv (u := .symB σ (.ref r τ₀)) (w := .borrowShr ℓ τ₀)
          (.ref 0 r τ₀) rfl rfl rfl rfl rfl rfl rfl rfl hvl hvu
      obtain ⟨hbr_v, hls_v, _, _⟩ := val_contains_or_of_lookup_update hvl hvu
      have htr_v := val_update_noLoanShr_triples (fun _ => rfl) hvl hvu
      have hset_any_eq : ∀ (P : Val → Bool), (∀ _ : Unit, P v_r' = P v_r) →
          (A_h.vals.set idx v_r').any P = A_h.vals.any P := fun P hP => by
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]; constructor
        · rintro ⟨z, hz, hpz⟩; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          by_cases hj : j = idx
          · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq; exact ⟨v_r, List.mem_of_getElem? hidx, by simpa [hP ()] using hpz⟩
          · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq; exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hpz⟩
        · rintro ⟨z, hz, hpz⟩; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
          by_cases hj : j = idx
          · subst hj; have : z = v_r := by have hg := List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩; rw [hidx] at hg; cases hg; rfl
            subst this; exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, List.getElem_set_self ..⟩, by simpa [hP ()] using hpz⟩
          · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by rw [List.getElem_set_ne (Ne.symm hj)]; exact hj_eq⟩, hpz⟩
      have hbr_A_ne : ∀ ℓ', ℓ' ≠ ℓ →
          ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsBorrowShrRes ℓ' = A_h.containsBorrowShrRes ℓ' := fun ℓ' hne =>
        hset_any_eq (·.containsBorrowShrRes ℓ') fun _ => by
          have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
          rw [hbr_v ℓ' rfl]; simp [Val.containsBorrowShrRes, hbeq]
      have hbr_A_true : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsBorrowShrRes ℓ = Bool.true := by
        simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
        refine ⟨v_r', List.mem_iff_getElem.mpr ⟨idx, by have := List.getElem?_eq_some_iff.mp hidx; rw [List.length_set]; omega, List.getElem_set_self ..⟩, ?_⟩
        rw [hbr_v ℓ rfl]; simp [Val.containsBorrowShrRes]
      have hls_A : ∀ ℓ', ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).containsLoanShr ℓ' = A_h.containsLoanShr ℓ' := fun ℓ' =>
        hset_any_eq (·.containsLoanShr ℓ') (fun _ => by simpa [Val.containsLoanShr] using hls_v ℓ' rfl)
      have hmut_A : ({ A_h with vals := A_h.vals.set idx v_r' } : RegionAbs).loansMutData = A_h.loansMutData ∧
          regionAbsLoanMutTys { A_h with vals := A_h.vals.set idx v_r' } = regionAbsLoanMutTys A_h :=
        ⟨flatMap_list_set_eq' hidx hlmd_v, flatMap_list_set_eq' hidx hlm_v⟩
      have hbor_A : List.Forall₂ (fun p q => p.1 = q.1 ∧ RefRegionEquiv p.2 q.2)
          (regionAbsBorrowMutTys { A_h with vals := A_h.vals.set idx v_r' }) (regionAbsBorrowMutTys A_h) :=
        flatMap_list_set_forall₂ (fun _ => ⟨rfl, .self _⟩) hidx hbm_v
      have htrip_A : ∀ ℓ_s p ℓ', NestedShrTriple (A_h.vals.set idx v_r') ℓ_s p ℓ' → NestedShrTriple A_h.vals ℓ_s p ℓ' := by
        intro ℓ_s p ℓ' ⟨z, hz, hzt⟩; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
        by_cases hj : j = idx
        · subst hj; simp only [List.getElem_set_self] at hj_eq; subst hj_eq
          exact ⟨v_r, List.mem_of_getElem? hidx, htr_v ℓ_s p ℓ' hzt⟩
        · rw [List.getElem_set_ne (Ne.symm hj)] at hj_eq
          exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, hj_eq⟩, hzt⟩
      let fracsOut' : AbsId → FracMap := fun aid =>
        if aid == absId then (fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else fracsOut absId ℓ') else fracsOut aid
      have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ → foldAbsFrac Ω'.abs fracsOut' ℓ' = foldAbsFrac Ω.abs fracsOut ℓ' := fun ℓ' hne =>
        foldAbsFrac_congr_absId_at' hmap_ids fun B _ => by
          by_cases he : B.absId = absId
          · subst he; simp only [fracsOut', beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
          · simp only [fracsOut', beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
      have hfold_eq : foldAbsFrac Ω'.abs fracsOut' ℓ = some q.half.toShrFrac := by
        have hmem_exp : (let A_mid := { A_h with vals := A_h.vals.set idx v_r' }
            let A' := A_mid.expandSymRef σ σ₀ r τ₀
            if A_mid.absId == ownerId then { A' with vals := A'.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else A') ∈ Ω'.abs := by
          dsimp only [Ω', State.expandSymRefProjs]; rw [List.mem_map]; refine ⟨{ A_h with vals := A_h.vals.set idx v_r' }, ?_, rfl⟩
          rw [hΩ₁]; dsimp only [State.updateAbsVals]; exact List.mem_map.mpr ⟨A_h, hA_h, by simp [hAid_h]⟩
        have hnd_exp : (Ω'.abs.map RegionAbs.absId).Nodup := by rw [hmap_ids]; exact habs_nodup
        have hid_exp : (let A_mid := { A_h with vals := A_h.vals.set idx v_r' }
            let A' := A_mid.expandSymRef σ σ₀ r τ₀
            if A_mid.absId == ownerId then { A' with vals := A'.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else A').absId = absId := by
          dsimp only [RegionAbs.expandSymRef]; split <;> exact hAid_h
        have hother_exp : ∀ B ∈ Ω'.abs, B.absId ≠ absId → fracsOut' B.absId ℓ = none := by
          intro B hB hne_a; simp only [fracsOut', beq_false_of_ne hne_a, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨C, hC, hCe⟩ := List.mem_map.mp (hmap_ids ▸ List.mem_map_of_mem (f := RegionAbs.absId) hB)
          rw [← hCe]; exact hfracOut_none C hC
        rw [foldAbsFrac_eval_single' fracsOut' hmem_exp hnd_exp (fun B hB hne => hother_exp B hB (by rwa [hid_exp] at hne))]
        rw [hid_exp]; simp [fracsOut']
      iexists fracsOut'
      isplitl []; · ipureintro; refine ⟨hfold_ne, ?_⟩; simp only [↓reduceIte, hfold_eq]
      · dsimp only [Ω', State.expandSymRefProjs]; rw [hΩ₁]; dsimp only [State.updateAbsVals]
        let f_abs : RegionAbs → RegionAbs := fun B =>
          let B_mid := if B.absId == absId then { B with vals := A_h.vals.set idx v_r' } else B
          let B' := B_mid.expandSymRef σ σ₀ r τ₀
          if B_mid.absId == ownerId then { B' with vals := B'.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else B'
        have h_map_eq : ((Ω.abs.map fun A => if A.absId == absId then { A with vals := A_h.vals.set idx v_r' } else A).map
            fun A => let A' := A.expandSymRef σ σ₀ r τ₀
              if A.absId == ownerId then { A' with vals := A'.vals ++ [Val.loanShr ℓ (Val.mkSym σ₀ τ₀)] } else A') =
            Ω.abs.map f_abs := by rw [List.map_map]; rfl
        rw [h_map_eq]; dsimp only [OwnAbsListNested]; rw [BI.BigSepL.bigSepL_map]
        have hsplit_abs : ∃ pre_a suf_a : List RegionAbs, Ω.abs = pre_a ++ A_h :: suf_a := by
          suffices hgen : ∀ (xs : List RegionAbs), A_h ∈ xs → ∃ pre_a suf_a : List RegionAbs, xs = pre_a ++ A_h :: suf_a from hgen Ω.abs hA_h
          intro xs hxs; induction xs with
          | nil => cases hxs
          | cons x xs ih =>
            rcases List.mem_cons.mp hxs with rfl | hxs'
            · exact ⟨[], xs, rfl⟩
            · obtain ⟨pre_a, suf_a, heq⟩ := ih hxs'; exact ⟨x :: pre_a, suf_a, by rw [heq]; rfl⟩
        obtain ⟨pre_a, suf_a, hΩ_split⟩ := hsplit_abs
        have hnd_sp := habs_nodup
        rw [hΩ_split, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd_sp
        have hpre_ne : ∀ B ∈ pre_a, B.absId ≠ absId := fun B hB he =>
          hnd_sp.2.2 B.absId (List.mem_map_of_mem hB) A_h.absId (by simp) (he.trans hAid_h.symm)
        have hsuf_ne : ∀ B ∈ suf_a, B.absId ≠ absId := fun B hB he =>
          hnd_sp.2.1.1 (by rw [hAid_h, ← he]; exact List.mem_map_of_mem hB)
        have hB_mono_step : ∀ {B : RegionAbs}, B ∈ Ω.abs → B.absId ≠ absId →
            OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq B.absId) (fracsOut B.absId) B
                (edgesExtraOuts edges B.absId) (edgesExtraIns edges B.absId) ⊢
              OwnAbsEntryNested γt M L' S' S_sym' ρ₂ ctx (fracsReq' B.absId) (fracsOut B.absId)
                (let B' := B.expandSymRef σ σ₀ r τ₀
                 if B.absId == ownerId then { B' with vals := B'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else B')
                (edgesExtraOuts edges B.absId) (edgesExtraIns edges B.absId) := by
          intro B hB hne_id
          have hB₁ : B ∈ Ω₁.abs := by
            rw [hΩ₁]; dsimp only [State.updateAbsVals]; exact List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hne_id]⟩
          exact habs_expand_step (f_outB := fracsOut B.absId) (L_in := L) (S_in := S)
            hB hB₁ rfl rfl rfl rfl (fun ℓ' hc => by
              have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_abs B hB] at hc; cases hc
              exact ⟨by dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl, ShrCtx.put_ne _ _ hne_ℓ⟩)
        have hA_h_one : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq A_h.absId) (fracsOut A_h.absId) A_h
              (edgesExtraOuts edges A_h.absId) (edgesExtraIns edges A_h.absId) ∗
            optShrTok γt L' S' ℓ (some q.half.toShrFrac) ⊢
            OwnAbsEntryNested γt M L' S' S_sym' ρ₂ ctx (fracsReq' (f_abs A_h).absId) (fracsOut' (f_abs A_h).absId) (f_abs A_h)
              (edgesExtraOuts edges (f_abs A_h).absId) (edgesExtraIns edges (f_abs A_h).absId) := by
          let A_mid : RegionAbs := { A_h with vals := A_h.vals.set idx v_r' }
          have hA_mid_mem₁ : A_mid ∈ Ω₁.abs := by
            rw [hΩ₁]; dsimp only [State.updateAbsVals]; exact List.mem_map.mpr ⟨A_h, hA_h, by simp [hAid_h, A_mid]⟩
          have hf_eq : f_abs A_h = (let B' := A_mid.expandSymRef σ σ₀ r τ₀
              if A_mid.absId == ownerId then { B' with vals := B'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else B') := by
            dsimp only [f_abs, A_mid]; simp [hAid_h]
          have hL_old_h : ∀ ℓ', A_h.containsLoan ℓ' = Bool.true → L' ℓ' = L ℓ' := fun ℓ' hc => by
            have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_abs A_h hA_h] at hc; cases hc
            dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; rfl
          have hS_old_h : ∀ ℓ', A_h.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' := fun ℓ' hc => by
            have hne_ℓ : ℓ' ≠ ℓ := fun he => by rw [he, hno_ℓ_abs A_h hA_h] at hc; cases hc
            exact ShrCtx.put_ne _ _ hne_ℓ
          have hfout_eq : fracsOut' A_mid.absId = fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else fracsOut A_h.absId ℓ' := by
            funext ℓ'; simp [fracsOut', A_mid, hAid_h]
          iintro ⟨HA, Htk⟩
          ihave Hmid : OwnAbsEntryNested (GF := GF) γt M L' S' S_sym ρ ctx (fracsReq A_h.absId) (fracsOut' A_mid.absId) A_mid
              (edgesExtraOuts edges A_h.absId) (edgesExtraIns edges A_h.absId) $$ [HA Htk]
          · rw [hfout_eq]
            iapply (OwnAbsEntryNested.update_insideSharedValue_addBorShr_refChange hL_old_h hS_old_h
              (fun _ _ _ => rfl) rfl hmut_A.2 hbor_A (hno_ℓ_nbr_abs A_h hA_h) hbr_A_true hbr_A_ne hls_A htrip_A)
            iframe HA Htk
          have hf_id_A : (f_abs A_h).absId = A_mid.absId := by
            dsimp only [f_abs, A_mid, RegionAbs.expandSymRef]; simp only [hAid_h, beq_self_eq_true, ↓reduceIte]; split <;> rfl
          rw [hf_id_A, hf_eq]
          iapply (habs_expand_step (f_outB := fracsOut' A_mid.absId) (L_in := L') (S_in := S')
            hA_h hA_mid_mem₁ rfl rfl rfl hmut_A.1 (fun _ _ => ⟨rfl, rfl⟩))
          iexact Hmid
        irevert Habs Htok_abs; rw [hΩ_split]; simp only [↓reduceIte]; iintro Habs Htok
        icases BI.BigSepL.bigSepL_append.mp $$ Habs with ⟨Hpre, Htail⟩
        icases BI.BigSepL.bigSepL_cons.mp $$ Htail with ⟨HA_h, Hsuf⟩
        ihave HA_h' := hA_h_one $$ [HA_h Htok]
        · iframe HA_h Htok
        ihave Hpre' : ([∗list] x ∈ pre_a, OwnAbsEntryNested (GF := GF) γt M L' S' S_sym' ρ₂ ctx
            (fracsReq' (f_abs x).absId) (fracsOut' (f_abs x).absId) (f_abs x)
            (edgesExtraOuts edges (f_abs x).absId) (edgesExtraIns edges (f_abs x).absId)) $$ [Hpre]
        · iapply (BI.BigSepL.bigSepL_mono
            (Φ := fun _ B => OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq B.absId) (fracsOut B.absId)
              B (edgesExtraOuts edges B.absId) (edgesExtraIns edges B.absId))
            fun {k B} hgetB => by
              have hB := List.mem_of_getElem? hgetB
              have hne_id := hpre_ne B hB
              have hBΩ : B ∈ Ω.abs := by rw [hΩ_split]; exact List.mem_append_left _ hB
              have hf_id : (f_abs B).absId = B.absId := by
                dsimp only [f_abs, RegionAbs.expandSymRef]; simp only [beq_false_of_ne hne_id, Bool.false_eq_true, ↓reduceIte]; split <;> rfl
              have hf_eq : f_abs B = (let B' := B.expandSymRef σ σ₀ r τ₀
                  if B.absId == ownerId then { B' with vals := B'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else B') := by
                dsimp only [f_abs]; simp [beq_false_of_ne hne_id]
              have hfeq_out : fracsOut B.absId = fracsOut' B.absId := by
                simp only [fracsOut', beq_false_of_ne hne_id, Bool.false_eq_true, ↓reduceIte]
              rw [hf_id, hf_eq, ← hfeq_out]
              exact hB_mono_step hBΩ hne_id)
          iexact Hpre
        ihave Hsuf' : ([∗list] x ∈ suf_a, OwnAbsEntryNested (GF := GF) γt M L' S' S_sym' ρ₂ ctx
            (fracsReq' (f_abs x).absId) (fracsOut' (f_abs x).absId) (f_abs x)
            (edgesExtraOuts edges (f_abs x).absId) (edgesExtraIns edges (f_abs x).absId)) $$ [Hsuf]
        · iapply (BI.BigSepL.bigSepL_mono
            (Φ := fun _ B => OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq B.absId) (fracsOut B.absId)
              B (edgesExtraOuts edges B.absId) (edgesExtraIns edges B.absId))
            fun {k B} hgetB => by
              have hB := List.mem_of_getElem? hgetB
              have hne_id := hsuf_ne B hB
              have hBΩ : B ∈ Ω.abs := by rw [hΩ_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hB)
              have hf_id : (f_abs B).absId = B.absId := by
                dsimp only [f_abs, RegionAbs.expandSymRef]; simp only [beq_false_of_ne hne_id, Bool.false_eq_true, ↓reduceIte]; split <;> rfl
              have hf_eq : f_abs B = (let B' := B.expandSymRef σ σ₀ r τ₀
                  if B.absId == ownerId then { B' with vals := B'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else B') := by
                dsimp only [f_abs]; simp [beq_false_of_ne hne_id]
              have hfeq_out : fracsOut B.absId = fracsOut' B.absId := by
                simp only [fracsOut', beq_false_of_ne hne_id, Bool.false_eq_true, ↓reduceIte]
              rw [hf_id, hf_eq, ← hfeq_out]
              exact hB_mono_step hBΩ hne_id)
          iexact Hsuf
        iapply BI.BigSepL.bigSepL_append.mpr
        isplitl [Hpre']; · iexact Hpre'
        · iapply BI.BigSepL.bigSepL_cons.mpr; iframe HA_h' Hsuf'
  icases Habs_res with ⟨%fracsOut', ⟨%hfold_abs_ne, %hfold_abs_ℓ⟩, Habs'⟩
  have huniq₁ : Ω₁.UniqueLoanShr := expandSymRef_uniqueLoanShr_mid' hall₁ hA_own_mem₁ hAid hwf'.uniqueLoanShr
  have hls_eq_states := expandSymRef_hls_eq_states' (ownerId := ownerId) (ℓ := ℓ) (σ₀ := σ₀)
    habs_nodup hlook hupd hprojs₁
  have hfind_rel : ∀ ℓ' w₀, Ω.findSharedLoanVal? ℓ' = some w₀ →
      ∃ w₁, Ω'.findSharedLoanVal? ℓ' = some w₁ ∧
        (w₁ = w₀ ∨ ∃ vh_w, w₀.lookup vh_w = some (.symB σ (.ref r τ₀)) ∧ w₀.update vh_w w_new = some w₁) := by
    intro ℓ' w₀ hfw
    have hne_ℓ : ℓ' ≠ ℓ := fun he => by
      subst he; exact hfreshLoan (State.containsLoan_of_containsLoanShr (State.containsLoanShr_of_findSharedLoanVal?_self' hwf.uniqueLoanShr hfw))
    dsimp only [Ω']; rw [State.findSharedLoanVal?_expandSymRefProjs_ne hall₁ howner hne_ℓ]
    exact State.findSharedLoanVal?_update_of_countZero'
      hwf.wf.allUniqueAbs hwf.uniqueLoanShr huniq₁ hlook hupd (fun _ => rfl) (fun _ => rfl) hfw
  have hval' := expandSymRef_val_matches_shr'
    (L' := L') (S' := S') (S_sym' := S_sym') (vars₂ := ρ₂.vars)
    (u_pl := u_pl) (hv := hv) (ℓ_pl := ℓ_pl) (r_sym := r_sym)
    hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf'.uniqueLoanShr huniq₁ hall₁ howner hlook hupd
    hfreshLoan hfresh₀ hnoRef hσ_mem hne₀_σ hls_eq_states.1 hval hmatch_u hsz_u hρ₀_vars hρ_σ
    hρ_old_sym hS_σ hlv_eq hL'_self
    (fun ℓ' hne => by dsimp only [L']; rw [beq_false_of_ne hne]; rfl)
    hS'_self (fun ℓ' hne => ShrCtx.put_ne _ _ hne)
    (SymCtx.put_self _ _ _) (fun σ' hne => SymCtx.put_ne _ hne _)
  have hmk_eval : EvalValData Ω' ρ₂.vars (.mkSym σ₀ τ₀) (some hv) := by
    cases hb : τ₀.hasBorrows <;> simp only [Val.mkSym, hb, ↓reduceIte, Bool.false_eq_true]
    · rw [← hρ₀_vars]; exact .sym σ₀ τ₀
    · rw [← hρ₀_vars]; exact .symB σ₀ τ₀
  have hw_eval : EvalValData Ω' ρ₂.vars w_new (some hv) :=
    .borrowShr τ₀ (State.findSharedLoanVal?_expandSymRefProjs_self hwf'.uniqueLoanShr howner) hmk_eval
  have hagree_S : ShrCtxLocalEvalAgree qTargets Ω' ρ₂.vars S :=
    ShrCtxLocalEvalAgree.update_sym_hole hwf.uniqueLoanShr hagree hρ_σ (fun σ' hnf => hρ_old_sym σ' hnf) hw_eval hfind_rel
  have hagree' : ShrCtxLocalEvalAgree qTargets Ω' ρ₂.vars S' :=
    shrCtxLocalEvalAgree_put' hagree_S (State.findSharedLoanVal?_expandSymRefProjs_self hwf'.uniqueLoanShr howner) hmk_eval
  imodintro; iexists ρ₂
  isplitl []; · ipureintro; exact hwf'
  isplitl [Henv' Habs' Hpool' Hsb']
  · dsimp only [OwnStateNestedBaseFrameAt, OwnStateNested]
    iexists L', S', S_sym', uMap, fracsEnv', loanFracsEnv, fracsReq', fracsOut', f_pool', ls_pool'
    isplitl []
    · ipureintro
      exact ExtSymCtxPin.of_expandSymRef' hExt hfresh₀ hupd fun σ_e hnf => by
        have hne₀ : σ_e ≠ σ₀ := fun he => hnf (he.symm ▸ hfresh₀)
        exact SymCtx.put_ne _ hne₀ _
    iexists edges
    isplitl []
    · ipureintro
      have habs_nodup' : (Ω'.abs.map RegionAbs.absId).Nodup := by rw [hmap_ids]; exact habs_nodup
      obtain ⟨hsb_nd', hsb_dom', hproj_dom'⟩ :=
        expandSymRef_symBs_nodup_dom' (S_sym' := S_sym') hwf.wf.allUniqueAbs hall₁ hsb_nd hsb_dom
          hproj_dom hwf.projWF hsymB_τ hlook hfresh₀ hupd howner hprojs₁
          ⟨.shared u_pl [], SymCtx.put_self _ _ _, fun hno => ShrSpineOK_of_SymTyMatchesShr hmatch_u hno⟩
          (fun σ' hne => SymCtx.put_ne _ hne _)
      have hfold_loan : foldEnvFrac Ω'.env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv :=
        expandSymRef_foldLoan_eq' loanFracsEnv hlook hupd
      have hedges' : HandoffEdgesWF Ω' edges := hedges.of_map fun B hB => by
        dsimp only [Ω', State.expandSymRefProjs]
        cases hia : h.insideAbs with
        | false =>
          obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
          rw [hΩ₁]; refine ⟨_, List.mem_map_of_mem hB, ?_, ?_⟩ <;> (dsimp only [RegionAbs.expandSymRef]; split <;> rfl)
        | true =>
          obtain ⟨absId, idx, A_h, _, v_r', _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
          rw [hΩ₁]; dsimp only [State.updateAbsVals]
          refine ⟨_, List.mem_map_of_mem (List.mem_map_of_mem hB), ?_, ?_⟩ <;>
            (dsimp only [RegionAbs.expandSymRef]; split <;> split <;> rfl)
      have hchildTys' : ∀ B ∈ Ω'.abs, ctx.childTys B.absId = B.childOutTys := by
        intro B hB
        dsimp only [Ω', State.expandSymRefProjs] at hB
        obtain ⟨B₁, hB₁, rfl⟩ := List.mem_map.mp hB
        have hAid_eq : (let A' := B₁.expandSymRef σ σ₀ r τ₀
            if B₁.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A').absId = B₁.absId := by
          dsimp only [RegionAbs.expandSymRef]; split <;> rfl
        have hct_eq : (let A' := B₁.expandSymRef σ σ₀ r τ₀
            if B₁.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A').childOutTys = B₁.childOutTys := by
          dsimp only [RegionAbs.expandSymRef]; split <;> rfl
        rw [hAid_eq, hct_eq]
        cases hia : h.insideAbs with
        | false =>
          obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
          rw [hΩ₁] at hB₁; exact hchildTys B₁ hB₁
        | true =>
          obtain ⟨absId, idx, A_h, _, v_r', _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
          rw [hΩ₁] at hB₁; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB₁
          by_cases he : B₀.absId = absId
          · simp only [he, beq_self_eq_true, ↓reduceIte]; simpa [he] using hchildTys B₀ hB₀
          · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; exact hchildTys B₀ hB₀
      have hremAbs' : ∀ B ∈ Ω'.abs,
          (∀ vs, ctx.remAbs B.absId vs ⊢ ctx.remAbs B.absId vs ∗ ctx.remAbs B.absId vs) ∨
          ((Ω'.removeAbs B.absId).abs.countP fun C => C.waitsOn.contains B.absId) ≤ 1 := by
        intro B hB
        dsimp only [Ω', State.expandSymRefProjs] at hB
        obtain ⟨B₁, hB₁, rfl⟩ := List.mem_map.mp hB
        have hAid_eq : (let A' := B₁.expandSymRef σ σ₀ r τ₀
            if B₁.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A').absId = B₁.absId := by
          dsimp only [RegionAbs.expandSymRef]; split <;> rfl
        have hcnt_exp : ∀ (aid : AbsId) (xs : List RegionAbs),
            (((xs.map (fun B => let A' := B.expandSymRef σ σ₀ r τ₀
                if B.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A')).filter
              (fun C => C.absId != aid)).countP fun C => C.waitsOn.contains aid) =
              ((xs.filter (fun C => C.absId != aid)).countP fun C => C.waitsOn.contains aid) :=
          fun aid xs => countP_waitsOn_removeAbs_map _
            (fun C => by dsimp only [RegionAbs.expandSymRef]; split <;> rfl)
            (fun C => by dsimp only [RegionAbs.expandSymRef]; split <;> rfl) aid xs
        cases hia : h.insideAbs with
        | false =>
          obtain ⟨_, _, _, _, _, _, _, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
          rw [hΩ₁] at hB₁
          dsimp only [Ω', State.removeAbs, State.expandSymRefProjs]
          rw [hAid_eq, hΩ₁, hcnt_exp]
          exact hremAbs B₁ hB₁
        | true =>
          obtain ⟨absId, idx, A_h, _, v_r', _, _, _, _, _, _, hΩ₁⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
          rw [hΩ₁] at hB₁; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB₁
          have hBid : (if B₀.absId == absId then { B₀ with vals := A_h.vals.set idx v_r' } else B₀).absId = B₀.absId := by
            split <;> rfl
          have hcnt_upd : ∀ (aid : AbsId) (xs : List RegionAbs),
              (((xs.map (fun C => if C.absId == absId then { C with vals := A_h.vals.set idx v_r' } else C)).filter
                (fun C => C.absId != aid)).countP fun C => C.waitsOn.contains aid) =
                ((xs.filter (fun C => C.absId != aid)).countP fun C => C.waitsOn.contains aid) :=
            fun aid xs => countP_waitsOn_removeAbs_map _ (fun C => by split <;> rfl) (fun C => by split <;> rfl) aid xs
          dsimp only [Ω', State.removeAbs, State.expandSymRefProjs]
          rw [hAid_eq, hBid, hΩ₁, hcnt_exp, State.updateAbsVals, hcnt_upd]
          exact hremAbs B₀ hB₀
      refine ⟨⟨habs_nodup', hsb_nd', hsb_dom', hproj_dom', hls_nodup', hpool_mem',
        fun ℓ' hc' => ?_, fun ℓ' h_ex => ?_, fun ℓ' B' hB' hcl' => ?_, fun ℓ' q' hqf => ?_,
        fun ℓ' hs => ?_, hval', hagree', fun ℓ' ℓ_pl' hLe => ?_, fun ℓ' us hSe => ?_,
        hchildTys', hremAbs'⟩, hedges'⟩
      · by_cases he : ℓ' = ℓ
        · subst he; simp only [f_pool', beq_self_eq_true, ↓reduceIte]; exact optFracIsPos_some_toShrFrac q.half
        · simp only [f_pool', beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
          exact hpool_res ℓ' ((hls_eq_states.1 ℓ' he).mp hc')
      · have hne_ℓ : ℓ' ≠ ℓ := fun he => by
          subst he; obtain ⟨id', u', hg', hc'⟩ := h_ex
          obtain ⟨id'', u'', hg'', hc''⟩ := (hls_eq_states.2.2.2.2 ℓ').mp ⟨id', u', hg', hc'⟩
          rw [hno_ℓ_ls_env id'' u'' hg''] at hc''; cases hc''
        have hfp_ne : f_pool' ℓ' = f_pool ℓ' := by simp only [f_pool', beq_false_of_ne hne_ℓ, Bool.false_eq_true, ↓reduceIte]
        dsimp only [FracMap.add]
        rw [hfp_ne, hfold_loan, show Ω'.env = Ω₁.env from rfl, hfold_env_ne ℓ' hne_ℓ, hfold_abs_ne ℓ' hne_ℓ]
        exact hshr_env ℓ' ((hls_eq_states.2.2.2.2 ℓ').mp h_ex)
      · by_cases he : ℓ' = ℓ
        · subst he
          have hBid_own : B'.absId = ownerId := expandSymRef_abs_not_owner_no_loanShr' habs_nodup hlook hupd hno_ℓ_ls_abs hB' hcl'
          have hreq_ℓ : fracsReq' B'.absId ℓ' = some q.toShrFrac := by simp [fracsReq', hBid_own]
          have hsum_ℓ : f_pool'.add ((foldEnvFrac Ω'.env fracsEnv').add (foldAbsFrac Ω'.abs fracsOut')) ℓ' = some q.toShrFrac := by
            have hfp_self : f_pool' ℓ' = some q.half.toShrFrac := by simp [f_pool']
            have h_ea : (foldEnvFrac Ω'.env fracsEnv').add (foldAbsFrac Ω'.abs fracsOut') ℓ' = some q.half.toShrFrac := by
              dsimp only [FracMap.add]
              cases hia : h.insideAbs <;> simp only [hia, Bool.false_eq_true, ↓reduceIte] at hfold_env_ℓ hfold_abs_ℓ <;>
                (rw [show Ω'.env = Ω₁.env from rfl, hfold_env_ℓ, hfold_abs_ℓ]; rfl)
            dsimp only [FracMap.add] at h_ea ⊢
            change optQpAdd (f_pool' ℓ') _ = _; rw [hfp_self, h_ea]; simp [optQpAdd, ShrFrac.half_add_half]
          rw [hreq_ℓ, hsum_ℓ]; exact optQpLe_refl _
        · have hne_ℓ : ℓ' ≠ ℓ := he
          have hfp_ne : f_pool' ℓ' = f_pool ℓ' := by simp only [f_pool', beq_false_of_ne hne_ℓ, Bool.false_eq_true, ↓reduceIte]
          have hreq_ne : fracsReq' B'.absId ℓ' = fracsReq B'.absId ℓ' := by
            by_cases hoid : B'.absId = ownerId
            · simp only [fracsReq', hoid, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne_ℓ, Bool.false_eq_true]
            · simp only [fracsReq', beq_false_of_ne hoid, Bool.false_eq_true, ↓reduceIte]
          dsimp only [FracMap.add]
          rw [hreq_ne, hfp_ne, show Ω'.env = Ω₁.env from rfl, hfold_env_ne ℓ' hne_ℓ, hfold_abs_ne ℓ' hne_ℓ]
          dsimp only [Ω', State.expandSymRefProjs] at hB'
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
          have hAid_eq : (let A' := B.expandSymRef σ σ₀ r τ₀
              if B.absId == ownerId then { A' with vals := A'.vals ++ [.loanShr ℓ (.mkSym σ₀ τ₀)] } else A').absId = B.absId := by
            dsimp only [RegionAbs.expandSymRef]; split <;> rfl
          obtain ⟨B₀, hB₀, hBid₀, hcl₀⟩ := expandSymRef_mem_ls_orig' (ownerId := ownerId) (ℓ := ℓ)
            (σ := σ) (σ₀ := σ₀) (r := r) (τ₀ := τ₀) habs_nodup hlook hupd hne_ℓ hB hcl'
          rw [hAid_eq, ← hBid₀]; exact hshr_abs ℓ' B₀ hB₀ hcl₀
      · have hne_ℓ : ℓ' ≠ ℓ := fun he => by
          subst he; exact hfreshLoan ((State.containsLoan_iff_five Ω ℓ').mpr (.inr (.inl (hqt ℓ' q' hqf).1)))
        have hfp_ne : f_pool' ℓ' = f_pool ℓ' := by simp only [f_pool', beq_false_of_ne hne_ℓ, Bool.false_eq_true, ↓reduceIte]
        refine ⟨(hls_eq_states.2.1 ℓ' hne_ℓ).mpr (hqt ℓ' q' hqf).1,
          fun hc => (hqt ℓ' q' hqf).2.1 ((hls_eq_states.1 ℓ' hne_ℓ).mp hc), ?_⟩
        dsimp only [FracMap.add]; rw [hfp_ne, show Ω'.env = Ω₁.env from rfl, hfold_env_ne ℓ' hne_ℓ, hfold_abs_ne ℓ' hne_ℓ]
        exact (hqt ℓ' q' hqf).2.2
      · by_cases he : ℓ' = ℓ
        · subst he; rw [hS'_self]; rfl
        · dsimp only [S']; rw [ShrCtx.put_ne _ _ he]
          have hfp_ne : f_pool' ℓ' = f_pool ℓ' := by simp only [f_pool', beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
          dsimp only [FracMap.add] at hs
          rw [hfp_ne, show Ω'.env = Ω₁.env from rfl, hfold_env_ne ℓ' he, hfold_abs_ne ℓ' he] at hs; exact hS ℓ' hs
      · have hne_ℓ : ℓ' ≠ ℓ := fun he => by subst he; exact hfreshLoan (hL_ext ℓ' ℓ_pl' hLe).1
        refine ⟨(hls_eq_states.2.2.2.1 ℓ' hne_ℓ).mpr (hL_ext ℓ' ℓ_pl' hLe).1,
          fun hc => (hL_ext ℓ' ℓ_pl' hLe).2.1 ((hls_eq_states.1 ℓ' hne_ℓ).mp hc),
          fun hc => (hL_ext ℓ' ℓ_pl' hLe).2.2.1 ((hls_eq_states.2.2.1 ℓ').mp hc),
          by dsimp only [L']; rw [beq_false_of_ne hne_ℓ]; exact (hL_ext ℓ' ℓ_pl' hLe).2.2.2⟩
      · have hne_ℓ : ℓ' ≠ ℓ := fun he => by
          subst he; exact hfreshLoan ((State.containsLoan_iff_five Ω ℓ').mpr
            (.inr (.inl (hqt ℓ' _ (Option.isSome_iff_exists.mp (hS_ext ℓ' us hSe).1).choose_spec).1)))
        exact ⟨(hS_ext ℓ' us hSe).1, by dsimp only [S']; rw [ShrCtx.put_ne _ _ hne_ℓ]; exact (hS_ext ℓ' us hSe).2⟩
    · irevert Habs' Hsb'; dsimp only [Ω', State.expandSymRefProjs]; iintro Habs' Hsb'; iframe Henv' Habs' Hpool' Hsb'
  · iexact Hwp

end NestedRefExpandSound

end LeanDev.LLBCSharp.IrisWP
