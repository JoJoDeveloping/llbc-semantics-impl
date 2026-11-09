import LeanDev.LLBCSharp.HLLC.BridgeRefinement

namespace LeanDev.LLBCSharp

/-! ## 1. Synthesized Literal Lambdas (`ValSynthLams`) -/

/-- `"_tmp_"`-prefixed binder names (fixed by every `IdSubst.applyHLLCVar`). -/
def isTmpVarName (x : Var) : Bool := List.isPrefixOf ['_', 't', 'm', 'p', '_'] x.toList

@[simp] theorem isTmpVarName_tmpVar (j : Nat) : isTmpVarName (tmpVar j) = Bool.true := by
  simp [isTmpVarName, tmpVar, String.toList_append, List.isPrefixOf]

/-- Synthesized literal `HLLC.Val` shape inside translated HLLC expressions (only unit/const/identity `.lam`s). -/
def ValSynthLams : HLLC.Val → Bool
  | .lit _ => Bool.true
  | .pair a b => ValSynthLams a && ValSynthLams b
  | .inl a | .inr a => ValSynthLams a
  | .lam x (.val w) => isTmpVarName x && hllcValHasNoLam w
  | .lam x (.var y) => isTmpVarName x && x == y
  | .lam _ _ => Bool.false

/-! ## 2. Reorganization `EnvState.SemWF` Preservation (`ReorgEnv.preserves_semWF`) -/

private theorem abs_eq_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {v_old w_new : Val}
    (hna : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some v_old) (hupd : Ω.update h w_new = some Ω') :
    Ω'.abs = Ω.abs := by
  rcases State.update_decomp hlook hupd with ⟨_, _, _, _, _, rfl, _, _⟩ | ⟨hia, _⟩
  · rfl
  · rw [hna] at hia; cases hia

private theorem hasNoDeadLeaves_of_isPlainVal {v : Val} (hp : v.isPlainVal = Bool.true) :
    v.hasNoDeadLeaves = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Val.hasNoDeadLeaves, Bool.and_eq_true] at hp ⊢
    exact ⟨iha hp.1, ihb hp.2⟩
  | left a _ iha => exact iha hp
  | right a _ iha => exact iha hp
  | bot _ | loanMut _ _ | loanShr _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

private theorem containsBorrowShrResWithTy_false_of_isPlain {v : Val} (hp : v.isPlainVal = Bool.true)
    (ℓ : Loan) (τ : Ty) : v.containsBorrowShrResWithTy ℓ τ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [Val.containsBorrowShrResWithTy, iha hp.1, ihb hp.2]
  | left a _ iha => exact iha hp
  | right a _ iha => exact iha hp
  | bot _ | loanMut _ _ | loanShr _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

private theorem ReleaseAbsValsHLLC.borrowMut_tys_eq {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    ((vs.flatMap Val.activeBorrowsMutTyped).map Prod.snd) =
      pairs.map (fun p => eraseTySharp p.2.2) := by
  induction hrel with
  | nil _ => rfl
  | plain hplain _ ih =>
    simpa [Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows (hasNoBorrows_of_hasNoLoansOrBorrows hplain)] using ih
  | sharedBorrow _ _ ih => simpa [Val.activeBorrowsMutTyped] using ih
  | @mutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ hty _ ih =>
    simp [Val.activeBorrowsMutTyped, hty, ih]

private theorem ReleaseAbsValsHLLC.containsSymWithTy_inv {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {σ : SymId} {τ : Ty}
    (hc : Ω'.containsSymWithTy σ τ) :
    Ω.containsSymWithTy σ τ ∨ ∃ u, (u, σ, τ) ∈ pairs := by
  induction hrel with
  | nil _ => exact .inl hc
  | plain _ _ ih => exact ih hc
  | @sharedBorrow Ω₀ _ ℓ₀ τ₀ _ u₀ _ _ hfresh _ ih =>
    rcases ih hc with (⟨id, w, hg, hs⟩ | ⟨B, hB, w, hw, hs⟩) | ⟨u, hm⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw; simp [Val.containsSymWithTy] at hs
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, w, hg, hs⟩)
    · exact .inl (.inr ⟨B, hB, w, hw, hs⟩)
    · exact .inr ⟨u, hm⟩
  | @mutBorrow Ω₀ _ ℓ₀ _ _ u₀ σ₀ τ₀ _ _ hfreshAnon _ _ _ _ _ ih =>
    rcases ih hc with (⟨id, w, hg, hs⟩ | ⟨B, hB, w, hw, hs⟩) | ⟨u, hm⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw
        simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hs
        rcases hs with ⟨rfl, rfl⟩; exact .inr ⟨u₀, .head _⟩
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, w, hg, hs⟩)
    · exact .inl (.inr ⟨B, hB, w, hw, hs⟩)
    · exact .inr ⟨u, .tail _ hm⟩

private theorem lookup?_bindReleaseTupleEnv_symVar_of_ne (ρ : HLLCEnv)
    (pairs : List (Unnamed × SymId × Ty)) (hv? : Option HLLC.Val) {σ : SymId}
    (hne : ∀ p ∈ pairs, p.2.1 ≠ σ) :
    (bindReleaseTupleEnv ρ pairs hv?).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  induction pairs generalizing ρ hv? with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u₀, σ₀, τ₀⟩
    have hstep (w : HLLC.Val) :
        (((ρ.set (symVar σ₀) w).set (anonVar u₀) w).lookup? (symVar σ)) = ρ.lookup? (symVar σ) := by
      have hs : symVar σ ≠ symVar σ₀ := mt symVar_inj.mp (hne (u₀, σ₀, τ₀) (.head _)).symm
      simp [(anonVar_ne_symVar u₀ σ).symm, hs]
    cases rest with
    | nil => exact hstep _
    | cons p₁ rs =>
      have hne' : ∀ p ∈ p₁ :: rs, p.2.1 ≠ σ := fun p hp => hne p (.tail _ hp)
      cases hv? with
      | some hv =>
        cases hv with
        | pair v₀ v_rest => exact (ih _ (some v_rest) hne').trans (hstep v₀)
        | _ => exact (ih _ none hne').trans (hstep _)
      | none => exact (ih _ none hne').trans (hstep _)

private theorem bindReleaseTupleEnv_sym_hasType (ρ : HLLCEnv)
    (pairs : List (Unnamed × SymId × Ty)) {hv : HLLC.Val}
    (hnd : (pairs.map (fun p => p.2.1)).Nodup)
    (ht : HLLC.ValHasType [] hv (mkTupleTy (pairs.map (fun p => eraseTySharp p.2.2))))
    {u : Unnamed} {σ : SymId} {τ : Ty} (hm : (u, σ, τ) ∈ pairs) :
    ∃ w, (bindReleaseTupleEnv ρ pairs (some hv)).lookup? (symVar σ) = some w ∧
      HLLC.ValHasType [] w (eraseTySharp τ) := by
  induction pairs generalizing ρ hv with
  | nil => cases hm
  | cons p₀ rest ih =>
    rcases p₀ with ⟨u₀, σ₀, τ₀⟩
    obtain ⟨hnot_in, hnd_rest⟩ := List.nodup_cons.mp hnd
    cases rest with
    | nil =>
      rcases List.mem_singleton.mp hm with ⟨⟩
      exact ⟨hv, by simp [bindReleaseTupleEnv, (anonVar_ne_symVar u σ).symm], ht⟩
    | cons p₁ rs =>
      cases ht with | @pair v₀ v_rest _ _ ht₀ ht_rest =>
      dsimp only [bindReleaseTupleEnv]
      rcases List.mem_cons.mp hm with hEq | htl
      · cases hEq
        refine ⟨v₀, ?_, ht₀⟩
        rw [lookup?_bindReleaseTupleEnv_symVar_of_ne _ _ _
          (fun p hp he => hnot_in (List.mem_map.mpr ⟨p, hp, he⟩))]
        simp [(anonVar_ne_symVar u σ).symm]
      · exact ih _ hnd_rest ht_rest htl

private theorem hole_insideAbs_of_root_abs {h : Hole} {a : AbsId} {i : Nat}
    (hr : h.root = .abs a i) : h.insideAbs = Bool.true := by
  induction h with
  | id _ => simp [Hole.root] at hr
  | abs _ _ => rfl
  | step _ _ ih => exact ih hr

private theorem hole_insideAbs_false_of_root_ne_abs {h : Hole}
    (hne : ∀ a i, h.root ≠ .abs a i) : h.insideAbs = Bool.false := by
  induction h with
  | id _ => rfl
  | abs a i => exact False.elim (hne a i rfl)
  | step _ _ ih => exact ih hne

private theorem abs_eq_of_nodup_absId' {As : List RegionAbs} (hnodup : (As.map RegionAbs.absId).Nodup)
    {A₁ A₂ : RegionAbs} (h₁ : A₁ ∈ As) (h₂ : A₂ ∈ As) (heid : A₁.absId = A₂.absId) : A₁ = A₂ := by
  induction As with
  | nil => cases h₁
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact False.elim (hnodup.1 ⟨A₂, h₂', heid.symm⟩)
    · exact False.elim (hnodup.1 ⟨A₁, h₁', heid⟩)
    · exact ih hnodup.2 h₁' h₂'

private theorem endMutBorrow_preserves_abs_wt {prog_hllc : HLLC.Prog} {S : EnvState} {Ω₁ Ω' : State}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} {ρ' : HLLCEnv}
    (hS : S.SemWF prog_hllc)
    (hbor : S.Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hupd₁ : S.Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ))
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (happly : ApplyReorgEndMutEnv S.Ω Ω' h_loan h_borrow ℓ τ v S.ρ ρ')
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true) :
    ∀ B' ∈ Ω'.abs, ∃ f, ρ'.lookup? (backVar B'.absId) = some f ∧
      ClosureSemWF (mkTupleTy B'.loanMutTys) (mkTupleTy B'.borrowMutTys) f := by
  have habs₁ := abs_eq_of_update_not_insideAbs hnotInAbs hbor hupd₁
  cases happly with
  | envRoot hnotAbs _ =>
    intro B' hB'
    rw [abs_eq_of_update_not_insideAbs (hole_insideAbs_false_of_root_ne_abs hnotAbs) hlook₁ hupd₂, habs₁] at hB'
    rw [applyHoleUpdateEnv_lookup?_backVar]
    exact hS.abs_wt B' hB'
  | @absNone absId _ hroot hnone =>
    have habsId : h_loan.absId? = some absId := by rw [Hole.absId?_eq_root_absId?, hroot]; rfl
    rcases State.update_decomp hlook₁ hupd₂ with ⟨hna, _⟩ | ⟨_, absId', A, idx, _, rn, habsId', hfind₁, _, _, rfl, _⟩
    · rw [hole_insideAbs_of_root_abs hroot] at hna; cases hna
    · cases habsId'.symm.trans habsId
      have hfind : S.Ω.findAbs? absId = some A := by simpa [State.findAbs?, habs₁] using hfind₁
      have hA_id : A.absId = absId := eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfind)
      have hfind' : (Ω₁.updateAbsVals absId (A.vals.set idx rn)).findAbs? absId = some { A with vals := A.vals.set idx rn } := by
        have hf : Ω₁.findAbs? A.absId = some A := hA_id ▸ hfind₁
        simpa [hA_id] using State.findAbs?_updateAbsVals_self hf (A.vals.set idx rn)
      exfalso; rcases hnone with hn | hn <;> simp [hfind, hfind'] at hn
  | @absSome absId _ A A' hv? e_tr hroot hA hA' heval htr =>
    have habsId : h_loan.absId? = some absId := by rw [Hole.absId?_eq_root_absId?, hroot]; rfl
    rcases State.update_decomp hlook₁ hupd₂ with ⟨hna, _⟩ | ⟨_, absId', A_u, idx, _, rn, habsId', hfind₁, _, hidx, rfl, hr⟩
    · rw [hole_insideAbs_of_root_abs hroot] at hna; cases hna
    · cases habsId'.symm.trans habsId
      have hfind : S.Ω.findAbs? absId = some A_u := by simpa [State.findAbs?, habs₁] using hfind₁
      cases hA.symm.trans hfind
      have hA_id : A.absId = absId := eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hA)
      have hfind' : (Ω₁.updateAbsVals absId (A.vals.set idx rn)).findAbs? absId = some { A with vals := A.vals.set idx rn } := by
        have hf : Ω₁.findAbs? A.absId = some A := hA_id ▸ hfind₁
        simpa [hA_id] using State.findAbs?_updateAbsVals_self hf (A.vals.set idx rn)
      cases hA'.symm.trans hfind'
      obtain ⟨hv, rfl, _, _, hevp_hv⟩ := HoleOrValToExprHLLC.stepEval_of_lookup_borrowMut [] hS.wf hnotInAbs hbor htr heval
      obtain ⟨hv_pl, hty_v⟩ := Val.hasPlainTy_iff.mp (hplain_abs (hole_insideAbs_of_root_abs hroot))
      subst hty_v
      have hhv_wt := hS.valHasType_of_evalValWithPrev_noDeadLeaves hevp_hv rfl (hasNoDeadLeaves_of_isPlainVal hv_pl)
        (fun σ' τ' hs => State.containsSymWithTy_of_lookup hbor (by simpa [Val.containsSymWithTy] using hs))
        (fun ℓ' τ' hb => by rw [containsBorrowShrResWithTy_false_of_isPlain hv_pl] at hb; cases hb)
      have hbm_eq : ({ A with vals := A.vals.set idx rn } : RegionAbs).borrowMutTys = A.borrowMutTys :=
        List.map_flatMap_set_eq_of_eq Val.activeBorrowsMutTyped Prod.snd hidx
          (hr.activeBorrowsMutTyped_snd_eq rfl (by simp [(activeLoansBorrows_eq_nil_of_isPlainVal hv_pl).2, Val.activeBorrowsMutTyped]))
      intro B' hB'
      simp only [State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB₁, hB'_eq⟩ := hB'; rw [habs₁] at hB₁
      by_cases he : B.absId == absId
      · simp only [he, ↓reduceIte] at hB'_eq; subst hB'_eq
        have hBA : B = A := abs_eq_of_nodup_absId' hS.wf.wf_Ω.allUniqueAbs hB₁ (List.mem_of_find?_eq_some hA) ((eq_of_beq he).trans hA_id.symm)
        subst hBA; subst hA_id
        obtain ⟨f_A, hlk_A, hf_A⟩ := hS.abs_wt B hB₁
        refine ⟨_, by rw [HLLCEnv.lookup?_set]; simp; rfl, ?_⟩
        rw [hbm_eq]
        exact mkReorgEndMutClosureBody_closureSemWF hS.wf.no_tmp hlk_A hf_A hhv_wt
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hB'_eq; subst hB'_eq
        have hne_bv : backVar B.absId ≠ backVar absId := fun hc => by rw [backVar_inj.mp hc, beq_self_eq_true] at he; exact he rfl
        rw [HLLCEnv.lookup?_set]; simp only [hne_bv, ↓reduceIte]
        exact hS.abs_wt B hB₁

theorem ReorgEnv.preserves_semWF {prog_hllc : HLLC.Prog} {m : SymMode} {S S' : EnvState}
    (hreorg : ReorgEnv m S S') (hS : S.SemWF prog_hllc) : S'.SemWF prog_hllc := by
  induction hreorg with
  | none => exact hS
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hS)
  | @endMutBorrow S₀ Ω₁ Ω' h_loan h_borrow ℓ τ v ρ' hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty =>
    obtain ⟨hlook₁, _⟩ := reorg_endMutBorrow_loanShr hS.wf.wf_Ω.allUniqueAbs hS.wf.uniqueLoanShr hS.wf.loanShrClean
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ huniq
    refine ⟨(ReorgEnv.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty (m := m)).preserves_wf hS.wf,
      fun σ' τ_s hc => ?_, endMutBorrow_preserves_abs_wt hS hbor hnotInAbs hupd₁ hlook₁ hupd₂ happly hplain_abs⟩
    rw [EnvState.ρ_stepTo, happly.lookup?_symVar]
    rcases State.containsSymWithTy_of_update hlook₁ hupd₂ hc with hc₁ | hv
    · rcases State.containsSymWithTy_of_update hbor hupd₁ hc₁ with h₀ | hbot
      · exact hS.sym_wt σ' τ_s h₀
      · simp [Val.containsSymWithTy] at hbot
    · exact hS.sym_wt σ' τ_s (State.containsSymWithTy_of_lookup hbor (by simpa [Val.containsSymWithTy] using hv))
  | @endSharedReservedBorrow S₀ Ω' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    refine ⟨(ReorgEnv.endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd (m := m)).preserves_wf hS.wf,
      fun σ' τ_s hc => ?_, fun B' hB' => ?_⟩
    · rcases State.containsSymWithTy_of_update hlook hupd hc with h₀ | hbot
      · exact hS.sym_wt σ' τ_s h₀
      · simp [Val.containsSymWithTy] at hbot
    · rw [EnvState.Ω_stepTo, abs_eq_of_update_not_insideAbs hnotInAbs hlook hupd] at hB'; exact hS.abs_wt B' hB'
  | @endSharedLoan S₀ Ω' h ℓ v hlook hnoBor hupd hfres_abs huniq =>
    refine ⟨(ReorgEnv.endSharedLoan hlook hnoBor hupd hfres_abs huniq (m := m)).preserves_wf hS.wf,
      fun σ' τ_s hc => ?_, fun B' hB' => ?_⟩
    · rcases State.containsSymWithTy_of_update hlook hupd hc with h₀ | hv
      · exact hS.sym_wt σ' τ_s h₀
      · exact hS.sym_wt σ' τ_s (State.containsSymWithTy_of_lookup hlook (by simpa [Val.containsSymWithTy] using hv))
    · obtain ⟨B, hB, hid, hbt⟩ := State.abs_backFnTy_of_update hS.wf.wf_Ω.allUniqueAbs hlook hupd rfl rfl rfl hB'
      obtain ⟨f, hlk, hf⟩ := hS.abs_wt B hB
      exact ⟨f, hid ▸ hlk, ClosureSemWF.of_backFnTy_eq hbt hf⟩
  | @activateReserved S₀ Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v ρ' hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty =>
    obtain ⟨_, hlook₃, _⟩ := reorg_activateReserved_loanShr hS.wf.wf_Ω.allUniqueAbs hS.wf.uniqueLoanShr hS.wf.loanShrClean
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hupd₂
    refine ⟨(ReorgEnv.activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty (m := m)).preserves_wf hS.wf,
      fun σ' τ_s hc => ?_, fun B' hB' => ?_⟩
    · rw [EnvState.ρ_stepTo, href.lookup?_sym_back_eq.1]
      rcases State.containsSymWithTy_of_update hlook₃ hupd₂ hc with hc₃ | hlm
      · rcases State.containsSymWithTy_of_update hbor hupd₁ hc₃ with h₀ | hbm
        · exact hS.sym_wt σ' τ_s h₀
        · exact hS.sym_wt σ' τ_s (State.containsSymWithTy_of_lookup hloan (by simpa [Val.containsSymWithTy] using hbm))
      · simp [Val.containsSymWithTy] at hlm
    · rw [EnvState.ρ_stepTo, href.lookup?_sym_back_eq.2]
      rw [EnvState.Ω_stepTo, abs_eq_of_update_not_insideAbs hloanNotAbs hlook₃ hupd₂, abs_eq_of_update_not_insideAbs hborNotAbs hbor hupd₁] at hB'
      exact hS.abs_wt B' hB'
  | @expandPair S₀ Ω' h σ σ₀ σ₁ τ₀ τ₁ hv₀ hv₁ hm hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq =>
    obtain ⟨hv_p, hlk_p, hwt_p⟩ := hS.sym_wt σ (.pair τ₀ τ₁) (State.containsSymWithTy_of_lookup hlook (by simp [Val.containsSymWithTy]))
    rw [hlook_ρ] at hlk_p; injection hlk_p with he; subst he
    cases hwt_p with | pair hwt₀ hwt₁ =>
    refine ⟨(ReorgEnv.expandPair hm hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq (m := m)).preserves_wf hS.wf,
      fun σ' τ_s hc => ?_, fun B' hB' => ?_⟩
    · rcases State.containsSymWithTy_of_update hlook hupd hc with hold | hnew
      · have hne₁ : symVar σ' ≠ symVar σ₁ := mt symVar_inj.mp fun he => hfresh₁ (he ▸ State.containsSym_of_containsSymWithTy hold)
        have hne₀ : symVar σ' ≠ symVar σ₀ := mt symVar_inj.mp fun he => hfresh₀ (he ▸ State.containsSym_of_containsSymWithTy hold)
        rw [EnvState.ρ_stepTo, HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]; simp only [hne₁, hne₀, ↓reduceIte]
        exact hS.sym_wt σ' τ_s hold
      · simp only [Val.containsSymWithTy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hnew
        rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hv₀, by simp [mt symVar_inj.mp hne], hwt₀⟩
        · exact ⟨hv₁, by simp, hwt₁⟩
    · obtain ⟨B, hB, hid, hbt⟩ := State.abs_backFnTy_of_update hS.wf.wf_Ω.allUniqueAbs hlook hupd rfl rfl rfl hB'
      obtain ⟨f, hlk, hf⟩ := hS.abs_wt B hB
      exact ⟨f, by simp [(symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm, hid, hlk],
        ClosureSemWF.of_backFnTy_eq hbt hf⟩
  | @endAbstraction S₀ Ω' A pairs shrPairs ρ' hm hA hrel happly huniq =>
    obtain ⟨hlm, _, _, hnd_s, hfr_s, _, _⟩ := hrel.struct_props
    have hbm := hrel.borrowMut_tys_eq
    cases happly with | @mk hv_out? ρ' heval hshr =>
    obtain ⟨f_A, hlk_A, hf_A⟩ := hS.abs_wt A (List.mem_of_find?_eq_some hA)
    have hlm_ty : mkTupleTy A.loanMutTys = .unit := by simp [RegionAbs.loanMutTys, RegionAbs.loansMutTyped, hlm, mkTupleTy]
    have hbm_ty : mkTupleTy A.borrowMutTys = mkTupleTy (pairs.map (fun p => eraseTySharp p.2.2)) := by
      simp [RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hbm]
    obtain ⟨hv_out, hpure_A, hwt_out⟩ := hf_A.2 (.lit .unit) (hlm_ty.symm ▸ .litUnit)
    rw [Expr.substMany_app, Expr.substMany_var, hlk_A, Expr.substMany_val] at heval
    cases heval.det hpure_A
    refine ⟨(ReorgEnv.endAbstraction hm hA hrel (.mk (by rw [Expr.substMany_app, Expr.substMany_var, hlk_A, Expr.substMany_val]; exact hpure_A) hshr) huniq (m := m)).preserves_wf hS.wf,
      fun σ' τ_s hc => ?_, fun B' hB' => ?_⟩
    · rw [EnvState.ρ_stepTo, hshr.lookup?_symVar]
      rcases hrel.containsSymWithTy_inv hc with hrem | ⟨u, hm_p⟩
      · have hrem_s : (S₀.Ω.removeAbs A.absId).containsSym σ' := State.containsSym_of_containsSymWithTy hrem
        rw [lookup?_bindReleaseTupleEnv_symVar_of_ne _ _ _ (fun p hp he => hfr_s p hp (he ▸ hrem_s)), HLLCEnv.lookup?_erase]
        simp only [symVar_ne_backVar σ' A.absId, ↓reduceIte]
        rcases hrem with ⟨id, w, hg, hs⟩ | ⟨B, hB, w, hw, hs⟩
        · exact hS.sym_wt σ' τ_s (.inl ⟨id, w, hg, hs⟩)
        · exact hS.sym_wt σ' τ_s (.inr ⟨B, (List.mem_filter.mp hB).1, w, hw, hs⟩)
      · exact bindReleaseTupleEnv_sym_hasType _ _ hnd_s (hbm_ty ▸ hwt_out) hm_p
    · rw [EnvState.Ω_stepTo, hrel.abs_eq] at hB'
      simp only [State.removeAbs, List.mem_filter, bne_iff_ne] at hB'
      rw [EnvState.ρ_stepTo, hshr.lookup?_backVar, lookup?_backVar_bindReleaseTupleEnv, HLLCEnv.lookup?_erase]
      simp only [mt backVar_inj.mp hB'.2, ↓reduceIte]
      exact hS.abs_wt B' hB'.1

theorem ReorgStarEnv.preserves_semWF {prog_hllc : HLLC.Prog} {m : SymMode} {S S' : EnvState}
    (h : ReorgStarEnv m S S') (hS : S.SemWF prog_hllc) : S'.SemWF prog_hllc := by
  induction h with
  | refl _ => exact hS
  | step hhead _ ih => exact ih (hhead.preserves_semWF hS)

/-! ## 3. Program-Parameterized Logical Relation (`ProgValRel`) -/

def hllcTyFirstOrder : HLLC.Ty → Bool
  | .bool | .int | .unit => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => hllcTyFirstOrder τ₀ && hllcTyFirstOrder τ₁
  | .fn τ_arg τ_ret => hllcTyHasNoFn τ_arg && hllcTyHasNoFn τ_ret

theorem hllcTyFirstOrder_of_hasNoFn {τ : HLLC.Ty} (h : hllcTyHasNoFn τ = Bool.true) :
    hllcTyFirstOrder τ = Bool.true := by
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at h; simp [hllcTyFirstOrder, ih₀ h.1, ih₁ h.2]
  | fn _ _ _ _ => simp [hllcTyHasNoFn] at h

theorem hllcTyFirstOrder_mkTupleTy {τs : List HLLC.Ty}
    (h : ∀ τ ∈ τs, hllcTyFirstOrder τ = Bool.true) : hllcTyFirstOrder (mkTupleTy τs) = Bool.true := by
  induction τs with
  | nil => rfl
  | cons τ rest ih =>
    cases rest with
    | nil => exact h τ List.mem_cons_self
    | cons τ₁ rs =>
      simp [mkTupleTy, hllcTyFirstOrder, h τ List.mem_cons_self, ih fun u hu => h u (List.mem_cons_of_mem _ hu)]

private theorem mutBorrowTysAt_hasNoFn (ρ : RegionVar) (τ : Ty) :
    ∀ t ∈ τ.mutBorrowTysAt ρ, hllcTyHasNoFn t = Bool.true := by
  induction τ with
  | bool | int | unit => intro _ hm; cases hm
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    intro t hm; rcases List.mem_append.mp hm with h₀ | h₁; exact ih₀ t h₀; exact ih₁ t h₁
  | ref _ _ ih => exact ih
  | refMut ρ' u ih =>
    intro t hm; dsimp [Ty.mutBorrowTysAt] at hm; split at hm
    · rcases List.mem_cons.mp hm with rfl | htl; exact eraseTySharp_hasNoFn u; exact ih t htl
    · exact ih t hm

theorem eraseReturnTy_firstOrder (fd : FunDecl) : hllcTyFirstOrder (eraseReturnTy fd) = Bool.true := by
  unfold eraseReturnTy; dsimp only []
  split
  · have hbt : hllcTyFirstOrder (mkTupleTy (fd.regions.map fun ρ =>
        HLLC.Ty.fn (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
          (mkTupleTy ((fd.params.map Prod.snd).flatMap fun τ => τ.mutBorrowTysAt ρ)))) = Bool.true := by
      refine hllcTyFirstOrder_mkTupleTy fun t ht => ?_
      obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp ht
      simp only [hllcTyFirstOrder, Bool.and_eq_true]
      exact ⟨mkTupleTy_hasNoFn (mutBorrowTysAt_hasNoFn ρ fd.retTy),
        mkTupleTy_hasNoFn fun u hu => by
          obtain ⟨τ, _, hu'⟩ := List.mem_flatMap.mp hu; exact mutBorrowTysAt_hasNoFn ρ τ u hu'⟩
    cases hregs : fd.regions <;> simp only [hregs, List.map_nil, List.map_cons] at hbt ⊢
    · exact hllcTyFirstOrder_of_hasNoFn (eraseTySharp_hasNoFn fd.retTy)
    · simp [hllcTyFirstOrder, hllcTyFirstOrder_of_hasNoFn (eraseTySharp_hasNoFn fd.retTy), hbt]
  · exact hllcTyFirstOrder_of_hasNoFn (eraseTySharp_hasNoFn fd.retTy)

def ProgValRel (prog : HLLC.Prog) : HLLC.Ty → HLLC.Val → HLLC.Val → Prop
  | .bool, v₀, v₁ => v₀ = v₁ ∧ HLLC.ValHasType prog v₀ .bool
  | .int, v₀, v₁ => v₀ = v₁ ∧ HLLC.ValHasType prog v₀ .int
  | .unit, v₀, v₁ => v₀ = v₁ ∧ HLLC.ValHasType prog v₀ .unit
  | .pair τ₀ τ₁, v₀, v₁ =>
      ∃ a₀ b₀ a₁ b₁, v₀ = .pair a₀ b₀ ∧ v₁ = .pair a₁ b₁ ∧
        ProgValRel prog τ₀ a₀ a₁ ∧ ProgValRel prog τ₁ b₀ b₁
  | .sum τ₀ τ₁, v₀, v₁ =>
      (∃ a₀ a₁, v₀ = .inl a₀ ∧ v₁ = .inl a₁ ∧ ProgValRel prog τ₀ a₀ a₁) ∨
      (∃ b₀ b₁, v₀ = .inr b₀ ∧ v₁ = .inr b₁ ∧ ProgValRel prog τ₁ b₀ b₁)
  | .fn τ_arg τ_ret, f₀, f₁ =>
      (∃ x₀ b₀, f₀ = .lam x₀ b₀) ∧ (∃ x₁ b₁, f₁ = .lam x₁ b₁) ∧
      (∀ va m₀ res₀, ProgValRel prog τ_arg va va → res₀ ≠ .div →
        HLLC.StepEval prog m₀ (.app (.val f₀) (.val va)) res₀ →
        ∃ m₁, HLLC.StepEval prog m₁ (.app (.val f₁) (.val va)) res₀ ∧
          (∀ o, res₀ = .val o → ProgValRel prog τ_ret o o)) ∧
      (∀ va m₁ res₁, ProgValRel prog τ_arg va va → res₁ ≠ .div →
        HLLC.StepEval prog m₁ (.app (.val f₁) (.val va)) res₁ →
        ∃ m₀, HLLC.StepEval prog m₀ (.app (.val f₀) (.val va)) res₁ ∧
          (∀ o, res₁ = .val o → ProgValRel prog τ_ret o o))

theorem ProgValRel.symm {prog τ v₀ v₁} (h : ProgValRel prog τ v₀ v₁) : ProgValRel prog τ v₁ v₀ := by
  induction τ generalizing v₀ v₁ with
  | bool | int | unit => obtain ⟨rfl, ht⟩ := h; exact ⟨rfl, ht⟩
  | pair _ _ ih₀ ih₁ => obtain ⟨a₀, b₀, a₁, b₁, rfl, rfl, h₀, h₁⟩ := h; exact ⟨a₁, b₁, a₀, b₀, rfl, rfl, ih₀ h₀, ih₁ h₁⟩
  | sum _ _ ih₀ ih₁ =>
    rcases h with ⟨a₀, a₁, rfl, rfl, ha⟩ | ⟨b₀, b₁, rfl, rfl, hb⟩
    · exact .inl ⟨a₁, a₀, rfl, rfl, ih₀ ha⟩
    · exact .inr ⟨b₁, b₀, rfl, rfl, ih₁ hb⟩
  | fn _ _ _ _ => exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem ProgValRel.trans {prog τ v₀ v₁ v₂}
    (h₀₁ : ProgValRel prog τ v₀ v₁) (h₁₂ : ProgValRel prog τ v₁ v₂) :
    ProgValRel prog τ v₀ v₂ := by
  induction τ generalizing v₀ v₁ v₂ with
  | bool | int | unit => obtain ⟨rfl, ht⟩ := h₀₁; obtain ⟨rfl, _⟩ := h₁₂; exact ⟨rfl, ht⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨a₀, b₀, a₁, b₁, rfl, rfl, ha, hb⟩ := h₀₁
    obtain ⟨a₁', b₁', a₂, b₂, he, rfl, ha', hb'⟩ := h₁₂
    cases he
    exact ⟨a₀, b₀, a₂, b₂, rfl, rfl, ih₀ ha ha', ih₁ hb hb'⟩
  | sum _ _ ih₀ ih₁ =>
    rcases h₀₁ with ⟨a₀, a₁, rfl, rfl, ha⟩ | ⟨b₀, b₁, rfl, rfl, hb⟩
    · rcases h₁₂ with ⟨a₁', a₂, he, rfl, ha'⟩ | ⟨_, _, he, _⟩
      · cases he; exact .inl ⟨a₀, a₂, rfl, rfl, ih₀ ha ha'⟩
      · cases he
    · rcases h₁₂ with ⟨_, _, he, _⟩ | ⟨b₁', b₂, he, rfl, hb'⟩
      · cases he
      · cases he; exact .inr ⟨b₀, b₂, rfl, rfl, ih₁ hb hb'⟩
  | fn _ _ _ _ =>
    obtain ⟨hl₀, _, hf₀₁, hb₀₁⟩ := h₀₁
    obtain ⟨_, hl₂, hf₁₂, hb₁₂⟩ := h₁₂
    refine ⟨hl₀, hl₂, fun va m₀ res₀ hva hne hev => ?_, fun va m₂ res₂ hva hne hev => ?_⟩
    · obtain ⟨m₁, hev₁, ho⟩ := hf₀₁ va m₀ res₀ hva hne hev
      obtain ⟨m₂, hev₂, _⟩ := hf₁₂ va m₁ res₀ hva hne hev₁
      exact ⟨m₂, hev₂, ho⟩
    · obtain ⟨m₁, hev₁, ho⟩ := hb₁₂ va m₂ res₂ hva hne hev
      obtain ⟨m₀, hev₀, _⟩ := hb₀₁ va m₁ res₂ hva hne hev₁
      exact ⟨m₀, hev₀, ho⟩

theorem ProgValRel.eq_and_hasType_of_hasNoFn {prog τ v₀ v₁}
    (h : ProgValRel prog τ v₀ v₁) (hnf : hllcTyHasNoFn τ = Bool.true) :
    v₀ = v₁ ∧ HLLC.ValHasType [] v₀ τ ∧ HLLC.ValHasType prog v₀ τ := by
  induction τ generalizing v₀ v₁ with
  | bool => obtain ⟨rfl, hv⟩ := h; cases hv with | litBool b => exact ⟨rfl, .litBool b, .litBool b⟩
  | int => obtain ⟨rfl, hv⟩ := h; cases hv with | litInt n => exact ⟨rfl, .litInt n, .litInt n⟩
  | unit => obtain ⟨rfl, hv⟩ := h; cases hv; exact ⟨rfl, .litUnit, .litUnit⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    obtain ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩ := h
    obtain ⟨rfl, e₀, p₀⟩ := ih₀ h₀ hnf.1; obtain ⟨rfl, e₁, p₁⟩ := ih₁ h₁ hnf.2
    exact ⟨rfl, .pair e₀ e₁, .pair p₀ p₁⟩
  | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    rcases h with ⟨_, _, rfl, rfl, ha⟩ | ⟨_, _, rfl, rfl, hb⟩
    · obtain ⟨rfl, ea, pa⟩ := ih₀ ha hnf.1; exact ⟨rfl, .inl ea, .inl pa⟩
    · obtain ⟨rfl, eb, pb⟩ := ih₁ hb hnf.2; exact ⟨rfl, .inr eb, .inr pb⟩
  | fn _ _ _ _ => simp [hllcTyHasNoFn] at hnf

theorem ProgValRel.of_valHasType_firstOrder {prog} (hprog : HLLC.ProgWellTyped prog)
    {τ v} (hfo : hllcTyFirstOrder τ = Bool.true) (hv : HLLC.ValHasType prog v τ) :
    ProgValRel prog τ v v := by
  induction τ generalizing v with
  | bool | int | unit => exact ⟨rfl, hv⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [hllcTyFirstOrder, Bool.and_eq_true] at hfo
    cases hv with | pair ha hb => exact ⟨_, _, _, _, rfl, rfl, ih₀ hfo.1 ha, ih₁ hfo.2 hb⟩
  | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyFirstOrder, Bool.and_eq_true] at hfo
    cases hv with
    | inl ha => exact .inl ⟨_, _, rfl, rfl, ih₀ hfo.1 ha⟩
    | inr hb => exact .inr ⟨_, _, rfl, rfl, ih₁ hfo.2 hb⟩
  | fn τ_arg τ_ret _ ih_ret =>
    simp only [hllcTyFirstOrder, Bool.and_eq_true] at hfo
    cases hv with | @lam x b _ _ hbody =>
    have hstep : ∀ va m₀ res₀, ProgValRel prog τ_arg va va → res₀ ≠ .div →
        HLLC.StepEval prog m₀ (.app (.val (.lam x b)) (.val va)) res₀ →
        ∃ m₁, HLLC.StepEval prog m₁ (.app (.val (.lam x b)) (.val va)) res₀ ∧
          (∀ o, res₀ = .val o → ProgValRel prog τ_ret o o) :=
      fun va m₀ res₀ hva _ hev => ⟨m₀, hev, fun o ho => by
        subst ho
        exact ih_ret (hllcTyFirstOrder_of_hasNoFn hfo.2)
          (stepEval_valHasType hprog (.app (.val (.lam hbody)) (.val (hva.eq_and_hasType_of_hasNoFn hfo.1).2.2)) hev)⟩
    exact ⟨⟨x, b, rfl⟩, ⟨x, b, rfl⟩, hstep, hstep⟩

theorem ProgValRel.refl_of_hasNoLam {prog τ v}
    (hv : HLLC.ValHasType prog v τ) (hnl : hllcValHasNoLam v = Bool.true) : ProgValRel prog τ v v := by
  induction τ generalizing v with
  | bool | int | unit => exact ⟨rfl, hv⟩
  | pair _ _ ih₀ ih₁ =>
    cases hv with | pair h₀ h₁ =>
    simp only [hllcValHasNoLam, Bool.and_eq_true] at hnl
    exact ⟨_, _, _, _, rfl, rfl, ih₀ h₀ hnl.1, ih₁ h₁ hnl.2⟩
  | sum _ _ ih₀ ih₁ =>
    cases hv with
    | inl h₀ => exact .inl ⟨_, _, rfl, rfl, ih₀ h₀ hnl⟩
    | inr h₁ => exact .inr ⟨_, _, rfl, rfl, ih₁ h₁ hnl⟩
  | fn _ _ _ _ => cases hv with | lam _ => simp [hllcValHasNoLam] at hnl

theorem ProgValRel.refl_of_valSynthLams {prog τ v}
    (hv : HLLC.ValHasType prog v τ) (hs : ValSynthLams v = Bool.true) : ProgValRel prog τ v v := by
  induction τ generalizing v with
  | bool | int | unit => exact ⟨rfl, hv⟩
  | pair _ _ ih₀ ih₁ =>
    cases hv with | pair h₀ h₁ =>
    simp only [ValSynthLams, Bool.and_eq_true] at hs
    exact ⟨_, _, _, _, rfl, rfl, ih₀ h₀ hs.1, ih₁ h₁ hs.2⟩
  | sum _ _ ih₀ ih₁ =>
    cases hv with
    | inl h₀ => exact .inl ⟨_, _, rfl, rfl, ih₀ h₀ hs⟩
    | inr h₁ => exact .inr ⟨_, _, rfl, rfl, ih₁ h₁ hs⟩
  | fn τ_arg τ_ret _ _ =>
    cases hv with | @lam x body _ _ hbody =>
    cases body with
    | val w =>
      simp only [ValSynthLams, Bool.and_eq_true] at hs
      cases hbody with | val hw =>
      have hstep : ∀ va m₀ res₀, ProgValRel prog τ_arg va va → res₀ ≠ .div →
          HLLC.StepEval prog m₀ (.app (.val (.lam x (.val w))) (.val va)) res₀ →
          ∃ m₁, HLLC.StepEval prog m₁ (.app (.val (.lam x (.val w))) (.val va)) res₀ ∧
            (∀ o, res₀ = .val o → ProgValRel prog τ_ret o o) := by
        intro va m₀ res₀ _ hne hev
        have hdet := stepEval_det_nondiv hev (.appVal (.val 1 _) (.val 1 _) (.val 0 w)) hne nofun
        subst hdet
        exact ⟨m₀, hev, fun _ ho => by cases ho; exact ProgValRel.refl_of_hasNoLam hw hs.2⟩
      exact ⟨⟨x, _, rfl⟩, ⟨x, _, rfl⟩, hstep, hstep⟩
    | var y =>
      simp only [ValSynthLams, Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨_, rfl⟩ := hs
      cases hbody with | var hlk =>
      simp only [HLLC.TyEnv.lookup?_cons_self, Option.some.injEq] at hlk; subst hlk
      have hstep : ∀ va m₀ res₀, ProgValRel prog τ_arg va va → res₀ ≠ .div →
          HLLC.StepEval prog m₀ (.app (.val (.lam x (.var x))) (.val va)) res₀ →
          ∃ m₁, HLLC.StepEval prog m₁ (.app (.val (.lam x (.var x))) (.val va)) res₀ ∧
            (∀ o, res₀ = .val o → ProgValRel prog τ_arg o o) := by
        intro va m₀ res₀ hva hne hev
        have happ : HLLC.StepEval prog 2 (.app (.val (.lam x (.var x))) (.val va)) (.val va) :=
          .appVal (.val 1 _) (.val 1 _) (by simp [HLLC.Expr.subst]; exact .val 0 va)
        have hdet := stepEval_det_nondiv hev happ hne nofun
        subst hdet
        exact ⟨m₀, hev, fun _ ho => by cases ho; exact hva⟩
      exact ⟨⟨x, _, rfl⟩, ⟨x, _, rfl⟩, hstep, hstep⟩
    | _ => simp [ValSynthLams] at hs

theorem ProgValRel.refl_of_hasNoFn {prog : HLLC.Prog} {τ : HLLC.Ty} {v : HLLC.Val}
    (ht : HLLC.ValHasType prog v τ) (hnofn : hllcTyHasNoFn τ = Bool.true) : ProgValRel prog τ v v :=
  ProgValRel.refl_of_hasNoLam ht (valHasType_hasNoLam_of_hasNoFn ht hnofn)

theorem valHasType_weaken_noFn {prog : HLLC.Prog} {v : HLLC.Val} {τ : HLLC.Ty}
    (ht : HLLC.ValHasType [] v τ) (hnf : hllcTyHasNoFn τ = Bool.true) : HLLC.ValHasType prog v τ := by
  induction τ generalizing v with
  | bool => cases ht with | litBool b => exact .litBool b
  | int => cases ht with | litInt n => exact .litInt n
  | unit => cases ht; exact .litUnit
  | pair _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    cases ht with | pair h₀ h₁ => exact .pair (ih₀ h₀ hnf.1) (ih₁ h₁ hnf.2)
  | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    cases ht with
    | inl h₀ => exact .inl (ih₀ h₀ hnf.1)
    | inr h₁ => exact .inr (ih₁ h₁ hnf.2)
  | fn _ _ _ _ => simp [hllcTyHasNoFn] at hnf

theorem ProgValRel.of_closureSemWF {prog : HLLC.Prog} {τ_arg τ_ret : HLLC.Ty} {f₀ f₁ : HLLC.Val}
    (harg_nf : hllcTyHasNoFn τ_arg = Bool.true) (hret_nf : hllcTyHasNoFn τ_ret = Bool.true)
    (hwf : ClosureSemWF τ_arg τ_ret f₀) (hlam₁ : ∃ x₁ b₁, f₁ = .lam x₁ b₁)
    (hcl : ClosureEquiv f₀ f₁) :
    ProgValRel prog (.fn τ_arg τ_ret) f₀ f₁ := by
  have hrun : ∀ va, ProgValRel prog τ_arg va va → ∃ out k₀ k₁,
      HLLC.StepEval [] k₀ (.app (.val f₀) (.val va)) (.val out) ∧
      HLLC.StepEval [] k₁ (.app (.val f₁) (.val va)) (.val out) ∧ HLLC.ValHasType [] out τ_ret := by
    intro va hva
    obtain ⟨out, hp₀, hout_ty⟩ := hwf.2 va (hva.eq_and_hasType_of_hasNoFn harg_nf).2.1
    have hp₁ := (hcl va (some out)).mp hp₀
    cases hp₀ with | val hs₀ =>
    cases hp₁ with | val hs₁ =>
    exact ⟨out, _, _, hs₀, hs₁, hout_ty⟩
  have hout {o} (ho : HLLC.ValHasType [] o τ_ret) : ProgValRel prog τ_ret o o :=
    ProgValRel.refl_of_hasNoFn (valHasType_weaken_noFn ho hret_nf) hret_nf
  refine ⟨hwf.1, hlam₁, fun va m₀ res₀ hva hne hev => ?_, fun va m₁ res₁ hva hne hev => ?_⟩
  · obtain ⟨out, _, k₁, hs₀, hs₁, hty⟩ := hrun va hva
    have heq := stepEval_det_nondiv hev (HLLC.StepEval.prog_weaken_empty (prog := prog) hs₀) hne nofun
    subst heq
    exact ⟨k₁, HLLC.StepEval.prog_weaken_empty hs₁, fun _ ho => by cases ho; exact hout hty⟩
  · obtain ⟨out, k₀, _, hs₀, hs₁, hty⟩ := hrun va hva
    have heq := stepEval_det_nondiv hev (HLLC.StepEval.prog_weaken_empty (prog := prog) hs₁) hne nofun
    subst heq
    exact ⟨k₀, HLLC.StepEval.prog_weaken_empty hs₀, fun _ ho => by cases ho; exact hout hty⟩

theorem ProgValRel.eq_of_hasNoFn {prog τ v₀ v₁} (h : ProgValRel prog τ v₀ v₁)
    (hnf : hllcTyHasNoFn τ = Bool.true) : v₀ = v₁ :=
  (h.eq_and_hasType_of_hasNoFn hnf).1

theorem ProgValRel.pair_mk {prog τ₀ τ₁ a₀ a₁ b₀ b₁} (h₀ : ProgValRel prog τ₀ a₀ a₁)
    (h₁ : ProgValRel prog τ₁ b₀ b₁) : ProgValRel prog (.pair τ₀ τ₁) (.pair a₀ b₀) (.pair a₁ b₁) :=
  ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩

theorem ProgValRel.pair_inv {prog τ₀ τ₁ a₀ b₀ v₁} (h : ProgValRel prog (.pair τ₀ τ₁) (.pair a₀ b₀) v₁) :
    ∃ a₁ b₁, v₁ = .pair a₁ b₁ ∧ ProgValRel prog τ₀ a₀ a₁ ∧ ProgValRel prog τ₁ b₀ b₁ := by
  obtain ⟨_, _, a₁, b₁, h₀, rfl, ha, hb⟩ := h; cases h₀; exact ⟨a₁, b₁, rfl, ha, hb⟩

theorem ProgValRel.inl_mk {prog τ₀ τ₁ a₀ a₁} (h : ProgValRel prog τ₀ a₀ a₁) :
    ProgValRel prog (.sum τ₀ τ₁) (.inl a₀) (.inl a₁) := .inl ⟨_, _, rfl, rfl, h⟩

theorem ProgValRel.inr_mk {prog τ₀ τ₁ b₀ b₁} (h : ProgValRel prog τ₁ b₀ b₁) :
    ProgValRel prog (.sum τ₀ τ₁) (.inr b₀) (.inr b₁) := .inr ⟨_, _, rfl, rfl, h⟩

theorem ProgValRel.inl_inv {prog τ₀ τ₁ a₀ v₁} (h : ProgValRel prog (.sum τ₀ τ₁) (.inl a₀) v₁) :
    ∃ a₁, v₁ = .inl a₁ ∧ ProgValRel prog τ₀ a₀ a₁ := by
  rcases h with ⟨_, a₁, h₀, rfl, ha⟩ | ⟨_, _, h₀, _⟩
  · cases h₀; exact ⟨a₁, rfl, ha⟩
  · cases h₀

theorem ProgValRel.inr_inv {prog τ₀ τ₁ b₀ v₁} (h : ProgValRel prog (.sum τ₀ τ₁) (.inr b₀) v₁) :
    ∃ b₁, v₁ = .inr b₁ ∧ ProgValRel prog τ₁ b₀ b₁ := by
  rcases h with ⟨_, _, h₀, _⟩ | ⟨_, b₁, h₀, rfl, hb⟩
  · cases h₀
  · cases h₀; exact ⟨b₁, rfl, hb⟩

theorem ProgValRel.evalUnOp {prog op τ_in τ_out v₀ v₁ v'}
    (hut : HLLC.UnOpHasType op τ_in τ_out) (hv : ProgValRel prog τ_in v₀ v₁)
    (hop : HLLC.evalUnOp op v₀ = some v') :
    HLLC.evalUnOp op v₁ = some v' ∧ ProgValRel prog τ_out v' v' := by
  cases hut <;> obtain rfl := hv.eq_of_hasNoFn rfl
  · exact match v₀, hop with | .lit (.int k), rfl => ⟨rfl, rfl, .litInt _⟩
  · exact match v₀, hop with | .lit (.bool b), rfl => ⟨rfl, rfl, .litBool _⟩

theorem ProgValRel.evalBinOp {prog op τ₀ τ₁ τ_out a₀ a₁ b₀ b₁ v'}
    (hbt : HLLC.BinOpHasType op τ₀ τ₁ τ_out) (ha : ProgValRel prog τ₀ a₀ a₁) (hb : ProgValRel prog τ₁ b₀ b₁)
    (hop : HLLC.evalBinOp op a₀ b₀ = some v') :
    HLLC.evalBinOp op a₁ b₁ = some v' ∧ ProgValRel prog τ_out v' v' := by
  cases hbt <;> obtain rfl := ha.eq_of_hasNoFn rfl <;> obtain rfl := hb.eq_of_hasNoFn rfl
  · exact match a₀, b₀, hop with | .lit (.int _), .lit (.int _), rfl => ⟨rfl, rfl, .litInt _⟩
  · exact match a₀, b₀, hop with | .lit (.int _), .lit (.int _), rfl => ⟨rfl, rfl, .litInt _⟩
  · exact match a₀, b₀, hop with | .lit (.int _), .lit (.int _), rfl => ⟨rfl, rfl, .litInt _⟩
  · exact match a₀, b₀, hop with | .lit (.int _), .lit (.int _), rfl => ⟨rfl, rfl, .litBool _⟩
  · exact match a₀, b₀, hop with | .lit (.int _), .lit (.int _), rfl => ⟨rfl, rfl, .litBool _⟩

/-! ## 4. Unified Continuation Simulation (`ClosedSim`, `SynthCont`) -/

inductive ValMask where
  | eq
  | any
  | bound
  | pair (m₀ m₁ : ValMask)
  | sum (m₀ m₁ : ValMask)
  deriving DecidableEq

def ValMask.Holds : ValMask → HLLC.Val → HLLC.Val → Prop
  | .eq, v₀, v₁ => v₀ = v₁
  | .any, _, _ => True
  | .bound, _, _ => False
  | .pair m₀ m₁, .pair a₀ b₀, .pair a₁ b₁ => m₀.Holds a₀ a₁ ∧ m₁.Holds b₀ b₁
  | .pair _ _, _, _ => True
  | .sum m₀ _, .inl a₀, .inl a₁ => m₀.Holds a₀ a₁
  | .sum _ m₁, .inr b₀, .inr b₁ => m₁.Holds b₀ b₁
  | .sum _ _, _, _ => True

theorem ValMask.Holds.symm {m : ValMask} {v₀ v₁ : HLLC.Val} (h : m.Holds v₀ v₁) : m.Holds v₁ v₀ := by
  induction m generalizing v₀ v₁ with
  | eq => exact Eq.symm h
  | any => trivial
  | bound => cases h
  | pair m₀ m₁ ih₀ ih₁ =>
    cases v₀ <;> cases v₁ <;> try trivial
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  | sum m₀ m₁ ih₀ ih₁ =>
    cases v₀ <;> cases v₁ <;> try trivial
    · exact ih₀ h
    · exact ih₁ h

theorem ValMask.Holds.of_eq : ∀ (m : ValMask), m ≠ .bound →
    (∀ m₀ m₁, m = .pair m₀ m₁ → False) → (∀ m₀ m₁, m = .sum m₀ m₁ → False) →
    ∀ {v₀ v₁ : HLLC.Val}, v₀ = v₁ → m.Holds v₀ v₁
  | .eq, _, _, _, _, _, rfl => rfl
  | .any, _, _, _, _, _, _ => trivial
  | .bound, h, _, _, _, _, _ => False.elim (h rfl)
  | .pair _ _, _, h, _, _, _, _ => False.elim (h _ _ rfl)
  | .sum _ _, _, _, h, _, _, _ => False.elim (h _ _ rfl)

/-- Paired binder environment: an entry `(x₀, x₁, τ, m)` relates the left variable `x₀` with the right
    variable `x₁` at type `τ` under mask `m` (the two sides may use different binder names). -/
abbrev MaskTyEnv := List (Var × Var × HLLC.Ty × ValMask)

def MaskTyEnv.lookupLeftIdx? : MaskTyEnv → Var → Option (Nat × HLLC.Ty × ValMask)
  | [], _ => none
  | (y₀, _, τ, m) :: rest, x =>
      if y₀ == x then some (0, τ, m) else (lookupLeftIdx? rest x).map fun p => (p.1 + 1, p.2)

def MaskTyEnv.lookupRightIdx? : MaskTyEnv → Var → Option (Nat × HLLC.Ty × ValMask)
  | [], _ => none
  | (_, y₁, τ, m) :: rest, x =>
      if y₁ == x then some (0, τ, m) else (lookupRightIdx? rest x).map fun p => (p.1 + 1, p.2)

/-- `x₀` (left) and `x₁` (right) are bound by the *same* (innermost) entry of `Δ`. -/
def MaskTyEnv.RelVar (Δ : MaskTyEnv) (x₀ x₁ : Var) (τ : HLLC.Ty) (m : ValMask) : Prop :=
  ∃ k, MaskTyEnv.lookupLeftIdx? Δ x₀ = some (k, τ, m) ∧ MaskTyEnv.lookupRightIdx? Δ x₁ = some (k, τ, m)

def MaskTyEnv.swap (Δ : MaskTyEnv) : MaskTyEnv :=
  Δ.map fun e => (e.2.1, e.1, e.2.2)

def MaskTyEnv.toLeftTyEnv (Δ : MaskTyEnv) : HLLC.TyEnv :=
  Δ.map fun e => (e.1, e.2.2.1)

abbrev MaskTyEnv.toTyEnv := MaskTyEnv.toLeftTyEnv

/-- Left-variable lookup (ignoring the right binder names). -/
def MaskTyEnv.lookup? : MaskTyEnv → Var → Option (HLLC.Ty × ValMask)
  | [], _ => none
  | (y, _, tm) :: rest, x => if y == x then some tm else MaskTyEnv.lookup? rest x

/-- Every entry binds the same variable on both sides. -/
def MaskTyEnv.AllDiag (Δ : MaskTyEnv) : Prop := ∀ e ∈ Δ, e.1 = e.2.1

@[simp] theorem MaskTyEnv.swap_nil : MaskTyEnv.swap [] = [] := rfl

@[simp] theorem MaskTyEnv.swap_cons (x₀ x₁ : Var) (τ : HLLC.Ty) (m : ValMask) (Δ : MaskTyEnv) :
    MaskTyEnv.swap ((x₀, x₁, τ, m) :: Δ) = (x₁, x₀, τ, m) :: Δ.swap := rfl

@[simp] theorem MaskTyEnv.swap_swap (Δ : MaskTyEnv) : Δ.swap.swap = Δ := by
  induction Δ with
  | nil => rfl
  | cons e Δ ih => obtain ⟨x₀, x₁, τ, m⟩ := e; rw [MaskTyEnv.swap_cons, MaskTyEnv.swap_cons, ih]

@[simp] theorem MaskTyEnv.lookup?_nil (x : Var) : MaskTyEnv.lookup? [] x = none := rfl

@[simp] theorem MaskTyEnv.lookup?_cons_self (x z : Var) (tm : HLLC.Ty × ValMask) (Δ : MaskTyEnv) :
    MaskTyEnv.lookup? ((x, z, tm) :: Δ) x = some tm := by simp [MaskTyEnv.lookup?]

theorem MaskTyEnv.lookup?_cons_ne {x y z : Var} {tm : HLLC.Ty × ValMask} {Δ : MaskTyEnv} (hne : y ≠ x) :
    MaskTyEnv.lookup? ((y, z, tm) :: Δ) x = MaskTyEnv.lookup? Δ x := by
  simp [MaskTyEnv.lookup?, beq_false_of_ne hne]

@[simp] theorem MaskTyEnv.lookupLeftIdx?_cons_self (x z : Var) (τ : HLLC.Ty) (m : ValMask) (Δ : MaskTyEnv) :
    MaskTyEnv.lookupLeftIdx? ((x, z, τ, m) :: Δ) x = some (0, τ, m) := by simp [MaskTyEnv.lookupLeftIdx?]

theorem MaskTyEnv.lookupLeftIdx?_cons_ne {x y z : Var} {τ : HLLC.Ty} {m : ValMask} {Δ : MaskTyEnv}
    (hne : y ≠ x) : MaskTyEnv.lookupLeftIdx? ((y, z, τ, m) :: Δ) x =
      (MaskTyEnv.lookupLeftIdx? Δ x).map fun p => (p.1 + 1, p.2) := by
  simp only [MaskTyEnv.lookupLeftIdx?, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]

@[simp] theorem MaskTyEnv.lookupRightIdx?_cons_self (x z : Var) (τ : HLLC.Ty) (m : ValMask) (Δ : MaskTyEnv) :
    MaskTyEnv.lookupRightIdx? ((z, x, τ, m) :: Δ) x = some (0, τ, m) := by simp [MaskTyEnv.lookupRightIdx?]

theorem MaskTyEnv.lookupRightIdx?_cons_ne {x y z : Var} {τ : HLLC.Ty} {m : ValMask} {Δ : MaskTyEnv}
    (hne : y ≠ x) : MaskTyEnv.lookupRightIdx? ((z, y, τ, m) :: Δ) x =
      (MaskTyEnv.lookupRightIdx? Δ x).map fun p => (p.1 + 1, p.2) := by
  simp only [MaskTyEnv.lookupRightIdx?, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]

theorem MaskTyEnv.lookupLeftIdx?_swap (Δ : MaskTyEnv) (x : Var) :
    MaskTyEnv.lookupLeftIdx? Δ.swap x = MaskTyEnv.lookupRightIdx? Δ x := by
  induction Δ with
  | nil => rfl
  | cons e Δ ih =>
    obtain ⟨x₀, x₁, τ, m⟩ := e
    simp only [MaskTyEnv.swap_cons, MaskTyEnv.lookupLeftIdx?, MaskTyEnv.lookupRightIdx?, ih]

theorem MaskTyEnv.lookupRightIdx?_swap (Δ : MaskTyEnv) (x : Var) :
    MaskTyEnv.lookupRightIdx? Δ.swap x = MaskTyEnv.lookupLeftIdx? Δ x := by
  induction Δ with
  | nil => rfl
  | cons e Δ ih =>
    obtain ⟨x₀, x₁, τ, m⟩ := e
    simp only [MaskTyEnv.swap_cons, MaskTyEnv.lookupLeftIdx?, MaskTyEnv.lookupRightIdx?, ih]

theorem MaskTyEnv.map_succ_eq_some {o : Option (Nat × HLLC.Ty × ValMask)} {k : Nat} {τ : HLLC.Ty}
    {m : ValMask} :
    o.map (fun p => (p.1 + 1, p.2)) = some (k, τ, m) ↔ ∃ k', k = k' + 1 ∧ o = some (k', τ, m) := by
  cases o with
  | none => simp
  | some p =>
    obtain ⟨k', τ', m'⟩ := p
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨k', rfl, rfl, rfl, rfl⟩
    · rintro ⟨k'', rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

theorem MaskTyEnv.relVar_nil {x₀ x₁ : Var} {τ : HLLC.Ty} {m : ValMask} : ¬ MaskTyEnv.RelVar [] x₀ x₁ τ m := by
  rintro ⟨_, h, _⟩; cases h

theorem MaskTyEnv.relVar_cons {z₀ z₁ : Var} {τ' : HLLC.Ty} {m' : ValMask} {Δ : MaskTyEnv}
    {x₀ x₁ : Var} {τ : HLLC.Ty} {m : ValMask} :
    MaskTyEnv.RelVar ((z₀, z₁, τ', m') :: Δ) x₀ x₁ τ m ↔
      (z₀ = x₀ ∧ z₁ = x₁ ∧ τ' = τ ∧ m' = m) ∨ (z₀ ≠ x₀ ∧ z₁ ≠ x₁ ∧ MaskTyEnv.RelVar Δ x₀ x₁ τ m) := by
  constructor
  · rintro ⟨k, hl, hr⟩
    by_cases h₀ : z₀ = x₀
    · subst h₀
      rw [MaskTyEnv.lookupLeftIdx?_cons_self] at hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      by_cases h₁ : z₁ = x₁
      · exact .inl ⟨rfl, h₁, rfl, rfl⟩
      · rw [MaskTyEnv.lookupRightIdx?_cons_ne h₁, MaskTyEnv.map_succ_eq_some] at hr
        obtain ⟨k', hk, _⟩ := hr; omega
    · rw [MaskTyEnv.lookupLeftIdx?_cons_ne h₀, MaskTyEnv.map_succ_eq_some] at hl
      obtain ⟨k', rfl, hl'⟩ := hl
      by_cases h₁ : z₁ = x₁
      · subst h₁
        rw [MaskTyEnv.lookupRightIdx?_cons_self] at hr
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        omega
      · rw [MaskTyEnv.lookupRightIdx?_cons_ne h₁, MaskTyEnv.map_succ_eq_some] at hr
        obtain ⟨k'', hk, hr'⟩ := hr
        obtain rfl : k' = k'' := by omega
        exact .inr ⟨h₀, h₁, k', hl', hr'⟩
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨h₀, h₁, k, hl, hr⟩)
    · exact ⟨0, MaskTyEnv.lookupLeftIdx?_cons_self _ _ _ _ _, MaskTyEnv.lookupRightIdx?_cons_self _ _ _ _ _⟩
    · exact ⟨k + 1, by rw [MaskTyEnv.lookupLeftIdx?_cons_ne h₀, hl]; rfl,
        by rw [MaskTyEnv.lookupRightIdx?_cons_ne h₁, hr]; rfl⟩

theorem MaskTyEnv.RelVar.swap {Δ : MaskTyEnv} {x₀ x₁ : Var} {τ : HLLC.Ty} {m : ValMask}
    (h : MaskTyEnv.RelVar Δ x₀ x₁ τ m) : MaskTyEnv.RelVar Δ.swap x₁ x₀ τ m := by
  obtain ⟨k, h₀, h₁⟩ := h
  exact ⟨k, by rw [MaskTyEnv.lookupLeftIdx?_swap]; exact h₁, by rw [MaskTyEnv.lookupRightIdx?_swap]; exact h₀⟩

theorem MaskTyEnv.AllDiag.tail {e : Var × Var × HLLC.Ty × ValMask} {Δ : MaskTyEnv}
    (hd : MaskTyEnv.AllDiag (e :: Δ)) : MaskTyEnv.AllDiag Δ :=
  fun e' he' => hd e' (List.mem_cons_of_mem _ he')

theorem MaskTyEnv.relVar_of_lookup?_diag {Δ : MaskTyEnv} (hd : MaskTyEnv.AllDiag Δ) {x : Var}
    {τ : HLLC.Ty} {m : ValMask} (h : MaskTyEnv.lookup? Δ x = some (τ, m)) : MaskTyEnv.RelVar Δ x x τ m := by
  induction Δ with
  | nil => cases h
  | cons e Δ ih =>
    obtain ⟨y, y', τ', m'⟩ := e
    obtain rfl : y = y' := hd _ List.mem_cons_self
    by_cases hyx : y = x
    · subst hyx
      rw [MaskTyEnv.lookup?_cons_self] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact MaskTyEnv.relVar_cons.mpr (.inl ⟨rfl, rfl, rfl, rfl⟩)
    · rw [MaskTyEnv.lookup?_cons_ne hyx] at h
      exact MaskTyEnv.relVar_cons.mpr (.inr ⟨hyx, hyx, ih hd.tail h⟩)

theorem MaskTyEnv.RelVar.diag {Δ : MaskTyEnv} (hd : MaskTyEnv.AllDiag Δ) {x₀ x₁ : Var} {τ : HLLC.Ty}
    {m : ValMask} (h : MaskTyEnv.RelVar Δ x₀ x₁ τ m) : x₀ = x₁ ∧ MaskTyEnv.lookup? Δ x₀ = some (τ, m) := by
  induction Δ with
  | nil => exact absurd h MaskTyEnv.relVar_nil
  | cons e Δ ih =>
    obtain ⟨y, y', τ', m'⟩ := e
    obtain rfl : y = y' := hd _ List.mem_cons_self
    rcases MaskTyEnv.relVar_cons.mp h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨h₀, _, h'⟩
    · exact ⟨rfl, MaskTyEnv.lookup?_cons_self _ _ _ _⟩
    · obtain ⟨rfl, hlk⟩ := ih hd.tail h'
      exact ⟨rfl, (MaskTyEnv.lookup?_cons_ne h₀).trans hlk⟩

def GenEnvSim (prog : HLLC.Prog) (Δ Δ' : MaskTyEnv) (ρ₀ ρ₁ : HLLCEnv) : Prop :=
  ∀ x₀ x₁ τ m, MaskTyEnv.RelVar Δ x₀ x₁ τ m →
    (ρ₀.lookup? x₀ = none ∧ ρ₁.lookup? x₁ = none ∧ MaskTyEnv.RelVar Δ' x₀ x₁ τ m) ∨
    (∃ w₀ w₁, ρ₀.lookup? x₀ = some w₀ ∧ ρ₁.lookup? x₁ = some w₁ ∧ ProgValRel prog τ w₀ w₁ ∧ m.Holds w₀ w₁)

theorem GenEnvSim.erase_cons {prog} {Δ Δ' : MaskTyEnv} {ρ₀ ρ₁ : HLLCEnv} (z₀ z₁ : Var) (τ₁ : HLLC.Ty)
    (m₁ : ValMask) (h : GenEnvSim prog Δ Δ' ρ₀ ρ₁) :
    GenEnvSim prog ((z₀, z₁, τ₁, m₁) :: Δ) ((z₀, z₁, τ₁, m₁) :: Δ') (ρ₀.erase z₀) (ρ₁.erase z₁) := by
  intro x₀ x₁ τ m hrel
  rcases MaskTyEnv.relVar_cons.mp hrel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨h₀, h₁, hrel'⟩
  · exact .inl ⟨by simp, by simp, MaskTyEnv.relVar_cons.mpr (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · have h₀' : x₀ ≠ z₀ := Ne.symm h₀
    have h₁' : x₁ ≠ z₁ := Ne.symm h₁
    rcases h x₀ x₁ τ m hrel' with ⟨hn₀, hn₁, hrel''⟩ | ⟨w₀, w₁, hs₀, hs₁, hr, hm⟩
    · exact .inl ⟨by rw [HLLCEnv.lookup?_erase]; simp [h₀', hn₀],
        by rw [HLLCEnv.lookup?_erase]; simp [h₁', hn₁], MaskTyEnv.relVar_cons.mpr (.inr ⟨h₀, h₁, hrel''⟩)⟩
    · exact .inr ⟨w₀, w₁, by rw [HLLCEnv.lookup?_erase]; simp [h₀', hs₀],
        by rw [HLLCEnv.lookup?_erase]; simp [h₁', hs₁], hr, hm⟩

theorem GenEnvSim.single {prog} {Δ : MaskTyEnv} (x₀ x₁ : Var) {τ₁ : HLLC.Ty} {m₁ : ValMask} {w₀ w₁ : HLLC.Val}
    (hr : ProgValRel prog τ₁ w₀ w₁) (hm : m₁.Holds w₀ w₁) :
    GenEnvSim prog ((x₀, x₁, τ₁, m₁) :: Δ) Δ [(x₀, w₀)] [(x₁, w₁)] := by
  intro y₀ y₁ τ m hrel
  rcases MaskTyEnv.relVar_cons.mp hrel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨h₀, h₁, hrel'⟩
  · exact .inr ⟨w₀, w₁, by simp [HLLCEnv.lookup?], by simp [HLLCEnv.lookup?], hr, hm⟩
  · exact .inl ⟨by simp [HLLCEnv.lookup?, h₀], by simp [HLLCEnv.lookup?, h₁], hrel'⟩

structure LamSimSpec (prog : HLLC.Prog)
    (LB : MaskTyEnv → HLLC.Expr → HLLC.Expr → HLLC.Ty → Prop) : Prop where
  symm : ∀ {Δ b₀ b₁ τ}, LB Δ b₀ b₁ τ → LB Δ.swap b₁ b₀ τ
  substMany : ∀ {Δ Δ' b₀ b₁ τ ρ₀ ρ₁}, LB Δ b₀ b₁ τ → GenEnvSim prog Δ Δ' ρ₀ ρ₁ →
    LB Δ' (b₀.substMany ρ₀) (b₁.substMany ρ₁) τ
  eval_lam : ∀ {x₀ x₁ b₀ b₁ τ_arg τ_ret}, LB [(x₀, x₁, τ_arg, .eq)] b₀ b₁ τ_ret →
    ProgValRel prog (.fn τ_arg τ_ret) (.lam x₀ b₀) (.lam x₁ b₁)

def ValMask.Sub (m m' : ValMask) : Prop :=
  ∀ v₀ v₁, m.Holds v₀ v₁ → m'.Holds v₀ v₁

theorem ValMask.Sub.refl (m : ValMask) : m.Sub m := fun _ _ h => h
theorem ValMask.Sub.trans {m₀ m₁ m₂ : ValMask} (h₀ : m₀.Sub m₁) (h₁ : m₁.Sub m₂) : m₀.Sub m₂ :=
  fun v₀ v₁ h => h₁ v₀ v₁ (h₀ v₀ v₁ h)
theorem ValMask.Sub.any (m : ValMask) : m.Sub .any := fun _ _ _ => trivial
theorem ValMask.Sub.eq_sum : ValMask.Sub .eq (.sum .eq .eq) := by
  intro v₀ v₁ h; subst h; cases v₀ <;> trivial
theorem ValMask.Sub.sum_right {m_acc m m' : ValMask} (h : m.Sub m') :
    (ValMask.sum m_acc m).Sub (.sum m_acc m') := by
  intro v₀ v₁ hs
  cases v₀ with
  | inl a₀ => cases v₁ with | inl a₁ => exact hs | lit _ | pair _ _ | inr _ | lam _ _ => trivial
  | inr b₀ => cases v₁ with | inr b₁ => exact h _ _ hs | lit _ | pair _ _ | inl _ | lam _ _ => trivial
  | lit _ | pair _ _ | lam _ _ => trivial

mutual
  inductive ClosedSim (prog : HLLC.Prog)
      (LB : MaskTyEnv → HLLC.Expr → HLLC.Expr → HLLC.Ty → Prop) :
      MaskTyEnv → HLLC.Expr → HLLC.Expr → HLLC.Ty → ValMask → Prop where
    | val {Δ v₀ v₁ τ m} : ProgValRel prog τ v₀ v₁ → m.Holds v₀ v₁ → ClosedSim prog LB Δ (.val v₀) (.val v₁) τ m
    | var {Δ x₀ x₁ τ m₀ m} : MaskTyEnv.RelVar Δ x₀ x₁ τ m₀ → m₀.Sub m →
        ClosedSim prog LB Δ (.var x₀) (.var x₁) τ m
    | panic {Δ τ m} : ClosedSim prog LB Δ .panic .panic τ m
    | unop {Δ op e₀ e₁ τ_in τ_out m} :
        ClosedSim prog LB Δ e₀ e₁ τ_in .any → HLLC.UnOpHasType op τ_in τ_out → ValMask.Sub .eq m →
        ClosedSim prog LB Δ (.unop op e₀) (.unop op e₁) τ_out m
    | binop {Δ op a₀ a₁ b₀ b₁ τ₀ τ₁ τ_out m} :
        ClosedSim prog LB Δ a₀ a₁ τ₀ .any → ClosedSim prog LB Δ b₀ b₁ τ₁ .any →
        HLLC.BinOpHasType op τ₀ τ₁ τ_out → ValMask.Sub .eq m →
        ClosedSim prog LB Δ (.binop op a₀ b₀) (.binop op a₁ b₁) τ_out m
    | pair {Δ a₀ a₁ b₀ b₁ τ₀ τ₁ m₀ m₁ m} :
        ClosedSim prog LB Δ a₀ a₁ τ₀ m₀ → ClosedSim prog LB Δ b₀ b₁ τ₁ m₁ →
        (∀ x₀ x₁ y₀ y₁, m₀.Holds x₀ x₁ → m₁.Holds y₀ y₁ → m.Holds (.pair x₀ y₀) (.pair x₁ y₁)) →
        ClosedSim prog LB Δ (.pair a₀ b₀) (.pair a₁ b₁) (.pair τ₀ τ₁) m
    | fst {Δ e₀ e₁ τ₀ τ₁ m₀ m} :
        ClosedSim prog LB Δ e₀ e₁ (.pair τ₀ τ₁) (.pair m₀ .any) → m₀.Sub m →
        ClosedSim prog LB Δ (.fst e₀) (.fst e₁) τ₀ m
    | snd {Δ e₀ e₁ τ₀ τ₁ m₁ m} :
        ClosedSim prog LB Δ e₀ e₁ (.pair τ₀ τ₁) (.pair .any m₁) → m₁.Sub m →
        ClosedSim prog LB Δ (.snd e₀) (.snd e₁) τ₁ m
    | inl {Δ e₀ e₁ τ₀ τ₁ m₀ m} :
        ClosedSim prog LB Δ e₀ e₁ τ₀ m₀ →
        (∀ x₀ x₁, m₀.Holds x₀ x₁ → m.Holds (.inl x₀) (.inl x₁)) →
        ClosedSim prog LB Δ (.inl e₀) (.inl e₁) (.sum τ₀ τ₁) m
    | inr {Δ e₀ e₁ τ₀ τ₁ m₁ m} :
        ClosedSim prog LB Δ e₀ e₁ τ₁ m₁ →
        (∀ y₀ y₁, m₁.Holds y₀ y₁ → m.Holds (.inr y₀) (.inr y₁)) →
        ClosedSim prog LB Δ (.inr e₀) (.inr e₁) (.sum τ₀ τ₁) m
    | ite {Δ c₀ c₁ t₀ t₁ e₀ e₁ τ m} :
        ClosedSim prog LB Δ c₀ c₁ .bool .any → ClosedSim prog LB Δ t₀ t₁ τ m → ClosedSim prog LB Δ e₀ e₁ τ m →
        ClosedSim prog LB Δ (.ite c₀ t₀ e₀) (.ite c₁ t₁ e₁) τ m
    | letIn {Δ x₀ x₁ a₀ a₁ b₀ b₁ τ₁ τ₂ m₁ m} :
        ClosedSim prog LB Δ a₀ a₁ τ₁ m₁ → ClosedSim prog LB ((x₀, x₁, τ₁, m₁) :: Δ) b₀ b₁ τ₂ m →
        ClosedSim prog LB Δ (.letIn x₀ a₀ b₀) (.letIn x₁ a₁ b₁) τ₂ m
    | matchSum {Δ s₀ s₁ x₀ x₁ y₀ y₁ l₀ l₁ r₀ r₁ τ₀ τ₁ τ m₀ m₁ m} :
        ClosedSim prog LB Δ s₀ s₁ (.sum τ₀ τ₁) (.sum m₀ m₁) →
        ClosedSim prog LB ((x₀, x₁, τ₀, m₀) :: Δ) l₀ l₁ τ m →
        ClosedSim prog LB ((y₀, y₁, τ₁, m₁) :: Δ) r₀ r₁ τ m →
        ClosedSim prog LB Δ (.matchSum s₀ x₀ l₀ y₀ r₀) (.matchSum s₁ x₁ l₁ y₁ r₁) τ m
    | loop {Δ init₀ init₁ x₀ x₁ body₀ body₁ τ_acc τ_out m_acc m} :
        ClosedSim prog LB Δ init₀ init₁ τ_acc m_acc →
        ClosedSim prog LB ((x₀, x₁, τ_acc, m_acc) :: Δ) body₀ body₁ (.sum τ_acc τ_out) (.sum m_acc m) →
        ClosedSim prog LB Δ (.loop init₀ x₀ body₀) (.loop init₁ x₁ body₁) τ_out m
    | app {Δ ef₀ ef₁ ea₀ ea₁ τ_arg τ_ret m} :
        ClosedSim prog LB Δ ef₀ ef₁ (.fn τ_arg τ_ret) .any →
        ClosedSim prog LB Δ ea₀ ea₁ τ_arg .eq →
        ValMask.Sub .eq m →
        ClosedSim prog LB Δ (.app ef₀ ea₀) (.app ef₁ ea₁) τ_ret m
    | lam {Δ x₀ x₁ b₀ b₁ τ_arg τ_ret m} :
        LB ((x₀, x₁, τ_arg, .eq) :: Δ) b₀ b₁ τ_ret → ValMask.Sub .any m →
        ClosedSim prog LB Δ (.lam x₀ b₀) (.lam x₁ b₁) (.fn τ_arg τ_ret) m
    | call {Δ fn args₀ args₁ paramTys fd m} :
        prog.findFun? fn = some fd → fd.params.map Prod.snd = paramTys →
        (∀ vs k v, List.Forall₂ (fun τ w => ProgValRel prog τ w w) paramTys vs →
          HLLC.StepEval prog k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (.val v) → ProgValRel prog fd.retTy v v) →
        ClosedSimArgs prog LB Δ args₀ args₁ paramTys → ValMask.Sub .eq m →
        ClosedSim prog LB Δ (.call fn args₀) (.call fn args₁) fd.retTy m

  inductive ClosedSimArgs (prog : HLLC.Prog)
      (LB : MaskTyEnv → HLLC.Expr → HLLC.Expr → HLLC.Ty → Prop) :
      MaskTyEnv → List HLLC.Expr → List HLLC.Expr → List HLLC.Ty → Prop where
    | nil {Δ} : ClosedSimArgs prog LB Δ [] [] []
    | cons {Δ e₀ e₁ es₀ es₁ τ τs} :
        ClosedSim prog LB Δ e₀ e₁ τ .eq → ClosedSimArgs prog LB Δ es₀ es₁ τs →
        ClosedSimArgs prog LB Δ (e₀ :: es₀) (e₁ :: es₁) (τ :: τs)
end

mutual
  theorem ClosedSim.symm {prog LB} (hLB : LamSimSpec prog LB)
      {Δ e₀ e₁ τ m} (h : ClosedSim prog LB Δ e₀ e₁ τ m) : ClosedSim prog LB Δ.swap e₁ e₀ τ m := by
    cases h with
    | val hr hm => exact .val (ProgValRel.symm hr) hm.symm
    | var hlk hs => exact .var hlk.swap hs
    | panic => exact .panic
    | unop he hop hs => exact .unop (he.symm hLB) hop hs
    | binop ha hb hop hs => exact .binop (ha.symm hLB) (hb.symm hLB) hop hs
    | pair ha hb hs => exact .pair (ha.symm hLB) (hb.symm hLB) hs
    | fst he hs => exact .fst (he.symm hLB) hs
    | snd he hs => exact .snd (he.symm hLB) hs
    | inl he hs => exact .inl (he.symm hLB) hs
    | inr he hs => exact .inr (he.symm hLB) hs
    | ite hc ht he => exact .ite (hc.symm hLB) (ht.symm hLB) (he.symm hLB)
    | letIn ha hb => exact .letIn (ha.symm hLB) (hb.symm hLB)
    | matchSum hs hl hr => exact .matchSum (hs.symm hLB) (hl.symm hLB) (hr.symm hLB)
    | loop hi hb => exact .loop (hi.symm hLB) (hb.symm hLB)
    | app hf ha hs => exact .app (hf.symm hLB) (ha.symm hLB) hs
    | lam hb hs => exact .lam (hLB.symm hb) hs
    | call hf hp hret ha hs => exact .call hf hp hret (ha.symm hLB) hs

  theorem ClosedSimArgs.symm {prog LB} (hLB : LamSimSpec prog LB)
      {Δ es₀ es₁ τs} (h : ClosedSimArgs prog LB Δ es₀ es₁ τs) :
      ClosedSimArgs prog LB Δ.swap es₁ es₀ τs := by
    cases h with
    | nil => exact .nil
    | cons he hes => exact .cons (he.symm hLB) (hes.symm hLB)
end

theorem ClosedSim.mono_mask {prog LB Δ e₀ e₁ τ m m'}
    (h : ClosedSim prog LB Δ e₀ e₁ τ m) (hsub : m.Sub m') : ClosedSim prog LB Δ e₀ e₁ τ m' := by
  cases h with
  | val hr hm => exact .val hr (hsub _ _ hm)
  | var hlk hs => exact .var hlk (hs.trans hsub)
  | panic => exact .panic
  | unop he hop hs => exact .unop he hop (hs.trans hsub)
  | binop ha hb hop hs => exact .binop ha hb hop (hs.trans hsub)
  | pair ha hb hs => exact .pair ha hb (fun x₀ x₁ y₀ y₁ h₀ h₁ => hsub _ _ (hs x₀ x₁ y₀ y₁ h₀ h₁))
  | fst he hs => exact .fst he (hs.trans hsub)
  | snd he hs => exact .snd he (hs.trans hsub)
  | inl he hs => exact .inl he (fun x₀ x₁ h₀ => hsub _ _ (hs x₀ x₁ h₀))
  | inr he hs => exact .inr he (fun y₀ y₁ h₁ => hsub _ _ (hs y₀ y₁ h₁))
  | ite hc ht he => exact .ite hc (ht.mono_mask hsub) (he.mono_mask hsub)
  | letIn ha hb => exact .letIn ha (hb.mono_mask hsub)
  | matchSum hs hl hr => exact .matchSum hs (hl.mono_mask hsub) (hr.mono_mask hsub)
  | loop hi hb => exact .loop hi (hb.mono_mask hsub.sum_right)
  | app hf ha hs => exact .app hf ha (hs.trans hsub)
  | lam hb hs => exact .lam hb (hs.trans hsub)
  | call hf hp hret ha hs => exact .call hf hp hret ha (hs.trans hsub)

mutual
  theorem ClosedSim.substMany {prog LB} (hLB : LamSimSpec prog LB)
      {Δ Δ' e₀ e₁ τ m ρ₀ ρ₁} (h : ClosedSim prog LB Δ e₀ e₁ τ m)
      (hρ : GenEnvSim prog Δ Δ' ρ₀ ρ₁) :
      ClosedSim prog LB Δ' (e₀.substMany ρ₀) (e₁.substMany ρ₁) τ m := by
    cases h with
    | val hr hm => simp only [Expr.substMany_val]; exact .val hr hm
    | var hlk hs =>
      rcases hρ _ _ _ _ hlk with ⟨hn₀, hn₁, hlk'⟩ | ⟨w₀, w₁, hs₀, hs₁, hr, hm⟩
      · rw [Expr.substMany_var_of_lookup?_none hn₀, Expr.substMany_var_of_lookup?_none hn₁]; exact .var hlk' hs
      · rw [Expr.substMany_var_of_lookup?_some hs₀, Expr.substMany_var_of_lookup?_some hs₁]; exact .val hr (hs _ _ hm)
    | panic => simp only [Expr.substMany_panic]; exact .panic
    | unop he hop hs => simp only [Expr.substMany_unop]; exact .unop (he.substMany hLB hρ) hop hs
    | binop ha hb hop hs =>
      simp only [Expr.substMany_binop]; exact .binop (ha.substMany hLB hρ) (hb.substMany hLB hρ) hop hs
    | pair ha hb hs => simp only [Expr.substMany_pair]; exact .pair (ha.substMany hLB hρ) (hb.substMany hLB hρ) hs
    | fst he hs => simp only [Expr.substMany_fst]; exact .fst (he.substMany hLB hρ) hs
    | snd he hs => simp only [Expr.substMany_snd]; exact .snd (he.substMany hLB hρ) hs
    | inl he hs => simp only [Expr.substMany_inl]; exact .inl (he.substMany hLB hρ) hs
    | inr he hs => simp only [Expr.substMany_inr]; exact .inr (he.substMany hLB hρ) hs
    | ite hc ht he =>
      simp only [Expr.substMany_ite]; exact .ite (hc.substMany hLB hρ) (ht.substMany hLB hρ) (he.substMany hLB hρ)
    | letIn ha hb =>
      simp only [Expr.substMany_letIn]; exact .letIn (ha.substMany hLB hρ) (hb.substMany hLB (hρ.erase_cons _ _ _ _))
    | matchSum hs hl hr =>
      simp only [Expr.substMany_matchSum]; exact .matchSum (hs.substMany hLB hρ)
        (hl.substMany hLB (hρ.erase_cons _ _ _ _)) (hr.substMany hLB (hρ.erase_cons _ _ _ _))
    | loop hi hb =>
      simp only [Expr.substMany_loop]; exact .loop (hi.substMany hLB hρ) (hb.substMany hLB (hρ.erase_cons _ _ _ _))
    | app hf ha hs => simp only [Expr.substMany_app]; exact .app (hf.substMany hLB hρ) (ha.substMany hLB hρ) hs
    | lam hb hs => simp only [Expr.substMany_lam]; exact .lam (hLB.substMany hb (hρ.erase_cons _ _ _ _)) hs
    | call hf hp hret ha hs =>
      simp only [Expr.substMany_call]; exact .call hf hp hret (ha.substMany hLB hρ) hs

  theorem ClosedSimArgs.substMany {prog LB} (hLB : LamSimSpec prog LB)
      {Δ Δ' es₀ es₁ τs ρ₀ ρ₁} (h : ClosedSimArgs prog LB Δ es₀ es₁ τs) (hρ : GenEnvSim prog Δ Δ' ρ₀ ρ₁) :
      ClosedSimArgs prog LB Δ' (es₀.map fun e => e.substMany ρ₀) (es₁.map fun e => e.substMany ρ₁) τs := by
    cases h with | nil => exact .nil | cons he hes => exact .cons (he.substMany hLB hρ) (hes.substMany hLB hρ)
end

theorem ClosedSim.subst {prog LB} (hLB : LamSimSpec prog LB)
    {Δ x₀ x₁ τ₁ m₁ e₀ e₁ τ m w₀ w₁} (h : ClosedSim prog LB ((x₀, x₁, τ₁, m₁) :: Δ) e₀ e₁ τ m)
    (hr : ProgValRel prog τ₁ w₀ w₁) (hm : m₁.Holds w₀ w₁) :
    ClosedSim prog LB Δ (e₀.subst x₀ w₀) (e₁.subst x₁ w₁) τ m :=
  h.substMany hLB (GenEnvSim.single x₀ x₁ hr hm)

def ClosedSimRes (prog : HLLC.Prog) (τ : HLLC.Ty) (m : ValMask) :
    HLLC.Result → HLLC.Result → Prop
  | .val v₀, .val v₁ => ProgValRel prog τ v₀ v₁ ∧ m.Holds v₀ v₁
  | .panic, .panic => True
  | _, _ => False

theorem ClosedSimRes.val_inv {prog τ m v₀ res₁} (hr : ClosedSimRes prog τ m (.val v₀) res₁) :
    ∃ v₁, res₁ = .val v₁ ∧ ProgValRel prog τ v₀ v₁ ∧ m.Holds v₀ v₁ := by
  cases res₁ with | val v₁ => exact ⟨v₁, rfl, hr⟩ | panic => cases hr | div => cases hr

theorem ClosedSimRes.eq_panic_of_abort {prog τ m res₀ res₁}
    (hr : ClosedSimRes prog τ m res₀ res₁) (hab : res₀.isAbort) (hne : res₀ ≠ .div) :
    res₀ = .panic ∧ res₁ = .panic := by
  cases res₀ with
  | val _ => cases hab
  | div => exact False.elim (hne rfl)
  | panic => cases res₁ with | panic => exact ⟨rfl, rfl⟩ | val _ => cases hr | div => cases hr

theorem ClosedSimRes.ne_div_right {prog τ m res₀ res₁} (hr : ClosedSimRes prog τ m res₀ res₁) :
    res₁ ≠ .div := by rintro rfl; cases res₀ <;> cases hr

private theorem ClosedSimArgs.stepEval_val_eq {prog LB} {n args₀ args₁ τs vs₀}
    (ha : ClosedSimArgs prog LB [] args₀ args₁ τs)
    (hargs : HLLC.StepEvalArgs prog (n + 1) args₀ (.inr vs₀))
    (ih : ∀ e₀ ∈ args₀, ∀ e₁ τ res₀, ClosedSim prog LB [] e₀ e₁ τ .eq →
      HLLC.StepEval prog (n + 1) e₀ res₀ → res₀ ≠ .div →
      ∃ m₁ res₁, HLLC.StepEval prog (m₁ + 1) e₁ res₁ ∧ ClosedSimRes prog τ .eq res₀ res₁) :
    List.Forall₂ (fun τ w => ProgValRel prog τ w w) τs vs₀ ∧ ∃ m₁, HLLC.StepEvalArgs prog (m₁ + 1) args₁ (.inr vs₀) := by
  induction args₀ generalizing args₁ τs vs₀ with
  | nil => cases ha; cases hargs with | nil _ => exact ⟨.nil, 0, .nil 0⟩
  | cons e₀ es₀ ihes =>
    cases ha with | cons he hes => cases hargs with | consVal he₀ hes₀ =>
      obtain ⟨m₁, res₁, he₁, hr₁⟩ := ih _ List.mem_cons_self _ _ _ he he₀ nofun
      obtain ⟨v₁, rfl, hv₁, hmeq⟩ := hr₁.val_inv
      cases hmeq
      obtain ⟨hvs, m₂, hes₁⟩ := ihes hes hes₀ (fun e hm => ih e (List.mem_cons_of_mem _ hm))
      exact ⟨.cons hv₁ hvs, m₁ + m₂ + 1, .consVal (HLLC.StepEval.mono_fuel (by omega) he₁ nofun)
        (HLLC.StepEvalArgs.mono_fuel (by omega) hes₁ nofun)⟩

private theorem ClosedSimArgs.stepEval_abort {prog LB} {n args₀ args₁ τs res₀}
    (ha : ClosedSimArgs prog LB [] args₀ args₁ τs)
    (hargs : HLLC.StepEvalArgs prog (n + 1) args₀ (.inl res₀)) (hne : res₀ ≠ .div)
    (ih : ∀ e₀ ∈ args₀, ∀ e₁ τ r₀, ClosedSim prog LB [] e₀ e₁ τ .eq →
      HLLC.StepEval prog (n + 1) e₀ r₀ → r₀ ≠ .div →
      ∃ m₁ r₁, HLLC.StepEval prog (m₁ + 1) e₁ r₁ ∧ ClosedSimRes prog τ .eq r₀ r₁) :
    res₀ = .panic ∧ ∃ m₁, HLLC.StepEvalArgs prog (m₁ + 1) args₁ (.inl .panic) := by
  induction args₀ generalizing args₁ τs with
  | nil => cases hargs
  | cons e₀ es₀ ihes =>
    cases ha with | cons he hes =>
      cases hargs with
      | consAbortHead he₀ hab =>
        obtain ⟨m₁, res₁, he₁, hr₁⟩ := ih _ List.mem_cons_self _ _ _ he he₀ hne
        obtain ⟨rfl, rfl⟩ := hr₁.eq_panic_of_abort hab hne; exact ⟨rfl, m₁, .consAbortHead he₁ trivial⟩
      | consAbortTail he₀ hes₀ =>
        obtain ⟨m₁, res₁, he₁, hr₁⟩ := ih _ List.mem_cons_self _ _ _ he he₀ nofun
        obtain ⟨_, rfl, _, _⟩ := hr₁.val_inv
        obtain ⟨rfl, m₂, hes₁⟩ := ihes hes hes₀ (fun e hm => ih e (List.mem_cons_of_mem _ hm))
        exact ⟨rfl, m₁ + m₂ + 1, .consAbortTail (HLLC.StepEval.mono_fuel (by omega) he₁ nofun)
          (HLLC.StepEvalArgs.mono_fuel (by omega) hes₁ nofun)⟩

theorem ClosedSim.stepEval {prog LB} (hLB : LamSimSpec prog LB)
    (n : Nat) (e₀ : HLLC.Expr) {e₁ : HLLC.Expr} {τ : HLLC.Ty} {m : ValMask} {res₀ : HLLC.Result}
    (h : ClosedSim prog LB [] e₀ e₁ τ m)
    (hev : HLLC.StepEval prog n e₀ res₀) (hne : res₀ ≠ .div) :
    ∃ m₁ res₁, HLLC.StepEval prog (m₁ + 1) e₁ res₁ ∧ ClosedSimRes prog τ m res₀ res₁ := by
  have mono {j : Nat} (K : Nat) {e : HLLC.Expr} {r : HLLC.Result} (hle : j ≤ K) (hr : r ≠ .div)
      (hs : HLLC.StepEval prog j e r) : HLLC.StepEval prog K e r := HLLC.StepEval.mono_fuel hle hs hr
  match n, e₀ with
  | 0, _ => cases hev; exact False.elim (hne rfl)
  | k + 1, .val _ => cases h with | val hv hm => cases hev with | val _ _ => exact ⟨0, .val _, .val 0 _, hv, hm⟩
  | k + 1, .var _ => cases h with | var hlk _ => exact absurd hlk MaskTyEnv.relVar_nil
  | k + 1, .panic => cases h with | panic => cases hev with | panic _ => exact ⟨0, .panic, .panic 0, trivial⟩
  | k + 1, .unop _ _ => cases h with | unop he hut hs =>
      cases hev with
      | unopVal ha₀ hop =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ he ha₀ nofun
        obtain ⟨va₁, rfl, hva, _⟩ := hra.val_inv; obtain ⟨hop₁, hvo⟩ := ProgValRel.evalUnOp hut hva hop
        exact ⟨ma, .val _, .unopVal ha₁ hop₁, hvo, hs _ _ rfl⟩
      | unopAbort ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ he ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .unopAbort ha₁ trivial, trivial⟩
  | k + 1, .binop _ _ _ => cases h with | binop ha hb hbt hs =>
      cases hev with
      | binopVal ha₀ hb₀ hop =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ ha ha₀ nofun; obtain ⟨_, rfl, hva, _⟩ := hra.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hLB (k + 1) _ hb hb₀ nofun; obtain ⟨_, rfl, hvb, _⟩ := hrb.val_inv
        obtain ⟨hop₁, hvo⟩ := ProgValRel.evalBinOp hbt hva hvb hop
        exact ⟨ma + mb + 1, .val _, .binopVal (mono _ (by omega) nofun ha₁) (mono _ (by omega) nofun hb₁) hop₁, hvo, hs _ _ rfl⟩
      | binopAbortLeft ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ ha ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .binopAbortLeft ha₁ trivial, trivial⟩
      | binopAbortRight ha₀ hb₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ ha ha₀ nofun; obtain ⟨_, rfl, _, _⟩ := hra.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hLB (k + 1) _ hb hb₀ hne
        obtain ⟨rfl, rfl⟩ := hrb.eq_panic_of_abort hab hne
        exact ⟨ma + mb + 1, .panic, .binopAbortRight (mono _ (by omega) nofun ha₁) (mono _ (by omega) nofun hb₁) trivial, trivial⟩
  | k + 1, .pair _ _ => cases h with | pair ha hb hs =>
      cases hev with
      | pairVal ha₀ hb₀ =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ ha ha₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hLB (k + 1) _ hb hb₀ nofun; obtain ⟨_, rfl, hvb, hmb⟩ := hrb.val_inv
        exact ⟨ma + mb + 1, .val _, .pairVal (mono _ (by omega) nofun ha₁) (mono _ (by omega) nofun hb₁),
          ProgValRel.pair_mk hva hvb, hs _ _ _ _ hma hmb⟩
      | pairAbortLeft ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ ha ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .pairAbortLeft ha₁ trivial, trivial⟩
      | pairAbortRight ha₀ hb₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ ha ha₀ nofun; obtain ⟨_, rfl, _, _⟩ := hra.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hLB (k + 1) _ hb hb₀ hne
        obtain ⟨rfl, rfl⟩ := hrb.eq_panic_of_abort hab hne
        exact ⟨ma + mb + 1, .panic, .pairAbortRight (mono _ (by omega) nofun ha₁) (mono _ (by omega) nofun hb₁) trivial, trivial⟩
  | k + 1, .fst _ => cases h with | fst he hs =>
      cases hev with
      | fstVal ha₀ =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ he ha₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        obtain ⟨_, _, rfl, h₀, _⟩ := ProgValRel.pair_inv hva; exact ⟨ma, .val _, .fstVal ha₁, h₀, hs _ _ hma.1⟩
      | fstAbort ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ he ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .fstAbort ha₁ trivial, trivial⟩
  | k + 1, .snd _ => cases h with | snd he hs =>
      cases hev with
      | sndVal ha₀ =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ he ha₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        obtain ⟨_, _, rfl, _, h₁⟩ := ProgValRel.pair_inv hva; exact ⟨ma, .val _, .sndVal ha₁, h₁, hs _ _ hma.2⟩
      | sndAbort ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ he ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .sndAbort ha₁ trivial, trivial⟩
  | k + 1, .inl _ => cases h with | inl he hs =>
      cases hev with
      | inlVal ha₀ =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ he ha₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        exact ⟨ma, .val _, .inlVal ha₁, ProgValRel.inl_mk hva, hs _ _ hma⟩
      | inlAbort ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ he ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .inlAbort ha₁ trivial, trivial⟩
  | k + 1, .inr _ => cases h with | inr he hs =>
      cases hev with
      | inrVal ha₀ =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ he ha₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        exact ⟨ma, .val _, .inrVal ha₁, ProgValRel.inr_mk hva, hs _ _ hma⟩
      | inrAbort ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ he ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .inrAbort ha₁ trivial, trivial⟩
  | k + 1, .ite _ _ _ => cases h with | ite hc ht he =>
      cases hev with
      | iteTrue hc₀ ht₀ =>
        obtain ⟨mc, _, hc₁, hrc⟩ := stepEval hLB (k + 1) _ hc hc₀ nofun; obtain ⟨_, rfl, hvc, _⟩ := hrc.val_inv
        obtain rfl := ProgValRel.eq_of_hasNoFn hvc rfl
        obtain ⟨mt, res₁, ht₁, hrt⟩ := stepEval hLB (k + 1) _ ht ht₀ hne
        exact ⟨mc + mt + 1, res₁, .iteTrue (mono _ (by omega) nofun hc₁) (mono _ (by omega) hrt.ne_div_right ht₁), hrt⟩
      | iteFalse hc₀ he₀ =>
        obtain ⟨mc, _, hc₁, hrc⟩ := stepEval hLB (k + 1) _ hc hc₀ nofun; obtain ⟨_, rfl, hvc, _⟩ := hrc.val_inv
        obtain rfl := ProgValRel.eq_of_hasNoFn hvc rfl
        obtain ⟨me, res₁, he₁, hre⟩ := stepEval hLB (k + 1) _ he he₀ hne
        exact ⟨mc + me + 1, res₁, .iteFalse (mono _ (by omega) nofun hc₁) (mono _ (by omega) hre.ne_div_right he₁), hre⟩
      | iteAbort hc₀ hab =>
        obtain ⟨mc, _, hc₁, hrc⟩ := stepEval hLB (k + 1) _ hc hc₀ hne
        obtain ⟨rfl, rfl⟩ := hrc.eq_panic_of_abort hab hne; exact ⟨mc, .panic, .iteAbort hc₁ trivial, trivial⟩
  | k + 1, .letIn _ _ _ => cases h with | letIn ha hb =>
      cases hev with
      | letVal ha₀ hb₀ =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ ha ha₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        obtain ⟨mb, res₁, hb₁, hrb⟩ := stepEval hLB (k + 1) _ (hb.subst hLB hva hma) hb₀ hne
        exact ⟨ma + mb + 1, res₁, .letVal (mono _ (by omega) nofun ha₁) (mono _ (by omega) hrb.ne_div_right hb₁), hrb⟩
      | letAbort ha₀ hab =>
        obtain ⟨ma, _, ha₁, hra⟩ := stepEval hLB (k + 1) _ ha ha₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne; exact ⟨ma, .panic, .letAbort ha₁ trivial, trivial⟩
  | k + 1, .matchSum _ _ _ _ _ => cases h with | matchSum hs hl hr =>
      cases hev with
      | matchInl hs₀ hl₀ =>
        obtain ⟨ms, _, hs₁, hrs⟩ := stepEval hLB (k + 1) _ hs hs₀ nofun; obtain ⟨_, rfl, hvs, hms⟩ := hrs.val_inv
        obtain ⟨_, rfl, hva⟩ := ProgValRel.inl_inv hvs
        obtain ⟨ml, res₁, hl₁, hrl⟩ := stepEval hLB (k + 1) _ (hl.subst hLB hva hms) hl₀ hne
        exact ⟨ms + ml + 1, res₁, .matchInl (mono _ (by omega) nofun hs₁) (mono _ (by omega) hrl.ne_div_right hl₁), hrl⟩
      | matchInr hs₀ hr₀ =>
        obtain ⟨ms, _, hs₁, hrs⟩ := stepEval hLB (k + 1) _ hs hs₀ nofun; obtain ⟨_, rfl, hvs, hms⟩ := hrs.val_inv
        obtain ⟨_, rfl, hvb⟩ := ProgValRel.inr_inv hvs
        obtain ⟨mr, res₁, hr₁, hrr⟩ := stepEval hLB (k + 1) _ (hr.subst hLB hvb hms) hr₀ hne
        exact ⟨ms + mr + 1, res₁, .matchInr (mono _ (by omega) nofun hs₁) (mono _ (by omega) hrr.ne_div_right hr₁), hrr⟩
      | matchAbort hs₀ hab =>
        obtain ⟨ms, _, hs₁, hrs⟩ := stepEval hLB (k + 1) _ hs hs₀ hne
        obtain ⟨rfl, rfl⟩ := hrs.eq_panic_of_abort hab hne; exact ⟨ms, .panic, .matchAbort hs₁ trivial, trivial⟩
  | k + 1, .loop _ _ _ => cases h with | loop hi hb =>
      cases hev with
      | loopBreak hi₀ hb₀ =>
        obtain ⟨mi, _, hi₁, hri⟩ := stepEval hLB (k + 1) _ hi hi₀ nofun; obtain ⟨_, rfl, hvi, hmi⟩ := hri.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hLB (k + 1) _ (hb.subst hLB hvi hmi) hb₀ nofun; obtain ⟨_, rfl, hvb, hmb⟩ := hrb.val_inv
        obtain ⟨_, rfl, hvo⟩ := ProgValRel.inr_inv hvb
        exact ⟨mi + mb + 1, .val _, .loopBreak (mono _ (by omega) nofun hi₁) (mono _ (by omega) nofun hb₁), hvo, hmb⟩
      | loopContinue hi₀ hb₀ hrest =>
        obtain ⟨mi, _, hi₁, hri⟩ := stepEval hLB (k + 1) _ hi hi₀ nofun; obtain ⟨_, rfl, hvi, hmi⟩ := hri.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hLB (k + 1) _ (hb.subst hLB hvi hmi) hb₀ nofun; obtain ⟨_, rfl, hvb, hmb⟩ := hrb.val_inv
        obtain ⟨_, rfl, hvn⟩ := ProgValRel.inl_inv hvb
        obtain ⟨mr, res₁, hr₁, hrr⟩ := stepEval hLB k _ (.loop (.val hvn hmb) hb) hrest hne
        let M := mi + mb + mr + 2
        exact ⟨M, res₁, .loopContinue (mono _ (by omega) nofun hi₁) (mono _ (by omega) nofun hb₁)
          (mono _ (by omega) hrr.ne_div_right hr₁), hrr⟩
      | loopInitAbort hi₀ hab =>
        obtain ⟨mi, _, hi₁, hri⟩ := stepEval hLB (k + 1) _ hi hi₀ hne
        obtain ⟨rfl, rfl⟩ := hri.eq_panic_of_abort hab hne; exact ⟨mi, .panic, .loopInitAbort hi₁ trivial, trivial⟩
      | loopBodyAbort hi₀ hb₀ hab =>
        obtain ⟨mi, _, hi₁, hri⟩ := stepEval hLB (k + 1) _ hi hi₀ nofun; obtain ⟨_, rfl, hvi, hmi⟩ := hri.val_inv
        obtain ⟨mb, _, hb₁, hrb⟩ := stepEval hLB (k + 1) _ (hb.subst hLB hvi hmi) hb₀ hne
        obtain ⟨rfl, rfl⟩ := hrb.eq_panic_of_abort hab hne
        exact ⟨mi + mb + 1, .panic, .loopBodyAbort (mono _ (by omega) nofun hi₁) (mono _ (by omega) nofun hb₁) trivial, trivial⟩
  | k + 1, .app _ _ => cases h with | app hf ha hs =>
      cases hev with
      | appVal hef₀ hea₀ hb₀ =>
        obtain ⟨mf, _, hef₁, hrf⟩ := stepEval hLB (k + 1) _ hf hef₀ nofun; obtain ⟨_, rfl, hvf, _⟩ := hrf.val_inv
        obtain ⟨ma, _, hea₁, hra⟩ := stepEval hLB (k + 1) _ ha hea₀ nofun; obtain ⟨_, rfl, hva, hma⟩ := hra.val_inv
        cases hma
        obtain ⟨mb, happ₁, hres⟩ := hvf.2.2.1 _ _ _ hva hne (.appVal (.val k _) (.val k _) hb₀)
        have hres_sim : ClosedSimRes prog τ m res₀ res₀ := by
          cases res₀ with
          | val o => exact ⟨hres o rfl, hs _ _ rfl⟩
          | panic => trivial
          | div => exact False.elim (hne rfl)
        cases happ₁ with
        | zero => exact False.elim (hres_sim.ne_div_right rfl)
        | @appVal nb _ _ _ _ _ _ hf₁ ha₁ hb₁ =>
          cases hf₁ with | val _ _ =>
          cases ha₁ with | val _ _ =>
          let M := mf + ma + nb + 2
          exact ⟨M, res₀, .appVal (mono _ (by omega) nofun hef₁) (mono _ (by omega) nofun hea₁)
            (mono _ (by omega) hres_sim.ne_div_right hb₁), hres_sim⟩
        | appAbortFn hf₁ hab => cases hf₁; cases hab
        | appAbortArg _ ha₁ hab => cases ha₁; cases hab
      | appAbortFn hef₀ hab =>
        obtain ⟨mf, _, hef₁, hrf⟩ := stepEval hLB (k + 1) _ hf hef₀ hne
        obtain ⟨rfl, rfl⟩ := hrf.eq_panic_of_abort hab hne; exact ⟨mf, .panic, .appAbortFn hef₁ trivial, trivial⟩
      | appAbortArg hef₀ hea₀ hab =>
        obtain ⟨mf, _, hef₁, hrf⟩ := stepEval hLB (k + 1) _ hf hef₀ nofun; obtain ⟨_, rfl, _, _⟩ := hrf.val_inv
        obtain ⟨ma, _, hea₁, hra⟩ := stepEval hLB (k + 1) _ ha hea₀ hne
        obtain ⟨rfl, rfl⟩ := hra.eq_panic_of_abort hab hne
        exact ⟨mf + ma + 1, .panic, .appAbortArg (mono _ (by omega) nofun hef₁) (mono _ (by omega) nofun hea₁) trivial, trivial⟩
  | k + 1, .lam _ _ => cases h with | lam hb hs =>
      cases hev with | lam _ _ _ => exact ⟨0, .val _, .lam 0 _ _, hLB.eval_lam hb, hs _ _ trivial⟩
  | k + 1, .call _ args₀ => cases h with | call hfind _ hret ha hs =>
      cases hev with
      | callVal hargs₀ hfind' hlen hbody₀ =>
        rw [hfind] at hfind'; injection hfind' with hfd; subst hfd
        obtain ⟨hvs, ma, hargs₁⟩ := ha.stepEval_val_eq hargs₀
          (fun e' hm _ _ _ h' hev' hne' => stepEval hLB (k + 1) e' h' hev' hne')
        refine ⟨ma + k + 1, res₀, .callVal (HLLC.StepEvalArgs.mono_fuel (by omega) hargs₁ nofun) hfind hlen
          (mono _ (by omega) hne hbody₀), ?_⟩
        cases res₀ with | val v => exact ⟨hret _ k v hvs hbody₀, hs _ _ rfl⟩ | panic => trivial | div => exact False.elim (hne rfl)
      | callAbortArgs hargs₀ =>
        obtain ⟨rfl, ma, hargs₁⟩ := ha.stepEval_abort hargs₀ hne
          (fun e' hm _ _ _ h' hev' hne' => stepEval hLB (k + 1) e' h' hev' hne')
        exact ⟨ma, .panic, .callAbortArgs hargs₁, trivial⟩
termination_by (n, e₀.numNodes)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp only [HLLC.Expr.numNodes, HLLC.Expr.numNodes_subst];
       try have := HLLC.Expr.numNodesList_mem hm
       omega)

/-! ## 5. Type-Free Synthesized Continuation Grammar (`SynthExpr`, `SynthCont`) -/

def defaultVarMask (x : Var) : ValMask :=
  if List.isPrefixOf ['_', 'b', 'a', 'c', 'k', '_'] x.toList ||
     List.isPrefixOf ['_', 't', 'm', 'p', '_'] x.toList then .any else .eq

@[simp] theorem defaultVarMask_progVar (x : Var) : defaultVarMask (progVar x) = .eq := by
  simp [defaultVarMask, progVar, String.toList_append, List.isPrefixOf]
@[simp] theorem defaultVarMask_anonVar (u : Unnamed) : defaultVarMask (anonVar u) = .eq := by
  simp [defaultVarMask, anonVar, String.toList_append, List.isPrefixOf]
@[simp] theorem defaultVarMask_identToHLLC (id : Ident) : defaultVarMask (identToHLLC id) = .eq := by
  cases id <;> simp [identToHLLC]
@[simp] theorem defaultVarMask_symVar (σ : SymId) : defaultVarMask (symVar σ) = .eq := by
  simp [defaultVarMask, symVar, String.toList_append, List.isPrefixOf]
@[simp] theorem defaultVarMask_backVar (a : AbsId) : defaultVarMask (backVar a) = .any := by
  simp [defaultVarMask, backVar, String.toList_append, List.isPrefixOf]
@[simp] theorem defaultVarMask_tmpVar (j : Nat) : defaultVarMask (tmpVar j) = .any := by
  simp [defaultVarMask, tmpVar, String.toList_append, List.isPrefixOf]

def lookupMask : List (Var × ValMask) → Var → ValMask
  | [], x => defaultVarMask x
  | (y, m) :: rest, x => if y == x then m else lookupMask rest x

@[simp] theorem lookupMask_nil (x : Var) : lookupMask [] x = defaultVarMask x := rfl
@[simp] theorem lookupMask_cons_self (x : Var) (m : ValMask) (M : List (Var × ValMask)) :
    lookupMask ((x, m) :: M) x = m := by simp [lookupMask]
theorem lookupMask_cons_ne {x y : Var} (hne : y ≠ x) (m : ValMask) (M : List (Var × ValMask)) :
    lookupMask ((y, m) :: M) x = lookupMask M x := by simp [lookupMask, beq_false_of_ne hne]

def MaskEnvCompat (Δ : MaskTyEnv) (M : List (Var × ValMask)) : Prop :=
  ∀ x τ, HLLC.TyEnv.lookup? Δ.toTyEnv x = some τ → MaskTyEnv.RelVar Δ x x τ (lookupMask M x)

theorem MaskEnvCompat.cons {Δ : MaskTyEnv} {M : List (Var × ValMask)} (h : MaskEnvCompat Δ M)
    (y : Var) (τ₁ : HLLC.Ty) (m₁ : ValMask) :
    MaskEnvCompat ((y, y, τ₁, m₁) :: Δ) ((y, m₁) :: M) := by
  intro x τ hlk
  change HLLC.TyEnv.lookup? ((y, τ₁) :: Δ.toTyEnv) x = some τ at hlk
  by_cases hyx : y = x
  · subst hyx; rw [HLLC.TyEnv.lookup?_cons_self] at hlk; injection hlk with hτ
    subst hτ; rw [lookupMask_cons_self]; exact MaskTyEnv.relVar_cons.mpr (.inl ⟨rfl, rfl, rfl, rfl⟩)
  · rw [HLLC.TyEnv.lookup?_cons_ne hyx] at hlk
    rw [lookupMask_cons_ne hyx]
    exact MaskTyEnv.relVar_cons.mpr (.inr ⟨hyx, hyx, h x τ hlk⟩)

def canonicalMaskEnv (Ω : State) : MaskTyEnv :=
  (canonicalTyEnv Ω).map fun (x, τ) => (x, x, τ, defaultVarMask x)

@[simp] theorem canonicalMaskEnv_toTyEnv (Ω : State) :
    (canonicalMaskEnv Ω).toTyEnv = canonicalTyEnv Ω := by
  unfold canonicalMaskEnv MaskTyEnv.toTyEnv MaskTyEnv.toLeftTyEnv
  induction canonicalTyEnv Ω with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨x, τ⟩; exact congrArg ((x, τ) :: ·) ih

theorem canonicalMaskEnv_allDiag (Ω : State) : MaskTyEnv.AllDiag (canonicalMaskEnv Ω) := by
  intro e he
  obtain ⟨⟨x, τ⟩, _, rfl⟩ := List.mem_map.mp he
  rfl

theorem canonicalMaskEnv_compat (Ω : State) : MaskEnvCompat (canonicalMaskEnv Ω) [] := by
  intro x τ hlk; rw [canonicalMaskEnv_toTyEnv] at hlk
  refine MaskTyEnv.relVar_of_lookup?_diag (canonicalMaskEnv_allDiag Ω) ?_
  unfold canonicalMaskEnv
  generalize canonicalTyEnv Ω = Γ at hlk
  induction Γ with
  | nil => cases hlk
  | cons hd tl ih =>
    rcases hd with ⟨y, τ_y⟩
    dsimp only [HLLC.TyEnv.lookup?, List.map_cons, MaskTyEnv.lookup?] at hlk ⊢
    split at hlk
    · rename_i heq; injection hlk with hτ; subst hτ; cases eq_of_beq heq; simp
    · rename_i hne; simp only [List.map_cons, MaskTyEnv.lookup?, hne]; exact ih hlk

inductive SynthLamBody : List (Var × ValMask) → HLLC.Expr → Prop where
  | val {M w} : ValSynthLams w = Bool.true → SynthLamBody M (.val w)
  | var {M x} : lookupMask M x = .eq → SynthLamBody M (.var x)
  | panic {M} : SynthLamBody M .panic
  | unop {M op e} : SynthLamBody M e → SynthLamBody M (.unop op e)
  | binop {M op a b} : SynthLamBody M a → SynthLamBody M b → SynthLamBody M (.binop op a b)
  | pair {M a b} : SynthLamBody M a → SynthLamBody M b → SynthLamBody M (.pair a b)
  | fst {M e} : SynthLamBody M e → SynthLamBody M (.fst e)
  | snd {M e} : SynthLamBody M e → SynthLamBody M (.snd e)
  | inl {M e} : SynthLamBody M e → SynthLamBody M (.inl e)
  | inr {M e} : SynthLamBody M e → SynthLamBody M (.inr e)
  | ite {M c t f} : SynthLamBody M c → SynthLamBody M t → SynthLamBody M f → SynthLamBody M (.ite c t f)
  | letIn (j : Nat) {M a b} :
      SynthLamBody M a → SynthLamBody ((tmpVar j, .eq) :: M) b →
      SynthLamBody M (.letIn (tmpVar j) a b)
  | matchSum (j₀ j₁ : Nat) {M s l r} :
      SynthLamBody M s → SynthLamBody ((tmpVar j₀, .eq) :: M) l →
      SynthLamBody ((tmpVar j₁, .eq) :: M) r →
      SynthLamBody M (.matchSum s (tmpVar j₀) l (tmpVar j₁) r)
  | appBack (a : AbsId) {M arg} : SynthLamBody M arg → SynthLamBody M (.app (.var (backVar a)) arg)

mutual
  inductive SynthExpr : List (Var × ValMask) → HLLC.Expr → ValMask → Prop where
    | val {M v m} : ValSynthLams v = Bool.true → m.Holds v v → SynthExpr M (.val v) m
    | var {M x m} : (lookupMask M x).Sub m → SynthExpr M (.var x) m
    | panic {M m} : SynthExpr M .panic m
    | unop {M op e m} : SynthExpr M e .any → ValMask.Sub .eq m → SynthExpr M (.unop op e) m
    | binop {M op a b m} : SynthExpr M a .any → SynthExpr M b .any → ValMask.Sub .eq m → SynthExpr M (.binop op a b) m
    | pair {M a b m₀ m₁ m} :
        SynthExpr M a m₀ → SynthExpr M b m₁ →
        (∀ x₀ x₁ y₀ y₁, m₀.Holds x₀ x₁ → m₁.Holds y₀ y₁ → m.Holds (.pair x₀ y₀) (.pair x₁ y₁)) →
        SynthExpr M (.pair a b) m
    | fst {M e m₀ m} : SynthExpr M e (.pair m₀ .any) → m₀.Sub m → SynthExpr M (.fst e) m
    | snd {M e m₁ m} : SynthExpr M e (.pair .any m₁) → m₁.Sub m → SynthExpr M (.snd e) m
    | inl {M e m₀ m} :
        SynthExpr M e m₀ → (∀ x₀ x₁, m₀.Holds x₀ x₁ → m.Holds (.inl x₀) (.inl x₁)) → SynthExpr M (.inl e) m
    | inr {M e m₁ m} :
        SynthExpr M e m₁ → (∀ y₀ y₁, m₁.Holds y₀ y₁ → m.Holds (.inr y₀) (.inr y₁)) → SynthExpr M (.inr e) m
    | ite {M c t f m} : SynthExpr M c .any → SynthExpr M t m → SynthExpr M f m → SynthExpr M (.ite c t f) m
    | letIn {M x a b m₁ m} : SynthExpr M a m₁ → SynthExpr ((x, m₁) :: M) b m → SynthExpr M (.letIn x a b) m
    | matchSum {M s x₀ l x₁ r m₀ m₁ m} :
        SynthExpr M s (.sum m₀ m₁) → SynthExpr ((x₀, m₀) :: M) l m → SynthExpr ((x₁, m₁) :: M) r m →
        SynthExpr M (.matchSum s x₀ l x₁ r) m
    | loop {M init x body m_acc m} :
        SynthExpr M init m_acc → SynthExpr ((x, m_acc) :: M) body (.sum m_acc m) →
        SynthExpr M (.loop init x body) m
    | app {M ef ea m} : SynthExpr M ef .any → SynthExpr M ea .eq → ValMask.Sub .eq m → SynthExpr M (.app ef ea) m
    | lam {M idx b m} :
        SynthLamBody ((tmpVar idx, .eq) :: M) b → ValMask.Sub .any m → SynthExpr M (.lam (tmpVar idx) b) m
    | call {M fn args m} : SynthExprArgs M args → ValMask.Sub .eq m → SynthExpr M (.call fn args) m

  inductive SynthExprArgs : List (Var × ValMask) → List HLLC.Expr → Prop where
    | nil {M} : SynthExprArgs M []
    | cons {M e es} : SynthExpr M e .eq → SynthExprArgs M es → SynthExprArgs M (e :: es)
end

structure SynthCont (e : HLLC.Expr) : Prop where
  synth : SynthExpr [] e .any
  no_tmp : ExprNoTmpVars e

theorem SynthExpr.mono_mask {M : List (Var × ValMask)} {e : HLLC.Expr} {m m' : ValMask}
    (h : SynthExpr M e m) (hsub : m.Sub m') : SynthExpr M e m' := by
  cases h with
  | val hv hm => exact .val hv (hsub _ _ hm)
  | var hs => exact .var (hs.trans hsub)
  | panic => exact .panic
  | unop he hs => exact .unop he (hs.trans hsub)
  | binop ha hb hs => exact .binop ha hb (hs.trans hsub)
  | pair ha hb hs => exact .pair ha hb (fun x₀ x₁ y₀ y₁ h₀ h₁ => hsub _ _ (hs x₀ x₁ y₀ y₁ h₀ h₁))
  | fst he hs => exact .fst he (hs.trans hsub)
  | snd he hs => exact .snd he (hs.trans hsub)
  | inl he hs => exact .inl he (fun x₀ x₁ h₀ => hsub _ _ (hs x₀ x₁ h₀))
  | inr he hs => exact .inr he (fun y₀ y₁ h₁ => hsub _ _ (hs y₀ y₁ h₁))
  | ite hc ht hf => exact .ite hc (ht.mono_mask hsub) (hf.mono_mask hsub)
  | letIn ha hb => exact .letIn ha (hb.mono_mask hsub)
  | matchSum hs hl hr => exact .matchSum hs (hl.mono_mask hsub) (hr.mono_mask hsub)
  | loop hi hb => exact .loop hi (hb.mono_mask hsub.sum_right)
  | app hf ha hs => exact .app hf ha (hs.trans hsub)
  | lam hb hs => exact .lam hb (hs.trans hsub)
  | call ha hs => exact .call ha (hs.trans hsub)

theorem SynthLamBody.to_synthExpr {M : List (Var × ValMask)} {e : HLLC.Expr}
    (h : SynthLamBody M e) : SynthExpr M e .eq := by
  induction h with
  | val hw => exact .val hw rfl
  | var hm => exact .var (hm ▸ ValMask.Sub.refl .eq)
  | panic => exact .panic
  | unop _ ih => exact .unop (ih.mono_mask (.any _)) (.refl .eq)
  | binop _ _ iha ihb => exact .binop (iha.mono_mask (.any _)) (ihb.mono_mask (.any _)) (.refl .eq)
  | pair _ _ iha ihb => exact .pair iha ihb (fun _ _ _ _ h₀ h₁ => h₀ ▸ h₁ ▸ rfl)
  | fst _ ih =>
    exact .fst (ih.mono_mask fun v₀ v₁ h => by subst h; cases v₀ <;> trivial) (.refl .eq)
  | snd _ ih =>
    exact .snd (ih.mono_mask fun v₀ v₁ h => by subst h; cases v₀ <;> trivial) (.refl .eq)
  | inl _ ih => exact .inl ih (fun _ _ h₀ => h₀ ▸ rfl)
  | inr _ ih => exact .inr ih (fun _ _ h₁ => h₁ ▸ rfl)
  | ite _ _ _ ihc iht ihf => exact .ite (ihc.mono_mask (.any _)) iht ihf
  | letIn j _ _ iha ihb => exact .letIn iha ihb
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr => exact .matchSum (ihs.mono_mask .eq_sum) ihl ihr
  | appBack a _ iha => exact .app (.var (.any _)) iha (.refl .eq)

mutual
  theorem SynthExpr.to_closedSim {prog : HLLC.Prog}
      {LB : MaskTyEnv → HLLC.Expr → HLLC.Expr → HLLC.Ty → Prop}
      (hlam : ∀ {Δ M idx b τ_arg τ_ret}, MaskEnvCompat Δ M → SynthLamBody ((tmpVar idx, .eq) :: M) b →
        HLLC.HasType prog ((tmpVar idx, τ_arg) :: Δ.toTyEnv) b τ_ret →
        LB ((tmpVar idx, tmpVar idx, τ_arg, .eq) :: Δ) b b τ_ret)
      (hcall : ∀ {fn fd vs k v}, prog.findFun? fn = some fd →
        List.Forall₂ (fun τ w => ProgValRel prog τ w w) (fd.params.map Prod.snd) vs →
        HLLC.StepEval prog k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (.val v) → ProgValRel prog fd.retTy v v)
      {Δ : MaskTyEnv} {M : List (Var × ValMask)} {e : HLLC.Expr} {τ : HLLC.Ty} {m : ValMask}
      (hs : SynthExpr M e m) (hc : MaskEnvCompat Δ M) (ht : HLLC.HasType prog Δ.toTyEnv e τ) :
      ClosedSim prog LB Δ e e τ m := by
    cases hs with
    | val hvl hm => cases ht with | val hv => exact .val (.refl_of_valSynthLams hv hvl) hm
    | var hsub => cases ht with | var hlk => exact .var (hc _ _ hlk) hsub
    | panic => exact .panic
    | unop he hsub =>
      cases ht with | unop hte hop => exact .unop (he.to_closedSim hlam hcall hc hte) hop hsub
    | binop ha hb hsub =>
      cases ht with | binop hta htb hop =>
        exact .binop (ha.to_closedSim hlam hcall hc hta) (hb.to_closedSim hlam hcall hc htb) hop hsub
    | pair ha hb hsub =>
      cases ht with | pair hta htb =>
        exact .pair (ha.to_closedSim hlam hcall hc hta) (hb.to_closedSim hlam hcall hc htb) hsub
    | fst he hsub => cases ht with | fst hte => exact .fst (he.to_closedSim hlam hcall hc hte) hsub
    | snd he hsub => cases ht with | snd hte => exact .snd (he.to_closedSim hlam hcall hc hte) hsub
    | inl he hsub => cases ht with | inl hte => exact .inl (he.to_closedSim hlam hcall hc hte) hsub
    | inr he hsub => cases ht with | inr hte => exact .inr (he.to_closedSim hlam hcall hc hte) hsub
    | ite hcd htr hfl =>
      cases ht with | ite htc htt htf =>
        exact .ite (hcd.to_closedSim hlam hcall hc htc)
          (htr.to_closedSim hlam hcall hc htt) (hfl.to_closedSim hlam hcall hc htf)
    | letIn ha hb =>
      cases ht with | letIn hta htb =>
        exact .letIn (ha.to_closedSim hlam hcall hc hta) (hb.to_closedSim hlam hcall (hc.cons _ _ _) htb)
    | matchSum hsc hl hr =>
      cases ht with | matchSum hts htl htr =>
        exact .matchSum (hsc.to_closedSim hlam hcall hc hts)
          (hl.to_closedSim hlam hcall (hc.cons _ _ _) htl)
          (hr.to_closedSim hlam hcall (hc.cons _ _ _) htr)
    | loop hi hb =>
      cases ht with | loop hti htb =>
        exact .loop (hi.to_closedSim hlam hcall hc hti) (hb.to_closedSim hlam hcall (hc.cons _ _ _) htb)
    | app hf ha hsub =>
      cases ht with | app htf hta =>
        exact .app (hf.to_closedSim hlam hcall hc htf) (ha.to_closedSim hlam hcall hc hta) hsub
    | lam hb hsub =>
      cases ht with | lam htb => exact .lam (hlam hc hb htb) hsub
    | call ha hsub =>
      cases ht with | call hfind htargs =>
        exact .call hfind rfl (fun _ _ _ hvs hst => hcall hfind hvs hst)
          (ha.to_closedSim hlam hcall hc htargs) hsub

  theorem SynthExprArgs.to_closedSim {prog : HLLC.Prog}
      {LB : MaskTyEnv → HLLC.Expr → HLLC.Expr → HLLC.Ty → Prop}
      (hlam : ∀ {Δ M idx b τ_arg τ_ret}, MaskEnvCompat Δ M → SynthLamBody ((tmpVar idx, .eq) :: M) b →
        HLLC.HasType prog ((tmpVar idx, τ_arg) :: Δ.toTyEnv) b τ_ret →
        LB ((tmpVar idx, tmpVar idx, τ_arg, .eq) :: Δ) b b τ_ret)
      (hcall : ∀ {fn fd vs k v}, prog.findFun? fn = some fd →
        List.Forall₂ (fun τ w => ProgValRel prog τ w w) (fd.params.map Prod.snd) vs →
        HLLC.StepEval prog k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (.val v) → ProgValRel prog fd.retTy v v)
      {Δ : MaskTyEnv} {M : List (Var × ValMask)} {es : List HLLC.Expr} {τs : List HLLC.Ty}
      (hs : SynthExprArgs M es) (hc : MaskEnvCompat Δ M) (ht : HLLC.ArgsHaveType prog Δ.toTyEnv es τs) :
      ClosedSimArgs prog LB Δ es es τs := by
    cases hs with
    | nil => cases ht; exact .nil
    | cons he hes =>
      cases ht with | cons hte htes =>
        exact .cons (he.to_closedSim hlam hcall hc hte) (hes.to_closedSim hlam hcall hc htes)
end

private theorem maskTyEnv_mem_of_lookup?_some {Δ : MaskTyEnv} {x : Var} {tm : HLLC.Ty × ValMask}
    (h : MaskTyEnv.lookup? Δ x = some tm) : ∃ x₁, (x, x₁, tm) ∈ Δ := by
  induction Δ with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨y, y₁, tm_y⟩; dsimp only [MaskTyEnv.lookup?] at h
    split at h
    · rename_i heq; injection h with htm; subst htm; cases eq_of_beq heq; exact ⟨y₁, List.mem_cons_self⟩
    · obtain ⟨x₁, hm⟩ := ih h; exact ⟨x₁, List.mem_cons_of_mem _ hm⟩

theorem canonicalMaskEnv_lookup?_cases {Ω : State} {x : Var} {τ : HLLC.Ty} {m : ValMask}
    (hlk : MaskTyEnv.lookup? (canonicalMaskEnv Ω) x = some (τ, m)) :
    (∃ id w, Ω id = some w ∧ w.isBot = Bool.false ∧ x = identToHLLC id ∧ τ = eraseTySharp w.ty ∧ m = .eq) ∨
    (∃ σ τ_s, Ω.containsSymWithTy σ τ_s ∧ x = symVar σ ∧ τ = eraseTySharp τ_s ∧ m = .eq) ∨
    (∃ A ∈ Ω.abs, x = backVar A.absId ∧ τ = A.backFnTy ∧ m = .any) := by
  obtain ⟨x₁, hmem₁⟩ := maskTyEnv_mem_of_lookup?_some hlk
  obtain ⟨⟨x', τ'⟩, hmem, hmk⟩ := List.mem_map.mp hmem₁
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl, rfl⟩
  unfold canonicalTyEnv at hmem
  simp only [List.mem_append, List.mem_filterMap, List.mem_map, List.mem_flatMap, Prod.exists] at hmem
  rcases hmem with ((⟨id, v, hm, hif⟩ | ⟨σ, τ_s, ⟨w, hw, hcol⟩, hmk⟩) | ⟨A, hA, hmk⟩)
  · cases hb : v.isBot <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
      Option.some.injEq, Prod.mk.injEq] at hif
    rcases hif with ⟨rfl, rfl⟩
    exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm, hb, rfl, rfl, by simp⟩
  · simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl⟩
    have hcon : Ω.containsSymWithTy σ τ_s := by
      rcases hw with ⟨id, v, hm, rfl⟩ | ⟨A, hA, hv⟩
      · exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm, Val.mem_collectSyms_iff.mp hcol⟩
      · exact .inr ⟨A, hA, w, hv, Val.mem_collectSyms_iff.mp hcol⟩
    exact .inr (.inl ⟨σ, τ_s, hcon, rfl, rfl, by simp⟩)
  · simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl⟩
    exact .inr (.inr ⟨A, hA, rfl, rfl, by simp⟩)

/-- Paired-variable version of `canonicalMaskEnv_lookup?_cases`: the canonical environment is diagonal. -/
theorem canonicalMaskEnv_relVar_cases {Ω : State} {x₀ x₁ : Var} {τ : HLLC.Ty} {m : ValMask}
    (h : MaskTyEnv.RelVar (canonicalMaskEnv Ω) x₀ x₁ τ m) :
    x₀ = x₁ ∧
    ((∃ id w, Ω id = some w ∧ w.isBot = Bool.false ∧ x₀ = identToHLLC id ∧ τ = eraseTySharp w.ty ∧ m = .eq) ∨
    (∃ σ τ_s, Ω.containsSymWithTy σ τ_s ∧ x₀ = symVar σ ∧ τ = eraseTySharp τ_s ∧ m = .eq) ∨
    (∃ A ∈ Ω.abs, x₀ = backVar A.absId ∧ τ = A.backFnTy ∧ m = .any)) :=
  let ⟨heq, hlk⟩ := h.diag (canonicalMaskEnv_allDiag Ω)
  ⟨heq, canonicalMaskEnv_lookup?_cases hlk⟩

/-! ## 6. `ProgValRel` Lambda Simulation (`lamSimSpec_prog`) -/

theorem lamSimSpec_empty {prog : HLLC.Prog} :
    LamSimSpec prog (fun _ _ _ _ => False) := ⟨nofun, nofun, nofun⟩

/-- Lambda-body relation for `ProgValRel`: paired bodies related by a lambda-free `ClosedSim`. -/
def ProgLamSim (prog : HLLC.Prog) (Δ : MaskTyEnv) (b₀ b₁ : HLLC.Expr) (τ_ret : HLLC.Ty) : Prop :=
  ClosedSim prog (fun _ _ _ _ => False) Δ b₀ b₁ τ_ret .eq

theorem lamSimSpec_prog {prog : HLLC.Prog} : LamSimSpec prog (ProgLamSim prog) where
  symm h := h.symm lamSimSpec_empty
  substMany h hρ := h.substMany lamSimSpec_empty hρ
  eval_lam {x₀ x₁ b₀ b₁ τ_arg τ_ret} h := by
    have hstep {y₀ y₁ : Var} {g₀ g₁ : HLLC.Expr}
        (hc : ClosedSim prog (fun _ _ _ _ => False) [(y₀, y₁, τ_arg, .eq)] g₀ g₁ τ_ret .eq)
        (va : HLLC.Val) (m₀ : Nat) (res₀ : HLLC.Result)
        (hva : ProgValRel prog τ_arg va va) (hne : res₀ ≠ .div)
        (hev : HLLC.StepEval prog m₀ (.app (.val (.lam y₀ g₀)) (.val va)) res₀) :
        ∃ m₁, HLLC.StepEval prog m₁ (.app (.val (.lam y₁ g₁)) (.val va)) res₀ ∧
          (∀ o, res₀ = .val o → ProgValRel prog τ_ret o o) := by
      cases hev with
      | zero => exact False.elim (hne rfl)
      | appAbortFn hf hab => cases hf; cases hab
      | appAbortArg _ ha hab => cases ha; cases hab
      | @appVal k _ _ _ _ _ _ hf ha hb₀ =>
        cases hf; cases ha
        obtain ⟨mb₁, res₁, hb₁, hres⟩ :=
          (hc.subst lamSimSpec_empty hva rfl).stepEval lamSimSpec_empty k _ hb₀ hne
        cases res₀ with
        | div => exact False.elim (hne rfl)
        | panic =>
          obtain ⟨_, rfl⟩ := hres.eq_panic_of_abort trivial hne
          exact ⟨mb₁ + 2, .appVal (.val (mb₁ + 1) _) (.val (mb₁ + 1) _) hb₁, nofun⟩
        | val o₀ =>
          obtain ⟨o₁, rfl, hvo, heq⟩ := hres.val_inv; cases heq
          exact ⟨mb₁ + 2, .appVal (.val (mb₁ + 1) _) (.val (mb₁ + 1) _) hb₁, fun _ ho => by cases ho; exact hvo⟩
    exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, hstep h, hstep (h.symm lamSimSpec_empty)⟩

theorem SynthLamBody.to_closedSim_empty {prog : HLLC.Prog}
    {Δ : MaskTyEnv} {M : List (Var × ValMask)} {e : HLLC.Expr} {τ : HLLC.Ty}
    (hs : SynthLamBody M e) (hc : MaskEnvCompat Δ M) (ht : HLLC.HasType prog Δ.toTyEnv e τ) :
    ClosedSim prog (fun _ _ _ _ => False) Δ e e τ .eq := by
  induction hs generalizing Δ τ with
  | val hw => cases ht with | val hv => exact .val (.refl_of_valSynthLams hv hw) rfl
  | var hm => cases ht with | var hlk => exact .var (hc _ _ hlk) (hm ▸ .refl .eq)
  | panic => exact .panic
  | unop _ ih => cases ht with | unop hte hop => exact .unop ((ih hc hte).mono_mask (.any _)) hop (.refl .eq)
  | binop _ _ iha ihb =>
    cases ht with | binop hta htb hop =>
      exact .binop ((iha hc hta).mono_mask (.any _)) ((ihb hc htb).mono_mask (.any _)) hop (.refl .eq)
  | pair _ _ iha ihb =>
    cases ht with | pair hta htb => exact .pair (iha hc hta) (ihb hc htb) (fun _ _ _ _ h₀ h₁ => h₀ ▸ h₁ ▸ rfl)
  | fst _ ih =>
    cases ht with | fst hte =>
      exact .fst ((ih hc hte).mono_mask fun v₀ _ h => by subst h; cases v₀ <;> trivial) (.refl .eq)
  | snd _ ih =>
    cases ht with | snd hte =>
      exact .snd ((ih hc hte).mono_mask fun v₀ _ h => by subst h; cases v₀ <;> trivial) (.refl .eq)
  | inl _ ih => cases ht with | inl hte => exact .inl (ih hc hte) (fun _ _ h₀ => h₀ ▸ rfl)
  | inr _ ih => cases ht with | inr hte => exact .inr (ih hc hte) (fun _ _ h₁ => h₁ ▸ rfl)
  | ite _ _ _ ihc iht ihf =>
    cases ht with | ite htc htt htf => exact .ite ((ihc hc htc).mono_mask (.any _)) (iht hc htt) (ihf hc htf)
  | letIn j _ _ iha ihb => cases ht with | letIn hta htb => exact .letIn (iha hc hta) (ihb (hc.cons _ _ _) htb)
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr =>
    cases ht with | matchSum hts htl htr =>
      exact .matchSum ((ihs hc hts).mono_mask .eq_sum) (ihl (hc.cons _ _ _) htl) (ihr (hc.cons _ _ _) htr)
  | appBack a _ iha =>
    cases ht with | app htf hta => cases htf with | var hlk =>
      exact .app (.var (hc _ _ hlk) (.any _)) (iha hc hta) (.refl .eq)

theorem loanMutTys_hasNoFn (A : RegionAbs) : hllcTyHasNoFn (mkTupleTy A.loanMutTys) = Bool.true := by
  have hval : ∀ (v : Val) p, p ∈ v.activeLoansMutTyped → hllcTyHasNoFn p.2 = Bool.true := by
    intro v; induction v with
    | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => intro _ hm; cases hm
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
    | pair _ _ ih₀ ih₁ =>
      intro p hm; rcases List.mem_append.mp hm with h₀ | h₁; exact ih₀ p h₀; exact ih₁ p h₁
    | loanMut _ τ => intro p hm; rcases List.mem_singleton.mp hm with rfl; exact eraseTySharp_hasNoFn τ
  refine mkTupleTy_hasNoFn fun t ht => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  obtain ⟨v, _, hpv⟩ := List.mem_flatMap.mp hp
  exact hval v p hpv

theorem stepEvalArgs_map_val (prog : HLLC.Prog) (n : Nat) (vs : List HLLC.Val) :
    HLLC.StepEvalArgs prog (n + 1) (vs.map HLLC.Expr.val) (.inr vs) := by
  induction vs with
  | nil => exact .nil n
  | cons v rest ih => exact .consVal (.val n v) ih

theorem argsHaveType_map_val {prog : HLLC.Prog} {τs : List HLLC.Ty} {vs : List HLLC.Val}
    (hnf : ∀ τ ∈ τs, hllcTyHasNoFn τ = Bool.true)
    (hvs : List.Forall₂ (fun τ w => ProgValRel prog τ w w) τs vs) :
    HLLC.ArgsHaveType prog [] (vs.map HLLC.Expr.val) τs := by
  induction hvs with
  | nil => exact .nil
  | cons hr _ ih =>
    exact .cons (.val (hr.eq_and_hasType_of_hasNoFn (hnf _ List.mem_cons_self)).2.2)
      (ih fun τ hτ => hnf τ (List.mem_cons_of_mem _ hτ))


/-! ## 7. Reorganization Bridge (`ReorgHLLCM.preserves_synthExpr` & `ReorgHLLCM.eval_hllc`) -/

def MaskEnvClean (M : List (Var × ValMask)) : Prop :=
  (∀ id, lookupMask M (identToHLLC id) = .eq) ∧ (∀ σ, lookupMask M (symVar σ) = .eq)

theorem MaskEnvClean.nil : MaskEnvClean [] :=
  ⟨fun id => defaultVarMask_identToHLLC id, fun σ => defaultVarMask_symVar σ⟩

theorem MaskEnvClean.cons_eq {M : List (Var × ValMask)} (h : MaskEnvClean M) (x : Var) :
    MaskEnvClean ((x, .eq) :: M) :=
  ⟨fun id => by by_cases he : x = identToHLLC id; (subst he; simp); simp [lookupMask_cons_ne he, h.1 id],
   fun σ => by by_cases he : x = symVar σ; (subst he; simp); simp [lookupMask_cons_ne he, h.2 σ]⟩

theorem MaskEnvClean.cons_backVar {M : List (Var × ValMask)} (h : MaskEnvClean M) (a : AbsId) (m : ValMask) :
    MaskEnvClean ((backVar a, m) :: M) :=
  ⟨fun id => by rw [lookupMask_cons_ne (identToHLLC_ne_backVar id a).symm]; exact h.1 id,
   fun σ => by rw [lookupMask_cons_ne (symVar_ne_backVar σ a).symm]; exact h.2 σ⟩

theorem MaskEnvClean.cons_tmpVar {M : List (Var × ValMask)} (h : MaskEnvClean M) (j : Nat) (m : ValMask) :
    MaskEnvClean ((tmpVar j, m) :: M) :=
  ⟨fun id => by rw [lookupMask_cons_ne (identToHLLC_ne_tmpVar id j).symm]; exact h.1 id,
   fun σ => by rw [lookupMask_cons_ne (symVar_ne_tmpVar σ j).symm]; exact h.2 σ⟩

theorem defaultHLLCVal_hasNoLam (τ : Ty) : hllcValHasNoLam (defaultHLLCVal τ) = Bool.true := by
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ => simp [defaultHLLCVal, hllcValHasNoLam, ih₀, ih₁]
  | sum _ _ ih₀ _ => exact ih₀
  | ref _ _ ih | refMut _ _ ih => exact ih

theorem valSynthLams_of_hasNoLam : ∀ (v : HLLC.Val), hllcValHasNoLam v = Bool.true → ValSynthLams v = Bool.true
  | .lit _, _ => rfl
  | .pair a b, h => by
    simp only [hllcValHasNoLam, ValSynthLams, Bool.and_eq_true] at h ⊢
    exact ⟨valSynthLams_of_hasNoLam a h.1, valSynthLams_of_hasNoLam b h.2⟩
  | .inl a, h => valSynthLams_of_hasNoLam a h
  | .inr a, h => valSynthLams_of_hasNoLam a h
  | .lam _ _, h => by simp [hllcValHasNoLam] at h

theorem defaultValOfHLLCTy_hasNoLam {τ : HLLC.Ty} (h : hllcTyHasNoFn τ = Bool.true) :
    hllcValHasNoLam (defaultValOfHLLCTy τ) = Bool.true := by
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at h
    simp [defaultValOfHLLCTy, hllcValHasNoLam, ih₀ h.1, ih₁ h.2]
  | sum _ _ ih₀ _ => simp only [hllcTyHasNoFn, Bool.and_eq_true] at h; exact ih₀ h.1
  | fn _ _ _ _ => simp [hllcTyHasNoFn] at h

theorem lookupMask_cons_eq_of_eq {M : List (Var × ValMask)} {x z : Var}
    (hz : lookupMask M z = .eq) : lookupMask ((x, .eq) :: M) z = .eq := by
  by_cases hx : x = z; (subst hx; simp); simp [lookupMask_cons_ne hx, hz]

theorem holeToExprHLLC_synthLamBody {M : List (Var × ValMask)} {h : Hole} {e : HLLC.Expr}
    (hc : MaskEnvClean M) (he : holeToExprHLLC h = some e) : SynthLamBody M e := by
  induction h generalizing e with
  | id x => injection he with he'; subst he'; exact .var (hc.1 x)
  | abs _ _ => cases he
  | step h₀ δ ih =>
    cases δ <;> simp only [holeToExprHLLC] at he
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he; exact .fst (ih he₀)
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he; exact .snd (ih he₀)
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he
      exact .matchSum 0 0 (ih he₀) (.var (by simp)) .panic
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he
      exact .matchSum 0 0 (ih he₀) .panic (.var (by simp))
    · exact ih he
    · exact ih he

theorem holeToExprStateHLLC_synthLamBody {M : List (Var × ValMask)} {Ω : State} {h : Hole} {e : HLLC.Expr}
    (hc : MaskEnvClean M) (he : holeToExprStateHLLC Ω h = some e) : SynthLamBody M e := by
  unfold holeToExprStateHLLC at he
  split at he
  · injection he with he'; subst he'; exact .var (hc.2 _)
  · injection he with he'; subst he'; exact .var (hc.2 _)
  · cases he
  · cases he
  · cases he
  · exact holeToExprHLLC_synthLamBody hc he

theorem TranslateValHLLC.synthLamBody {M : List (Var × ValMask)} {Ω : State} {v : Val} {e : HLLC.Expr}
    (hc : MaskEnvClean M) (htr : TranslateValHLLC Ω v e) : SynthLamBody M e := by
  induction htr with
  | lit _ => exact .val rfl
  | sym σ _ => exact .var (hc.2 σ)
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih
  | borrowMut _ _ ih | loanShr _ _ ih | borrowShr _ _ _ ih | borrowRes _ _ _ ih => exact ih
  | bot τ | loanMut _ τ | ignored τ => exact .val (valSynthLams_of_hasNoLam _ (defaultHLLCVal_hasNoLam τ))

theorem HoleOrValToExprHLLC.synthLamBody {M : List (Var × ValMask)} {Ω : State} {h : Hole} {v : Val} {e : HLLC.Expr}
    (hc : MaskEnvClean M) (htr : HoleOrValToExprHLLC Ω h v e) : SynthLamBody M e := by
  cases htr with
  | someHole hs => exact holeToExprStateHLLC_synthLamBody hc hs
  | noneHole _ ht => exact ht.synthLamBody hc

theorem holeUpdateExprHLLC_synthExpr {M : List (Var × ValMask)} {h : Hole} {rhs : HLLC.Expr}
    {x : Var} {e_upd : HLLC.Expr} (hc : MaskEnvClean M) (hrhs : SynthExpr M rhs .eq)
    (hu : holeUpdateExprHLLC h rhs = some (x, e_upd)) :
    (∃ id, x = identToHLLC id) ∧ SynthExpr M e_upd .eq := by
  induction h generalizing rhs x e_upd with
  | id id =>
    simp only [holeUpdateExprHLLC, Option.some.injEq, Prod.mk.injEq] at hu
    exact ⟨⟨id, hu.1.symm⟩, hu.2 ▸ hrhs⟩
  | abs _ _ => cases hu
  | step h₀ δ ih =>
    cases δ <;> simp only [holeUpdateExprHLLC] at hu
    · cases he : holeToExprHLLC h₀ with
      | none => rw [he] at hu; cases hu
      | some eh =>
        rw [he] at hu
        have heh := (holeToExprHLLC_synthLamBody hc he).to_synthExpr
        exact ih (.pair hrhs (.snd (heh.mono_mask fun v₀ _ hv => by subst hv; cases v₀ <;> trivial) (.refl .eq))
          (fun _ _ _ _ h₀ h₁ => h₀ ▸ h₁ ▸ rfl)) hu
    · cases he : holeToExprHLLC h₀ with
      | none => rw [he] at hu; cases hu
      | some eh =>
        rw [he] at hu
        have heh := (holeToExprHLLC_synthLamBody hc he).to_synthExpr
        exact ih (.pair (.fst (heh.mono_mask fun v₀ _ hv => by subst hv; cases v₀ <;> trivial) (.refl .eq)) hrhs
          (fun _ _ _ _ h₀ h₁ => h₀ ▸ h₁ ▸ rfl)) hu
    · exact ih (.inl hrhs (fun _ _ h₀ => h₀ ▸ rfl)) hu
    · exact ih (.inr hrhs (fun _ _ h₁ => h₁ ▸ rfl)) hu
    · exact ih hrhs hu
    · exact ih hrhs hu

theorem SynthLamBody.mono_eq {M M' : List (Var × ValMask)} {e : HLLC.Expr}
    (hs : SynthLamBody M e) (hm : ∀ z, lookupMask M z = .eq → lookupMask M' z = .eq) :
    SynthLamBody M' e := by
  induction hs generalizing M' with
  | val hw => exact .val hw
  | var hx => exact .var (hm _ hx)
  | panic => exact .panic
  | unop _ ih => exact .unop (ih hm)
  | binop _ _ iha ihb => exact .binop (iha hm) (ihb hm)
  | pair _ _ iha ihb => exact .pair (iha hm) (ihb hm)
  | fst _ ih => exact .fst (ih hm)
  | snd _ ih => exact .snd (ih hm)
  | inl _ ih => exact .inl (ih hm)
  | inr _ ih => exact .inr (ih hm)
  | ite _ _ _ ihc iht ihf => exact .ite (ihc hm) (iht hm) (ihf hm)
  | letIn j _ _ iha ihb =>
    exact .letIn j (iha hm) (ihb fun z hz => by
      by_cases h : tmpVar j = z; (subst h; simp); (rw [lookupMask_cons_ne h] at hz ⊢; exact hm z hz))
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr =>
    exact .matchSum j₀ j₁ (ihs hm)
      (ihl fun z hz => by by_cases h : tmpVar j₀ = z; (subst h; simp); (rw [lookupMask_cons_ne h] at hz ⊢; exact hm z hz))
      (ihr fun z hz => by by_cases h : tmpVar j₁ = z; (subst h; simp); (rw [lookupMask_cons_ne h] at hz ⊢; exact hm z hz))
  | appBack a _ iha => exact .appBack a (iha hm)

theorem SynthLamBody.mkTupleExpr {M : List (Var × ValMask)} {es : List HLLC.Expr}
    (h : ∀ e ∈ es, SynthLamBody M e) : SynthLamBody M (mkTupleExpr es) := by
  induction es with
  | nil => exact .val rfl
  | cons e rest ih =>
    cases rest with
    | nil => exact h e List.mem_cons_self
    | cons _ _ => exact .pair (h e List.mem_cons_self) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem SynthLamBody.lookupLoanExpr {M : List (Var × ValMask)}
    {table : List ((Loan × HLLC.Ty) × HLLC.Expr)} {p : Loan × HLLC.Ty}
    (ht : ∀ q e, (q, e) ∈ table → SynthLamBody M e) (hnf : hllcTyHasNoFn p.2 = Bool.true) :
    SynthLamBody M (lookupLoanExpr table p) := by
  unfold _root_.LeanDev.LLBCSharp.lookupLoanExpr
  induction table with
  | nil => exact .val (valSynthLams_of_hasNoLam _ (defaultValOfHLLCTy_hasNoLam hnf))
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩; simp only [List.findSome?_cons]
    by_cases hqp : (q == p) = Bool.true
    · simp only [hqp, ↓reduceIte]; exact ht q e List.mem_cons_self
    · simp only [Bool.not_eq_true] at hqp; simp only [hqp, Bool.false_eq_true, ↓reduceIte]
      exact ih fun q' e' hm => ht q' e' (List.mem_cons_of_mem _ hm)

def MaskRefines (m₁ m₀ : ValMask) : Prop :=
  m₁ = m₀ ∨ (m₀ = .any ∧ m₁ = .eq)

theorem MaskRefines.sub {m₁ m₀ : ValMask} (h : MaskRefines m₁ m₀) : m₁.Sub m₀ := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact .refl _
  · exact .any _

theorem MaskRefines.eq_of_eq {m₁ : ValMask} (h : MaskRefines m₁ .eq) : m₁ = .eq := by
  rcases h with rfl | ⟨hc, _⟩; rfl; cases hc

def EnvMaskClean (M : List (Var × ValMask)) : Prop :=
  ∀ x, (∀ j, x ≠ tmpVar j) → MaskRefines (lookupMask M x) (defaultVarMask x)

theorem EnvMaskClean.nil : EnvMaskClean [] := fun _ _ => .inl rfl

theorem EnvMaskClean.toMaskEnvClean {M : List (Var × ValMask)} (hc : EnvMaskClean M) : MaskEnvClean M :=
  ⟨fun id => (by simpa using hc (identToHLLC id) (identToHLLC_ne_tmpVar id) : MaskRefines _ .eq).eq_of_eq,
   fun σ => (by simpa using hc (symVar σ) (symVar_ne_tmpVar σ) : MaskRefines _ .eq).eq_of_eq⟩

theorem EnvMaskClean.cons_eq {M : List (Var × ValMask)} (hc : EnvMaskClean M) (y : Var) :
    EnvMaskClean ((y, .eq) :: M) := fun x hx => by
  by_cases h : y = x
  · subst h; rw [lookupMask_cons_self]; unfold defaultVarMask; split
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl rfl
  · rw [lookupMask_cons_ne h]; exact hc x hx

theorem EnvMaskClean.cons_backVar {M : List (Var × ValMask)} (hc : EnvMaskClean M) (a : AbsId) :
    EnvMaskClean ((backVar a, .any) :: M) := fun x hx => by
  by_cases h : backVar a = x
  · subst h; simp [MaskRefines]
  · rw [lookupMask_cons_ne h]; exact hc x hx

theorem EnvMaskClean.cons_tmpVar {M : List (Var × ValMask)} (hc : EnvMaskClean M) (j : Nat) (m : ValMask) :
    EnvMaskClean ((tmpVar j, m) :: M) := fun x hx => by
  rw [lookupMask_cons_ne (hx j).symm]; exact hc x hx

theorem SynthLamBody.letTuple_tmpVars (js : List Nat) :
    ∀ {M : List (Var × ValMask)} {e_tup body : HLLC.Expr} (tmpBase : Nat),
      SynthLamBody M e_tup →
      (∀ M', (∀ z, lookupMask M z = .eq → lookupMask M' z = .eq) →
        (∀ j ∈ js, lookupMask M' (tmpVar j) = .eq) → SynthLamBody M' body) →
      SynthLamBody M (letTuple (js.map tmpVar) e_tup body tmpBase) := by
  induction js with
  | nil =>
    intro M e_tup body tmpBase he hb
    exact .letIn tmpBase he (hb _ (fun _ hz => lookupMask_cons_eq_of_eq hz) nofun)
  | cons j rest ih =>
    intro M e_tup body tmpBase he hb
    cases rest with
    | nil =>
      exact .letIn j he (hb _ (fun _ hz => lookupMask_cons_eq_of_eq hz)
        fun j' hj' => by rcases List.mem_singleton.mp hj' with rfl; simp)
    | cons j₁ rs =>
      refine .letIn tmpBase he (.letIn j (.fst (.var (by simp))) (ih (tmpBase + 1)
        (.snd (.var (lookupMask_cons_eq_of_eq (by simp)))) fun M' hm' hj' => hb M'
          (fun z hz => hm' z (lookupMask_cons_eq_of_eq (lookupMask_cons_eq_of_eq hz)))
          fun k hk => ?_))
      rcases List.mem_cons.mp hk with rfl | htl
      · exact hm' _ (by simp)
      · exact hj' k htl

theorem SynthExpr.letTuple_eq (xs : List Var) :
    ∀ {M : List (Var × ValMask)} {e_tup body : HLLC.Expr} {m : ValMask} (tmpBase : Nat),
      EnvMaskClean M → SynthExpr M e_tup .eq →
      (∀ M', EnvMaskClean M' → SynthExpr M' body m) →
      SynthExpr M (letTuple xs e_tup body tmpBase) m := by
  induction xs with
  | nil => intro _ _ _ _ _ hc he hb; exact .letIn he (hb _ (hc.cons_eq _))
  | cons x rest ih =>
    intro M e_tup body m tmpBase hc he hb
    cases rest with
    | nil => exact .letIn he (hb _ (hc.cons_eq _))
    | cons r rs =>
      have hfst : SynthExpr ((tmpVar tmpBase, .eq) :: M) (.fst (.var (tmpVar tmpBase))) .eq :=
        .fst (.var (by simp; exact fun v₀ _ h => by subst h; cases v₀ <;> trivial)) (.refl .eq)
      have hsnd : SynthExpr ((x, .eq) :: (tmpVar tmpBase, .eq) :: M) (.snd (.var (tmpVar tmpBase))) .eq :=
        .snd (.var (by rw [lookupMask_cons_eq_of_eq (by simp)]; exact fun v₀ _ h => by subst h; cases v₀ <;> trivial))
          (.refl .eq)
      exact .letIn he (.letIn hfst (ih (tmpBase + 1) ((hc.cons_eq _).cons_eq _) hsnd hb))

theorem BindShrReleasesHLLC.synthExpr {M : List (Var × ValMask)} {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {k e : HLLC.Expr} {m : ValMask}
    (hshr : BindShrReleasesHLLC Ω_rem shrPairs k e) (hc : EnvMaskClean M)
    (hk : ∀ M', EnvMaskClean M' → SynthExpr M' k m) : SynthExpr M e m := by
  induction hshr generalizing M with
  | nil _ => exact hk M hc
  | cons he _ ih => exact .letIn (he.synthLamBody hc.toMaskEnvClean).to_synthExpr (ih (hc.cons_eq _) hk)

theorem SynthLamBody.congr_maskRefines {M₀ M₁ : List (Var × ValMask)} {e : HLLC.Expr}
    (hs : SynthLamBody M₀ e)
    (hm : ∀ x, e.hasVar x = Bool.true → MaskRefines (lookupMask M₁ x) (lookupMask M₀ x)) :
    SynthLamBody M₁ e := by
  induction hs generalizing M₁ with
  | val hw => exact .val hw
  | var hx => exact .var (hx ▸ hm _ (by simp [HLLC.Expr.hasVar])).eq_of_eq
  | panic => exact .panic
  | unop _ ih => exact .unop (ih hm)
  | binop _ _ iha ihb =>
    exact .binop (iha fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
      (ihb fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
  | pair _ _ iha ihb =>
    exact .pair (iha fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
      (ihb fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
  | fst _ ih => exact .fst (ih hm)
  | snd _ ih => exact .snd (ih hm)
  | inl _ ih => exact .inl (ih hm)
  | inr _ ih => exact .inr (ih hm)
  | ite _ _ _ ihc iht ihf =>
    exact .ite (ihc fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
      (iht fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
      (ihf fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
  | letIn j _ _ iha ihb =>
    refine .letIn j (iha fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx])) (ihb fun x hx => ?_)
    by_cases h : tmpVar j = x; (subst h; simp [MaskRefines])
    rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx])
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr =>
    refine .matchSum j₀ j₁ (ihs fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
      (ihl fun x hx => ?_) (ihr fun x hx => ?_)
    · by_cases h : tmpVar j₀ = x; (subst h; simp [MaskRefines])
      rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx])
    · by_cases h : tmpVar j₁ = x; (subst h; simp [MaskRefines])
      rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx])
  | appBack a _ iha => exact .appBack a (iha fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))

mutual
  theorem SynthExpr.congr_maskRefines :
      ∀ {M₀ M₁ : List (Var × ValMask)} {e : HLLC.Expr} {m : ValMask},
        SynthExpr M₀ e m →
        (∀ x, e.hasVar x = Bool.true → MaskRefines (lookupMask M₁ x) (lookupMask M₀ x)) →
        SynthExpr M₁ e m
    | _, _, .val _, _, .val hv hmh, _ => .val hv hmh
    | _, _, .var _, _, .var hsub, hm => .var ((hm _ (by simp [HLLC.Expr.hasVar])).sub.trans hsub)
    | _, _, .panic, _, .panic, _ => .panic
    | _, _, .unop _ _, _, .unop he hsub, hm => .unop (he.congr_maskRefines hm) hsub
    | _, _, .binop _ _ _, _, .binop ha hb hsub, hm =>
      .binop (ha.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (hb.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx])) hsub
    | _, _, .pair _ _, _, .pair ha hb hsub, hm =>
      .pair (ha.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (hb.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx])) hsub
    | _, _, .fst _, _, .fst he hsub, hm => .fst (he.congr_maskRefines hm) hsub
    | _, _, .snd _, _, .snd he hsub, hm => .snd (he.congr_maskRefines hm) hsub
    | _, _, .inl _, _, .inl he hsub, hm => .inl (he.congr_maskRefines hm) hsub
    | _, _, .inr _, _, .inr he hsub, hm => .inr (he.congr_maskRefines hm) hsub
    | _, _, .ite _ _ _, _, .ite hc ht hf, hm =>
      .ite (hc.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (ht.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (hf.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
    | _, _, .letIn y _ _, _, .letIn ha hb, hm =>
      .letIn (ha.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (hb.congr_maskRefines fun x hx => by
          by_cases h : y = x; (subst h; simp [MaskRefines])
          rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx]))
    | _, _, .matchSum _ x₀ _ x₁ _, _, .matchSum hsc hl hr, hm =>
      .matchSum (hsc.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (hl.congr_maskRefines fun x hx => by
          by_cases h : x₀ = x; (subst h; simp [MaskRefines])
          rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx]))
        (hr.congr_maskRefines fun x hx => by
          by_cases h : x₁ = x; (subst h; simp [MaskRefines])
          rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx]))
    | _, _, .loop _ y _, _, .loop hi hb, hm =>
      .loop (hi.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (hb.congr_maskRefines fun x hx => by
          by_cases h : y = x; (subst h; simp [MaskRefines])
          rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx]))
    | _, _, .app _ _, _, .app hf ha hsub, hm =>
      .app (hf.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx]))
        (ha.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVar, hx])) hsub
    | _, _, .lam _ _, _, @SynthExpr.lam _ idx _ _ hb hsub, hm =>
      .lam (hb.congr_maskRefines fun x hx => by
        by_cases h : tmpVar idx = x; (subst h; simp [MaskRefines])
        rw [lookupMask_cons_ne h, lookupMask_cons_ne h]; exact hm x (by simp [HLLC.Expr.hasVar, h, hx])) hsub
    | _, _, .call _ _, _, .call ha hsub, hm => .call (ha.congr_maskRefines hm) hsub

  theorem SynthExprArgs.congr_maskRefines :
      ∀ {M₀ M₁ : List (Var × ValMask)} {es : List HLLC.Expr},
        SynthExprArgs M₀ es →
        (∀ x, HLLC.Expr.hasVarList x es = Bool.true → MaskRefines (lookupMask M₁ x) (lookupMask M₀ x)) →
        SynthExprArgs M₁ es
    | _, _, [], .nil, _ => .nil
    | _, _, _ :: _, .cons he hes, hm =>
      .cons (he.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVarList, hx]))
        (hes.congr_maskRefines fun x hx => hm x (by simp [HLLC.Expr.hasVarList, hx]))
end

theorem SynthCont.lift {k : HLLC.Expr} (hk : SynthCont k) {M : List (Var × ValMask)}
    (hc : EnvMaskClean M) : SynthExpr M k .any :=
  hk.synth.congr_maskRefines fun x hx => hc x fun j hj => by subst hj; rw [hk.no_tmp j] at hx; cases hx

theorem holeToExprHLLC_noTmpVars {h : Hole} {e : HLLC.Expr}
    (he : holeToExprHLLC h = some e) : ExprNoTmpVars e := by
  induction h generalizing e with
  | id x => injection he with he'; subst he'; intro j; simp [HLLC.Expr.hasVar, identToHLLC_ne_tmpVar x j]
  | abs _ _ => cases he
  | step h₀ δ ih =>
    cases δ <;> simp only [holeToExprHLLC] at he
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he; intro j; exact ih he₀ j
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he; intro j; exact ih he₀ j
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he; intro j
      by_cases hj : tmpVar 0 = tmpVar j <;> simp [HLLC.Expr.hasVar, hj, ih he₀ j]
    · obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he; intro j
      by_cases hj : tmpVar 0 = tmpVar j <;> simp [HLLC.Expr.hasVar, hj, ih he₀ j]
    · exact ih he
    · exact ih he

theorem holeToExprStateHLLC_noTmpVars {Ω : State} {h : Hole} {e : HLLC.Expr}
    (he : holeToExprStateHLLC Ω h = some e) : ExprNoTmpVars e := by
  unfold holeToExprStateHLLC at he; split at he
  · injection he with he'; subst he'; intro j; simp [HLLC.Expr.hasVar, symVar_ne_tmpVar _ j]
  · injection he with he'; subst he'; intro j; simp [HLLC.Expr.hasVar, symVar_ne_tmpVar _ j]
  · cases he
  · cases he
  · cases he
  · exact holeToExprHLLC_noTmpVars he

theorem TranslateValHLLC.noTmpVars {Ω : State} {v : Val} {e : HLLC.Expr}
    (htr : TranslateValHLLC Ω v e) : ExprNoTmpVars e := by
  induction htr with
  | lit _ | bot _ | loanMut _ _ | ignored _ => intro _; rfl
  | sym σ _ => intro j; simp [HLLC.Expr.hasVar, symVar_ne_tmpVar σ j]
  | pair _ _ ih₀ ih₁ => intro j; simp [HLLC.Expr.hasVar, ih₀ j, ih₁ j]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih
  | borrowShr _ _ _ ih | borrowRes _ _ _ ih => exact ih

theorem holeUpdateExprHLLC_noTmpVars {h : Hole} {rhs : HLLC.Expr} {x : Var} {e_upd : HLLC.Expr}
    (hrhs : ExprNoTmpVars rhs) (hu : holeUpdateExprHLLC h rhs = some (x, e_upd)) :
    ExprNoTmpVars e_upd := by
  induction h generalizing rhs x e_upd with
  | id _ => simp only [holeUpdateExprHLLC, Option.some.injEq, Prod.mk.injEq] at hu; exact hu.2 ▸ hrhs
  | abs _ _ => cases hu
  | step h₀ δ ih =>
    cases δ <;> simp only [holeUpdateExprHLLC] at hu
    · cases he : holeToExprHLLC h₀ with
      | none => rw [he] at hu; cases hu
      | some eh =>
        rw [he] at hu
        exact ih (fun j => by simp [HLLC.Expr.hasVar, hrhs j, holeToExprHLLC_noTmpVars he j]) hu
    · cases he : holeToExprHLLC h₀ with
      | none => rw [he] at hu; cases hu
      | some eh =>
        rw [he] at hu
        exact ih (fun j => by simp [HLLC.Expr.hasVar, holeToExprHLLC_noTmpVars he j, hrhs j]) hu
    · exact ih (rhs := .inl rhs) (fun j => hrhs j) hu
    · exact ih (rhs := .inr rhs) (fun j => hrhs j) hu
    · exact ih hrhs hu
    · exact ih hrhs hu

theorem letTuple_hasVar_false (xs : List Var) :
    ∀ (e_tup body : HLLC.Expr) (tmpBase : Nat) {z : Var},
      e_tup.hasVar z = Bool.false → (z ∈ xs ∨ body.hasVar z = Bool.false) →
      (letTuple xs e_tup body tmpBase).hasVar z = Bool.false := by
  induction xs with
  | nil =>
    intro e_tup body tmpBase z he hb; dsimp [letTuple]
    by_cases ht : tmpVar tmpBase = z; (subst ht; simp [HLLC.Expr.hasVar, he])
    rcases hb with hm | hb'; cases hm; simp [HLLC.Expr.hasVar, he, hb']
  | cons x rest ih =>
    intro e_tup body tmpBase z he hb
    cases rest with
    | nil =>
      dsimp [letTuple]
      by_cases hx : x = z; (subst hx; simp [HLLC.Expr.hasVar, he])
      rcases hb with hm | hb'
      · exact False.elim (hx (List.mem_singleton.mp hm).symm)
      · simp [HLLC.Expr.hasVar, he, hb']
    | cons x₁ rx =>
      dsimp [letTuple]
      by_cases ht : tmpVar tmpBase = z; (subst ht; simp [HLLC.Expr.hasVar, he])
      by_cases hx : x = z; (subst hx; simp [HLLC.Expr.hasVar, ht, he])
      have hb' : z ∈ x₁ :: rx ∨ body.hasVar z = Bool.false := by
        rcases hb with hm | h
        · rcases List.mem_cons.mp hm with rfl | htl; exact False.elim (hx rfl); exact .inl htl
        · exact .inr h
      have hi := ih (.snd (.var (tmpVar tmpBase))) body (tmpBase + 1) (by simp [HLLC.Expr.hasVar, ht]) hb'
      simp [HLLC.Expr.hasVar, ht, he, hi]

end LeanDev.LLBCSharp
