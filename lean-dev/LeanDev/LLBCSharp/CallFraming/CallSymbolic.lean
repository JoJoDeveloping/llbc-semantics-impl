import LeanDev.LLBCSharp.SubstAndFrame.Frame
import LeanDev.LLBCSharp.CallFraming.Projections
import LeanDev.LLBCSharp.CallFraming.MatchSymbolic
import LeanDev.LLBCSharp.LLBCPlus.Preservation
import LeanDev.LLBCSharp.LLBCPlus.StateRelBridge
import LeanDev.LLBCSharp.HLLC.BridgeRefinement

namespace LeanDev.LLBCSharp

set_option autoImplicit false

/-- **Theorem C.4 (`StepEvalStmtEnv.preserves_rel`, Appendix C of arXiv:2404.02680)**:
    Combining Lemma C.1 (`EvalOpEnv.preserves_rel`, `EvalRvalEnv.preserves_rel`),
    Lemma C.2 (`AssignSwapVarEnv.preserves_rel`, `AssignWriteEnv.preserves_rel`),
    and Lemma C.3 (`ReorgEnv.preserves_rel`), step-indexed statement evaluation
    `StepEvalStmtEnv .llbcPlus` preserves `StateRelEnv`. -/
theorem StepEvalStmtEnv.preserves_rel
    (hreorg_pres : ∀ {S_l S_r S'_r : EnvState},
      S_l.WF → StateRelEnv S_l S_r → ReorgEnv .llbcPlus S_r S'_r →
      ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l S'_r)
    {prog : Prog} {n : Nat} {S_l S_r : EnvState} {s : Stmt} {res_r : StepResultEnv}
    (hS_l : S_l.isConcrete)
    (hS_wf : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (heval : StepEvalStmtEnv .llbcPlus prog n S_r s res_r) :
    ∃ res_l, StepEvalStmtEnv .llbcPlus prog n S_l s res_l ∧ StepResultRelEnv res_l res_r :=
  StepEvalStmtEnv.preserves_rel_of_reorg hreorg_pres hS_l hS_wf hrel heval

/-- **Divergence Preservation (`DivergesEnv.preserves_rel`, Appendix C of arXiv:2404.02680)**:
    If `StateRelEnv S_l S_r` and `s` diverges from `S_r` in `LLBC+`, then `s` diverges from `S_l` in `LLBC+`. -/
theorem DivergesEnv.preserves_rel
    (hreorg_pres : ∀ {S_l S_r S'_r : EnvState},
      S_l.WF → StateRelEnv S_l S_r → ReorgEnv .llbcPlus S_r S'_r →
      ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l S'_r)
    {prog : Prog} {S_l S_r : EnvState} {s : Stmt}
    (hS_l : S_l.isConcrete)
    (hS_wf : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hdiv : DivergesEnv .llbcPlus prog S_r s) :
    DivergesEnv .llbcPlus prog S_l s := by
  intro n
  obtain ⟨res_l, heval_l, hres_rel⟩ := StepEvalStmtEnv.preserves_rel hreorg_pres hS_l hS_wf hrel (hdiv n)
  cases hres_rel with
  | div => exact heval_l

/-! ### Call-Frame Substitution and Signature-Instantiation Helpers -/

theorem List.forall₂_valCoarsen_isSymFree {vs_m vs_a : List Val}
    (hvcs : List.Forall₂ ValCoarsen vs_m vs_a) (w : Val) (hw : w ∈ vs_m) :
    w.isSymFree = Bool.true := by
  induction hvcs with
  | nil => contradiction
  | cons hvc hvcs' ih =>
    cases hw with
    | head _ => exact hvc.isSymFree_left
    | tail _ h_tl => exact ih h_tl

def IdSubst.callFrame (B : Nat) : IdSubst where
  loan := fun ℓ => 2 * ℓ + B
  sym := fun σ => 2 * σ + B
  absId := fun a => 2 * a + B
  unnamed := fun u => 2 * u + B
  var := id

theorem IdSubst.callFrame_inj (B : Nat) : (IdSubst.callFrame B).Injective where
  loan _ _ h := Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
  sym _ _ h := Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
  absId _ _ h := Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
  unnamed _ _ h := Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
  var _ _ h := h

private theorem WellTypedArg.of_stateCoarsen_valCoarsen
    {Ω_m Ω_a : State} {regions : List RegionVar} {v_m v_a : Val} {τ : Ty}
    (hc : StateCoarsen Ω_m Ω_a)
    (hvc : ValCoarsen v_m v_a)
    (ht : WellTypedArg Ω_a regions v_a τ) :
    WellTypedArg Ω_m regions v_m τ := by
  induction ht generalizing v_m with
  | symbolic hnoBor _ _ _ =>
    exact .symbolic hnoBor (by rwa [hvc.isPlainVal_eq]) (by rwa [hvc.sizeof_eq]) (by rwa [hvc.ty_eq])
  | pair _ _ ih₀ ih₁ =>
    cases hvc with
    | pair hvc₀ hvc₁ =>
      exact .pair (ih₀ hvc₀) (ih₁ hvc₁)
  | shared hmem hnoBor hloan _ _ _ =>
    cases hvc with
    | borrowShr ℓ _ =>
      obtain ⟨u_m, hlook_m, hvc_u⟩ := hc.lookup_of_right hloan
      cases hvc_u with
      | loanShr _ hvc_shr =>
        exact .shared hmem hnoBor hlook_m (by rwa [hvc_shr.isPlainVal_eq]) (by rwa [hvc_shr.sizeof_eq]) (by rwa [hvc_shr.ty_eq])
  | «mut» hmem hnoBor _ _ _ =>
    cases hvc with
    | borrowMut ℓ hvc₀ =>
      exact .mut hmem hnoBor (by rwa [hvc₀.isPlainVal_eq]) (by rwa [hvc₀.sizeof_eq]) (by rwa [hvc₀.ty_eq])

private theorem WellTypedArg.forall₂_of_stateCoarsen_valCoarsen
    {Ω_m Ω_a : State} {regions : List RegionVar} {vs_m vs_a : List Val} {paramTys : List Ty}
    (hc : StateCoarsen Ω_m Ω_a)
    (hvcs : List.Forall₂ ValCoarsen vs_m vs_a)
    (hts : List.Forall₂ (WellTypedArg Ω_a regions) vs_a paramTys) :
    List.Forall₂ (WellTypedArg Ω_m regions) vs_m paramTys := by
  induction hvcs generalizing paramTys with
  | nil =>
    cases hts
    exact .nil
  | cons hvc hvcs ih =>
    cases hts with
    | cons ht hts =>
      exact .cons (WellTypedArg.of_stateCoarsen_valCoarsen hc hvc ht) (ih hts)

private theorem ProjInput.of_valCoarsen
    {ρ : RegionVar} {v_m v_a v' : Val} {τ : Ty}
    (hvc : ValCoarsen v_m v_a)
    (hp : ProjInput ρ v_a τ v') :
    ProjInput ρ v_m τ v' := by
  induction hp generalizing v_m with
  | ignore hnoReg => exact .ignore hnoReg
  | pair _ _ ih₀ ih₁ =>
    cases hvc with
    | pair hvc₀ hvc₁ =>
      exact .pair (ih₀ hvc₀) (ih₁ hvc₁)
  | shared hnoBor =>
    cases hvc with
    | borrowShr ℓ _ =>
      exact .shared hnoBor
  | «mut» =>
    cases hvc with
    | borrowMut ℓ hvc₀ =>
      have h := hvc₀.invariants.2.2.1
      exact .mut (by rwa [h])

private theorem ProjInputs.of_valCoarsen
    {ρ : RegionVar} {vs_m vs_a : List Val} {paramTys : List Ty} {ps : List Val}
    (hvcs : List.Forall₂ ValCoarsen vs_m vs_a)
    (hps : ProjInputs ρ vs_a paramTys ps) :
    ProjInputs ρ vs_m paramTys ps := by
  induction hvcs generalizing ps paramTys with
  | nil =>
    cases hps
    exact .nil
  | cons hvc hvcs ih =>
    cases hps with
    | cons hp hps =>
      exact .cons (ProjInput.of_valCoarsen hvc hp) (ih hps)

theorem instSig_pullback_coarsen_shrValid
    {Ω_n_mid Ω_n : State} {argVals vs_m : List Val}
    (hvcs : List.Forall₂ ValCoarsen vs_m argVals)
    (hc_n : StateCoarsen Ω_n_mid Ω_n)
    (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true →
      ∃ h v_shr, Ω_n.lookup h = some (.loanShr ℓ v_shr)) :
    ∀ v ∈ vs_m, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ h v_shr, Ω_n_mid.lookup h = some (.loanShr ℓ v_shr) := by
  induction hvcs with
  | nil =>
    intro _ h
    cases h
  | cons hvc hvcs ih =>
    intro v hv ℓ hshr
    cases hv with
    | head _ =>
      have hvc_shr : _ = _ := (hvc.invariants.2.2.2.2.2 ℓ).2.2.2.2.1
      rw [hvc_shr] at hshr
      obtain ⟨h, v_shr_a, hlook⟩ := hshrValid _ (.head _) ℓ hshr
      obtain ⟨v_shr_m, hlook_m, hvc_shr_look⟩ := hc_n.lookup_of_right hlook
      cases hvc_shr_look with
      | loanShr _ hvc_shr_inner =>
        exact ⟨h, _, hlook_m⟩
    | tail _ ht =>
      apply ih (fun v hv ℓ hshr => hshrValid v (.tail _ hv) ℓ hshr) v ht ℓ hshr

theorem instSig_pullback_coarsen_disjOut
    {argVals vs_m : List Val} {v_out : Val}
    (hvcs : List.Forall₂ ValCoarsen vs_m argVals)
    (hdisjOut : ∀ v ∈ argVals, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false) :
    ∀ v ∈ vs_m, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false := by
  induction hvcs with
  | nil => intro _ hv; cases hv
  | cons hvc _ ih =>
    intro v hv ℓ hout_l
    cases hv with
    | head _ =>
      rw [(hvc.invariants.2.2.2.2.2 ℓ).1]
      exact hdisjOut _ (.head _) ℓ hout_l
    | tail _ ht =>
      exact ih (fun w hw => hdisjOut w (.tail _ hw)) v ht ℓ hout_l

theorem instSig_pullback_coarsen
    {Ω_n_mid Ω_n : State} {regions : List RegionVar} {paramTys : List Ty} {argVals vs_m : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω_n regions paramTys argVals retTy As v_out)
    (hvcs : List.Forall₂ ValCoarsen vs_m argVals)
    (hc_n : StateCoarsen Ω_n_mid Ω_n) :
    ∃ (A_in A_out : RegionVar → List Val) (absIds : List AbsId),
      As = (absIds.zip regions).map (fun (id, ρ) => { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ }) ∧
      absIds.length = regions.length ∧
      absIds.Nodup ∧
      (∀ id ∈ absIds, Ω_n_mid.FreshAbsId id) ∧
      List.Forall₂ (WellTypedArg Ω_n_mid regions) vs_m paramTys ∧
      (∀ ρ ∈ regions, ProjInputs ρ vs_m paramTys (A_in ρ)) ∧
      ProjOutput Ω_n retTy v_out A_out ∧
      (∀ v ∈ vs_m, ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ h v_shr, Ω_n_mid.lookup h = some (.loanShr ℓ v_shr)) ∧
      (∀ v ∈ vs_m, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false) := by
  cases hinst with
  | mk hlen hnodupAbs hfreshAbs htyped hin hout hshrValid hdisjOut =>
    refine ⟨_, _, _, rfl, hlen, hnodupAbs, ?_, ?_, ?_, hout, ?_, ?_⟩
    · intro id hid
      rw [StateCoarsen.freshAbsId_iff hc_n]
      exact hfreshAbs id hid
    · exact WellTypedArg.forall₂_of_stateCoarsen_valCoarsen hc_n hvcs htyped
    · intro ρ hρ
      exact ProjInputs.of_valCoarsen hvcs (hin ρ hρ)
    · exact instSig_pullback_coarsen_shrValid hvcs hc_n hshrValid
    · exact instSig_pullback_coarsen_disjOut hvcs hdisjOut

theorem exists_freshOddSym (Ω : State) : ∃ σ, Ω.FreshSym σ ∧ σ % 2 = 1 := by
  let σ := Ω.maxSym
  have h_mod := Nat.mod_two_eq_zero_or_one σ
  rcases h_mod with h_mod | h_mod
  · refine ⟨σ + 1, State.freshSym_of_maxSym_lt (by omega), ?_⟩
    rw [Nat.add_mod, h_mod]
  · refine ⟨σ + 2, State.freshSym_of_maxSym_lt (by omega), ?_⟩
    rw [Nat.add_mod, h_mod]

theorem exists_freshAbsId (Ω : State) : ∃ id, Ω.FreshAbsId id := by
  refine ⟨Ω.maxAbsId + 1, State.freshAbsId_of_maxAbsId_lt (by omega)⟩

theorem exists_freshUnnamed (Ω : State) : ∃ u, Ω (.unnamed u) = none := by
  refine ⟨Ω.maxUnnamed + 1, Ω.unnamed_eq_none_of_maxUnnamed_lt (by omega)⟩

theorem State.FreshLoan.pushAbs_custom {Ω : State} {ℓ : Loan} {A : RegionAbs}
    (hfresh : Ω.FreshLoan ℓ) (hA : ∀ v ∈ A.vals, v.containsLoan ℓ = Bool.false) :
    (Ω.pushAbs A).FreshLoan ℓ := by
  rintro (⟨id, w, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hfresh (Or.inl ⟨id, w, hlook, hcon⟩)
  · rcases List.mem_append.mp hB with hB | hB
    · exact hfresh (Or.inr ⟨B, hB, hcon⟩)
    · rcases List.mem_singleton.mp hB with rfl
      simp only [RegionAbs.containsLoan, List.any_eq_true] at hcon
      rcases hcon with ⟨v, hv_mem, hv_con⟩
      have := hA v hv_mem
      rw [hv_con] at this
      contradiction

theorem State.FreshSym.pushAbs_custom {Ω : State} {σ : SymId} {A : RegionAbs}
    (hfresh : Ω.FreshSym σ) (hA : ∀ v ∈ A.vals, v.containsSym σ = Bool.false) :
    (Ω.pushAbs A).FreshSym σ := by
  rintro (⟨id, w, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hfresh (Or.inl ⟨id, w, hlook, hcon⟩)
  · rcases List.mem_append.mp hB with hB | hB
    · exact hfresh (Or.inr ⟨B, hB, hcon⟩)
    · rcases List.mem_singleton.mp hB with rfl
      simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
      rcases hcon with ⟨v, hv_mem, hv_con⟩
      have := hA v hv_mem
      rw [hv_con] at this
      contradiction

theorem WellTypedArg.ty_eq_of_hasBorrows_false {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (hwt : WellTypedArg Ω regions v τ) (hnoBor : τ.hasBorrows = Bool.false) : v.ty = τ := by
  induction hwt with
  | symbolic _ _ _ hty => exact hty
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
    simp [Val.ty, ih₀ hnoBor.1, ih₁ hnoBor.2]
  | shared => exact False.elim (Bool.noConfusion hnoBor)
  | «mut» => exact False.elim (Bool.noConfusion hnoBor)

private theorem containsSym_false_of_lookup_freshSym {Ω : State} {h : Hole} {w : Val} {σ : SymId}
    (hf : Ω.FreshSym σ) (hlook : Ω.lookup h = some w) :
    w.containsSym σ = Bool.false := by
  cases hc : w.containsSym σ with
  | false => rfl
  | true => exact False.elim (hf (EnvState.containsSym_of_lookup hlook hc))

/-! ### `State`-level helper lemmas for the bootstrap `StateRel` -/

/-- The `State`-level refinement `StateRel` preserves `State.AllUniqueAbs`
    (adapted from `StateRelHLLC.preserves_allUniqueAbs`). -/
private theorem StateRel.preserves_allUniqueAbs {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (h : Ω_l.AllUniqueAbs) : Ω_r.AllUniqueAbs := by
  induction hrel with
  | refl => exact h
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | toSymbolic _ _ _ hupd _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | moveValue _ _ _ _ hupd _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; simpa [State.set] using (State.abs_map_absId_update hupd).symm ▸ h
  | @toAbs Ω₀ u _ _ _ _ hnodup hfresh =>
    exact (show (Ω₀.erase (.unnamed u)).AllUniqueAbs from h).pushAbsList hnodup (fun A hA => hfresh A hA)
  | mergeAbs _ _ _ _ _ _ hfreshAbs _ _ =>
    exact ((h.removeAbs _).removeAbs _).pushAbs hfreshAbs
  | clearAbs _ _ _ =>
    exact h.removeAbs _
  | freshMutLoan _ _ hupd _ _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; simpa [State.set] using (State.abs_map_absId_update hupd).symm ▸ h
  | freshSharedLoan _ _ hupd _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | reborrowMutBorrow _ _ hupd _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; simpa [State.set] using (State.abs_map_absId_update hupd).symm ▸ h
  | freshSharedBorrow _ _ _ =>
    exact h
  | reborrowSharedLoan _ _ _ hfreshAbs hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    have heq := (hrewSplits.abs_map_absId_eq).trans ((hrew.abs_map_absId_eq).trans (State.abs_map_absId_update hupd))
    exact State.AllUniqueAbs.pushAbs (by unfold State.AllUniqueAbs at h ⊢; rwa [heq])
      (State.FreshAbsId.of_abs_map_eq heq hfreshAbs)
  | absEndSharedLoan _ _ _ hupd _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | absEndDupSharedBorrow _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | reborrowSharedBorrow _ _ _ hfreshAbs hupd hrew _ _ _ _ _ _ hrewSplits =>
    have heq := (hrewSplits.abs_map_absId_eq).trans ((hrew.abs_map_absId_eq).trans (State.abs_map_absId_update hupd))
    exact State.AllUniqueAbs.pushAbs (by unfold State.AllUniqueAbs at h ⊢; rwa [heq])
      (State.FreshAbsId.of_abs_map_eq heq hfreshAbs)
  | absClearValue _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | absDeconstructPair _ _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | absDeconstructSum _ _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | anonValue _ _ =>
    exact h
  | absPerm _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | @substLoan Ω₀ ℓ_new ℓ_old _ _ =>
    unfold State.AllUniqueAbs at h ⊢
    have heq : (Ω₀.substLoan ℓ_new ℓ_old).abs.map RegionAbs.absId = Ω₀.abs.map RegionAbs.absId := by
      simp only [State.substLoan, List.map_map]
      congr 1
    rwa [heq]
  | botCongr _ hupd _ _ | borrowCongr _ _ hupd _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]

/-- `State`-level projection of `StateRelEnv.frame_mutBorrow_arg` (for symbol-free `v₀`). -/
private theorem StateRel.frame_mutBorrow_arg {Ω Ω₁ Ω₂ Ω₃ : State} {h : Hole}
    {ℓ₀ ℓ_ext ℓ_in : Loan} {v₀ : Val} {σ_in : SymId} {τ : Ty}
    {u₁ u₂ : Unnamed} {absId_reb absId_in : AbsId} {ρ : RegionVar}
    {r_reb r_in : List RegionVar}
    (hlook : Ω.lookup h = some (.borrowMut ℓ₀ v₀))
    (hnotAbs : h.insideAbs = Bool.false)
    (hplain : v₀.isPlainVal = Bool.true)
    (hsize : v₀.sizeof = τ.sizeof)
    (hty : v₀.ty = τ)
    (hfreshLoan_ext : Ω.FreshLoan ℓ_ext)
    (hupd₁ : Ω.update h (.borrowMut ℓ_ext v₀) = some Ω₁)
    (hfreshAnon₁ : Ω₁ (.unnamed u₁) = none)
    (hfreshAbs_reb : Ω₁.FreshAbsId absId_reb)
    (hfreshLoan_in :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] }).FreshLoan ℓ_in)
    (hupd₂ :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] }).update h (.borrowMut ℓ_in v₀) = some Ω₂)
    (hfreshAnon₂ : Ω₂ (.unnamed u₂) = none)
    (hfreshAbs_in : Ω₂.FreshAbsId absId_in)
    (hfreshSym_in :
      (Ω₂.pushAbs { absId := absId_in, regions := r_in, vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }).FreshSym σ_in)
    (hupd₃ :
      (Ω₂.pushAbs { absId := absId_in, regions := r_in, vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }).update (.step h .borrowMut) (.sym σ_in τ) = some Ω₃)
    (hsf : v₀.isSymFree = Bool.true) :
    StateRel Ω Ω₃ ∧
    ReborrowExtSpec [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] [.borrowMut ℓ_ext (.ignored τ)]
      [.borrowMut ℓ₀ (.ignored τ)] (projInputBorrows ρ (.borrowMut ℓ₀ v₀) (.refMut ρ τ)) := by
  obtain ⟨⟨ρ₃, hrel⟩, hspec⟩ := StateRelEnv.frame_mutBorrow_arg (S := { Ω := Ω, ρ := [] }) (ρ := ρ)
    (r_reb := r_reb) (r_in := r_in) hlook hnotAbs hplain hsize hty hfreshLoan_ext hupd₁ hfreshAnon₁
    hfreshAbs_reb hfreshLoan_in hupd₂ hfreshAnon₂ hfreshAbs_in hfreshSym_in hupd₃
    (fun σ hmem => by
      have hc := (Val.containsSym_iff_mem_allSyms (v := v₀) (σ := σ)).mpr hmem
      rw [Val.containsSym_eq_false_of_isSymFree hsf σ] at hc; cases hc)
  exact ⟨hrel.toStateRel, hspec⟩

/-- `State`-level projection of `StateRelEnv.frame_sharedBorrow_arg`. -/
private theorem StateRel.frame_sharedBorrow_arg {Ω Ω₁ Ω₂ : State} {h_loan h : Hole}
    {ℓ₀ ℓ_ext ℓ_in : Loan} {v_shr : Val} {σ_ext σ_in : SymId} {τ : Ty}
    {absId_reb absId_in : AbsId} {ρ : RegionVar}
    {r_reb r_in : List RegionVar}
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₀ v_shr))
    (hplain : v_shr.isPlainVal = Bool.true)
    (hlook : Ω.lookup h = some (.borrowShr ℓ₀ τ))
    (hnotAbs : h.insideAbs = Bool.false)
    (hsize : v_shr.sizeof = τ.sizeof)
    (hty : v_shr.ty = τ)
    (hfreshLoan_ext : Ω.FreshLoan ℓ_ext)
    (hfreshSym_ext : Ω.FreshSym σ_ext)
    (hfreshAbs_reb : Ω.FreshAbsId absId_reb)
    (hupd₁ : Ω.update h (.borrowShr ℓ_ext τ) = some Ω₁)
    (hfreshLoan_in :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshLoan ℓ_in)
    (hfreshSym_in :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshSym σ_in)
    (hfreshAbs_in :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshAbsId absId_in)
    (hupd₂ :
      (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }).update h (.borrowShr ℓ_in τ) = some Ω₂)
    (huniq_loan : h_loan.UniqueAbsIn Ω) :
    StateRel Ω (Ω₂.pushAbs { absId := absId_in, regions := r_in, vals := [.borrowShr ℓ_ext τ, .loanShr ℓ_in (.sym σ_in τ)] }) ∧
    ReborrowExtSpec [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] [.borrowShr ℓ_ext τ]
      [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)]
      (projInputBorrows ρ (.borrowShr ℓ₀ τ) (.ref ρ τ)) := by
  obtain ⟨⟨ρ₂, hrel⟩, hspec⟩ := StateRelEnv.frame_sharedBorrow_arg (S := { Ω := Ω, ρ := [] }) (ρ := ρ)
    (r_reb := r_reb) (r_in := r_in) hloan hplain hlook hnotAbs hsize hty hfreshLoan_ext hfreshSym_ext
    hfreshAbs_reb hupd₁ hfreshLoan_in hfreshSym_in hfreshAbs_in hupd₂ huniq_loan
  exact ⟨hrel.toStateRel, hspec⟩

/-- Restricted parameter-framing relation capturing the 5 `StateRel` combinators used by
    `frame_single_arg` and `frame_params_list`, enabling clean environment lifting in Phase 2. -/
inductive FrameParamRel : State → State → Prop where
  | refl (Ω : State) : FrameParamRel Ω Ω
  | trans {Ω₀ Ω₁ Ω₂ : State} : FrameParamRel Ω₀ Ω₁ → FrameParamRel Ω₁ Ω₂ → FrameParamRel Ω₀ Ω₂
  | toSymbolic {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      (hnotAbs : h.insideAbs = Bool.false)
      (hlook : Ω_l.lookup h = some v)
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω_l.FreshSym σ)
      (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
      (hsize : v.sizeof = τ.sizeof)
      (hty : v.ty = τ)
      (huniq : h.UniqueAbsIn Ω_l) :
      FrameParamRel Ω_l Ω_r
  | mutBorrow {Ω Ω₁ Ω₂ Ω₃ : State} {h : Hole}
      {ℓ₀ ℓ_ext ℓ_in : Loan} {v₀ : Val} {σ_in : SymId} {τ : Ty}
      {u₁ u₂ : Unnamed} {absId_reb absId_in : AbsId}
      {r_reb r_in : List RegionVar}
      (hlook : Ω.lookup h = some (.borrowMut ℓ₀ v₀))
      (hnotAbs : h.insideAbs = Bool.false)
      (hplain : v₀.isPlainVal = Bool.true)
      (hsize : v₀.sizeof = τ.sizeof)
      (hty : v₀.ty = τ)
      (hfreshLoan_ext : Ω.FreshLoan ℓ_ext)
      (hupd₁ : Ω.update h (.borrowMut ℓ_ext v₀) = some Ω₁)
      (hfreshAnon₁ : Ω₁ (.unnamed u₁) = none)
      (hfreshAbs_reb : Ω₁.FreshAbsId absId_reb)
      (hfreshLoan_in :
        (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] }).FreshLoan ℓ_in)
      (hupd₂ :
        (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] }).update h (.borrowMut ℓ_in v₀) = some Ω₂)
      (hfreshAnon₂ : Ω₂ (.unnamed u₂) = none)
      (hfreshAbs_in : Ω₂.FreshAbsId absId_in)
      (hfreshSym_in :
        (Ω₂.pushAbs { absId := absId_in, regions := r_in, vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }).FreshSym σ_in)
      (hupd₃ :
        (Ω₂.pushAbs { absId := absId_in, regions := r_in, vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }).update (.step h .borrowMut) (.sym σ_in τ) = some Ω₃)
      (hsf : v₀.isSymFree = Bool.true) :
      FrameParamRel Ω Ω₃
  | sharedBorrow {Ω Ω₁ Ω₂ : State} {h_loan h : Hole}
      {ℓ₀ ℓ_ext ℓ_in : Loan} {v_shr : Val} {σ_ext σ_in : SymId} {τ : Ty}
      {absId_reb absId_in : AbsId}
      {r_reb r_in : List RegionVar}
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ₀ v_shr))
      (hplain : v_shr.isPlainVal = Bool.true)
      (hlook : Ω.lookup h = some (.borrowShr ℓ₀ τ))
      (hnotAbs : h.insideAbs = Bool.false)
      (hsize : v_shr.sizeof = τ.sizeof)
      (hty : v_shr.ty = τ)
      (hfreshLoan_ext : Ω.FreshLoan ℓ_ext)
      (hfreshSym_ext : Ω.FreshSym σ_ext)
      (hfreshAbs_reb : Ω.FreshAbsId absId_reb)
      (hupd₁ : Ω.update h (.borrowShr ℓ_ext τ) = some Ω₁)
      (hfreshLoan_in :
        (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshLoan ℓ_in)
      (hfreshSym_in :
        (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshSym σ_in)
      (hfreshAbs_in :
        (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }).FreshAbsId absId_in)
      (hupd₂ :
        (Ω₁.pushAbs { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }).update h (.borrowShr ℓ_in τ) = some Ω₂)
      (huniq_loan : h_loan.UniqueAbsIn Ω) :
      FrameParamRel Ω (Ω₂.pushAbs { absId := absId_in, regions := r_in, vals := [.borrowShr ℓ_ext τ, .loanShr ℓ_in (.sym σ_in τ)] })

theorem FrameParamRel.toStateRel {Ω₁ Ω₂ : State} (h : FrameParamRel Ω₁ Ω₂) : StateRel Ω₁ Ω₂ := by
  induction h with
  | refl Ω => exact .refl Ω
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | toSymbolic _ hlook hplain hfresh hupd hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | mutBorrow hlook hnotAbs hplain hsize hty hfl₁ hupd₁ hfa₁ hfab₁ hfl₂ hupd₂ hfa₂ hfab₂ hfs₂ hupd₃ hsf =>
    exact (StateRel.frame_mutBorrow_arg (ρ := 0) hlook hnotAbs hplain hsize hty hfl₁ hupd₁ hfa₁
      hfab₁ hfl₂ hupd₂ hfa₂ hfab₂ hfs₂ hupd₃ hsf).1
  | sharedBorrow hloan hplain hlook hnotAbs hsize hty hfl₁ hfs₁ hfab₁ hupd₁ hfl₂ hfs₂ hfab₂ hupd₂ huniq =>
    exact (StateRel.frame_sharedBorrow_arg (ρ := 0) hloan hplain hlook hnotAbs hsize hty hfl₁ hfs₁
      hfab₁ hupd₁ hfl₂ hfs₂ hfab₂ hupd₂ huniq).1

theorem FrameParamRel.preserves_allUniqueAbs {Ω₁ Ω₂ : State}
    (h : FrameParamRel Ω₁ Ω₂) (hu : Ω₁.AllUniqueAbs) : Ω₂.AllUniqueAbs :=
  h.toStateRel.preserves_allUniqueAbs hu

theorem WellTypedArg.mono_lookup {Ω Ω' : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (hwt : WellTypedArg Ω regions v τ)
    (hmono : ∀ ℓ v_shr h_loan, v.containsBorrowShrRes ℓ = Bool.true → v_shr.isPlainVal = Bool.true →
      Ω.lookup h_loan = some (.loanShr ℓ v_shr) → Ω'.lookup h_loan = some (.loanShr ℓ v_shr)) :
    WellTypedArg Ω' regions v τ := by
  induction hwt with
  | symbolic hnoBor hplain hsize hty => exact .symbolic hnoBor hplain hsize hty
  | pair _ _ ih₀ ih₁ =>
    exact .pair
      (ih₀ (fun ℓ v_shr h_loan h_in hplain hlook => hmono ℓ v_shr h_loan (by simp [Val.containsBorrowShrRes, h_in]) hplain hlook))
      (ih₁ (fun ℓ v_shr h_loan h_in hplain hlook => hmono ℓ v_shr h_loan (by simp [Val.containsBorrowShrRes, h_in]) hplain hlook))
  | shared hmem hnoBor hlook hplain hsize hty =>
    exact .shared hmem hnoBor (hmono _ _ _ (by simp [Val.containsBorrowShrRes]) hplain hlook) hplain hsize hty
  | «mut» hmem hnoBor hplain hsize hty => exact .mut hmem hnoBor hplain hsize hty

private theorem AbsMap.containsLoan_append_iff {A₀ A₁ : RegionVar → List Val} {ℓ : Loan} :
    AbsMap.containsLoan (fun ρ => A₀ ρ ++ A₁ ρ) ℓ ↔
      AbsMap.containsLoan A₀ ℓ ∨ AbsMap.containsLoan A₁ ℓ := by
  constructor
  · rintro ⟨ρ, w, hw, hcon⟩
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact Or.inl ⟨ρ, w, hw₀, hcon⟩
    · exact Or.inr ⟨ρ, w, hw₁, hcon⟩
  · rintro (⟨ρ, w, hw₀, hcon⟩ | ⟨ρ, w, hw₁, hcon⟩)
    · exact ⟨ρ, w, List.mem_append_left _ hw₀, hcon⟩
    · exact ⟨ρ, w, List.mem_append_right _ hw₁, hcon⟩

private theorem AbsMap.containsSym_append_iff {A₀ A₁ : RegionVar → List Val} {σ : SymId} :
    AbsMap.containsSym (fun ρ => A₀ ρ ++ A₁ ρ) σ ↔
      AbsMap.containsSym A₀ σ ∨ AbsMap.containsSym A₁ σ := by
  constructor
  · rintro ⟨ρ, w, hw, hcon⟩
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact Or.inl ⟨ρ, w, hw₀, hcon⟩
    · exact Or.inr ⟨ρ, w, hw₁, hcon⟩
  · rintro (⟨ρ, w, hw₀, hcon⟩ | ⟨ρ, w, hw₁, hcon⟩)
    · exact ⟨ρ, w, List.mem_append_left _ hw₀, hcon⟩
    · exact ⟨ρ, w, List.mem_append_right _ hw₁, hcon⟩

private theorem InitExtern.not_containsSym {Ω : State} {τ : Ty} {A_ext : RegionVar → List Val}
    (hext : InitExtern Ω τ A_ext) (σ : SymId) :
    ¬ AbsMap.containsSym A_ext σ := by
  induction hext with
  | symbolic _ =>
    rintro ⟨_, _, hw, _⟩; nomatch hw
  | pair _ _ _ ih₀ ih₁ =>
    rintro ⟨ρ, w, hw, hcon⟩
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact ih₀ ⟨ρ, w, hw₀, hcon⟩
    · exact ih₁ ⟨ρ, w, hw₁, hcon⟩
  | shared _ _ =>
    rintro ⟨_, _, hw, hcon⟩
    dsimp only at hw
    split at hw <;> simp_all [Val.containsSym]
  | «mut» _ _ =>
    rintro ⟨_, _, hw, hcon⟩
    dsimp only at hw
    split at hw <;> simp_all [Val.containsSym]

private theorem InitExtern.pair_inv {Ω : State} {τ₀ τ₁ : Ty} {A_ext : RegionVar → List Val}
    (hext : InitExtern Ω (.pair τ₀ τ₁) A_ext) :
    ∃ A_ext₀ A_ext₁ : RegionVar → List Val,
      A_ext = (fun ρ => A_ext₀ ρ ++ A_ext₁ ρ) ∧
      InitExtern Ω τ₀ A_ext₀ ∧
      InitExtern Ω τ₁ A_ext₁ ∧
      DisjAbsLoan A_ext₀ A_ext₁ := by
  cases hext with
  | symbolic hnoBor =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
    exact ⟨fun _ => [], fun _ => [], rfl, .symbolic hnoBor.1, .symbolic hnoBor.2,
      fun _ ⟨_, _, hw, _⟩ => by nomatch hw⟩
  | pair h₀ h₁ hdisj =>
    exact ⟨_, _, rfl, h₀, h₁, hdisj⟩

private theorem WellTypedArg.pair_inv_of_isSymFree {Ω : State} {regions : List RegionVar}
    {v_m : Val} {τ₀ τ₁ : Ty}
    (hwt : WellTypedArg Ω regions v_m (.pair τ₀ τ₁))
    (hsf : v_m.isSymFree = Bool.true) :
    ∃ v_m₀ v_m₁,
      v_m = .pair v_m₀ v_m₁ ∧
      WellTypedArg Ω regions v_m₀ τ₀ ∧
      WellTypedArg Ω regions v_m₁ τ₁ ∧
      v_m₀.isSymFree = Bool.true ∧
      v_m₁.isSymFree = Bool.true := by
  cases hwt with
  | pair h₀ h₁ =>
    simp only [Val.isSymFree, Bool.and_eq_true] at hsf
    exact ⟨_, _, rfl, h₀, h₁, hsf.1, hsf.2⟩
  | symbolic hnoBor hplain _ hty =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
    cases v_m with
    | lit l => cases l <;> simp [Val.ty] at hty
    | sym _ _ => simp [Val.isSymFree] at hsf
    | left _ _ | right _ _ => simp [Val.ty] at hty
    | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
      simp [Val.isPlainVal] at hplain
    | pair v_m₀ v_m₁ =>
      simp only [Val.ty, Ty.pair.injEq] at hty
      simp only [Val.isPlainVal, Val.isSymFree, Bool.and_eq_true] at hplain hsf
      exact ⟨v_m₀, v_m₁, rfl,
        .symbolic hnoBor.1 hplain.1 (by rw [← hty.1, Val.sizeof_ty]) hty.1,
        .symbolic hnoBor.2 hplain.2 (by rw [← hty.2, Val.sizeof_ty]) hty.2,
        hsf.1, hsf.2⟩

private theorem WellTypedArg.containsLoanShr_false {Ω : State} {regions : List RegionVar}
    {v : Val} {τ : Ty} (hwt : WellTypedArg Ω regions v τ) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction hwt with
  | symbolic _ hplain _ _ => exact Val.containsLoanShr_false_of_isPlainVal hplain ℓ
  | pair _ _ ih₀ ih₁ => simp [Val.containsLoanShr, ih₀, ih₁]
  | shared _ _ _ _ _ _ => rfl
  | «mut» _ _ hplain _ _ => exact Val.containsLoanShr_false_of_isPlainVal hplain ℓ

private theorem Hole.disjoint_step_fst_snd (h : Hole) :
    (Hole.step h .fst).Disjoint (Hole.step h .snd) := by
  refine ⟨?_, ?_⟩
  · rintro (heq | hpre)
    · cases heq
    · exact Hole.not_step_isPrefixOf_of_isPrefixOf .fst (Hole.isPrefixOf_refl h) hpre
  · rintro (heq | hpre)
    · cases heq
    · exact Hole.not_step_isPrefixOf_of_isPrefixOf .snd (Hole.isPrefixOf_refl h) hpre

private theorem State.lookup_pair_of_lookup_fst_snd {Ω : State} {h : Hole} {u₀ u₁ : Val}
    (hfst : Ω.lookup (.step h .fst) = some u₀)
    (hsnd : Ω.lookup (.step h .snd) = some u₁) :
    Ω.lookup h = some (.pair u₀ u₁) := by
  simp only [State.lookup] at hfst hsnd
  split at hfst <;> try contradiction
  rename_i w₀ w₁ hlook
  rw [hlook] at hsnd
  cases hfst
  cases hsnd
  exact hlook

private theorem Hole.disjoint_loanShr_step_fst {Ω : State} {regions : List RegionVar}
    {h h_loan : Hole} {v_m₀ v_m₁ v_shr : Val} {τ₀ : Ty} {ℓ : Loan}
    (hlook : Ω.lookup h = some (.pair v_m₀ v_m₁))
    (hwt₀ : WellTypedArg Ω regions v_m₀ τ₀)
    (hbor : v_m₁.containsBorrowShrRes ℓ = Bool.true)
    (hplain_shr : v_shr.isPlainVal = Bool.true)
    (hlook_loan : Ω.lookup h_loan = some (.loanShr ℓ v_shr)) :
    h_loan.Disjoint (.step h .fst) := by
  have hlook_fst : Ω.lookup (.step h .fst) = some v_m₀ := by
    simp [State.lookup, hlook]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hpre)
    · rw [hlook_fst] at hlook_loan
      injection hlook_loan with hEq
      have hcon : v_m₀.containsLoanShr ℓ = Bool.true := by rw [hEq]; simp [Val.containsLoanShr]
      rw [hwt₀.containsLoanShr_false ℓ] at hcon
      contradiction
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hpre
      rw [State.lookup_append hlook_loan vh] at hlook
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlook
      · rw [Val.lookup_prepend] at hlook
        cases δ₀ <;> simp [Val.lookup] at hlook
        have hp := Val.isPlainVal_of_lookup hplain_shr hlook
        simp only [Val.isPlainVal, Bool.and_eq_true] at hp
        rw [Val.containsBorrowShrRes_false_of_isPlainVal hp.2 ℓ] at hbor
        contradiction
  · intro hpre
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hpre
    rw [State.lookup_append hlook_fst vh] at hlook_loan
    have hno := Val.containsLoanShr_false_of_lookup hlook_loan (hwt₀.containsLoanShr_false ℓ)
    simp [Val.containsLoanShr] at hno

inductive AbsDelta (regions : List RegionVar) :
    (RegionVar → List Val) → (RegionVar → List Val) → (RegionVar → List Val) → List RegionAbs → Prop where
  | empty :
      AbsDelta regions (fun _ => []) (fun _ => []) (fun _ => []) []
  | single {ρ : RegionVar} (hρ : ρ ∈ regions) (A_r A_io : RegionAbs) (v_ext v_out : List Val)
      (hr : A_r.regions = []) (hio : A_io.regions = [])
      (hvals_io : A_io.vals = v_ext ++ v_out)
      (hv_ext : (v_ext.flatMap Val.activeLoansMutTyped) = [] := by rfl)
      (hv_out : (v_out.flatMap Val.activeBorrowsMutTyped) = [] := by rfl) :
      AbsDelta regions
        (fun ρ' => if ρ' == ρ then A_r.vals else [])
        (fun ρ' => if ρ' == ρ then v_ext else [])
        (fun ρ' => if ρ' == ρ then v_out else [])
        [A_r, A_io]
  | append {r₀ r₁ e₀ e₁ o₀ o₁ : RegionVar → List Val} {As₀ As₁ : List RegionAbs}
      (d₀ : AbsDelta regions r₀ e₀ o₀ As₀)
      (d₁ : AbsDelta regions r₁ e₁ o₁ As₁) :
      AbsDelta regions
        (fun ρ => r₀ ρ ++ r₁ ρ)
        (fun ρ => e₀ ρ ++ e₁ ρ)
        (fun ρ => o₀ ρ ++ o₁ ρ)
        (As₀ ++ As₁)

private theorem StateRel.frame_single_arg
    {Ω : State} {regions : List RegionVar}
    {v_m : Val} {τ : Ty} {v_param : Val} {A_out A_ext : RegionVar → List Val}
    {sub : IdSubst}
    {h : Hole}
    (hwt : WellTypedArg Ω regions v_m τ)
    (hsf_m : v_m.isSymFree = Bool.true)
    (hext : InitExtern State.empty τ A_ext)
    (hproj : ProjOutput State.empty τ v_param A_out)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some v_m)
    (huniq : Ω.AllUniqueAbs)
    (hdisjExtParams : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → v_param.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A_out ℓ)
    (hfreshLoan_ext : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → Ω.FreshLoan (sub.loan ℓ))
    (hfreshSym_ext : ∀ σ, AbsMap.containsSym A_ext σ → Ω.FreshSym (sub.sym σ))
    (hfreshLoan_out : ∀ ℓ, v_param.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ → Ω.FreshLoan (sub.loan ℓ))
    (hfreshSym_out : ∀ σ, v_param.containsSym σ = Bool.true ∨ AbsMap.containsSym A_out σ → Ω.FreshSym (sub.sym σ))
    (hsubInj : sub.Injective)
    (hneq_ext_in_l : ∀ ℓ_ext ℓ_in, AbsMap.containsLoan A_ext ℓ_ext → v_param.containsLoan ℓ_in = Bool.true ∨ AbsMap.containsLoan A_out ℓ_in → sub.loan ℓ_ext ≠ sub.loan ℓ_in)
    (hneq_ext_in_s : ∀ σ_ext σ_in, AbsMap.containsSym A_ext σ_ext → v_param.containsSym σ_in = Bool.true ∨ AbsMap.containsSym A_out σ_in → sub.sym σ_ext ≠ sub.sym σ_in)
    (hsub_sym_even : ∀ σ, (sub.sym σ) % 2 = 0)
    :
    ∃ (Ω_end : State) (A_reb A_in : RegionVar → List Val) (As_new : List RegionAbs),
      FrameParamRel Ω Ω_end ∧
      Ω_end.lookup h = some (v_param.applySubst sub) ∧
      (∀ h', h'.Disjoint h → ((Ω.lookup h').isSome = Bool.true ∨ h'.insideAbs = Bool.false) → Ω_end.lookup h' = Ω.lookup h') ∧
      (∀ ℓ, ¬ AbsMap.containsLoan A_ext ℓ → v_param.containsLoan ℓ = Bool.false → ¬ AbsMap.containsLoan A_out ℓ → Ω.FreshLoan (sub.loan ℓ) → Ω_end.FreshLoan (sub.loan ℓ)) ∧
      (∀ σ, ¬ AbsMap.containsSym A_ext σ → v_param.containsSym σ = Bool.false → ¬ AbsMap.containsSym A_out σ → Ω.FreshSym (sub.sym σ) → Ω_end.FreshSym (sub.sym σ)) ∧
      (∀ ρ', ReborrowExtSpec (A_reb ρ') ((A_ext ρ').map (Val.applySubst sub)) (A_in ρ') (projInputBorrows ρ' v_m τ)) ∧
      Ω_end.abs = Ω.abs ++ As_new ∧
      AbsDelta regions A_reb (fun ρ => (A_ext ρ).map (Val.applySubst sub)) (fun ρ => (A_out ρ).map (Val.applySubst sub)) As_new ∧
      (∀ ρ' w σ, w ∈ A_reb ρ' → w.containsSym σ = Bool.true → σ % 2 = 1) := by
  induction hproj generalizing v_m h Ω A_ext with
  | @symbolic _ σ hnoBor_m _ =>
    have hplain_m : v_m.isPlainVal = Bool.true := WellTypedArg.isPlainVal_of_hasBorrows_false hwt hnoBor_m
    have hsize_m : v_m.sizeof = _ := WellTypedArg.sizeof_eq hwt
    have hty_m : v_m.ty = _ := WellTypedArg.ty_eq_of_hasBorrows_false hwt hnoBor_m
    have huniq_m : h.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotAbs
    have hfreshSym : Ω.FreshSym (sub.sym σ) := hfreshSym_out _ (by left; simp [Val.containsSym])
    obtain ⟨Ω_end, hupd, hlook_end⟩ := State.update_lookup_self hlook ((Val.sym σ _).applySubst sub)
    refine ⟨Ω_end, fun _ => [], fun _ => [], [], ?_, hlook_end, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ hw _ => nomatch hw⟩
    · exact FrameParamRel.toSymbolic hnotAbs hlook hplain_m hfreshSym (by simpa [Val.applySubst] using hupd) hsize_m hty_m huniq_m
    · intro h' hd _
      exact State.lookup_of_update_disjoint hd.symm hupd
    · intro ℓ _ _ _ hf
      exact State.FreshLoan.of_update hf hupd (by simp [Val.containsLoan, Val.applySubst])
    · intro σ' _ hnoSym _ hf
      exact State.FreshSym.of_update hf hupd (by
        simp [Val.containsSym, Val.applySubst]
        intro heq
        have hseq : σ' = σ := hsubInj.sym heq
        subst hseq
        simp [Val.containsSym] at hnoSym)
    · intro ρ
      have hproj_bor_empty : projInputBorrows ρ v_m _ = [] := projInputBorrows_eq_nil_of_containsRegion_false (Ty.containsRegion_false_of_hasBorrows_false hnoBor_m ρ)
      have hA_ext_empty : A_ext ρ = [] := InitExtern.eq_empty_of_hasBorrows_false hext hnoBor_m ρ
      simp [hproj_bor_empty, hA_ext_empty]
      apply ReborrowExtSpec.empty
    · simp [State.update_abs_eq_of_not_insideAbs hnotAbs hupd]
    · have hA_ext_eq : (fun ρ => (A_ext ρ).map (Val.applySubst sub)) = (fun _ => []) := by
        funext ρ; simp [InitExtern.eq_empty_of_hasBorrows_false hext hnoBor_m ρ]
      rw [hA_ext_eq]
      exact AbsDelta.empty
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ _ _ hdisj ih₀ ih₁ =>
    obtain ⟨v_m₀, v_m₁, rfl, hwt₀, hwt₁, hsf₀, hsf₁⟩ := WellTypedArg.pair_inv_of_isSymFree hwt hsf_m
    obtain ⟨A_ext₀, A_ext₁, rfl, hext₀, hext₁, hdisj_ext⟩ := InitExtern.pair_inv hext
    have hlook_fst : Ω.lookup (.step h .fst) = some v_m₀ := by
      simp [State.lookup, hlook]
    have hlook_snd : Ω.lookup (.step h .snd) = some v_m₁ := by
      simp [State.lookup, hlook]
    have hdisjExt₀ : ∀ ℓ, AbsMap.containsLoan A_ext₀ ℓ → v₀.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A₀ ℓ := by
      intro ℓ h₀
      obtain ⟨hval, hout⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inl h₀))
      simp only [Val.containsLoan, Bool.or_eq_false_iff, AbsMap.containsLoan_append_iff, not_or] at hval hout
      exact ⟨hval.1, hout.1⟩
    have hfreshLoan_ext₀ : ∀ ℓ, AbsMap.containsLoan A_ext₀ ℓ → Ω.FreshLoan (sub.loan ℓ) :=
      fun ℓ h₀ => hfreshLoan_ext ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inl h₀))
    have hfreshSym_ext₀ : ∀ σ, AbsMap.containsSym A_ext₀ σ → Ω.FreshSym (sub.sym σ) :=
      fun σ h₀ => hfreshSym_ext σ (AbsMap.containsSym_append_iff.mpr (Or.inl h₀))
    have hfreshLoan_out₀ : ∀ ℓ, v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ → Ω.FreshLoan (sub.loan ℓ) := by
      intro ℓ h₀
      apply hfreshLoan_out ℓ
      rcases h₀ with h₀ | h₀
      · exact Or.inl (by simp [Val.containsLoan, h₀])
      · exact Or.inr (AbsMap.containsLoan_append_iff.mpr (Or.inl h₀))
    have hfreshSym_out₀ : ∀ σ, v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ → Ω.FreshSym (sub.sym σ) := by
      intro σ h₀
      apply hfreshSym_out σ
      rcases h₀ with h₀ | h₀
      · exact Or.inl (by simp [Val.containsSym, h₀])
      · exact Or.inr (AbsMap.containsSym_append_iff.mpr (Or.inl h₀))
    have hneq_ext_in_l₀ : ∀ ℓ_ext ℓ_in, AbsMap.containsLoan A_ext₀ ℓ_ext →
        v₀.containsLoan ℓ_in = Bool.true ∨ AbsMap.containsLoan A₀ ℓ_in → sub.loan ℓ_ext ≠ sub.loan ℓ_in := by
      intro ℓ_ext ℓ_in hext_l hin_l
      apply hneq_ext_in_l ℓ_ext ℓ_in (AbsMap.containsLoan_append_iff.mpr (Or.inl hext_l))
      rcases hin_l with hin_l | hin_l
      · exact Or.inl (by simp [Val.containsLoan, hin_l])
      · exact Or.inr (AbsMap.containsLoan_append_iff.mpr (Or.inl hin_l))
    have hneq_ext_in_s₀ : ∀ σ_ext σ_in, AbsMap.containsSym A_ext₀ σ_ext →
        v₀.containsSym σ_in = Bool.true ∨ AbsMap.containsSym A₀ σ_in → sub.sym σ_ext ≠ sub.sym σ_in :=
      fun σ_ext _ hcon _ => False.elim (hext₀.not_containsSym σ_ext hcon)
    obtain ⟨Ω_mid, A_reb₀, A_in₀, As₀, hrel₀, hlook_mid_fst, hdisj_mid, hfreshLoan_mid, hfreshSym_mid, hspec₀, habs₀, hdelta₀, hodd₀⟩ :=
      ih₀ (h := .step h .fst) hwt₀ hsf₀ hext₀ hnotAbs hlook_fst huniq hdisjExt₀ hfreshLoan_ext₀ hfreshSym_ext₀
        hfreshLoan_out₀ hfreshSym_out₀ hneq_ext_in_l₀ hneq_ext_in_s₀
    have hwt₁_mid : WellTypedArg Ω_mid regions v_m₁ τ₁ := by
      refine hwt₁.mono_lookup (fun ℓ v_shr h_loan hbor hplain_shr hlook_loan => ?_)
      have hd_loan := Hole.disjoint_loanShr_step_fst hlook hwt₀ hbor hplain_shr hlook_loan
      rw [hdisj_mid h_loan hd_loan (Or.inl (by simp [hlook_loan]))]
      exact hlook_loan
    have hlook_mid_snd : Ω_mid.lookup (.step h .snd) = some v_m₁ := by
      rw [hdisj_mid (.step h .snd) (Hole.disjoint_step_fst_snd h).symm (Or.inl (by simp [hlook_snd]))]
      exact hlook_snd
    have huniq_mid : Ω_mid.AllUniqueAbs := hrel₀.preserves_allUniqueAbs huniq
    have hdisjExt₁ : ∀ ℓ, AbsMap.containsLoan A_ext₁ ℓ → v₁.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A₁ ℓ := by
      intro ℓ h₁
      obtain ⟨hval, hout⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inr h₁))
      simp only [Val.containsLoan, Bool.or_eq_false_iff, AbsMap.containsLoan_append_iff, not_or] at hval hout
      exact ⟨hval.2, hout.2⟩
    have hfreshLoan_ext₁ : ∀ ℓ, AbsMap.containsLoan A_ext₁ ℓ → Ω_mid.FreshLoan (sub.loan ℓ) := by
      intro ℓ h₁
      have hnoExt₀ : ¬ AbsMap.containsLoan A_ext₀ ℓ := fun h₀ => hdisj_ext ℓ h₀ h₁
      obtain ⟨hval, hout⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inr h₁))
      simp only [Val.containsLoan, Bool.or_eq_false_iff, AbsMap.containsLoan_append_iff, not_or] at hval hout
      exact hfreshLoan_mid ℓ hnoExt₀ hval.1 hout.1
        (hfreshLoan_ext ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inr h₁)))
    have hfreshSym_ext₁ : ∀ σ, AbsMap.containsSym A_ext₁ σ → Ω_mid.FreshSym (sub.sym σ) :=
      fun σ h₁ => False.elim (hext₁.not_containsSym σ h₁)
    have hfreshLoan_out₁ : ∀ ℓ, v₁.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₁ ℓ → Ω_mid.FreshLoan (sub.loan ℓ) := by
      intro ℓ h₁
      have h_in_pair : (v₀.pair v₁).containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan (fun ρ => A₀ ρ ++ A₁ ρ) ℓ := by
        rcases h₁ with h₁ | h₁
        · exact Or.inl (by simp [Val.containsLoan, h₁])
        · exact Or.inr (AbsMap.containsLoan_append_iff.mpr (Or.inr h₁))
      have hnoExt₀ : ¬ AbsMap.containsLoan A_ext₀ ℓ := by
        intro h₀
        obtain ⟨hval, hout⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inl h₀))
        rcases h_in_pair with h_in | h_in
        · rw [hval] at h_in; contradiction
        · exact hout h_in
      have hnoVal₀ : v₀.containsLoan ℓ = Bool.false := by
        cases hEq : v₀.containsLoan ℓ
        · rfl
        · obtain ⟨hval₁, hout₁⟩ := hdisj.2 ℓ (Or.inl hEq)
          rcases h₁ with h₁ | h₁
          · rw [hval₁] at h₁; contradiction
          · exact False.elim (hout₁ h₁)
      have hnoOut₀ : ¬ AbsMap.containsLoan A₀ ℓ := by
        intro h₀
        obtain ⟨hval₁, hout₁⟩ := hdisj.2 ℓ (Or.inr h₀)
        rcases h₁ with h₁ | h₁
        · rw [hval₁] at h₁; contradiction
        · exact hout₁ h₁
      exact hfreshLoan_mid ℓ hnoExt₀ hnoVal₀ hnoOut₀ (hfreshLoan_out ℓ h_in_pair)
    have hfreshSym_out₁ : ∀ σ, v₁.containsSym σ = Bool.true ∨ AbsMap.containsSym A₁ σ → Ω_mid.FreshSym (sub.sym σ) := by
      intro σ h₁
      have h_in_pair : (v₀.pair v₁).containsSym σ = Bool.true ∨ AbsMap.containsSym (fun ρ => A₀ ρ ++ A₁ ρ) σ := by
        rcases h₁ with h₁ | h₁
        · exact Or.inl (by simp [Val.containsSym, h₁])
        · exact Or.inr (AbsMap.containsSym_append_iff.mpr (Or.inr h₁))
      have hnoVal₀ : v₀.containsSym σ = Bool.false := by
        cases hEq : v₀.containsSym σ
        · rfl
        · obtain ⟨hval₁, hout₁⟩ := hdisj.1 σ (Or.inl hEq)
          rcases h₁ with h₁ | h₁
          · rw [hval₁] at h₁; contradiction
          · exact False.elim (hout₁ h₁)
      have hnoOut₀ : ¬ AbsMap.containsSym A₀ σ := by
        intro h₀
        obtain ⟨hval₁, hout₁⟩ := hdisj.1 σ (Or.inr h₀)
        rcases h₁ with h₁ | h₁
        · rw [hval₁] at h₁; contradiction
        · exact hout₁ h₁
      exact hfreshSym_mid σ (hext₀.not_containsSym σ) hnoVal₀ hnoOut₀ (hfreshSym_out σ h_in_pair)
    have hneq_ext_in_l₁ : ∀ ℓ_ext ℓ_in, AbsMap.containsLoan A_ext₁ ℓ_ext →
        v₁.containsLoan ℓ_in = Bool.true ∨ AbsMap.containsLoan A₁ ℓ_in → sub.loan ℓ_ext ≠ sub.loan ℓ_in := by
      intro ℓ_ext ℓ_in hext_l hin_l
      apply hneq_ext_in_l ℓ_ext ℓ_in (AbsMap.containsLoan_append_iff.mpr (Or.inr hext_l))
      rcases hin_l with hin_l | hin_l
      · exact Or.inl (by simp [Val.containsLoan, hin_l])
      · exact Or.inr (AbsMap.containsLoan_append_iff.mpr (Or.inr hin_l))
    have hneq_ext_in_s₁ : ∀ σ_ext σ_in, AbsMap.containsSym A_ext₁ σ_ext →
        v₁.containsSym σ_in = Bool.true ∨ AbsMap.containsSym A₁ σ_in → sub.sym σ_ext ≠ sub.sym σ_in :=
      fun σ_ext _ hcon _ => False.elim (hext₁.not_containsSym σ_ext hcon)
    obtain ⟨Ω_end, A_reb₁, A_in₁, As₁, hrel₁, hlook_end_snd, hdisj_end, hfreshLoan_end, hfreshSym_end, hspec₁, habs₁, hdelta₁, hodd₁⟩ :=
      ih₁ (h := .step h .snd) hwt₁_mid hsf₁ hext₁ hnotAbs hlook_mid_snd huniq_mid hdisjExt₁ hfreshLoan_ext₁ hfreshSym_ext₁
        hfreshLoan_out₁ hfreshSym_out₁ hneq_ext_in_l₁ hneq_ext_in_s₁
    have hlook_end_fst : Ω_end.lookup (.step h .fst) = some (v₀.applySubst sub) := by
      rw [hdisj_end (.step h .fst) (Hole.disjoint_step_fst_snd h) (Or.inl (by simp [hlook_mid_fst]))]
      exact hlook_mid_fst
    refine ⟨Ω_end, fun ρ => A_reb₀ ρ ++ A_reb₁ ρ, fun ρ => A_in₀ ρ ++ A_in₁ ρ, As₀ ++ As₁,
      FrameParamRel.trans hrel₀ hrel₁,
      State.lookup_pair_of_lookup_fst_snd hlook_end_fst hlook_end_snd,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h' hd hcond
      have hd_fst : h'.Disjoint (.step h .fst) := hd.step_right .fst
      have hd_snd : h'.Disjoint (.step h .snd) := hd.step_right .snd
      have hmid_eq : Ω_mid.lookup h' = Ω.lookup h' := hdisj_mid h' hd_fst hcond
      have hcond_mid : (Ω_mid.lookup h').isSome = Bool.true ∨ h'.insideAbs = Bool.false := by
        rcases hcond with hsome | hnotAbs'
        · exact Or.inl (by rwa [hmid_eq])
        · exact Or.inr hnotAbs'
      rw [hdisj_end h' hd_snd hcond_mid, hmid_eq]
    · intro ℓ hnoExt hnoVal hnoOut hf
      simp only [AbsMap.containsLoan_append_iff, not_or] at hnoExt hnoOut
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hnoVal
      exact hfreshLoan_end ℓ hnoExt.2 hnoVal.2 hnoOut.2
        (hfreshLoan_mid ℓ hnoExt.1 hnoVal.1 hnoOut.1 hf)
    · intro σ hnoExt hnoVal hnoOut hf
      simp only [AbsMap.containsSym_append_iff, not_or] at hnoExt hnoOut
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hnoVal
      exact hfreshSym_end σ hnoExt.2 hnoVal.2 hnoOut.2
        (hfreshSym_mid σ hnoExt.1 hnoVal.1 hnoOut.1 hf)
    · intro ρ'
      simpa [projInputBorrows, List.map_append] using ReborrowExtSpec.append (hspec₀ ρ') (hspec₁ ρ')
    · rw [habs₁, habs₀, List.append_assoc]
    · simpa [List.map_append] using AbsDelta.append hdelta₀ hdelta₁
    · intro ρ' w σ hw hcon
      rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact hodd₀ ρ' w σ hw₀ hcon
      · exact hodd₁ ρ' w σ hw₁ hcon
  | @shared ρ_shr τ_shr σ_shr ℓ_shr _ _ _ =>
    cases hwt with
    | symbolic hnoBor_m => exact False.elim (by simp [Ty.hasBorrows] at hnoBor_m)
    | shared hmem_m _hnoBor_m hloan_m hplain_m hsize_m hty_m =>
      rename_i ℓ₀ h_loan _v_shr
      cases hext with
      | symbolic hnoBor_ext => exact False.elim (by simp [Ty.hasBorrows] at hnoBor_ext)
      | shared _hnoBor_ext _hfreshLoan_ext' =>
        rename_i ℓ_ext
        let ℓ_in := sub.loan ℓ_shr
        let σ_in := sub.sym σ_shr
        have huniq_loan : h_loan.UniqueAbsIn Ω := huniq.uniqueAbsIn h_loan
        have hfreshLoan_ext'' : Ω.FreshLoan (sub.loan ℓ_ext) := hfreshLoan_ext ℓ_ext ⟨ρ_shr, .borrowShr ℓ_ext τ_shr, by simp, by simp [Val.containsLoan]⟩
        obtain ⟨σ_ext_val, hfreshSym_ext'', hodd_ext⟩ := exists_freshOddSym Ω
        have hfreshLoan_in : Ω.FreshLoan ℓ_in := hfreshLoan_out ℓ_shr (by left; simp [Val.containsLoan])
        have hfreshSym_in : Ω.FreshSym σ_in := hfreshSym_out σ_shr (Or.inr ⟨ρ_shr, .loanShr ℓ_shr (.sym σ_shr τ_shr), by simp, by simp [Val.containsSym]⟩)
        have hneq_ext_in_l' : sub.loan ℓ_ext ≠ ℓ_in := hneq_ext_in_l ℓ_ext ℓ_shr ⟨ρ_shr, .borrowShr ℓ_ext τ_shr, by simp, by simp [Val.containsLoan]⟩ (by left; simp [Val.containsLoan])
        have hneq_ext_in_s' : σ_ext_val ≠ σ_in := by
          intro heq
          have hev : σ_in % 2 = 0 := hsub_sym_even σ_shr
          rw [← heq, hodd_ext] at hev
          contradiction

        obtain ⟨Ω₁, hupd₁, _⟩ := State.update_lookup_self hlook (.borrowShr (sub.loan ℓ_ext) τ_shr)
        have ⟨absId_reb, hfreshAbs_reb⟩ := exists_freshAbsId Ω
        let A_reb : RegionAbs := { absId := absId_reb, regions := [], vals := [.borrowShr ℓ₀ τ_shr, .loanShr (sub.loan ℓ_ext) (.sym σ_ext_val τ_shr)] }
        have hneq_in_0 : ℓ_in ≠ ℓ₀ := by
          intro heq
          have hcon : (Val.borrowShr ℓ₀ τ_shr).containsLoan ℓ_in = Bool.true := by simp [Val.containsLoan, heq]
          have := State.containsLoan_of_lookup_val hlook hcon
          exact False.elim (hfreshLoan_in this)

        have hfreshLoan_in' : (Ω₁.pushAbs A_reb).FreshLoan ℓ_in := by
          apply State.FreshLoan.pushAbs_custom (A := A_reb)
          · exact State.FreshLoan.of_update hfreshLoan_in hupd₁ (by simp [Val.containsLoan, beq_false_of_ne hneq_ext_in_l'.symm])
          · intro v' hv'
            change v' ∈ [.borrowShr ℓ₀ τ_shr, .loanShr (sub.loan ℓ_ext) (.sym σ_ext_val τ_shr)] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsLoan, beq_false_of_ne hneq_in_0]
            · simp [Val.containsLoan, beq_false_of_ne hneq_ext_in_l'.symm]

        have hfreshSym_in' : (Ω₁.pushAbs A_reb).FreshSym σ_in := by
          apply State.FreshSym.pushAbs_custom (A := A_reb)
          · exact State.FreshSym.of_update hfreshSym_in hupd₁ (by simp [Val.containsSym])
          · intro v' hv'
            change v' ∈ [.borrowShr ℓ₀ τ_shr, .loanShr (sub.loan ℓ_ext) (.sym σ_ext_val τ_shr)] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsSym]
            · simp [Val.containsSym, beq_false_of_ne hneq_ext_in_s'.symm]

        have ⟨absId_in, hfreshAbs_in⟩ := exists_freshAbsId (Ω₁.pushAbs A_reb)
        have hlook₂ : (Ω₁.pushAbs A_reb).lookup h = some (.borrowShr (sub.loan ℓ_ext) τ_shr) := by
          rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
              State.lookup_self_of_update_not_insideAbs (by simpa using hnotAbs) hlook hupd₁]

        obtain ⟨Ω₂, hupd₂, _⟩ := State.update_lookup_self hlook₂ (.borrowShr ℓ_in τ_shr)
        let A_in_abs : RegionAbs := { absId := absId_in, regions := [], vals := [.borrowShr (sub.loan ℓ_ext) τ_shr, .loanShr ℓ_in (.sym σ_in τ_shr)] }

        have ⟨_, hspec⟩ := StateRel.frame_sharedBorrow_arg (r_in := []) (ρ := ρ_shr) hloan_m hplain_m hlook hnotAbs hsize_m hty_m
          hfreshLoan_ext'' hfreshSym_ext'' hfreshAbs_reb hupd₁ hfreshLoan_in' hfreshSym_in' hfreshAbs_in hupd₂ huniq_loan
        have hrel := FrameParamRel.sharedBorrow (r_in := []) hloan_m hplain_m hlook hnotAbs hsize_m hty_m
          hfreshLoan_ext'' hfreshSym_ext'' hfreshAbs_reb hupd₁ hfreshLoan_in' hfreshSym_in' hfreshAbs_in hupd₂ huniq_loan

        refine ⟨Ω₂.pushAbs A_in_abs, fun ρ' => if ρ' == ρ_shr then A_reb.vals else [], fun ρ' => if ρ' == ρ_shr then A_reb.vals else [], [A_reb, A_in_abs], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hrel
        · rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs]
          exact State.lookup_self_of_update_not_insideAbs (by simpa [Hole.insideAbs] using hnotAbs) hlook₂ hupd₂
        · intro h' hd hcond
          have hl1 : (Ω₁.pushAbs A_reb).lookup h' = Ω.lookup h' := by
            rcases hcond with hlook' | hnotAbs'
            · have hlook₁ : Ω₁.lookup h' = Ω.lookup h' := State.lookup_of_update_disjoint hd.symm hupd₁
              cases hv : Ω.lookup h'
              · simp [hv] at hlook'
              · rw [hv] at hlook₁
                exact State.lookup_pushAbs_of_lookup hlook₁ A_reb
            · rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs']
              exact State.lookup_of_update_disjoint hd.symm hupd₁
          have hl2 : (Ω₂.pushAbs A_in_abs).lookup h' = (Ω₁.pushAbs A_reb).lookup h' := by
            rcases hcond with hlook' | hnotAbs'
            · have hlook₂_h' : Ω₂.lookup h' = (Ω₁.pushAbs A_reb).lookup h' := State.lookup_of_update_disjoint hd.symm hupd₂
              cases hv : Ω.lookup h'
              · simp [hv] at hlook'
              · rw [hl1, hv] at hlook₂_h' ⊢
                exact State.lookup_pushAbs_of_lookup hlook₂_h' A_in_abs
            · rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs']
              exact State.lookup_of_update_disjoint hd.symm hupd₂
          rw [hl2, hl1]
        · intro ℓ_new hnoExt hnoParam _ hf
          have hneq_ext : sub.loan ℓ_new ≠ sub.loan ℓ_ext := by
            intro heq
            have : ℓ_new = ℓ_ext := hsubInj.loan heq
            subst this
            revert hnoExt
            simp [AbsMap.containsLoan, Val.containsLoan]
          have hneq_in : sub.loan ℓ_new ≠ ℓ_in := by
            intro heq
            have : ℓ_new = ℓ_shr := hsubInj.loan heq
            subst this
            revert hnoParam
            simp [Val.containsLoan]
          have hneq_0 : sub.loan ℓ_new ≠ ℓ₀ := by
            intro heq
            have hcon : (Val.borrowShr ℓ₀ τ_shr).containsLoan (sub.loan ℓ_new) = Bool.true := by simp [Val.containsLoan, heq]
            have := State.containsLoan_of_lookup_val hlook hcon
            exact False.elim (hf this)
          have hf₁ := State.FreshLoan.of_update hf hupd₁ (by simp [Val.containsLoan, beq_false_of_ne hneq_ext])
          have hf_reb := State.FreshLoan.pushAbs_custom (A := A_reb) hf₁ (by
            intro v' hv'
            change v' ∈ [.borrowShr ℓ₀ τ_shr, .loanShr (sub.loan ℓ_ext) (.sym σ_ext_val τ_shr)] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsLoan, beq_false_of_ne hneq_0]
            · simp [Val.containsLoan, beq_false_of_ne hneq_ext]
          )
          have hf₂ := State.FreshLoan.of_update hf_reb hupd₂ (by simp [Val.containsLoan, beq_false_of_ne hneq_in])
          exact State.FreshLoan.pushAbs_custom (A := A_in_abs) hf₂ (by
            intro v' hv'
            change v' ∈ [.borrowShr (sub.loan ℓ_ext) τ_shr, .loanShr ℓ_in (.sym σ_in τ_shr)] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsLoan, beq_false_of_ne hneq_ext]
            · simp [Val.containsLoan, beq_false_of_ne hneq_in]
          )
        · intro σ_new _ _ hnoOut hf
          have hneq_ext : sub.sym σ_new ≠ σ_ext_val := by
            intro heq
            have hev := hsub_sym_even σ_new
            rw [heq, hodd_ext] at hev
            contradiction
          have hneq_in : sub.sym σ_new ≠ σ_in := by
            intro heq
            have : σ_new = σ_shr := hsubInj.sym heq
            subst this
            exact hnoOut ⟨ρ_shr, .loanShr ℓ_shr (.sym σ_new τ_shr), by simp, by simp [Val.containsSym]⟩
          have hf₁ := State.FreshSym.of_update hf hupd₁ (by simp [Val.containsSym])
          have hf_reb := State.FreshSym.pushAbs_custom (A := A_reb) hf₁ (by
            intro v' hv'
            change v' ∈ [.borrowShr ℓ₀ τ_shr, .loanShr (sub.loan ℓ_ext) (.sym σ_ext_val τ_shr)] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · rfl
            · simp [Val.containsSym, beq_false_of_ne hneq_ext]
          )
          have hf₂ := State.FreshSym.of_update hf_reb hupd₂ (by simp [Val.containsSym])
          exact State.FreshSym.pushAbs_custom (A := A_in_abs) hf₂ (by
            intro v' hv'
            change v' ∈ [.borrowShr (sub.loan ℓ_ext) τ_shr, .loanShr ℓ_in (.sym σ_in τ_shr)] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · rfl
            · simp [Val.containsSym, beq_false_of_ne hneq_in]
          )
        · intro ρ'
          by_cases h_eq : ρ' = ρ_shr
          · cases h_eq
            simp [Val.applySubst]
            simpa [projInputBorrows, A_reb] using hspec
          · have hbeq : (ρ' == ρ_shr) = Bool.false := beq_false_of_ne h_eq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, projInputBorrows]
            exact ReborrowExtSpec.empty
        · simp [State.pushAbs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd₂,
            State.update_abs_eq_of_not_insideAbs hnotAbs hupd₁]
        · have hext_eq : (fun ρ => List.map (Val.applySubst sub) (if ρ == ρ_shr then [Val.borrowShr ℓ_ext τ_shr] else [])) =
              (fun ρ' => if ρ' == ρ_shr then [Val.borrowShr (sub.loan ℓ_ext) τ_shr] else []) := by
            funext ρ'; split <;> rfl
          have hout_eq : (fun ρ => List.map (Val.applySubst sub) (if ρ == ρ_shr then [Val.loanShr ℓ_shr (Val.sym σ_shr τ_shr)] else [])) =
              (fun ρ' => if ρ' == ρ_shr then [Val.loanShr ℓ_in (Val.sym σ_in τ_shr)] else []) := by
            funext ρ'; split <;> rfl
          rw [hext_eq, hout_eq]
          exact AbsDelta.single hmem_m A_reb A_in_abs [.borrowShr (sub.loan ℓ_ext) τ_shr] [.loanShr ℓ_in (.sym σ_in τ_shr)] rfl rfl rfl
        · intro ρ' w σ hw hcon
          dsimp only [A_reb] at hw
          split at hw
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · simp [Val.containsSym] at hcon
            · simp only [Val.containsSym, beq_iff_eq] at hcon
              subst hcon; exact hodd_ext
          · nomatch hw
  | @«mut» ρ_mut τ_mut σ_mut ℓ_mut _ _ _ =>
    cases hwt with
    | symbolic hnoBor_m => exact False.elim (by simp [Ty.hasBorrows] at hnoBor_m)
    | «mut» hmem_m _hnoBor_m hplain_m hsize_m hty_m =>
      rename_i ℓ₀ v₀
      cases hext with
      | symbolic hnoBor_ext => exact False.elim (by simp [Ty.hasBorrows] at hnoBor_ext)
      | «mut» _hnoBor_ext _hfreshLoan_ext' =>
        rename_i ℓ_ext
        let ℓ_in := sub.loan ℓ_mut
        let σ_in := sub.sym σ_mut
        have hplain : v₀.isPlainVal = Bool.true := hplain_m
        have hsize : v₀.sizeof = τ_mut.sizeof := hsize_m
        have hty : v₀.ty = τ_mut := hty_m
        have hfreshLoan_ext'' : Ω.FreshLoan (sub.loan ℓ_ext) := hfreshLoan_ext ℓ_ext ⟨ρ_mut, .borrowMut ℓ_ext (.ignored τ_mut), by simp, by simp [Val.containsLoan]⟩
        have hfreshLoan_in : Ω.FreshLoan ℓ_in := hfreshLoan_out ℓ_mut (by left; simp [Val.containsLoan])
        have hfreshSym_in : Ω.FreshSym σ_in := hfreshSym_out σ_mut (by left; simp [Val.containsSym])
        have hneq_ext_in_l' : sub.loan ℓ_ext ≠ ℓ_in := hneq_ext_in_l ℓ_ext ℓ_mut ⟨ρ_mut, .borrowMut ℓ_ext (.ignored τ_mut), by simp, by simp [Val.containsLoan]⟩ (by left; simp [Val.containsLoan])

        obtain ⟨Ω₁, hupd₁, _⟩ := State.update_lookup_self hlook (.borrowMut (sub.loan ℓ_ext) v₀)
        have ⟨u₁, hfreshAnon₁⟩ := exists_freshUnnamed Ω₁
        have ⟨absId_reb, hfreshAbs_reb⟩ := exists_freshAbsId Ω₁
        let A_reb : RegionAbs := { absId := absId_reb, regions := [], vals := [.borrowMut ℓ₀ (.ignored τ_mut), .loanMut (sub.loan ℓ_ext) τ_mut] }
        have hneq_in_0 : ℓ_in ≠ ℓ₀ := by
          intro heq
          have hcon : (Val.borrowMut ℓ₀ v₀).containsLoan ℓ_in = Bool.true := by simp [Val.containsLoan, heq]
          have := State.containsLoan_of_lookup_val hlook hcon
          exact False.elim (hfreshLoan_in this)
        have hnoLoan_v₀ : v₀.containsLoan ℓ_in = Bool.false := by
          cases eq : v₀.containsLoan ℓ_in
          · rfl
          · have hcon : (Val.borrowMut ℓ₀ v₀).containsLoan ℓ_in = Bool.true := by simp [Val.containsLoan, eq]
            have := State.containsLoan_of_lookup_val hlook hcon
            exact False.elim (hfreshLoan_in this)
        have hfreshLoan_in' : (Ω₁.pushAbs A_reb).FreshLoan ℓ_in := by
          apply State.FreshLoan.pushAbs_custom (A := A_reb)
          · exact State.FreshLoan.of_update hfreshLoan_in hupd₁ (by simp [Val.containsLoan, beq_false_of_ne hneq_ext_in_l'.symm, hnoLoan_v₀])
          · intro v' hv'
            change v' ∈ [.borrowMut ℓ₀ (.ignored τ_mut), .loanMut (sub.loan ℓ_ext) τ_mut] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsLoan, beq_false_of_ne hneq_in_0]
            · simp [Val.containsLoan, beq_false_of_ne hneq_ext_in_l'.symm]
        have hlook₂ : (Ω₁.pushAbs A_reb).lookup h = some (.borrowMut (sub.loan ℓ_ext) v₀) := by
          rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
              State.lookup_self_of_update_not_insideAbs (by simpa using hnotAbs) hlook hupd₁]
        obtain ⟨Ω₂, hupd₂, _⟩ := State.update_lookup_self hlook₂ (.borrowMut ℓ_in v₀)
        have ⟨u₂, hfreshAnon₂⟩ := exists_freshUnnamed Ω₂
        have ⟨absId_in, hfreshAbs_in⟩ := exists_freshAbsId Ω₂
        let A_in_abs : RegionAbs := { absId := absId_in, regions := [], vals := [.borrowMut (sub.loan ℓ_ext) (.ignored τ_mut), .loanMut ℓ_in τ_mut] }
        have hnoSym_v₀ : v₀.containsSym σ_in = Bool.false := by
          have hnot := containsSym_false_of_lookup_freshSym hfreshSym_in hlook
          simp [Val.containsSym] at hnot
          exact hnot
        have hfreshSym_in' : (Ω₂.pushAbs A_in_abs).FreshSym σ_in := by
          apply State.FreshSym.pushAbs_custom (A := A_in_abs)
          · have hf₁ := State.FreshSym.of_update hfreshSym_in hupd₁ (by exact hnoSym_v₀)
            have hf₂ := State.FreshSym.pushAbs_custom (A := A_reb) hf₁ (by
              intro v' hv'
              change v' ∈ [.borrowMut ℓ₀ (.ignored τ_mut), .loanMut (sub.loan ℓ_ext) τ_mut] at hv'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
              rcases hv' with rfl | rfl
              · rfl
              · rfl)
            exact State.FreshSym.of_update hf₂ hupd₂ hnoSym_v₀
          · intro v' hv'
            change v' ∈ [.borrowMut (sub.loan ℓ_ext) (.ignored τ_mut), .loanMut ℓ_in τ_mut] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · rfl
            · simp [Val.containsSym]
        have hlook_h : (Ω₂.pushAbs A_in_abs).lookup h = some (.borrowMut ℓ_in v₀) := by
          rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
              State.lookup_self_of_update_not_insideAbs (by simpa using hnotAbs) hlook₂ hupd₂]
        obtain ⟨Ω₃, hupd₃_h, _⟩ := State.update_lookup_self hlook_h (.borrowMut ℓ_in (.sym σ_in τ_mut))
        have hupd₃ : (Ω₂.pushAbs A_in_abs).update (.step h .borrowMut) (.sym σ_in τ_mut) = some Ω₃ := by
          simp [State.update, hlook_h, hupd₃_h]
        have ⟨_, hspec⟩ := StateRel.frame_mutBorrow_arg (ρ := ρ_mut) hlook hnotAbs hplain hsize hty
          hfreshLoan_ext'' hupd₁ hfreshAnon₁ hfreshAbs_reb
          hfreshLoan_in' hupd₂ hfreshAnon₂ hfreshAbs_in hfreshSym_in' hupd₃ (by simpa [Val.isSymFree] using hsf_m)
        have hrel := FrameParamRel.mutBorrow hlook hnotAbs hplain hsize hty
          hfreshLoan_ext'' hupd₁ hfreshAnon₁ hfreshAbs_reb
          hfreshLoan_in' hupd₂ hfreshAnon₂ hfreshAbs_in hfreshSym_in' hupd₃ (by simpa [Val.isSymFree] using hsf_m)
        refine ⟨Ω₃, fun ρ' => if ρ' == ρ_mut then A_reb.vals else [], fun ρ' => projInputBorrows ρ' (.borrowMut ℓ₀ v₀) (.refMut ρ_mut τ_mut), [A_reb, A_in_abs], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hrel
        · exact State.lookup_self_of_update_not_insideAbs (by simpa [Hole.insideAbs] using hnotAbs) hlook_h hupd₃_h
        · intro h' hd hcond
          have hl1 : (Ω₁.pushAbs A_reb).lookup h' = Ω.lookup h' := by
            rcases hcond with hlook' | hnotAbs'
            · have hlook₁ : Ω₁.lookup h' = Ω.lookup h' := State.lookup_of_update_disjoint hd.symm hupd₁
              cases hv : Ω.lookup h'
              · simp [hv] at hlook'
              · rw [hv] at hlook₁
                exact State.lookup_pushAbs_of_lookup hlook₁ A_reb
            · rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs']
              exact State.lookup_of_update_disjoint hd.symm hupd₁
          have hl2 : (Ω₂.pushAbs A_in_abs).lookup h' = (Ω₁.pushAbs A_reb).lookup h' := by
            rcases hcond with hlook' | hnotAbs'
            · have hlook₂ : Ω₂.lookup h' = (Ω₁.pushAbs A_reb).lookup h' := State.lookup_of_update_disjoint hd.symm hupd₂
              cases hv : Ω.lookup h'
              · simp [hv] at hlook'
              · rw [hl1, hv] at hlook₂ ⊢
                exact State.lookup_pushAbs_of_lookup hlook₂ A_in_abs
            · rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs']
              exact State.lookup_of_update_disjoint hd.symm hupd₂
          have hl3 : Ω₃.lookup h' = (Ω₂.pushAbs A_in_abs).lookup h' := by
            exact State.lookup_of_update_disjoint hd.symm hupd₃_h
          rw [hl3, hl2, hl1]
        · intro ℓ_new hnoExt hnoParam _ hf
          have hneq_ext : sub.loan ℓ_new ≠ sub.loan ℓ_ext := by
            intro heq
            have : ℓ_new = ℓ_ext := hsubInj.loan heq
            subst this
            revert hnoExt
            simp [AbsMap.containsLoan, Val.containsLoan]
          have hneq_in : sub.loan ℓ_new ≠ ℓ_in := by
            intro heq
            have : ℓ_new = ℓ_mut := hsubInj.loan heq
            subst this
            revert hnoParam
            simp [Val.containsLoan]
          have hno_v₀ : v₀.containsLoan (sub.loan ℓ_new) = Bool.false := by
            cases eq : v₀.containsLoan (sub.loan ℓ_new)
            · rfl
            · have hcon : (Val.borrowMut ℓ₀ v₀).containsLoan (sub.loan ℓ_new) = Bool.true := by simp [Val.containsLoan, eq]
              have := State.containsLoan_of_lookup_val hlook hcon
              exact False.elim (hf this)
          have hneq_0 : sub.loan ℓ_new ≠ ℓ₀ := by
            intro heq
            have hcon : (Val.borrowMut ℓ₀ v₀).containsLoan (sub.loan ℓ_new) = Bool.true := by simp [Val.containsLoan, heq]
            have := State.containsLoan_of_lookup_val hlook hcon
            exact False.elim (hf this)
          have hf₁ := State.FreshLoan.of_update hf hupd₁ (by simp [Val.containsLoan, beq_false_of_ne hneq_ext, hno_v₀])
          have hf_reb := State.FreshLoan.pushAbs_custom (A := A_reb) hf₁ (by
            intro v' hv'
            change v' ∈ [.borrowMut ℓ₀ (.ignored τ_mut), .loanMut (sub.loan ℓ_ext) τ_mut] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsLoan, beq_false_of_ne hneq_0]
            · simp [Val.containsLoan, beq_false_of_ne hneq_ext]
          )
          have hf₂ := State.FreshLoan.of_update hf_reb hupd₂ (by simp [Val.containsLoan, beq_false_of_ne hneq_in, hno_v₀])
          have hf_in := State.FreshLoan.pushAbs_custom (A := A_in_abs) hf₂ (by
            intro v' hv'
            change v' ∈ [.borrowMut (sub.loan ℓ_ext) (.ignored τ_mut), .loanMut ℓ_in τ_mut] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · simp [Val.containsLoan, beq_false_of_ne hneq_ext]
            · simp [Val.containsLoan, beq_false_of_ne hneq_in]
          )
          exact State.FreshLoan.of_update hf_in hupd₃_h (by simp [Val.containsLoan, beq_false_of_ne hneq_in])
        · intro σ_new _ hnoParam _ hf
          have hneq_in : sub.sym σ_new ≠ σ_in := by
            intro heq
            have : σ_new = σ_mut := hsubInj.sym heq
            subst this
            revert hnoParam
            simp [Val.containsSym]
          have hno_v₀ : v₀.containsSym (sub.sym σ_new) = Bool.false := by
            have hnot := containsSym_false_of_lookup_freshSym hf hlook
            simp [Val.containsSym] at hnot
            exact hnot
          have hf₁ := State.FreshSym.of_update hf hupd₁ hno_v₀
          have hf_reb := State.FreshSym.pushAbs_custom (A := A_reb) hf₁ (by
            intro v' hv'
            change v' ∈ [.borrowMut ℓ₀ (.ignored τ_mut), .loanMut (sub.loan ℓ_ext) τ_mut] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · rfl
            · rfl
          )
          have hf₂ := State.FreshSym.of_update hf_reb hupd₂ hno_v₀
          have hf_in := State.FreshSym.pushAbs_custom (A := A_in_abs) hf₂ (by
            intro v' hv'
            change v' ∈ [.borrowMut (sub.loan ℓ_ext) (.ignored τ_mut), .loanMut ℓ_in τ_mut] at hv'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with rfl | rfl
            · rfl
            · rfl
          )
          exact State.FreshSym.of_update hf_in hupd₃_h (by simp [Val.containsSym, beq_false_of_ne hneq_in])
        · intro ρ'
          by_cases h_eq : ρ' = ρ_mut
          · cases h_eq
            simp [Val.applySubst]
            simpa [projInputBorrows, A_reb] using hspec
          · have hbeq : (ρ' == ρ_mut) = Bool.false := beq_false_of_ne h_eq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, projInputBorrows]
            exact ReborrowExtSpec.empty
        · simp [State.pushAbs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd₃_h,
            State.update_abs_eq_of_not_insideAbs hnotAbs hupd₂,
            State.update_abs_eq_of_not_insideAbs hnotAbs hupd₁]
        · have hext_eq : (fun ρ => List.map (Val.applySubst sub) (if ρ == ρ_mut then [Val.borrowMut ℓ_ext (Val.ignored τ_mut)] else [])) =
              (fun ρ' => if ρ' == ρ_mut then [Val.borrowMut (sub.loan ℓ_ext) (Val.ignored τ_mut)] else []) := by
            funext ρ'; split <;> rfl
          have hout_eq : (fun ρ => List.map (Val.applySubst sub) (if ρ == ρ_mut then [Val.loanMut ℓ_mut τ_mut] else [])) =
              (fun ρ' => if ρ' == ρ_mut then [Val.loanMut ℓ_in τ_mut] else []) := by
            funext ρ'; split <;> rfl
          rw [hext_eq, hout_eq]
          exact AbsDelta.single hmem_m A_reb A_in_abs [.borrowMut (sub.loan ℓ_ext) (.ignored τ_mut)] [.loanMut ℓ_in τ_mut] rfl rfl rfl
        · intro ρ' w σ hw hcon
          dsimp only [A_reb] at hw
          split at hw
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> simp [Val.containsSym] at hcon
          · nomatch hw

private theorem StateRel.frame_single_arg_var
    {Ω : State} {regions : List RegionVar}
    {x : Var} {v_m : Val} {τ : Ty} {v_param : Val} {A_out A_ext : RegionVar → List Val}
    {sub : IdSubst}
    (hwt : WellTypedArg Ω regions v_m τ)
    (hsf_m : v_m.isSymFree = Bool.true)
    (hext : InitExtern State.empty τ A_ext)
    (hproj : ProjOutput State.empty τ v_param A_out)
    (hlook : Ω (.var x) = some v_m)
    (huniq : Ω.AllUniqueAbs)
    (hdisjExtParams : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → v_param.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A_out ℓ)
    (hfreshLoan_ext : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → Ω.FreshLoan (sub.loan ℓ))
    (hfreshSym_ext : ∀ σ, AbsMap.containsSym A_ext σ → Ω.FreshSym (sub.sym σ))
    (hfreshLoan_out : ∀ ℓ, v_param.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ → Ω.FreshLoan (sub.loan ℓ))
    (hfreshSym_out : ∀ σ, v_param.containsSym σ = Bool.true ∨ AbsMap.containsSym A_out σ → Ω.FreshSym (sub.sym σ))
    (hsubInj : sub.Injective)
    (hneq_ext_in_l : ∀ ℓ_ext ℓ_in, AbsMap.containsLoan A_ext ℓ_ext → v_param.containsLoan ℓ_in = Bool.true ∨ AbsMap.containsLoan A_out ℓ_in → sub.loan ℓ_ext ≠ sub.loan ℓ_in)
    (hneq_ext_in_s : ∀ σ_ext σ_in, AbsMap.containsSym A_ext σ_ext → v_param.containsSym σ_in = Bool.true ∨ AbsMap.containsSym A_out σ_in → sub.sym σ_ext ≠ sub.sym σ_in)
    (hsub_sym_even : ∀ σ, (sub.sym σ) % 2 = 0) :
    ∃ (A_reb A_in : RegionVar → List Val) (As_new : List RegionAbs),
      let Ω_end := (Ω.set (.var x) (v_param.applySubst sub)).pushAbsList As_new
      FrameParamRel Ω Ω_end ∧
      (∀ ℓ, ¬ AbsMap.containsLoan A_ext ℓ → v_param.containsLoan ℓ = Bool.false → ¬ AbsMap.containsLoan A_out ℓ → Ω.FreshLoan (sub.loan ℓ) → Ω_end.FreshLoan (sub.loan ℓ)) ∧
      (∀ σ, ¬ AbsMap.containsSym A_ext σ → v_param.containsSym σ = Bool.false → ¬ AbsMap.containsSym A_out σ → Ω.FreshSym (sub.sym σ) → Ω_end.FreshSym (sub.sym σ)) ∧
      (∀ ρ', ReborrowExtSpec (A_reb ρ') ((A_ext ρ').map (Val.applySubst sub)) (A_in ρ') (projInputBorrows ρ' v_m τ)) ∧
      AbsDelta regions A_reb (fun ρ => (A_ext ρ).map (Val.applySubst sub)) (fun ρ => (A_out ρ).map (Val.applySubst sub)) As_new ∧
      (∀ ρ' w σ, w ∈ A_reb ρ' → w.containsSym σ = Bool.true → σ % 2 = 1) := by
  obtain ⟨Ω_end, A_reb, A_in, As_new, hrel, hlook_end, hdisj, hfl, hfs, hspec, habs, hdelta, hodd⟩ :=
    StateRel.frame_single_arg (h := .id (.var x)) hwt hsf_m hext hproj rfl hlook huniq
      hdisjExtParams hfreshLoan_ext hfreshSym_ext hfreshLoan_out hfreshSym_out
      hsubInj hneq_ext_in_l hneq_ext_in_s hsub_sym_even
  have hΩ_eq : Ω_end = (Ω.set (.var x) (v_param.applySubst sub)).pushAbsList As_new := by
    apply State.ext
    · intro id
      by_cases hid : id = .var x
      · subst hid
        simpa [State.lookup] using hlook_end
      · have hd : (Hole.id id).Disjoint (.id (.var x)) :=
          Hole.disjoint_of_ne_root (by simpa [Hole.root] using hid)
        have h_eq := hdisj (.id id) hd (Or.inr rfl)
        simpa [State.lookup, State.set_ne _ _ hid] using h_eq
    · exact habs
  subst hΩ_eq
  exact ⟨A_reb, A_in, As_new, hrel, hfl, hfs, hspec, hdelta, hodd⟩

private theorem State.bindVars_pushAbsList_comm (Ω : State) (vars : List (Var × Val)) (As : List RegionAbs) :
    (Ω.pushAbsList As).bindVars vars = (Ω.bindVars vars).pushAbsList As := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, v⟩
    exact ih (Ω.set (.var x) v)

private theorem State.lookup_pushAbsList_of_lookup {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) (As : List RegionAbs) :
    (Ω.pushAbsList As).lookup h = some u := by
  induction As generalizing Ω with
  | nil => simpa [State.pushAbsList_nil] using hlook
  | cons A As ih =>
    have h₁ : (Ω.pushAbs A).lookup h = some u := State.lookup_pushAbs_of_lookup hlook A
    simpa [State.pushAbsList, State.pushAbs] using ih h₁

private theorem WellTypedArg.of_set_var_pushAbsList {Ω : State} {regions : List RegionVar}
    {x : Var} {v_m w v : Val} {τ₀ τ : Ty} (As : List RegionAbs)
    (hlook_x : Ω (.var x) = some v_m)
    (hwt_x : WellTypedArg Ω regions v_m τ₀)
    (hwt : WellTypedArg Ω regions v τ) :
    WellTypedArg ((Ω.set (.var x) w).pushAbsList As) regions v τ := by
  refine hwt.mono_lookup (fun ℓ v_shr h_loan _ _ hlook_loan => ?_)
  apply State.lookup_pushAbsList_of_lookup
  have hne : h_loan.root ≠ .id (.var x) := by
    intro hroot
    obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
    rw [hroot, Hole.ofRoot] at h_eq
    have hlook_x' : Ω.lookup (.id (.var x)) = some v_m := hlook_x
    rw [h_eq, State.lookup_append hlook_x' vh] at hlook_loan
    have hno := Val.containsLoanShr_false_of_lookup hlook_loan (hwt_x.containsLoanShr_false ℓ)
    simp [Val.containsLoanShr] at hno
  rw [State.lookup_set_ne_root Ω w hne]
  exact hlook_loan

private theorem StateRel.frame_params_list
    {Ω : State} {regions : List RegionVar}
    {xs : List Var} {vs_m : List Val} {τs : List Ty} {paramVals : List Val}
    {A_ext A_out : RegionVar → List Val}
    {sub : IdSubst}
    (hlen_x : xs.length = vs_m.length)
    (hnodup_x : xs.Nodup)
    (hwt : List.Forall₂ (WellTypedArg Ω regions) vs_m τs)
    (hsf_m : ∀ w ∈ vs_m, w.isSymFree = Bool.true)
    (hext : InitExternList State.empty τs A_ext)
    (hproj : ProjOutputList State.empty τs paramVals A_out)
    (hlook : ∀ p ∈ xs.zip vs_m, Ω (.var p.1) = some p.2)
    (huniq : Ω.AllUniqueAbs)
    (hdisjExtParams : ∀ ℓ, AbsMap.containsLoan A_ext ℓ →
      (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A_out ℓ)
    (hfreshLoan_ext : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → Ω.FreshLoan (sub.loan ℓ))
    (hfreshLoan_out : ∀ ℓ, (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.true ∨ AbsMap.containsLoan A_out ℓ → Ω.FreshLoan (sub.loan ℓ))
    (hfreshSym_out : ∀ σ, (paramVals.any (fun v => v.containsSym σ)) = Bool.true ∨ AbsMap.containsSym A_out σ → Ω.FreshSym (sub.sym σ))
    (hsubInj : sub.Injective)
    (hsub_sym_even : ∀ σ, (sub.sym σ) % 2 = 0) :
    ∃ (A_reb A_in : RegionVar → List Val) (As_all : List RegionAbs),
      let Ω_end := (Ω.bindVars (xs.zip (paramVals.map (Val.applySubst sub)))).pushAbsList As_all
      FrameParamRel Ω Ω_end ∧
      (∀ ρ', ReborrowExtSpec (A_reb ρ') ((A_ext ρ').map (Val.applySubst sub)) (A_in ρ') (projInputsBorrows ρ' vs_m τs)) ∧
      AbsDelta regions A_reb (fun ρ => (A_ext ρ).map (Val.applySubst sub)) (fun ρ => (A_out ρ).map (Val.applySubst sub)) As_all ∧
      (∀ ρ' w σ, w ∈ A_reb ρ' → w.containsSym σ = Bool.true → σ % 2 = 1) := by
  induction hproj generalizing Ω xs vs_m A_ext with
  | nil =>
    cases hext
    cases hwt
    cases xs with
    | cons _ _ => simp at hlen_x
    | nil =>
      refine ⟨fun _ => [], fun _ => [], [], ?_, fun _ => .empty, .empty, fun _ _ _ hw _ => nomatch hw⟩
      simp [State.bindVars, State.pushAbsList_nil, FrameParamRel.refl]
  | @cons τ τs' v_param paramVals' A_out_hd A_out_tl hproj_hd _ hdisj_out ih =>
    cases hext with
    | @cons _ _ A_ext_hd A_ext_tl hext_hd hext_tl hdisj_ext =>
      cases hwt with
      | @cons v_m _ vs_m' _ hwt_hd hwt_tl =>
        cases xs with
        | nil => simp at hlen_x
        | cons x xs' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_x
          simp only [List.nodup_cons] at hnodup_x
          have hlook_x : Ω (.var x) = some v_m := hlook (x, v_m) List.mem_cons_self
          have hsf_hd : v_m.isSymFree = Bool.true := hsf_m v_m List.mem_cons_self
          have hdisj_hd : ∀ ℓ, AbsMap.containsLoan A_ext_hd ℓ →
              v_param.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A_out_hd ℓ := by
            intro ℓ hℓ
            obtain ⟨h1, h2⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inl hℓ))
            simp only [List.any_cons, Bool.or_eq_false_iff] at h1
            exact ⟨h1.1, fun ho => h2 (AbsMap.containsLoan_append_iff.mpr (Or.inl ho))⟩
          have hfl_ext_hd : ∀ ℓ, AbsMap.containsLoan A_ext_hd ℓ → Ω.FreshLoan (sub.loan ℓ) :=
            fun ℓ hℓ => hfreshLoan_ext ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inl hℓ))
          have hfs_ext_hd : ∀ σ, AbsMap.containsSym A_ext_hd σ → Ω.FreshSym (sub.sym σ) :=
            fun σ hσ => False.elim (hext_hd.not_containsSym σ hσ)
          have hfl_out_hd : ∀ ℓ, v_param.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out_hd ℓ → Ω.FreshLoan (sub.loan ℓ) := by
            rintro ℓ (hv | ho)
            · exact hfreshLoan_out ℓ (Or.inl (by simp [hv]))
            · exact hfreshLoan_out ℓ (Or.inr (AbsMap.containsLoan_append_iff.mpr (Or.inl ho)))
          have hfs_out_hd : ∀ σ, v_param.containsSym σ = Bool.true ∨ AbsMap.containsSym A_out_hd σ → Ω.FreshSym (sub.sym σ) := by
            rintro σ (hv | ho)
            · exact hfreshSym_out σ (Or.inl (by simp [hv]))
            · exact hfreshSym_out σ (Or.inr (AbsMap.containsSym_append_iff.mpr (Or.inl ho)))
          have hneq_l_hd : ∀ ℓ_ext ℓ_in, AbsMap.containsLoan A_ext_hd ℓ_ext →
              v_param.containsLoan ℓ_in = Bool.true ∨ AbsMap.containsLoan A_out_hd ℓ_in → sub.loan ℓ_ext ≠ sub.loan ℓ_in := by
            intro ℓ_ext ℓ_in hℓ_e hℓ_i hEq
            have := hsubInj.loan hEq; subst this
            obtain ⟨h1, h2⟩ := hdisj_hd ℓ_ext hℓ_e
            rcases hℓ_i with hv | ho
            · rw [h1] at hv; contradiction
            · exact h2 ho
          have hneq_s_hd : ∀ σ_ext σ_in, AbsMap.containsSym A_ext_hd σ_ext →
              v_param.containsSym σ_in = Bool.true ∨ AbsMap.containsSym A_out_hd σ_in → sub.sym σ_ext ≠ sub.sym σ_in :=
            fun σ_ext _ hσ _ => False.elim (hext_hd.not_containsSym σ_ext hσ)
          obtain ⟨A_reb_hd, A_in_hd, As_hd, hrel_hd, hfl_hd, hfs_hd, hspec_hd, hdelta_hd, hodd_hd⟩ :=
            StateRel.frame_single_arg_var hwt_hd hsf_hd hext_hd hproj_hd hlook_x huniq
              hdisj_hd hfl_ext_hd hfs_ext_hd hfl_out_hd hfs_out_hd hsubInj hneq_l_hd hneq_s_hd hsub_sym_even
          let Ω₁ := (Ω.set (.var x) (v_param.applySubst sub)).pushAbsList As_hd
          have huniq₁ : Ω₁.AllUniqueAbs := hrel_hd.preserves_allUniqueAbs huniq
          have hwt_tl₁ : List.Forall₂ (WellTypedArg Ω₁ regions) vs_m' τs' :=
            hwt_tl.imp (fun {_ _} => WellTypedArg.of_set_var_pushAbsList As_hd hlook_x hwt_hd)
          have hlook₁ : ∀ p ∈ xs'.zip vs_m', Ω₁ (.var p.1) = some p.2 := by
            intro p hp
            have hx_ne : Ident.var p.1 ≠ .var x := fun hEq => by
              injection hEq with hEq'; subst hEq'
              exact hnodup_x.1 (List.of_mem_zip hp).1
            have h₁ : (Ω.set (.var x) (v_param.applySubst sub)) (.var p.1) = some p.2 := by
              rw [State.set_ne _ _ hx_ne]
              exact hlook p (List.mem_cons_of_mem _ hp)
            exact State.lookup_pushAbsList_of_lookup (h := .id (.var p.1)) h₁ As_hd
          have hdisj_tl : ∀ ℓ, AbsMap.containsLoan A_ext_tl ℓ →
              (paramVals'.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A_out_tl ℓ := by
            intro ℓ hℓ
            obtain ⟨h1, h2⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inr hℓ))
            simp only [List.any_cons, Bool.or_eq_false_iff] at h1
            exact ⟨h1.2, fun ho => h2 (AbsMap.containsLoan_append_iff.mpr (Or.inr ho))⟩
          have hfl_ext_tl : ∀ ℓ, AbsMap.containsLoan A_ext_tl ℓ → Ω₁.FreshLoan (sub.loan ℓ) := by
            intro ℓ hℓ
            obtain ⟨h1, h2⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inr hℓ))
            simp only [List.any_cons, Bool.or_eq_false_iff] at h1
            exact hfl_hd ℓ (fun h_hd => hdisj_ext ℓ h_hd hℓ) h1.1
              (fun ho => h2 (AbsMap.containsLoan_append_iff.mpr (Or.inl ho)))
              (hfreshLoan_ext ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inr hℓ)))
          have hfl_out_tl : ∀ ℓ, (paramVals'.any (fun v => v.containsLoan ℓ)) = Bool.true ∨ AbsMap.containsLoan A_out_tl ℓ → Ω₁.FreshLoan (sub.loan ℓ) := by
            intro ℓ hℓ
            have hnot_ext_hd : ¬ AbsMap.containsLoan A_ext_hd ℓ := by
              intro h_ext
              obtain ⟨h1, h2⟩ := hdisjExtParams ℓ (AbsMap.containsLoan_append_iff.mpr (Or.inl h_ext))
              simp only [List.any_cons, Bool.or_eq_false_iff] at h1
              rcases hℓ with hv | ho
              · rw [h1.2] at hv; contradiction
              · exact h2 (AbsMap.containsLoan_append_iff.mpr (Or.inr ho))
            have hnot_v_hd : v_param.containsLoan ℓ = Bool.false := by
              cases hc : v_param.containsLoan ℓ; rfl
              obtain ⟨h1, h2⟩ := hdisj_out.2 ℓ (Or.inl hc)
              rcases hℓ with hv | ho
              · rw [h1] at hv; contradiction
              · exact False.elim (h2 ho)
            have hnot_o_hd : ¬ AbsMap.containsLoan A_out_hd ℓ := by
              intro ho_hd
              obtain ⟨h1, h2⟩ := hdisj_out.2 ℓ (Or.inr ho_hd)
              rcases hℓ with hv | ho
              · rw [h1] at hv; contradiction
              · exact h2 ho
            refine hfl_hd ℓ hnot_ext_hd hnot_v_hd hnot_o_hd (hfreshLoan_out ℓ ?_)
            rcases hℓ with hv | ho
            · exact Or.inl (by simp [hv])
            · exact Or.inr (AbsMap.containsLoan_append_iff.mpr (Or.inr ho))
          have hfs_out_tl : ∀ σ, (paramVals'.any (fun v => v.containsSym σ)) = Bool.true ∨ AbsMap.containsSym A_out_tl σ → Ω₁.FreshSym (sub.sym σ) := by
            intro σ hσ
            have hnot_v_hd : v_param.containsSym σ = Bool.false := by
              cases hc : v_param.containsSym σ; rfl
              obtain ⟨h1, h2⟩ := hdisj_out.1 σ (Or.inl hc)
              rcases hσ with hv | ho
              · rw [h1] at hv; contradiction
              · exact False.elim (h2 ho)
            have hnot_o_hd : ¬ AbsMap.containsSym A_out_hd σ := by
              intro ho_hd
              obtain ⟨h1, h2⟩ := hdisj_out.1 σ (Or.inr ho_hd)
              rcases hσ with hv | ho
              · rw [h1] at hv; contradiction
              · exact h2 ho
            refine hfs_hd σ (hext_hd.not_containsSym σ) hnot_v_hd hnot_o_hd (hfreshSym_out σ ?_)
            rcases hσ with hv | ho
            · exact Or.inl (by simp [hv])
            · exact Or.inr (AbsMap.containsSym_append_iff.mpr (Or.inr ho))
          obtain ⟨A_reb_tl, A_in_tl, As_tl, hrel_tl, hspec_tl, hdelta_tl, hodd_tl⟩ :=
            ih hlen_x hnodup_x.2 hwt_tl₁ (fun w hw => hsf_m w (List.mem_cons_of_mem _ hw))
              hext_tl hlook₁ huniq₁ hdisj_tl hfl_ext_tl hfl_out_tl hfs_out_tl
          refine ⟨fun ρ => A_reb_hd ρ ++ A_reb_tl ρ, fun ρ => A_in_hd ρ ++ A_in_tl ρ, As_hd ++ As_tl, ?_, ?_, ?_, ?_⟩
          · rw [State.bindVars_pushAbsList_comm, ← State.pushAbsList_append] at hrel_tl
            exact FrameParamRel.trans hrel_hd hrel_tl
          · intro ρ'
            simp only [List.map_append, projInputsBorrows]
            exact ReborrowExtSpec.append (hspec_hd ρ') (hspec_tl ρ')
          · have hext_map : (fun ρ => (A_ext_hd ρ ++ A_ext_tl ρ).map (Val.applySubst sub)) =
                (fun ρ => (A_ext_hd ρ).map (Val.applySubst sub) ++ (A_ext_tl ρ).map (Val.applySubst sub)) := by
              funext ρ; simp
            have hout_map : (fun ρ => (A_out_hd ρ ++ A_out_tl ρ).map (Val.applySubst sub)) =
                (fun ρ => (A_out_hd ρ).map (Val.applySubst sub) ++ (A_out_tl ρ).map (Val.applySubst sub)) := by
              funext ρ; simp
            rw [hext_map, hout_map]
            exact AbsDelta.append hdelta_hd hdelta_tl
          · intro ρ' w σ hw hcon
            rcases List.mem_append.mp hw with hw₀ | hw₁
            · exact hodd_hd ρ' w σ hw₀ hcon
            · exact hodd_tl ρ' w σ hw₁ hcon

private theorem State.bindBotVars_append (Ω : State) (xs ys : List (Var × Ty)) :
    Ω.bindBotVars (xs ++ ys) = (Ω.bindBotVars xs).bindBotVars ys := by
  induction xs generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    exact ih (Ω.set (.var x) (.bot τ))

private theorem State.bindBotVars_var_none_of_not_mem {Ω : State} {vars : List (Var × Ty)} {y : Var}
    (hnotMem : y ∉ vars.map Prod.fst) (hnone : Ω (.var y) = none) :
    (Ω.bindBotVars vars) (.var y) = none := by
  induction vars generalizing Ω with
  | nil => exact hnone
  | cons b tl ih =>
    rcases b with ⟨x, τ⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnotMem
    have hne : Ident.var y ≠ .var x := fun hEq => by injection hEq with hxy; exact hnotMem.1 hxy
    exact ih hnotMem.2 (by rw [State.set_ne _ _ hne]; exact hnone)

theorem DropVarsEnv.of_bindBotVars {S_l : EnvState} {Ω_r : State} {ρ_r : HLLCEnv}
    {vars : List (Var × Ty)}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l { Ω := Ω_r.bindBotVars vars, ρ := ρ_r })
    (hfresh : ∀ x ∈ vars.map Prod.fst, Ω_r (.var x) = none)
    (hnodup : (vars.map Prod.fst).Nodup) :
    ∃ S'_l ρ'_r, DropVarsEnv .llbcPlus S_l vars S'_l ∧ StateRelEnv S'_l { Ω := Ω_r, ρ := ρ'_r } := by
  induction vars generalizing S_l ρ_r with
  | nil =>
    exact ⟨S_l, ρ_r, .nil S_l, hrel⟩
  | cons hd xs ih =>
    rcases hd with ⟨x, τ⟩
    simp only [List.map_cons, List.nodup_cons] at hfresh hnodup
    have hx_not_mem : x ∉ xs.map Prod.fst := hnodup.1
    have hx_none_r : Ω_r (.var x) = none := hfresh x List.mem_cons_self
    let Ω'_r := Ω_r.bindBotVars xs
    have hx_none_r' : Ω'_r (.var x) = none :=
      State.bindBotVars_var_none_of_not_mem hx_not_mem hx_none_r
    have hcomm : (Ω_r.set (.var x) (.bot τ)).bindBotVars xs = Ω'_r.set (.var x) (.bot τ) :=
      State.bindBotVars_set_var_comm hx_not_mem (.bot τ)
    simp only [State.bindBotVars] at hrel
    rw [hcomm] at hrel
    let S₀_r : EnvState := { Ω := Ω'_r.set (.var x) (.bot τ), ρ := ρ_r }
    have hS₀_r : S₀_r.WF := hrel.preserves_wf hS_l
    have hx_r : S₀_r.lookup (.id (.var x)) = some (.bot τ) :=
      State.set_self Ω'_r (.var x) (.bot τ)
    have hdom_r : S₀_r.Ω.inDom x := by simp [S₀_r, State.inDom]
    let u_r : Unnamed := Ω'_r.maxUnnamed + 1
    have hu_none_r' : Ω'_r (.unnamed u_r) = none :=
      Ω'_r.unnamed_eq_none_of_maxUnnamed_lt (by omega)
    have hu_fresh_r : (S₀_r.Ω.set (.var x) (.bot τ)) (.unnamed u_r) = none := by
      rw [State.set_ne _ _ (fun h => Ident.noConfusion h),
          State.set_ne _ _ (fun h => Ident.noConfusion h)]
      exact hu_none_r'
    obtain ⟨hv_r?, heval_r⟩ :=
      hS₀_r.exists_evalHoleOrVal (v := .bot τ) (.id (.var x)) (fun _ hc => by cases hc)
    have hdrop1_r : DropVarsEnv .llbcPlus S₀_r [(x, τ)]
        (S₀_r.stepTo (((S₀_r.Ω.set (.var x) (.bot τ)).set (.unnamed u_r) (.bot τ)).erase (.var x))
          ((S₀_r.ρ.setOpt (anonVar u_r) hv_r?).erase (progVar x))) :=
      .cons (.base hdom_r) hx_r rfl rfl hu_fresh_r heval_r (.nil _) rfl
    obtain ⟨S₁_l, hdrop1_l, hrel₁⟩ := DropVarsEnv.preserves_rel hS_l hrel hdrop1_r
    have hS₁_l : S₁_l.WF := hdrop1_l.preserves_wf hS_l
    have hΩ₁_r : (((S₀_r.Ω.set (.var x) (.bot τ)).set (.unnamed u_r) (.bot τ)).erase (.var x)) =
        Ω'_r.set (.unnamed u_r) (.bot τ) := by
      dsimp only [S₀_r]
      rw [State.erase_set_comm _ _ (fun h => Ident.noConfusion h), State.erase_set_self,
        State.erase_set_of_none hx_none_r']
    let ρ₁_r := (S₀_r.ρ.setOpt (anonVar u_r) hv_r?).erase (progVar x)
    change StateRelEnv S₁_l { Ω := _, ρ := ρ₁_r } at hrel₁
    rw [hΩ₁_r] at hrel₁
    have herase : StateRelEnv { Ω := Ω'_r.set (.unnamed u_r) (.bot τ), ρ := ρ₁_r }
        (({ Ω := Ω'_r.set (.unnamed u_r) (.bot τ), ρ := ρ₁_r } : EnvState).eraseWithHLLC (.unnamed u_r)) :=
      StateRelEnv.erase_unnamed_bot (State.set_self Ω'_r (.unnamed u_r) (.bot τ))
    have herase_eq : ({ Ω := Ω'_r.set (.unnamed u_r) (.bot τ), ρ := ρ₁_r } : EnvState).eraseWithHLLC (.unnamed u_r) =
        { Ω := Ω'_r, ρ := ρ₁_r.erase (anonVar u_r) } := by
      simp [EnvState.eraseWithHLLC, State.erase_set_of_none hu_none_r', identToHLLC]
    rw [herase_eq] at herase
    obtain ⟨S₂_l, ρ₂_r, hdrop_xs, hrel₂⟩ :=
      ih hS₁_l (hrel₁.trans herase) (fun y hy => hfresh y (List.mem_cons_of_mem _ hy)) hnodup.2
    cases hdrop1_l with
    | cons hres_l hlook_l hover_l hupd_l hfresh_l heval_l hnil_l hsize_l =>
      cases hnil_l
      exact ⟨S₂_l, ρ₂_r, .cons hres_l hlook_l hover_l hupd_l hfresh_l heval_l hdrop_xs hsize_l, hrel₂⟩

theorem ProjOutput.canTakeMutBor {Ω : State} {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v_out A_out) :
    v_out.canTakeMutBor = Bool.true := by
  induction hproj with
  | symbolic _ _ => rfl
  | pair _ _ _ ih₀ ih₁ => simp [Val.canTakeMutBor, ih₀, ih₁]
  | shared _ _ _ => rfl
  | «mut» _ _ _ => rfl

theorem WellTypedArg.forall₂_sizeof_eq {Ω : State} {regions : List RegionVar}
    {vs : List Val} {tys : List Ty}
    (htyped : List.Forall₂ (WellTypedArg Ω regions) vs tys) :
    List.Forall₂ (fun v τ => v.sizeof = τ.sizeof) vs tys := by
  induction htyped with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.sizeof_eq ih

theorem FunDecl.shiftVars_var_fresh {Ω_l : State} (fd : FunDecl) (x : Var)
    (hx : x ∈ (fd.shiftVars Ω_l.freshVarShift).retVar ::
      ((fd.shiftVars Ω_l.freshVarShift).params.map Prod.fst ++
       (fd.shiftVars Ω_l.freshVarShift).locals.map Prod.fst)) :
    Ω_l (.var x) = none := by
  simp only [FunDecl.shiftVars_retVar, FunDecl.shiftVars_params, FunDecl.shiftVars_locals,
    List.map_map, List.mem_cons, List.mem_append, List.mem_map, Function.comp_apply] at hx
  rcases hx with rfl | ⟨⟨y, _⟩, _, rfl⟩ | ⟨⟨y, _⟩, _, rfl⟩ <;>
    exact State.freshVarShift_fresh Ω_l _

theorem State.FreshAbsId.removeAbs_self (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).FreshAbsId absId := by
  rintro ⟨B, hB, hEq⟩
  simp only [State.removeAbs, List.mem_filter, bne_iff_ne] at hB
  exact hB.2 hEq

theorem State.UniqueAbsAt.pushAbs_ne {Ω : State} {id : AbsId} {A : RegionAbs}
    (huniq : Ω.UniqueAbsAt id) (hne : A.absId ≠ id) :
    (Ω.pushAbs A).UniqueAbsAt id := by
  simp only [State.UniqueAbsAt, State.pushAbs, List.countP_append, List.countP_cons,
    List.countP_nil, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  exact huniq

theorem State.findAbs?_of_nodup_split {Ω : State} {pre suf : List RegionAbs} {A : RegionAbs}
    (huniq : Ω.AllUniqueAbs)
    (habs : Ω.abs = pre ++ A :: suf) :
    Ω.findAbs? A.absId = some A ∧
    (Ω.removeAbs A.absId).abs = pre ++ suf := by
  have hnodup : ((pre ++ A :: suf).map RegionAbs.absId).Nodup := habs ▸ huniq
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnodup
  rcases hnodup with ⟨_, ⟨hnot_suf, _⟩, hdisj⟩
  have hnot_pre : ∀ B ∈ pre, (B.absId == A.absId) = Bool.false := fun B hB =>
    beq_false_of_ne (fun hEq => hdisj B.absId (List.mem_map_of_mem hB) A.absId List.mem_cons_self hEq)
  have hnot_suf' : ∀ B ∈ suf, (B.absId == A.absId) = Bool.false := fun B hB =>
    beq_false_of_ne (fun hEq => hnot_suf (hEq ▸ List.mem_map_of_mem hB))
  constructor
  · simp only [State.findAbs?, habs, List.find?_append, List.find?_cons, beq_self_eq_true]
    have hnone : pre.find? (fun B => B.absId == A.absId) = none :=
      List.find?_eq_none.mpr (fun B hB hEq => by rw [hnot_pre B hB] at hEq; contradiction)
    simp [hnone]
  · simp only [State.removeAbs, habs, List.filter_append, List.filter_cons, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    have hf_pre : pre.filter (fun B => B.absId != A.absId) = pre :=
      List.filter_eq_self.mpr (fun B hB => by simp [bne, hnot_pre B hB])
    have hf_suf : suf.filter (fun B => B.absId != A.absId) = suf :=
      List.filter_eq_self.mpr (fun B hB => by simp [bne, hnot_suf' B hB])
    rw [hf_pre, hf_suf]

theorem State.updateAbsVals_of_nodup_split {Ω : State} {pre suf : List RegionAbs}
    {A : RegionAbs} (vals' : List Val)
    (huniq : Ω.AllUniqueAbs)
    (habs : Ω.abs = pre ++ A :: suf) :
    (Ω.updateAbsVals A.absId vals').abs = pre ++ { A with vals := vals' } :: suf := by
  have hnodup : ((pre ++ A :: suf).map RegionAbs.absId).Nodup := habs ▸ huniq
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnodup
  rcases hnodup with ⟨_, ⟨hnot_suf, _⟩, hdisj⟩
  have hnot_pre : ∀ B ∈ pre, (B.absId == A.absId) = Bool.false := fun B hB =>
    beq_false_of_ne (fun hEq => hdisj B.absId (List.mem_map_of_mem hB) A.absId List.mem_cons_self hEq)
  have hnot_suf' : ∀ B ∈ suf, (B.absId == A.absId) = Bool.false := fun B hB =>
    beq_false_of_ne (fun hEq => hnot_suf (hEq ▸ List.mem_map_of_mem hB))
  simp only [State.updateAbsVals, habs, List.map_append, List.map_cons, beq_self_eq_true, ↓reduceIte]
  have hm_pre : pre.map (fun (B : RegionAbs) => if B.absId == A.absId then { B with vals := vals' } else B) = pre :=
    (List.map_congr_left (g := id) (fun B hB => by simp [hnot_pre B hB])).trans (List.map_id pre)
  have hm_suf : suf.map (fun (B : RegionAbs) => if B.absId == A.absId then { B with vals := vals' } else B) = suf :=
    (List.map_congr_left (g := id) (fun B hB => by simp [hnot_suf' B hB])).trans (List.map_id suf)
  rw [hm_pre, hm_suf]

theorem State.AllUniqueAbs.of_pushAbs {Ω : State} {A : RegionAbs}
    (huniq : (Ω.pushAbs A).AllUniqueAbs) :
    Ω.AllUniqueAbs ∧ Ω.FreshAbsId A.absId := by
  simp only [State.AllUniqueAbs, State.pushAbs, List.map_append, List.map_cons, List.map_nil,
    List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
    and_self, true_and] at huniq
  refine ⟨huniq.1, ?_⟩
  rintro ⟨B, hB, hEq⟩
  exact huniq.2 B.absId (List.mem_map_of_mem hB) A.absId List.mem_cons_self hEq

theorem State.findAbs?_pushAbsList_of_some {Ω : State} {id : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? id = some A) (As : List RegionAbs) :
    (Ω.pushAbsList As).findAbs? id = some A := by
  simp only [State.findAbs?] at hA
  simp only [State.findAbs?, State.pushAbsList, List.find?_append, hA, Option.or]

theorem State.updateAbsVals_pushAbsList_of_some {Ω : State} {A₀ : RegionAbs}
    {As : List RegionAbs} (vals' : List Val)
    (hA₀ : Ω.findAbs? A₀.absId = some A₀)
    (huniq : (Ω.pushAbsList As).AllUniqueAbs) :
    (Ω.pushAbsList As).updateAbsVals A₀.absId vals' =
      (Ω.updateAbsVals A₀.absId vals').pushAbsList As := by
  obtain ⟨p₁, p₂, habs⟩ := List.append_of_mem (List.mem_of_find?_eq_some hA₀)
  have huniq₀ : Ω.AllUniqueAbs := by
    simp only [State.AllUniqueAbs, State.pushAbsList, List.map_append, List.nodup_append] at huniq
    exact huniq.1
  have habs_push : (Ω.pushAbsList As).abs = p₁ ++ A₀ :: (p₂ ++ As) := by
    simp [State.pushAbsList, habs, List.append_assoc]
  have h₁ := State.updateAbsVals_of_nodup_split vals' huniq habs_push
  have h₂ := State.updateAbsVals_of_nodup_split vals' huniq₀ habs
  refine State.ext (fun _ => rfl) ?_
  rw [h₁]
  simp [State.pushAbsList, h₂, List.append_assoc]

def mkRegionAbsList (ps : List (AbsId × RegionVar)) (regs : RegionVar → List RegionVar)
    (f : RegionVar → List Val) : List RegionAbs :=
  ps.map (fun (id, ρ) => { absId := id, regions := regs ρ, vals := f ρ })

theorem mkRegionAbsList_mem_and_map {ps : List (AbsId × RegionVar)}
    {regs : RegionVar → List RegionVar} {f : RegionVar → List Val} {ρ : RegionVar} (vals' : List Val)
    (hnodup_id : (ps.map Prod.fst).Nodup)
    (hnodup_reg : (ps.map Prod.snd).Nodup)
    (hρ : ρ ∈ ps.map Prod.snd) :
    ∃ id_ρ : AbsId,
      ({ absId := id_ρ, regions := regs ρ, vals := f ρ } : RegionAbs) ∈ mkRegionAbsList ps regs f ∧
      (mkRegionAbsList ps regs f).map (fun B => if B.absId == id_ρ then { B with vals := vals' } else B) =
        mkRegionAbsList ps regs (fun ρ' => if ρ' == ρ then vals' else f ρ') := by
  induction ps with
  | nil => cases hρ
  | cons hd tl ih =>
    rcases hd with ⟨id₀, ρ₀⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnodup_id hnodup_reg hρ
    rcases hρ with rfl | hρ_tl
    · refine ⟨id₀, List.mem_cons_self, ?_⟩
      simp only [mkRegionAbsList, List.map_cons, beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
      rw [List.map_map]
      refine List.map_congr_left (fun ⟨id', ρ'⟩ hmem => ?_)
      have hne_id : (id' == id₀) = Bool.false :=
        beq_false_of_ne (fun hEq => hnodup_id.1 (hEq ▸ List.mem_map_of_mem (f := Prod.fst) hmem))
      have hne_reg : (ρ' == ρ) = Bool.false :=
        beq_false_of_ne (fun hEq => hnodup_reg.1 (hEq ▸ List.mem_map_of_mem (f := Prod.snd) hmem))
      simp [Function.comp, hne_id, hne_reg]
    · obtain ⟨id_ρ, hmem, hmap⟩ := ih hnodup_id.2 hnodup_reg.2 hρ_tl
      have hid_mem : id_ρ ∈ tl.map Prod.fst := by
        simp only [mkRegionAbsList, List.mem_map] at hmem
        obtain ⟨⟨id', ρ'⟩, hm, hEq⟩ := hmem
        injection hEq with h1 _ _
        exact h1 ▸ List.mem_map_of_mem (f := Prod.fst) hm
      have hne_id : (id₀ == id_ρ) = Bool.false :=
        beq_false_of_ne (fun hEq => hnodup_id.1 (hEq ▸ hid_mem))
      have hne_reg : (ρ₀ == ρ) = Bool.false :=
        beq_false_of_ne (fun hEq => hnodup_reg.1 (hEq ▸ hρ_tl))
      refine ⟨id_ρ, List.mem_cons_of_mem _ hmem, ?_⟩
      simp only [mkRegionAbsList, List.map_cons, hne_id, hne_reg, Bool.false_eq_true, ↓reduceIte,
        List.cons.injEq, true_and]
      exact hmap

theorem List.perm_interleave {α : Type _} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  have hmid : (b ++ (c ++ d)).Perm (c ++ (b ++ d)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right d List.perm_append_comm
  simpa only [List.append_assoc] using List.Perm.append_left a hmid

private theorem State.union_empty_right (Ω : State) : Ω.union State.empty = Ω := by
  apply State.ext
  · intro i; simp [State.union_apply, State.empty_apply]
  · simp [State.union_abs, State.empty]

private theorem State.union_bindVars_right (Ω₁ Ω₂ : State) (bs : List (Var × Val)) :
    Ω₁.union (Ω₂.bindVars bs) = (Ω₁.union Ω₂).bindVars bs := by
  induction bs generalizing Ω₂ with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨x, v⟩
    simp only [State.bindVars, ih, State.union_set_right]

private theorem State.union_bindBotVars_right (Ω₁ Ω₂ : State) (vars : List (Var × Ty)) :
    Ω₁.union (Ω₂.bindBotVars vars) = (Ω₁.union Ω₂).bindBotVars vars := by
  induction vars generalizing Ω₂ with
  | nil => rfl
  | cons p vars ih =>
    rcases p with ⟨x, τ⟩
    simp only [State.bindBotVars, ih, State.union_set_right]

private theorem State.bindBotVars_pushAbsList_comm (Ω : State) (vars : List (Var × Ty)) (As : List RegionAbs) :
    (Ω.pushAbsList As).bindBotVars vars = (Ω.bindBotVars vars).pushAbsList As := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons p vars ih =>
    rcases p with ⟨x, τ⟩
    exact ih (Ω.set (.var x) (.bot τ))

theorem State.set_pushAbsList_comm (Ω : State) (id : Ident) (v : Val) (As : List RegionAbs) :
    (Ω.pushAbsList As).set id v = (Ω.set id v).pushAbsList As := rfl

theorem State.union_initSymState (Ω_n_mid : State) (As_reb : List RegionAbs)
    (fd : FunDecl) (paramVals : List Val) (A_in : List RegionAbs) :
    (Ω_n_mid.pushAbsList As_reb).union (fd.initSymState paramVals A_in) =
      ((((Ω_n_mid.bindVars ((fd.params.map Prod.fst).zip paramVals)).bindBotVars
        fd.locals).set (.var fd.retVar) (.bot fd.retTy)).pushAbsList As_reb).pushAbsList A_in := by
  simp only [FunDecl.initSymState, State.union_pushAbsList_right, State.union_set_right,
    State.union_bindBotVars_right, State.union_bindVars_right, State.union_empty_right,
    State.bindVars_pushAbsList_comm, State.bindBotVars_pushAbsList_comm, State.set_pushAbsList_comm]

theorem State.union_finalSymState (Ω_f : State) (fd : FunDecl)
    (v_out : Val) (A_sig : List RegionAbs)
    (hret : fd.retVar ∉ (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)) :
    Ω_f.union (fd.finalSymState v_out A_sig) =
      ((Ω_f.pushAbsList A_sig).set (.var fd.retVar) v_out).bindBotVars (fd.params ++ fd.locals) := by
  have hret' : fd.retVar ∉ (fd.params ++ fd.locals).map Prod.fst := by
    rwa [List.map_append]
  simp only [FunDecl.finalSymState, State.union_pushAbsList_right, State.union_set_right,
    State.union_bindBotVars_right, State.union_empty_right, ← State.bindBotVars_append]
  rw [← State.bindBotVars_set_var_comm hret' v_out,
    ← State.bindBotVars_pushAbsList_comm, ← State.set_pushAbsList_comm]

def AbsMapLoanProps (A : RegionVar → List Val) : Prop :=
  (∀ ρ w, w ∈ A ρ → (∃ ℓ τ₀, w = .borrowMut ℓ (.ignored τ₀)) ∨ (∃ ℓ τ₀, w = .borrowShr ℓ τ₀)) ∧
  (∀ ℓ ρ, (A ρ).countP (fun w => w.containsLoan ℓ) ≤ 1) ∧
  (∀ ℓ ρ₁ ρ₂, ρ₁ ≠ ρ₂ →
    (A ρ₁).any (fun w => w.containsLoan ℓ) = Bool.true →
    (A ρ₂).any (fun w => w.containsLoan ℓ) = Bool.false)

theorem AbsMapLoanProps.append {A₀ A₁ : RegionVar → List Val}
    (h₀ : AbsMapLoanProps A₀) (h₁ : AbsMapLoanProps A₁) (hdisj : DisjAbsLoan A₀ A₁) :
    AbsMapLoanProps (fun ρ => A₀ ρ ++ A₁ ρ) := by
  obtain ⟨hs₀, hc₀, hd₀⟩ := h₀
  obtain ⟨hs₁, hc₁, hd₁⟩ := h₁
  refine ⟨fun ρ w hw => ?_, fun ℓ ρ => ?_, fun ℓ ρ₁ ρ₂ hne ha => ?_⟩
  · exact (List.mem_append.mp hw).elim (hs₀ ρ w) (hs₁ ρ w)
  · rw [List.countP_append]
    by_cases hex : ∃ w ∈ A₀ ρ, w.containsLoan ℓ = Bool.true
    · obtain ⟨w, hw, hcon⟩ := hex
      have hz : (A₁ ρ).countP (fun u => u.containsLoan ℓ) = 0 :=
        List.countP_eq_zero.mpr (fun u hu hcu => hdisj ℓ ⟨ρ, w, hw, hcon⟩ ⟨ρ, u, hu, hcu⟩)
      have := hc₀ ℓ ρ; omega
    · have hz : (A₀ ρ).countP (fun u => u.containsLoan ℓ) = 0 :=
        List.countP_eq_zero.mpr (fun u hu hcu => hex ⟨u, hu, hcu⟩)
      have := hc₁ ℓ ρ; omega
  · simp only [List.any_append, Bool.or_eq_true, Bool.or_eq_false_iff] at ha ⊢
    rcases ha with ha | ha
    · obtain ⟨w, hw, hcon⟩ := List.any_eq_true.mp ha
      exact ⟨hd₀ ℓ ρ₁ ρ₂ hne ha,
        List.any_eq_false.mpr (fun u hu hcu => hdisj ℓ ⟨ρ₁, w, hw, hcon⟩ ⟨ρ₂, u, hu, hcu⟩)⟩
    · obtain ⟨w, hw, hcon⟩ := List.any_eq_true.mp ha
      exact ⟨List.any_eq_false.mpr (fun u hu hcu => hdisj ℓ ⟨ρ₂, u, hu, hcu⟩ ⟨ρ₁, w, hw, hcon⟩),
        hd₁ ℓ ρ₁ ρ₂ hne ha⟩

theorem InitExtern.loan_props {Ω : State} {τ : Ty} {A_ext : RegionVar → List Val}
    (hext : InitExtern Ω τ A_ext) : AbsMapLoanProps A_ext := by
  induction hext with
  | symbolic _ =>
    exact ⟨(fun _ _ hw => nomatch hw), (fun _ _ => Nat.zero_le _), (fun _ _ _ _ h => nomatch h)⟩
  | pair _ _ hdisj ih₀ ih₁ => exact ih₀.append ih₁ hdisj
  | @shared ρ₀ τ₀ ℓ₀ _ _ =>
    refine ⟨fun ρ w hw => ?_, fun ℓ ρ => ?_, fun ℓ ρ₁ ρ₂ hne h₁ => ?_⟩
    · dsimp only at hw; split at hw <;> simp at hw; subst hw; exact Or.inr ⟨ℓ₀, τ₀, rfl⟩
    · by_cases hρ : ρ == ρ₀ <;> simp [hρ, List.countP_cons, Val.containsLoan] <;> split <;> omega
    · by_cases hρ₁ : ρ₁ == ρ₀
      · simp [beq_false_of_ne (fun hEq => hne ((eq_of_beq hρ₁).trans hEq.symm))]
      · simp [hρ₁] at h₁
  | @«mut» ρ₀ τ₀ ℓ₀ _ _ =>
    refine ⟨fun ρ w hw => ?_, fun ℓ ρ => ?_, fun ℓ ρ₁ ρ₂ hne h₁ => ?_⟩
    · dsimp only at hw; split at hw <;> simp at hw; subst hw; exact Or.inl ⟨ℓ₀, τ₀, rfl⟩
    · by_cases hρ : ρ == ρ₀ <;> simp [hρ, List.countP_cons, Val.containsLoan] <;> split <;> omega
    · by_cases hρ₁ : ρ₁ == ρ₀
      · simp [beq_false_of_ne (fun hEq => hne ((eq_of_beq hρ₁).trans hEq.symm))]
      · simp [hρ₁] at h₁

theorem InitExternList.loan_props {Ω : State} {τs : List Ty} {A_ext : RegionVar → List Val}
    (hext : InitExternList Ω τs A_ext) : AbsMapLoanProps A_ext := by
  induction hext with
  | nil => exact ⟨(fun _ _ hw => nomatch hw), (fun _ _ => Nat.zero_le _), (fun _ _ _ _ h => nomatch h)⟩
  | cons hhd _ hdisj ih => exact hhd.loan_props.append ih hdisj

private theorem InitExtern.mem_regions_of_wellTypedArg {Ω Ω' : State} {regions : List RegionVar}
    {v : Val} {τ : Ty} {A_ext : RegionVar → List Val}
    (hwt : WellTypedArg Ω' regions v τ) (hext : InitExtern Ω τ A_ext) :
    ∀ ρ w, w ∈ A_ext ρ → ρ ∈ regions := by
  induction hext generalizing v with
  | symbolic _ => intro _ _ hw; nomatch hw
  | pair h₀ h₁ _ ih₀ ih₁ =>
    cases hwt with
    | symbolic hnoBor _ _ _ =>
      intro ρ w hw; simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
      rcases List.mem_append.mp hw with h | h
      · rw [h₀.eq_empty_of_hasBorrows_false hnoBor.1] at h; nomatch h
      · rw [h₁.eq_empty_of_hasBorrows_false hnoBor.2] at h; nomatch h
    | pair hwt₀ hwt₁ =>
      intro ρ w hw; exact (List.mem_append.mp hw).elim (ih₀ hwt₀ ρ w) (ih₁ hwt₁ ρ w)
  | shared _ _ =>
    cases hwt with
    | symbolic hnoBor _ _ _ => simp [Ty.hasBorrows] at hnoBor
    | shared hmem _ _ _ _ _ =>
      intro ρ w hw; dsimp only at hw; split at hw <;> simp at hw
      exact (eq_of_beq ‹_›) ▸ hmem
  | «mut» _ _ =>
    cases hwt with
    | symbolic hnoBor _ _ _ => simp [Ty.hasBorrows] at hnoBor
    | «mut» hmem _ _ _ _ =>
      intro ρ w hw; dsimp only at hw; split at hw <;> simp at hw
      exact (eq_of_beq ‹_›) ▸ hmem

private theorem InitExternList.mem_regions_of_wellTypedArg {Ω Ω' : State} {regions : List RegionVar}
    {vs : List Val} {τs : List Ty} {A_ext : RegionVar → List Val}
    (hwt : List.Forall₂ (WellTypedArg Ω' regions) vs τs) (hext : InitExternList Ω τs A_ext) :
    ∀ ρ w, w ∈ A_ext ρ → ρ ∈ regions := by
  induction hext generalizing vs with
  | nil => intro _ _ hw; nomatch hw
  | cons hhd _ _ ih =>
    cases hwt with
    | cons hwt_hd hwt_tl =>
      intro ρ w hw; exact (List.mem_append.mp hw).elim (hhd.mem_regions_of_wellTypedArg hwt_hd ρ w) (ih hwt_tl ρ w)

theorem ReborrowExtSpec.loan_bor_props {vals_reb vals_ext vals_rem vals_in : List Val}
    (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in) :
    (∀ ℓ, vals_reb.any (·.containsBorrowMut ℓ) = vals_in.any (·.containsBorrowMut ℓ) ∧
          vals_rem.any (·.containsBorrowMut ℓ) = vals_in.any (·.containsBorrowMut ℓ) ∧
          vals_reb.any (·.containsBorrowShrRes ℓ) = vals_in.any (·.containsBorrowShrRes ℓ) ∧
          vals_rem.any (·.containsBorrowShrRes ℓ) = vals_in.any (·.containsBorrowShrRes ℓ) ∧
          vals_reb.any (·.containsLoanMut ℓ) = vals_ext.any (·.containsBorrowMut ℓ) ∧
          vals_rem.any (·.containsLoanMut ℓ) = Bool.false ∧
          vals_reb.any (·.containsLoanShr ℓ) = vals_ext.any (·.containsBorrowShrRes ℓ) ∧
          vals_rem.any (·.containsLoanShr ℓ) = vals_ext.any (·.containsBorrowShrRes ℓ) ∧
          vals_reb.any (·.containsLoan ℓ) = (vals_in.any (·.containsLoan ℓ) || vals_ext.any (·.containsLoan ℓ)) ∧
          vals_rem.any (·.containsLoan ℓ) = (vals_in.any (·.containsLoan ℓ) || vals_ext.any (·.containsBorrowShrRes ℓ)) ∧
          vals_rem.countP (·.containsLoan ℓ) ≤ vals_in.countP (·.containsLoan ℓ) + vals_ext.countP (·.containsLoan ℓ)) ∧
    (∀ ℓ v, .loanShr ℓ v ∈ vals_rem → ∃ τ, .borrowShr ℓ τ ∈ vals_ext) := by
  induction hspec with
  | empty => exact ⟨fun _ => by simp, fun _ _ h => nomatch h⟩
  | mutBorrow ℓ₀ ℓ_ext τ =>
    refine ⟨fun ℓ => ?_, fun _ _ h => by simp at h⟩
    simp [Val.containsBorrowMut, Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsLoanShr, Val.containsLoan]
  | sharedBorrow ℓ₀ ℓ_ext σ_ext τ =>
    refine ⟨fun ℓ => ?_, fun ℓ v h => ?_⟩
    · by_cases h₀ : ℓ == ℓ₀ <;> by_cases he : ℓ == ℓ_ext <;>
        simp [Val.containsBorrowMut, Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsLoanShr, Val.containsLoan, h₀, he]
    · simp at h; rcases h with ⟨⟩ | ⟨rfl, rfl⟩; exact ⟨τ, by simp⟩
  | append _ _ ih₀ ih₁ =>
    obtain ⟨hp₀, hm₀⟩ := ih₀
    obtain ⟨hp₁, hm₁⟩ := ih₁
    refine ⟨fun ℓ => ?_, fun ℓ v h => ?_⟩
    · obtain ⟨b1₀, b2₀, s1₀, s2₀, m1₀, m2₀, l1₀, l2₀, c1₀, c2₀, k₀⟩ := hp₀ ℓ
      obtain ⟨b1₁, b2₁, s1₁, s2₁, m1₁, m2₁, l1₁, l2₁, c1₁, c2₁, k₁⟩ := hp₁ ℓ
      simp only [List.any_append, List.countP_append, b1₀, b2₀, s1₀, s2₀, m1₀, m2₀, l1₀, l2₀, c1₀, c2₀,
        b1₁, b2₁, s1₁, s2₁, m1₁, m2₁, l1₁, l2₁, c1₁, c2₁, Bool.or_false]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, by grind, by grind, by omega⟩
    · exact (List.mem_append.mp h).elim
        (fun h₀ => let ⟨τ, hτ⟩ := hm₀ ℓ v h₀; ⟨τ, List.mem_append_left _ hτ⟩)
        (fun h₁ => let ⟨τ, hτ⟩ := hm₁ ℓ v h₁; ⟨τ, List.mem_append_right _ hτ⟩)

private theorem projInputBorrows_val_props {ρ : RegionVar} {v : Val} {τ : Ty} {w : Val}
    (hw : w ∈ projInputBorrows ρ v τ) :
    (∀ σ, w.countSym σ = 0) ∧
    (∀ ℓ, w.containsLoanMut ℓ = Bool.false ∧ w.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, w.containsBorrowMut ℓ = Bool.true → v.containsBorrowMut ℓ = Bool.true) ∧
    (∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true → v.containsBorrowShrRes ℓ = Bool.true) ∧
    (∀ ℓ, w.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.true) := by
  induction v generalizing τ with
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨hs, hnl, hbm, hbs, hl⟩ := ih₀ h
        exact ⟨hs, hnl, fun ℓ hc => by simp [Val.containsBorrowMut, hbm ℓ hc],
          fun ℓ hc => by simp [Val.containsBorrowShrRes, hbs ℓ hc],
          fun ℓ hc => by simp [Val.containsLoan, hl ℓ hc]⟩
      · obtain ⟨hs, hnl, hbm, hbs, hl⟩ := ih₁ h
        exact ⟨hs, hnl, fun ℓ hc => by simp [Val.containsBorrowMut, hbm ℓ hc],
          fun ℓ hc => by simp [Val.containsBorrowShrRes, hbs ℓ hc],
          fun ℓ hc => by simp [Val.containsLoan, hl ℓ hc]⟩
    | _ => nomatch hw
  | borrowShr ℓ₀ _ =>
    cases τ with
    | ref ρ' _ =>
      simp only [projInputBorrows] at hw; split at hw <;> simp at hw; subst hw
      exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ h => h, fun _ h => h, fun _ h => h⟩
    | _ => nomatch hw
  | borrowMut ℓ₀ v₀ =>
    cases τ with
    | refMut ρ' τ₀ =>
      simp only [projInputBorrows] at hw; split at hw <;> simp at hw; subst hw
      exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
        fun ℓ h => by simp [Val.containsBorrowMut] at h ⊢; exact Or.inl h,
        fun ℓ h => by simp [Val.containsBorrowShrRes] at h,
        fun ℓ h => by simp [Val.containsLoan] at h ⊢; exact Or.inl h⟩
    | _ => nomatch hw
  | _ => cases τ <;> nomatch hw

theorem projInputsBorrows_val_props {ρ : RegionVar} {vs : List Val} {τs : List Ty} {w : Val}
    (hw : w ∈ projInputsBorrows ρ vs τs) :
    (∀ σ, w.countSym σ = 0) ∧
    (∀ ℓ, w.containsLoanMut ℓ = Bool.false ∧ w.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, w.containsBorrowMut ℓ = Bool.true → ∃ v ∈ vs, v.containsBorrowMut ℓ = Bool.true) ∧
    (∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true → ∃ v ∈ vs, v.containsBorrowShrRes ℓ = Bool.true) ∧
    (∀ ℓ, w.containsLoan ℓ = Bool.true → ∃ v ∈ vs, v.containsLoan ℓ = Bool.true) := by
  induction vs generalizing τs with
  | nil => nomatch hw
  | cons v vs' ih =>
    cases τs with
    | nil => nomatch hw
    | cons τ τs' =>
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨hs, hnl, hbm, hbs, hl⟩ := projInputBorrows_val_props h
        exact ⟨hs, hnl, fun ℓ hc => ⟨v, List.mem_cons_self, hbm ℓ hc⟩,
          fun ℓ hc => ⟨v, List.mem_cons_self, hbs ℓ hc⟩,
          fun ℓ hc => ⟨v, List.mem_cons_self, hl ℓ hc⟩⟩
      · obtain ⟨hs, hnl, hbm, hbs, hl⟩ := ih h
        exact ⟨hs, hnl,
          fun ℓ hc => let ⟨u, hu, hcu⟩ := hbm ℓ hc; ⟨u, List.mem_cons_of_mem _ hu, hcu⟩,
          fun ℓ hc => let ⟨u, hu, hcu⟩ := hbs ℓ hc; ⟨u, List.mem_cons_of_mem _ hu, hcu⟩,
          fun ℓ hc => let ⟨u, hu, hcu⟩ := hl ℓ hc; ⟨u, List.mem_cons_of_mem _ hu, hcu⟩⟩

theorem eq_of_mem_of_countP_le_one {α : Type _} {p : α → Bool} {xs : List α}
    (hc : xs.countP p ≤ 1) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs)
    (px : p x = Bool.true) (py : p y = Bool.true) : x = y := by
  induction xs with
  | nil => nomatch hx
  | cons hd tl ih =>
    rcases List.mem_cons.mp hx with rfl | hx_tl
    · rcases List.mem_cons.mp hy with rfl | hy_tl
      · rfl
      · rw [List.countP_cons, px] at hc; simp only [↓reduceIte] at hc
        have hz : tl.countP p = 0 := by omega
        exact False.elim (List.countP_eq_zero.mp hz y hy_tl py)
    · rcases List.mem_cons.mp hy with rfl | hy_tl
      · rw [List.countP_cons, py] at hc; simp only [↓reduceIte] at hc
        have hz : tl.countP p = 0 := by omega
        exact False.elim (List.countP_eq_zero.mp hz x hx_tl px)
      · simp only [List.countP_cons] at hc
        exact ih (by split at hc <;> omega) hx_tl hy_tl

theorem ProjOutputList.closedUnder_props {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val} (h : ProjOutputList Ω τs vs A_out) :
    vs.length = τs.length ∧
    (∀ v ∈ vs, ∀ S : Loan → Prop, v.closedUnder S) ∧
    (∀ ρ w, w ∈ A_out ρ → ∀ S : Loan → Prop, w.closedUnder S) := by
  induction h with
  | nil => exact ⟨rfl, (fun _ hv => nomatch hv), (fun _ _ hw => nomatch hw)⟩
  | cons hhd _ _ ih =>
    obtain ⟨_, _, hvc, hac⟩ := hhd.ext_props
    refine ⟨by simp [ih.1], fun v hv S => ?_, fun ρ w hw S => ?_⟩
    · exact (List.mem_cons.mp hv).elim (fun hEq => hEq ▸ hvc S) (fun hm => ih.2.1 v hm S)
    · exact (List.mem_append.mp hw).elim (fun hm => hac ρ w hm S) (fun hm => ih.2.2 ρ w hm S)

private theorem State.bindVars_some_cases {Ω : State} {bs : List (Var × Val)} {id : Ident} {w : Val}
    (h : (Ω.bindVars bs) id = some w) :
    Ω id = some w ∨ ∃ x : Var, id = .var x ∧ x ∈ bs.map Prod.fst ∧ w ∈ bs.map Prod.snd := by
  induction bs generalizing Ω with
  | nil => exact Or.inl h
  | cons hd tl ih =>
    rcases hd with ⟨x, v⟩
    rcases ih h with hset | ⟨y, rfl, hy, hw⟩
    · by_cases hEq : id = .var x
      · subst hEq; rw [State.set_self] at hset; injection hset with hEqV
        exact Or.inr ⟨x, rfl, List.mem_cons_self, hEqV ▸ List.mem_cons_self⟩
      · rw [State.set_ne _ _ hEq] at hset; exact Or.inl hset
    · exact Or.inr ⟨y, rfl, List.mem_cons_of_mem _ hy, List.mem_cons_of_mem _ hw⟩

private theorem State.bindBotVars_some_cases {Ω : State} {vars : List (Var × Ty)} {id : Ident} {w : Val}
    (h : (Ω.bindBotVars vars) id = some w) :
    Ω id = some w ∨ ∃ (x : Var) (τ : Ty), id = .var x ∧ x ∈ vars.map Prod.fst ∧ w = .bot τ := by
  induction vars generalizing Ω with
  | nil => exact Or.inl h
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    rcases ih h with hset | ⟨y, τ', rfl, hy, hw⟩
    · by_cases hEq : id = .var x
      · subst hEq; rw [State.set_self] at hset; injection hset with hEqV
        exact Or.inr ⟨x, τ, rfl, List.mem_cons_self, hEqV.symm⟩
      · rw [State.set_ne _ _ hEq] at hset; exact Or.inl hset
    · exact Or.inr ⟨y, τ', rfl, List.mem_cons_of_mem _ hy, hw⟩

private theorem FunDecl.initSymState_some_cases {fd : FunDecl} {paramVals : List Val}
    {A_in : List RegionAbs} {id : Ident} {w : Val}
    (h : (fd.initSymState paramVals A_in) id = some w) :
    ∃ x ∈ fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst),
      id = .var x ∧ (w ∈ paramVals ∨ ∃ τ, w = .bot τ) := by
  have h' : (((State.empty.bindVars ((fd.params.map Prod.fst).zip paramVals)).bindBotVars fd.locals).set
      (.var fd.retVar) (.bot fd.retTy)) id = some w := h
  by_cases hret : id = .var fd.retVar
  · subst hret; rw [State.set_self] at h'; injection h' with hw
    exact ⟨fd.retVar, List.mem_cons_self, rfl, Or.inr ⟨fd.retTy, hw.symm⟩⟩
  · rw [State.set_ne _ _ hret] at h'
    rcases State.bindBotVars_some_cases h' with hb | ⟨x, τ, rfl, hx, rfl⟩
    · rcases State.bindVars_some_cases hb with hemp | ⟨x, rfl, hx, hw⟩
      · rw [State.empty_apply id] at hemp; cases hemp
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
        exact ⟨p.1, List.mem_cons_of_mem _ (List.mem_append_left _ (List.of_mem_zip hp).1), rfl,
          Or.inl (List.of_mem_zip hq).2⟩
    · exact ⟨x, List.mem_cons_of_mem _ (List.mem_append_right _ hx), rfl, Or.inr ⟨τ, rfl⟩⟩

theorem InitSym.extBorrow_props {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω_init Ω' : State} {vs_m : List Val}
    (hinit : InitSym fd absIds A_ext paramVals Ω_init)
    (hwt : List.Forall₂ (WellTypedArg Ω' fd.regions) vs_m (fd.params.map Prod.snd)) :
    (∀ x, Ω_init (.var x) ≠ none → x ∈ fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)) ∧
    (∀ ℓ, AbsMap.containsLoan A_ext ℓ →
      ExtBorrowInv ℓ Ω_init ∧
      (Ω_init.containsBorrowMut ℓ → ∀ ρ, (A_ext ρ).any (·.containsBorrowShrRes ℓ) = Bool.false) ∧
      (Ω_init.containsBorrowShrRes ℓ → ∀ ρ, (A_ext ρ).any (·.containsBorrowMut ℓ) = Bool.false)) := by
  cases hinit with
  | mk hlenAbs _hnodupAbs hext hparams hdisjExt hA_in _hnodupV _hnodupR =>
    rename_i A_out_params A_in
    obtain ⟨_, hvc, hac⟩ := hparams.closedUnder_props
    obtain ⟨hshape, hcnt, hdisjR⟩ := hext.loan_props
    have hmemR := hext.mem_regions_of_wellTypedArg hwt
    refine ⟨fun x hx => ?_, fun ℓ hℓ => ?_⟩
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hx
      obtain ⟨y, hy, hEq, _⟩ := FunDecl.initSymState_some_cases hw
      injection hEq with hxy; exact hxy ▸ hy
    · obtain ⟨hnoParam, hnoOut⟩ := hdisjExt ℓ hℓ
      have hnoEnv : ∀ id w, (fd.initSymState paramVals A_in) id = some w → w.containsLoan ℓ = Bool.false := by
        intro id w hid
        obtain ⟨_, _, _, hw | ⟨τ, rfl⟩⟩ := FunDecl.initSymState_some_cases hid
        · exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hnoParam w hw)
        · rfl
      have hnoOutW : ∀ ρ w, w ∈ A_out_params ρ → w.containsLoan ℓ = Bool.false := by
        intro ρ w hw; cases hc : w.containsLoan ℓ
        · rfl
        · exact False.elim (hnoOut ⟨ρ, w, hw, hc⟩)
      refine ⟨⟨?_, ?_, ?_, ⟨fun ℓ' => ¬ AbsMap.containsLoan A_ext ℓ', fun h => h hℓ, ?_, ?_, ?_⟩⟩, ?_, ?_⟩
      · obtain ⟨ρ, w, hw, hcon⟩ := hℓ
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmemR ρ w hw)
        let A : RegionAbs := { absId := absIds[i]'(by omega), regions := [fd.regions[i]], vals := A_ext fd.regions[i] ++ A_out_params fd.regions[i] }
        have hA_mem : A ∈ (fd.initSymState paramVals A_in).abs := by
          rw [FunDecl.initSymState_abs, hA_in, List.mem_map]
          exact ⟨(absIds[i]'(by omega), fd.regions[i]), List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩, rfl⟩
        have hw_A : w ∈ A.vals := List.mem_append_left _ hw
        rcases hshape _ w hw with ⟨ℓ₀, τ₀, rfl⟩ | ⟨ℓ₀, τ₀, rfl⟩
        · simp [Val.containsLoan] at hcon; subst hcon
          exact Or.inl (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨_, hw_A, by simp [Val.containsBorrowMut]⟩⟩)
        · simp [Val.containsLoan] at hcon; subst hcon
          exact Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨_, hw_A, by simp [Val.containsBorrowShrRes]⟩⟩)
      · rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
        · exact Bool.noConfusion ((hnoEnv id w hid).symm.trans (Val.containsLoan_of_containsLoanMut hc))
        · rw [FunDecl.initSymState_abs, hA_in, List.mem_map] at hA
          obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA; obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
          rcases List.mem_append.mp hw with hwe | hwo
          · rcases hshape ρ w hwe with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Val.containsLoanMut] at hcw
          · exact Bool.noConfusion ((hnoOutW ρ w hwo).symm.trans (Val.containsLoan_of_containsLoanMut hcw))
      · rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
        · exact Bool.noConfusion ((hnoEnv id w hid).symm.trans (Val.containsLoan_of_containsLoanShr hc))
        · rw [FunDecl.initSymState_abs, hA_in, List.mem_map] at hA
          obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA; obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
          rcases List.mem_append.mp hw with hwe | hwo
          · rcases hshape ρ w hwe with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Val.containsLoanShr] at hcw
          · exact Bool.noConfusion ((hnoOutW ρ w hwo).symm.trans (Val.containsLoan_of_containsLoanShr hcw))
      · intro x w ℓ' hx hc hℓ'
        obtain ⟨_, _, _, hw | ⟨τ, rfl⟩⟩ := FunDecl.initSymState_some_cases hx
        · exact List.any_eq_false.mp (hdisjExt ℓ' hℓ').1 w hw hc
        · simp [Val.containsLoan] at hc
      · intro id w hid
        obtain ⟨_, _, _, hw | ⟨τ, rfl⟩⟩ := FunDecl.initSymState_some_cases hid
        · exact hvc w hw _
        · trivial
      · intro A hA w hw
        rw [FunDecl.initSymState_abs, hA_in, List.mem_map] at hA; obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA
        rcases List.mem_append.mp hw with hwe | hwo
        · rcases hshape ρ w hwe with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · exact ⟨fun _ _ hc => by simp [Val.containsLoan] at hc, trivial⟩
          · trivial
        · exact hac ρ w hwo _
      · intro hbm ρ; apply List.any_eq_false.mpr; intro u hu hcu
        rcases hbm with ⟨id, w, hid, hcw⟩ | ⟨A, hA, hc⟩
        · exact Bool.noConfusion ((hnoEnv id w hid).symm.trans (Val.containsLoan_of_containsBorrowMut hcw))
        · rw [FunDecl.initSymState_abs, hA_in, List.mem_map] at hA
          obtain ⟨⟨_, ρ₁⟩, _, rfl⟩ := hA; obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
          rcases List.mem_append.mp hw with hwe | hwo
          · by_cases hEqR : ρ₁ = ρ
            · subst hEqR
              have hEqW := eq_of_mem_of_countP_le_one (hcnt ℓ ρ₁) hwe hu
                (Val.containsLoan_of_containsBorrowMut hcw) (containsLoan_of_containsBorrowShrRes_val hcu)
              subst hEqW; rcases hshape ρ₁ w hwe with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Val.containsBorrowShrRes, Val.containsBorrowMut] at hcu hcw
            · have ha₂ := hdisjR ℓ ρ₁ ρ hEqR (List.any_eq_true.mpr ⟨w, hwe, Val.containsLoan_of_containsBorrowMut hcw⟩)
              exact Bool.noConfusion (ha₂.symm.trans (List.any_eq_true.mpr ⟨u, hu, containsLoan_of_containsBorrowShrRes_val hcu⟩))
          · exact Bool.noConfusion ((hnoOutW ρ₁ w hwo).symm.trans (Val.containsLoan_of_containsBorrowMut hcw))
      · intro hbs ρ; apply List.any_eq_false.mpr; intro u hu hcu
        rcases hbs with ⟨id, w, hid, hcw⟩ | ⟨A, hA, hc⟩
        · exact Bool.noConfusion ((hnoEnv id w hid).symm.trans (containsLoan_of_containsBorrowShrRes_val hcw))
        · rw [FunDecl.initSymState_abs, hA_in, List.mem_map] at hA
          obtain ⟨⟨_, ρ₁⟩, _, rfl⟩ := hA; obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
          rcases List.mem_append.mp hw with hwe | hwo
          · by_cases hEqR : ρ₁ = ρ
            · subst hEqR
              have hEqW := eq_of_mem_of_countP_le_one (hcnt ℓ ρ₁) hwe hu
                (containsLoan_of_containsBorrowShrRes_val hcw) (Val.containsLoan_of_containsBorrowMut hcu)
              subst hEqW; rcases hshape ρ₁ w hwe with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Val.containsBorrowShrRes, Val.containsBorrowMut] at hcw hcu
            · have ha₂ := hdisjR ℓ ρ₁ ρ hEqR (List.any_eq_true.mpr ⟨w, hwe, containsLoan_of_containsBorrowShrRes_val hcw⟩)
              exact Bool.noConfusion (ha₂.symm.trans (List.any_eq_true.mpr ⟨u, hu, Val.containsLoan_of_containsBorrowMut hcu⟩))
          · exact Bool.noConfusion ((hnoOutW ρ₁ w hwo).symm.trans (containsLoan_of_containsBorrowShrRes_val hcw))

theorem callFrameSubst_of_reborrow
    {fd : FunDecl} {absIds : List AbsId} {A_ext A_reb A_in_mid : RegionVar → List Val}
    {paramVals vs_m : List Val} {Ω_init Ω_n_mid : State}
    {rebPs : List (AbsId × RegionVar)} {sub : IdSubst}
    (hinit : InitSym fd absIds A_ext paramVals Ω_init)
    (hwt : List.Forall₂ (WellTypedArg Ω_n_mid fd.regions) vs_m (fd.params.map Prod.snd))
    (hvars_mid : ∀ x ∈ fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst), Ω_n_mid (.var x) = none)
    (hinj : sub.Injective)
    (hvar : sub.var = id)
    (hsym : ∀ σ, Ω_n_mid.FreshSym (sub.sym σ) ∧ (sub.sym σ) % 2 = 0)
    (habs : ∀ a, Ω_n_mid.FreshAbsId (sub.absId a) ∧ ∀ p ∈ rebPs, p.1 ≠ sub.absId a)
    (hunn : ∀ u, Ω_n_mid (.unnamed (sub.unnamed u)) = none)
    (hreb_sym : ∀ ρ w σ, w ∈ A_reb ρ → w.containsSym σ = Bool.true → σ % 2 = 1)
    (hspec : ∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext ρ).map (Val.applySubst sub))
      (A_in_mid ρ) (projInputsBorrows ρ vs_m (fd.params.map Prod.snd)))
    (hloan : ∀ ℓ, Ω_n_mid.FreshLoan (sub.loan ℓ) ∧ ∀ v ∈ vs_m, v.containsLoan (sub.loan ℓ) = Bool.false) :
    CallFrameSubst sub Ω_init (Ω_n_mid.pushAbsList (mkRegionAbsList rebPs (fun _ => []) A_reb)) := by
  obtain ⟨hdom, hextP⟩ := hinit.extBorrow_props hwt
  let Ω_f := Ω_n_mid.pushAbsList (mkRegionAbsList rebPs (fun _ => []) A_reb)
  have hnoIn : ∀ ρ ℓ, (projInputsBorrows ρ vs_m (fd.params.map Prod.snd)).any (·.containsLoan (sub.loan ℓ)) = Bool.false := by
    intro ρ ℓ; apply List.any_eq_false.mpr; intro w hw hc
    obtain ⟨v, hv, hcv⟩ := (projInputsBorrows_val_props hw).2.2.2.2 _ hc
    exact Bool.noConfusion (((hloan ℓ).2 v hv).symm.trans hcv)
  have hmemExt : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → AbsMap.containsLoan A_ext ℓ := by
    intro ℓ hnf; apply Classical.byContradiction; intro hne
    apply hnf; rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
    · exact (hloan ℓ).1 (Or.inl ⟨id, w, hid, hc⟩)
    · rcases List.mem_append.mp hA with hA₀ | hA₁
      · exact (hloan ℓ).1 (Or.inr ⟨A, hA₀, hc⟩)
      · simp only [mkRegionAbsList, List.mem_map] at hA₁
        obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA₁
        have hEq := ((hspec ρ).loan_bor_props.1 (sub.loan ℓ)).2.2.2.2.2.2.2.2.1
        simp only [RegionAbs.containsLoan] at hc
        rw [hEq, hnoIn ρ ℓ, Bool.false_or, List.any_eq_true] at hc
        obtain ⟨_, hw, hcw⟩ := hc; simp only [List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
        rw [Val.containsLoan_applySubst hinj.1] at hcw
        exact hne ⟨ρ, u, hu, hcw⟩
  refine {
    inj := hinj, var_eq := hvar
    freshSym := fun σ => ?_, freshAbsId := fun a => ?_, freshUnnamed := fun u => hunn u
    disj_var := fun x => ?_, extBorrow := fun ℓ hnf => (hextP ℓ (hmemExt ℓ hnf)).1
    noLoanShr_f_of_borrowMut := fun ℓ hbm => ?_, noLoanMut_f_of_borrowShrRes := fun ℓ hbs => ?_
    noBorrowMut_f := fun ℓ _ => ?_, noBorrowShrRes_f_of_borrowMut := fun ℓ _ => ?_ }
  · rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
    · exact (hsym σ).1 (Or.inl ⟨id, w, hid, hc⟩)
    · rcases List.mem_append.mp hA with hA₀ | hA₁
      · exact (hsym σ).1 (Or.inr ⟨A, hA₀, hc⟩)
      · simp only [mkRegionAbsList, List.mem_map] at hA₁; obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA₁
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        exact absurd (((hsym σ).2).symm.trans (hreb_sym ρ w (sub.sym σ) hw hcw)) (by decide)
  · rintro ⟨A, hA, hEq⟩
    rcases List.mem_append.mp hA with hA₀ | hA₁
    · exact (habs a).1 ⟨A, hA₀, hEq⟩
    · simp only [mkRegionAbsList, List.mem_map] at hA₁; obtain ⟨p, hp, rfl⟩ := hA₁
      exact (habs a).2 p hp hEq
  · by_cases hx : Ω_init (.var x) = none
    · exact Or.inr hx
    · exact Or.inl (hvars_mid x (hdom x hx))
  · by_cases hf : Ω_f.FreshLoan (sub.loan ℓ)
    · exact State.not_containsLoanShr_of_freshLoan hf
    · have hbm' : Ω_init.containsBorrowMut ℓ := hbm ▸ rfl
      have hnoShr := (hextP ℓ (hmemExt ℓ hf)).2.1 hbm'
      rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
      · exact (hloan ℓ).1 (Or.inl ⟨id, w, hid, Val.containsLoan_of_containsLoanShr hc⟩)
      · rcases List.mem_append.mp hA with hA₀ | hA₁
        · exact (hloan ℓ).1 (Or.inr ⟨A, hA₀, RegionAbs.containsLoan_of_containsLoanShr hc⟩)
        · simp only [mkRegionAbsList, List.mem_map] at hA₁; obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA₁
          simp only [RegionAbs.containsLoanShr] at hc
          rw [((hspec ρ).loan_bor_props.1 (sub.loan ℓ)).2.2.2.2.2.2.1, List.any_eq_true] at hc
          obtain ⟨_, hw, hcw⟩ := hc; simp only [List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
          rw [Val.containsBorrowShrRes_applySubst hinj.1] at hcw
          exact List.any_eq_false.mp (hnoShr ρ) u hu hcw
  · by_cases hf : Ω_f.FreshLoan (sub.loan ℓ)
    · exact State.not_containsLoanMut_of_freshLoan hf
    · have hbs' : Ω_init.containsBorrowShrRes ℓ := hbs ▸ rfl
      have hnoMut := (hextP ℓ (hmemExt ℓ hf)).2.2 hbs'
      rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
      · exact (hloan ℓ).1 (Or.inl ⟨id, w, hid, Val.containsLoan_of_containsLoanMut hc⟩)
      · rcases List.mem_append.mp hA with hA₀ | hA₁
        · exact (hloan ℓ).1 (Or.inr ⟨A, hA₀, RegionAbs.containsLoan_of_containsLoanMut hc⟩)
        · simp only [mkRegionAbsList, List.mem_map] at hA₁; obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA₁
          simp only [RegionAbs.containsLoanMut] at hc
          rw [((hspec ρ).loan_bor_props.1 (sub.loan ℓ)).2.2.2.2.1, List.any_eq_true] at hc
          obtain ⟨_, hw, hcw⟩ := hc; simp only [List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
          rw [Val.containsBorrowMut_applySubst hinj.1] at hcw
          exact List.any_eq_false.mp (hnoMut ρ) u hu hcw
  · rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
    · exact (hloan ℓ).1 (Or.inl ⟨id, w, hid, Val.containsLoan_of_containsBorrowMut hc⟩)
    · rcases List.mem_append.mp hA with hA₀ | hA₁
      · exact (hloan ℓ).1 (Or.inr ⟨A, hA₀, RegionAbs.containsLoan_of_containsBorrowMut hc⟩)
      · simp only [mkRegionAbsList, List.mem_map] at hA₁; obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA₁
        simp only [RegionAbs.containsBorrowMut] at hc
        rw [((hspec ρ).loan_bor_props.1 (sub.loan ℓ)).1, List.any_eq_true] at hc
        obtain ⟨u, hu, hcu⟩ := hc
        exact List.any_eq_false.mp (hnoIn ρ ℓ) u hu (Val.containsLoan_of_containsBorrowMut hcu)
  · rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
    · exact (hloan ℓ).1 (Or.inl ⟨id, w, hid, containsLoan_of_containsBorrowShrRes_val hc⟩)
    · rcases List.mem_append.mp hA with hA₀ | hA₁
      · exact (hloan ℓ).1 (Or.inr ⟨A, hA₀, RegionAbs.containsLoan_of_containsBorrowShrRes hc⟩)
      · simp only [mkRegionAbsList, List.mem_map] at hA₁; obtain ⟨⟨_, ρ⟩, _, rfl⟩ := hA₁
        simp only [RegionAbs.containsBorrowShrRes] at hc
        rw [((hspec ρ).loan_bor_props.1 (sub.loan ℓ)).2.2.1, List.any_eq_true] at hc
        obtain ⟨u, hu, hcu⟩ := hc
        exact List.any_eq_false.mp (hnoIn ρ ℓ) u hu (containsLoan_of_containsBorrowShrRes_val hcu)

theorem Val.applySubst_congr_loan_sym {s₁ s₂ : IdSubst}
    (hl : s₁.loan = s₂.loan) (hs : s₁.sym = s₂.sym) (v : Val) :
    v.applySubst s₁ = v.applySubst s₂ := by
  induction v with
  | lit _ | bot _ | ignored _ => rfl
  | sym σ τ => simp [Val.applySubst, hs]
  | borrowShr ℓ _ | borrowRes ℓ _ | loanMut ℓ _ => simp [Val.applySubst, hl]
  | left v _ ih | right v _ ih => simp [Val.applySubst, ih]
  | borrowMut ℓ v ih | loanShr ℓ v ih => simp [Val.applySubst, hl, ih]
  | pair v₀ v₁ ih₀ ih₁ => simp [Val.applySubst, ih₀, ih₁]

private theorem State.bindVars_set_var_comm {Ω : State} {bs : List (Var × Val)} {x : Var}
    (hx : x ∉ bs.map Prod.fst) (w : Val) :
    (Ω.set (.var x) w).bindVars bs = (Ω.bindVars bs).set (.var x) w := by
  induction bs generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have hne : Ident.var x ≠ .var y := fun h => hx.1 (Ident.var.inj h)
    simp only [State.bindVars, State.set_comm_ne Ω hne w v]
    exact ih hx.2

private theorem State.bindVars_bindBotVars_comm {Ω : State} {bs : List (Var × Val)} {vars : List (Var × Ty)}
    (hdisj : ∀ y ∈ vars.map Prod.fst, y ∉ bs.map Prod.fst) :
    (Ω.bindBotVars vars).bindVars bs = (Ω.bindVars bs).bindBotVars vars := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, τ⟩
    simp only [State.bindBotVars, List.map_cons, List.mem_cons] at hdisj ⊢
    rw [ih (fun z hz => hdisj z (Or.inr hz)), State.bindVars_set_var_comm (hdisj y (Or.inl rfl))]

private theorem State.bindVars_zip_overwrite {Ω : State} {xs : List Var} {vs₁ vs₂ : List Val}
    (hnodup : xs.Nodup) (h₁ : xs.length = vs₁.length) (h₂ : xs.length = vs₂.length) :
    (Ω.bindVars (xs.zip vs₁)).bindVars (xs.zip vs₂) = Ω.bindVars (xs.zip vs₂) := by
  induction xs generalizing Ω vs₁ vs₂ with
  | nil => rfl
  | cons x xs' ih =>
    cases vs₁ with
    | nil => simp at h₁
    | cons v₁ vs₁' =>
      cases vs₂ with
      | nil => simp at h₂
      | cons v₂ vs₂' =>
        simp only [List.nodup_cons, List.length_cons, Nat.add_right_cancel_iff] at hnodup h₁ h₂
        have hx₁ : x ∉ (xs'.zip vs₁').map Prod.fst := fun hm =>
          let ⟨_, hp, hEq⟩ := List.mem_map.mp hm; hnodup.1 (hEq ▸ (List.of_mem_zip hp).1)
        simp only [List.zip_cons_cons, State.bindVars]
        rw [← State.bindVars_set_var_comm hx₁ v₂, State.set_set_self, ih hnodup.2 h₁ h₂]

private theorem State.bindVars_lookup_of_nodup {Ω : State} {xs : List Var} {vs : List Val}
    (hnodup : xs.Nodup) :
    ∀ p ∈ xs.zip vs, (Ω.bindVars (xs.zip vs)) (.var p.1) = some p.2 := by
  induction xs generalizing Ω vs with
  | nil => intro _ hp; nomatch hp
  | cons x xs' ih =>
    cases vs with
    | nil => intro _ hp; nomatch hp
    | cons v vs' =>
      simp only [List.nodup_cons, List.zip_cons_cons, State.bindVars] at hnodup ⊢
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp_tl
      · have hx : x ∉ (xs'.zip vs').map Prod.fst := fun hm =>
          let ⟨_, hq, hEq⟩ := List.mem_map.mp hm; hnodup.1 (hEq ▸ (List.of_mem_zip hq).1)
        rw [State.bindVars_set_var_comm hx v, State.set_self]
      · exact ih hnodup.2 p hp_tl

private theorem State.lookup_of_ext_some {Ω₁ Ω₂ : State}
    (habs : Ω₂.abs = Ω₁.abs) (henv : ∀ id w, Ω₁ id = some w → Ω₂ id = some w)
    {h : Hole} {w : Val} (hlook : Ω₁.lookup h = some w) :
    Ω₂.lookup h = some w := by
  induction h generalizing w with
  | id i => exact henv i w hlook
  | abs a idx => simp only [State.lookup, State.findAbs?, habs] at hlook ⊢; exact hlook
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢ <;>
      (split at hlook <;> try contradiction) <;>
      (rename_i hp; rw [ih hp]; exact hlook)

private theorem State.bindVars_apply_of_ne_var {Ω : State} {bs : List (Var × Val)} {id : Ident}
    (hne : ∀ x ∈ bs.map Prod.fst, id ≠ .var x) :
    (Ω.bindVars bs) id = Ω id := by
  induction bs generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, v⟩
    rw [State.bindVars, ih (fun y hy => hne y (List.mem_cons_of_mem _ hy)),
      State.set_ne _ _ (hne x List.mem_cons_self)]

private theorem State.bindBotVars_apply_of_ne_var {Ω : State} {vars : List (Var × Ty)} {id : Ident}
    (hne : ∀ x ∈ vars.map Prod.fst, id ≠ .var x) :
    (Ω.bindBotVars vars) id = Ω id := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    rw [State.bindBotVars, ih (fun y hy => hne y (List.mem_cons_of_mem _ hy)),
      State.set_ne _ _ (hne x List.mem_cons_self)]

theorem foldr_nat_max_le {ns : List Nat} {n : Nat} (hn : n ∈ ns) :
    n ≤ ns.foldr max 0 := by
  induction ns with
  | nil => nomatch hn
  | cons hd tl ih =>
    exact (List.mem_cons.mp hn).elim (fun hEq => hEq ▸ Nat.le_max_left _ _)
      (fun hm => Nat.le_trans (ih hm) (Nat.le_max_right _ _))

theorem State.maxAbsId_le_of_subset_abs {Ω₁ Ω₂ : State}
    (hsub : ∀ A ∈ Ω₁.abs, A ∈ Ω₂.abs) :
    Ω₁.maxAbsId ≤ Ω₂.maxAbsId := by
  simp only [State.maxAbsId]
  have hle : ∀ as₀ : List RegionAbs, (∀ A ∈ as₀, A ∈ Ω₂.abs) →
      as₀.foldr (fun A acc => max A.absId acc) 0 ≤ Ω₂.maxAbsId := by
    intro as₀ has₀; induction as₀ with
    | nil => exact Nat.zero_le _
    | cons hd tl ih =>
      exact Nat.max_le.mpr ⟨foldr_abs_maxAbsId_le (has₀ hd List.mem_cons_self),
        ih (fun B hB => has₀ B (List.mem_cons_of_mem _ hB))⟩
  exact hle Ω₁.abs hsub

theorem map_applySubst_zip_regions (sub : IdSubst) (ids : List AbsId) (regions : List RegionVar)
    (f g : RegionVar → List Val) :
    ((ids.zip regions).map (fun (id, ρ) => ({ absId := id, regions := [ρ], vals := f ρ ++ g ρ } : RegionAbs))).map
      (RegionAbs.applySubst sub) =
    mkRegionAbsList ((ids.map sub.absId).zip regions) (fun ρ => [ρ])
      (fun ρ => (f ρ).map (Val.applySubst sub) ++ (g ρ).map (Val.applySubst sub)) := by
  induction ids generalizing regions with
  | nil => simp [mkRegionAbsList]
  | cons a rest ih =>
    cases regions with
    | nil => simp [mkRegionAbsList]
    | cons ρ ρs =>
      simp only [mkRegionAbsList, List.map_cons, List.zip_cons_cons, RegionAbs.applySubst, List.map_append]
      exact congrArg _ (ih ρs)

private theorem State.freshLoan_of_pre_bind {Ω : State} {bs : List (Var × Val)}
    {vars : List (Var × Ty)} {x_ret : Var} {τ_ret : Ty} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) (hbs : ∀ v ∈ bs.map Prod.snd, v.containsLoan ℓ = Bool.false) :
    (((Ω.bindVars bs).bindBotVars vars).set (.var x_ret) (.bot τ_ret)).FreshLoan ℓ := by
  rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
  · by_cases hret : id = .var x_ret
    · subst hret; rw [State.set_self] at hid; injection hid with hw; subst hw; simp [Val.containsLoan] at hc
    · rw [State.set_ne _ _ hret] at hid
      rcases State.bindBotVars_some_cases hid with hb | ⟨_, _, _, _, rfl⟩
      · rcases State.bindVars_some_cases hb with hΩ | ⟨_, _, _, hw⟩
        · exact hf (Or.inl ⟨id, w, hΩ, hc⟩)
        · exact Bool.noConfusion ((hbs w hw).symm.trans hc)
      · simp [Val.containsLoan] at hc
  · simp only [State.set, State.abs_bindBotVars, State.abs_bindVars] at hA
    exact hf (Or.inr ⟨A, hA, hc⟩)

private theorem State.freshSym_of_pre_bind {Ω : State} {bs : List (Var × Val)}
    {vars : List (Var × Ty)} {x_ret : Var} {τ_ret : Ty} {σ : SymId}
    (hf : Ω.FreshSym σ) (hbs : ∀ v ∈ bs.map Prod.snd, v.isSymFree = Bool.true) :
    (((Ω.bindVars bs).bindBotVars vars).set (.var x_ret) (.bot τ_ret)).FreshSym σ := by
  rintro (⟨id, w, hid, hc⟩ | ⟨A, hA, hc⟩)
  · by_cases hret : id = .var x_ret
    · subst hret; rw [State.set_self] at hid; injection hid with hw; subst hw; simp [Val.containsSym] at hc
    · rw [State.set_ne _ _ hret] at hid
      rcases State.bindBotVars_some_cases hid with hb | ⟨_, _, _, _, rfl⟩
      · rcases State.bindVars_some_cases hb with hΩ | ⟨_, _, _, hw⟩
        · exact hf (Or.inl ⟨id, w, hΩ, hc⟩)
        · exact Bool.noConfusion ((Val.containsSym_eq_false_of_isSymFree (hbs w hw) σ).symm.trans hc)
      · simp [Val.containsSym] at hc
  · simp only [State.set, State.abs_bindBotVars, State.abs_bindVars] at hA
    exact hf (Or.inr ⟨A, hA, hc⟩)

theorem nat_mul_two_add_even_mod (n k : Nat) : (2 * n + (2 * k + 2)) % 2 = 0 := by omega
theorem nat_mul_two_add_odd_mod (n k : Nat) : (2 * n + 1 + (2 * k + 2)) % 2 = 1 := by omega

theorem callSymbolic_phase2_params
    {fd' : FunDecl} {A_ext₀ A_out_params₀ : RegionVar → List Val}
    {paramVals₀ vs_m : List Val} {Ω₂_l Ω_n_mid : State}
    (v_out : Val)
    (hext₀ : InitExternList State.empty (fd'.params.map Prod.snd) A_ext₀)
    (hparams₀ : ProjOutputList State.empty (fd'.params.map Prod.snd) paramVals₀ A_out_params₀)
    (hdisjExt₀ : ∀ ℓ, AbsMap.containsLoan A_ext₀ ℓ →
      (paramVals₀.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A_out_params₀ ℓ)
    (hnodupV : (fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst)).Nodup)
    (hΩ₂_l : Ω₂_l.isConcrete)
    (hrel₂ : StateRel Ω₂_l (((Ω_n_mid.bindVars ((fd'.params.map Prod.fst).zip vs_m)).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy)))
    (hwt : List.Forall₂ (WellTypedArg Ω_n_mid fd'.regions) vs_m (fd'.params.map Prod.snd))
    (hsf_m : ∀ w ∈ vs_m, w.isSymFree = Bool.true)
    (hvars_mid : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst), Ω_n_mid (.var x) = none) :
    ∃ (M₀ : Nat) (A_reb A_in_mid : RegionVar → List Val) (As_all : List RegionAbs),
      let B₀ := 2 * M₀ + 2
      let sub₀ := IdSubst.callFrame B₀
      let Ω_pre := ((Ω_n_mid.bindVars ((fd'.params.map Prod.fst).zip vs_m)).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy)
      let Ω_base₀ := ((Ω_n_mid.bindVars ((fd'.params.map Prod.fst).zip (paramVals₀.map (Val.applySubst sub₀)))).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy)
      StateRel Ω₂_l (Ω_base₀.pushAbsList As_all) ∧
      FrameParamRel Ω_pre (Ω_base₀.pushAbsList As_all) ∧
      (Ω_base₀.pushAbsList As_all).AllUniqueAbs ∧
      (∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext₀ ρ).map (Val.applySubst sub₀)) (A_in_mid ρ) (projInputsBorrows ρ vs_m (fd'.params.map Prod.snd))) ∧
      AbsDelta fd'.regions A_reb (fun ρ => (A_ext₀ ρ).map (Val.applySubst sub₀)) (fun ρ => (A_out_params₀ ρ).map (Val.applySubst sub₀)) As_all ∧
      (∀ ρ w σ, w ∈ A_reb ρ → w.containsSym σ = Bool.true → σ % 2 = 1) ∧
      v_out.maxLoan ≤ M₀ ∧ Ω_n_mid.maxSym ≤ M₀ ∧ Ω_n_mid.maxUnnamed ≤ M₀ ∧
      (∀ ℓ ≥ B₀, Ω_n_mid.FreshLoan ℓ ∧ ∀ v ∈ vs_m, v.containsLoan ℓ = Bool.false) := by
  let xs := fd'.params.map Prod.fst
  let τs := fd'.params.map Prod.snd
  let Ω_pre := ((Ω_n_mid.bindVars (xs.zip vs_m)).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy)
  have hnodup_rest := (List.nodup_cons.mp hnodupV).2
  have hnodup_x : xs.Nodup := (List.nodup_append.mp hnodup_rest).1
  have hnot_ret_x : fd'.retVar ∉ xs := fun hm => (List.nodup_cons.mp hnodupV).1 (List.mem_append_left _ hm)
  have hdisj_lx : ∀ y ∈ fd'.locals.map Prod.fst, y ∉ xs :=
    fun y hy hm => (List.nodup_append.mp hnodup_rest).2.2 y hm y hy rfl
  have hlen_x : xs.length = vs_m.length := by have := hwt.length_eq; simp [xs] at this ⊢; omega
  have hlen_p : xs.length = paramVals₀.length := by have := hparams₀.closedUnder_props.1; simp [xs] at this ⊢; omega
  have huniq_pre : Ω_pre.AllUniqueAbs :=
    hrel₂.preserves_allUniqueAbs (State.AllUniqueAbs.of_isConcrete hΩ₂_l)
  have hwt_pre : List.Forall₂ (WellTypedArg Ω_pre fd'.regions) vs_m τs := by
    refine hwt.imp (fun {v τ} h => h.mono_lookup (fun _ _ h_loan _ _ hlook => ?_))
    refine State.lookup_of_ext_some (by simp [Ω_pre, State.set]) (fun id w hid => ?_) hlook
    have hne_all : ∀ z ∈ fd'.retVar :: (xs ++ fd'.locals.map Prod.fst), id ≠ .var z := by
      intro z hz hEq; subst hEq; rw [hvars_mid z hz] at hid; cases hid
    rw [State.set_ne _ _ (hne_all _ List.mem_cons_self),
      State.bindBotVars_apply_of_ne_var (fun z hz => hne_all z (List.mem_cons_of_mem _ (List.mem_append_right _ hz))),
      State.bindVars_apply_of_ne_var (fun z hz => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
        exact hne_all p.1 (List.mem_cons_of_mem _ (List.mem_append_left _ (List.of_mem_zip hp).1)))]
    exact hid
  have hlook_pre : ∀ p ∈ xs.zip vs_m, Ω_pre (.var p.1) = some p.2 := by
    intro p hp; have hp_x : p.1 ∈ xs := (List.of_mem_zip hp).1
    rw [State.set_ne _ _ (fun h => by injection h with h'; exact hnot_ret_x (h' ▸ hp_x)),
      State.bindBotVars_apply_of_ne_var (fun z hz h => by injection h with h'; exact hdisj_lx z hz (h' ▸ hp_x))]
    exact State.bindVars_lookup_of_nodup hnodup_x p hp
  let M₀ := max (max Ω_n_mid.maxLoan Ω_n_mid.maxSym)
    (max Ω_n_mid.maxUnnamed (max v_out.maxLoan (vs_m.foldr (fun v m => max v.maxLoan m) 0)))
  let B₀ := 2 * M₀ + 2
  let sub₀ := IdSubst.callFrame B₀
  have hloan_ge : ∀ ℓ ≥ B₀, Ω_n_mid.FreshLoan ℓ ∧ ∀ v ∈ vs_m, v.containsLoan ℓ = Bool.false := by
    intro ℓ hℓ; have hM : M₀ < ℓ := by omega
    have h1 : Ω_n_mid.maxLoan < ℓ := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hM
    refine ⟨State.freshLoan_of_maxLoan_lt h1, fun v hv => Val.containsLoan_false_of_maxLoan_lt ?_⟩
    have hv_le : v.maxLoan ≤ M₀ := Nat.le_trans (foldr_val_maxLoan_le hv)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    omega
  have hfl_pre : ∀ ℓ, Ω_pre.FreshLoan (sub₀.loan ℓ) := fun ℓ =>
    let ⟨hf, hvs⟩ := hloan_ge (sub₀.loan ℓ) (by dsimp [sub₀, IdSubst.callFrame]; omega)
    State.freshLoan_of_pre_bind hf (fun v hv => let ⟨p, hp, hEq⟩ := List.mem_map.mp hv; hEq ▸ hvs p.2 (List.of_mem_zip hp).2)
  have hfs_pre : ∀ σ, Ω_pre.FreshSym (sub₀.sym σ) := by
    intro σ
    have h1 : Ω_n_mid.maxSym < sub₀.sym σ := by
      have : Ω_n_mid.maxSym ≤ M₀ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      dsimp [sub₀, IdSubst.callFrame]; omega
    exact State.freshSym_of_pre_bind (State.freshSym_of_maxSym_lt h1)
      (fun v hv => let ⟨p, hp, hEq⟩ := List.mem_map.mp hv; hEq ▸ hsf_m p.2 (List.of_mem_zip hp).2)
  obtain ⟨A_reb, A_in_mid, As_all, hrel_fp, hspec₀, hdelta₀, hodd⟩ :=
    StateRel.frame_params_list hlen_x hnodup_x hwt_pre hsf_m hext₀ hparams₀ hlook_pre huniq_pre hdisjExt₀
      (fun ℓ _ => hfl_pre ℓ) (fun ℓ _ => hfl_pre ℓ) (fun σ _ => hfs_pre σ)
      (IdSubst.callFrame_inj B₀) (fun σ => nat_mul_two_add_even_mod σ M₀)
  have hpre_eq : Ω_pre.bindVars (xs.zip (paramVals₀.map (Val.applySubst sub₀))) =
      ((Ω_n_mid.bindVars (xs.zip (paramVals₀.map (Val.applySubst sub₀)))).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy) := by
    have hnot_ret_bs : fd'.retVar ∉ (xs.zip (paramVals₀.map (Val.applySubst sub₀))).map Prod.fst :=
      fun hm => let ⟨_, hp, hEq⟩ := List.mem_map.mp hm; hnot_ret_x (hEq ▸ (List.of_mem_zip hp).1)
    have hdisj_lbs : ∀ y ∈ fd'.locals.map Prod.fst, y ∉ (xs.zip (paramVals₀.map (Val.applySubst sub₀))).map Prod.fst :=
      fun y hy hm => let ⟨_, hp, hEq⟩ := List.mem_map.mp hm; hdisj_lx y hy (hEq ▸ (List.of_mem_zip hp).1)
    dsimp only [Ω_pre]
    rw [State.bindVars_set_var_comm hnot_ret_bs, State.bindVars_bindBotVars_comm hdisj_lbs,
      State.bindVars_zip_overwrite hnodup_x hlen_x (by simp [hlen_p])]
  rw [hpre_eq] at hrel_fp
  exact ⟨M₀, A_reb, A_in_mid, As_all, StateRel.trans hrel₂ hrel_fp.toStateRel, hrel_fp,
    hrel_fp.preserves_allUniqueAbs huniq_pre, hspec₀, hdelta₀, hodd,
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _),
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _), hloan_ge⟩

private def Val.projOutLoans : Val → List Loan
  | .pair v₀ v₁ => v₀.projOutLoans ++ v₁.projOutLoans
  | .borrowShr ℓ _ | .borrowMut ℓ _ => [ℓ]
  | _ => []

private theorem ProjOutput.projOutLoans_props {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (h : ProjOutput Ω τ v A) :
    (∀ ℓ, ℓ ∈ v.projOutLoans ↔ v.containsLoan ℓ = Bool.true) ∧
    v.projOutLoans.Nodup ∧
    (τ.hasBorrows = Bool.false → v.projOutLoans = [] ∧ v.isPlainVal = Bool.true ∧ v.ty = τ ∧ ∀ ρ, A ρ = []) := by
  induction h with
  | symbolic _ _ =>
    exact ⟨fun ℓ => by simp [Val.projOutLoans, Val.containsLoan], List.nodup_nil,
      fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩
  | pair h₀ h₁ hdisj ih₀ ih₁ =>
    refine ⟨fun ℓ => by simp [Val.projOutLoans, Val.containsLoan, ih₀.1, ih₁.1],
      List.nodup_append.mpr ⟨ih₀.2.1, ih₁.2.1, fun x hx y hy hxy => ?_⟩, fun hnb => ?_⟩
    · subst hxy; exact Bool.noConfusion (((hdisj.2 x (Or.inl ((ih₀.1 x).mp hx))).1).symm.trans ((ih₁.1 x).mp hy))
    · simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      obtain ⟨hl₀, hp₀, ht₀, hA₀⟩ := ih₀.2.2 hnb.1; obtain ⟨hl₁, hp₁, ht₁, hA₁⟩ := ih₁.2.2 hnb.2
      exact ⟨by simp [Val.projOutLoans, hl₀, hl₁], by simp [Val.isPlainVal, hp₀, hp₁],
        by simp [Val.ty, ht₀, ht₁], fun ρ => by simp [hA₀ ρ, hA₁ ρ]⟩
  | shared _ _ _ =>
    refine ⟨fun ℓ => ?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun hnb => by simp [Ty.hasBorrows] at hnb⟩
    simp only [Val.projOutLoans, List.mem_singleton, Val.containsLoan]
    exact ⟨fun h => h ▸ beq_self_eq_true _, eq_of_beq⟩
  | «mut» _ _ _ =>
    refine ⟨fun ℓ => ?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun hnb => by simp [Ty.hasBorrows] at hnb⟩
    simp only [Val.projOutLoans, List.mem_singleton, Val.containsLoan, Bool.or_false]
    exact ⟨fun h => h ▸ beq_self_eq_true _, eq_of_beq⟩

private theorem ProjOutput.projOutLoans_length_eq {Ω₀ Ω₁ : State} {τ : Ty} {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val}
    (h₀ : ProjOutput Ω₀ τ v₀ A₀) (h₁ : ProjOutput Ω₁ τ v₁ A₁) :
    v₀.projOutLoans.length = v₁.projOutLoans.length := by
  induction h₀ generalizing v₁ A₁ with
  | symbolic hnoBor _ => rw [(h₁.projOutLoans_props.2.2 hnoBor).1]; rfl
  | pair h₀a h₀b _ iha ihb =>
    cases h₁ with
    | symbolic hnoBor _ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
      simp [Val.projOutLoans, (h₀a.projOutLoans_props.2.2 hnoBor.1).1, (h₀b.projOutLoans_props.2.2 hnoBor.2).1]
    | pair h₁a h₁b _ => simp [Val.projOutLoans, iha h₁a, ihb h₁b]
  | shared _ _ _ => cases h₁ with | symbolic hnoBor _ => simp [Ty.hasBorrows] at hnoBor | shared _ _ _ => rfl
  | «mut» _ _ _ => cases h₁ with | symbolic hnoBor _ => simp [Ty.hasBorrows] at hnoBor | «mut» _ _ _ => rfl

private def overrideLoans (base : Loan → Loan) : List (Loan × Loan) → Loan → Loan
  | [], ℓ => base ℓ
  | (x, y) :: rest, ℓ => if ℓ == x then y else overrideLoans base rest ℓ

private theorem overrideLoans_props (base : Loan → Loan) {xs ys : List Loan}
    (hlen : xs.length = ys.length) (hnodupX : xs.Nodup) (hnodupY : ys.Nodup)
    (hbase : Function.Injective base) (hfresh : ∀ y ∈ ys, ∀ x, base x ≠ y) :
    (∀ p ∈ xs.zip ys, overrideLoans base (xs.zip ys) p.1 = p.2) ∧
    (∀ ℓ, ℓ ∉ xs → overrideLoans base (xs.zip ys) ℓ = base ℓ) ∧
    (∀ ℓ, (∃ y ∈ ys, overrideLoans base (xs.zip ys) ℓ = y) ∨ overrideLoans base (xs.zip ys) ℓ = base ℓ) ∧
    Function.Injective (overrideLoans base (xs.zip ys)) := by
  induction xs generalizing ys with
  | nil => exact ⟨(fun _ h => nomatch h), fun _ _ => rfl, fun _ => Or.inr rfl, hbase⟩
  | cons x xs' ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      obtain ⟨hx_not, hnodX'⟩ := List.nodup_cons.mp hnodupX; obtain ⟨hy_not, hnodY'⟩ := List.nodup_cons.mp hnodupY
      obtain ⟨ih1, ih2, ih3, ih_inj⟩ := ih (Nat.succ.inj hlen) hnodX' hnodY'
        (fun y' hy' => hfresh y' (List.mem_cons_of_mem _ hy'))
      refine ⟨fun p hp => ?_, fun ℓ hℓ => ?_, fun ℓ => ?_, fun a b hab => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | htl
        · simp [overrideLoans]
        · have hp1 : p.1 ≠ x := fun hEq => hx_not (hEq ▸ (List.of_mem_zip htl).1)
          simp [overrideLoans, beq_false_of_ne hp1, ih1 p htl]
      · simp only [List.mem_cons, not_or] at hℓ; simp [overrideLoans, beq_false_of_ne hℓ.1, ih2 ℓ hℓ.2]
      · by_cases hEq : ℓ = x
        · subst hEq; exact Or.inl ⟨y, List.mem_cons_self, by simp [overrideLoans]⟩
        · simp only [List.zip_cons_cons, overrideLoans, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
          exact (ih3 ℓ).elim (fun ⟨y', hy', hE⟩ => Or.inl ⟨y', List.mem_cons_of_mem _ hy', hE⟩) Or.inr
      · by_cases hax : a = x
        · subst hax; by_cases hbx : b = a
          · exact hbx.symm
          · simp only [List.zip_cons_cons, overrideLoans, beq_self_eq_true, beq_false_of_ne hbx, ↓reduceIte, Bool.false_eq_true] at hab
            exact (ih3 b).elim (fun ⟨y', hy', hE⟩ => absurd (hab.trans hE ▸ hy') hy_not)
              (fun hE => absurd (hab.trans hE).symm (hfresh y List.mem_cons_self b))
        · by_cases hbx : b = x
          · subst hbx
            simp only [List.zip_cons_cons, overrideLoans, beq_self_eq_true, beq_false_of_ne hax, ↓reduceIte, Bool.false_eq_true] at hab
            exact (ih3 a).elim (fun ⟨y', hy', hE⟩ => absurd (hab.symm.trans hE ▸ hy') hy_not)
              (fun hE => absurd (hab.symm.trans hE).symm (hfresh y List.mem_cons_self a))
          · simp only [List.zip_cons_cons, overrideLoans, beq_false_of_ne hax, beq_false_of_ne hbx, Bool.false_eq_true, ↓reduceIte] at hab
            exact ih_inj hab

private theorem Val.applySubst_congr_on_loans {s₁ s₂ : IdSubst} {v : Val}
    (hsym : s₁.sym = s₂.sym)
    (hloan : ∀ ℓ, v.containsLoan ℓ = Bool.true → s₁.loan ℓ = s₂.loan ℓ) :
    v.applySubst s₁ = v.applySubst s₂ := by
  induction v with
  | lit _ | bot _ | ignored _ => rfl
  | sym σ τ => simp [Val.applySubst, hsym]
  | left u _ ih | right u _ ih => simp [Val.applySubst, ih hloan]
  | pair a b iha ihb =>
    simp [Val.applySubst, iha (fun ℓ h => hloan ℓ (by simp [Val.containsLoan, h])),
      ihb (fun ℓ h => hloan ℓ (by simp [Val.containsLoan, h]))]
  | loanMut ℓ _ | borrowShr ℓ _ | borrowRes ℓ _ =>
    simp [Val.applySubst, hloan ℓ (by simp [Val.containsLoan])]
  | borrowMut ℓ u ih | loanShr ℓ u ih =>
    simp [Val.applySubst, hloan ℓ (by simp [Val.containsLoan]),
      ih (fun ℓ' h => hloan ℓ' (by simp [Val.containsLoan, h]))]

private theorem State.applySubst_congr_on_loans {s₁ s₂ : IdSubst} {Ω : State}
    (hinj₁ : s₁.Injective) (hsym : s₁.sym = s₂.sym) (habs : s₁.absId = s₂.absId)
    (hunn : s₁.unnamed = s₂.unnamed) (hvar : s₁.var = s₂.var)
    (hloan : ∀ ℓ, ¬ Ω.FreshLoan ℓ → s₁.loan ℓ = s₂.loan ℓ) :
    Ω.applySubst s₁ = Ω.applySubst s₂ := by
  have hid : s₁.applyIdent = s₂.applyIdent := by funext i; cases i <;> simp [IdSubst.applyIdent, hvar, hunn]
  apply State.ext
  · intro id'
    change (Iris.Std.PartialMap.get? (M := StateF) _ id') = (Iris.Std.PartialMap.get? (M := StateF) _ id')
    simp only [State.applySubst, Iris.Std.LawfulPartialMap.get?_map, hid]
    cases hget : Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.FiniteMap.kmap (M := StateF) (M' := StateF) s₂.applyIdent Ω.env) id' with
    | none => rfl
    | some v =>
      rw [← hid] at hget
      obtain ⟨i, _, hi⟩ := get?_kmap_of_some hinj₁.applyIdent hget
      exact congrArg some (Val.applySubst_congr_on_loans hsym (fun ℓ hc => hloan ℓ (fun hf => hf (Or.inl ⟨i, v, hi, hc⟩))))
  · simp only [State.applySubst_abs]; apply List.map_congr_left; intro A hA
    cases A; simp only [RegionAbs.applySubst, habs, RegionAbs.mk.injEq, true_and]
    apply List.map_congr_left; intro v hv
    exact Val.applySubst_congr_on_loans hsym (fun ℓ hc => hloan ℓ (fun hf => hf (Or.inr ⟨_, hA, List.any_eq_true.mpr ⟨v, hv, hc⟩⟩)))

private theorem ProjOutput.valCoarsen_of_plain {Ω : State} {τ : Ty} {v v_m : Val} {A : RegionVar → List Val}
    (h : ProjOutput Ω τ v A) (hnoBor : τ.hasBorrows = Bool.false)
    (hplain : v_m.isPlainVal = Bool.true) (hsf : v_m.isSymFree = Bool.true) (hty : v_m.ty = τ) :
    ValCoarsen v_m v := by
  induction h generalizing v_m with
  | symbolic _ _ => exact .toSym hplain hsf (by rw [← v_m.sizeof_ty, hty]) hty
  | pair h₀ h₁ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
    cases v_m with
    | pair a b =>
      simp only [Val.isPlainVal, Val.isSymFree, Bool.and_eq_true, Val.ty, Ty.pair.injEq] at hplain hsf hty
      exact .pair (ih₀ hnoBor.1 hplain.1 hsf.1 hty.1) (ih₁ hnoBor.2 hplain.2 hsf.2 hty.2)
    | lit l => cases l <;> simp [Val.ty] at hty
    | left _ _ | right _ _ => simp [Val.ty] at hty
    | sym _ _ => simp [Val.isSymFree] at hsf
    | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
      simp [Val.isPlainVal] at hplain
  | shared _ _ _ | «mut» _ _ _ => simp [Ty.hasBorrows] at hnoBor

private theorem zip_append_eq {α β : Type _} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (hlen : xs₁.length = ys₁.length) :
    (xs₁ ++ xs₂).zip (ys₁ ++ ys₂) = xs₁.zip ys₁ ++ xs₂.zip ys₂ := by
  induction xs₁ generalizing ys₁ with
  | nil => cases ys₁ <;> simp at hlen ⊢
  | cons x xs' ih =>
    cases ys₁ with
    | nil => simp at hlen
    | cons y ys' => simp [ih (Nat.succ.inj hlen)]

theorem forall₂_split_append_right {α β : Type _} {R : α → β → Prop} {xs : List α} {ys₁ ys₂ : List β}
    (h : List.Forall₂ R xs (ys₁ ++ ys₂)) :
    ∃ xs₁ xs₂, xs = xs₁ ++ xs₂ ∧ List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ := by
  induction ys₁ generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, h⟩
  | cons y ys' ih =>
    cases h with
    | cons hr htl =>
      obtain ⟨xs₁, xs₂, rfl, h₁, h₂⟩ := ih htl
      exact ⟨_ :: xs₁, xs₂, rfl, .cons hr h₁, h₂⟩

private theorem ProjOutput.coarsen_transfer {Ω₀ Ω₁ : State} {τ : Ty} {v₀ v₁ : Val}
    {A₀ A₁ : RegionVar → List Val} {sub : IdSubst}
    (h₀ : ProjOutput Ω₀ τ v₀ A₀) (h₁ : ProjOutput Ω₁ τ v₁ A₁)
    (hmap : ∀ p ∈ v₀.projOutLoans.zip v₁.projOutLoans, sub.loan p.1 = p.2) :
    (∀ {v_m}, ValCoarsen v_m (v₀.applySubst sub) → ValCoarsen v_m v₁) ∧
    (∀ ρ ws_m, List.Forall₂ ValCoarsen ws_m ((A₀ ρ).map (Val.applySubst sub)) → List.Forall₂ ValCoarsen ws_m (A₁ ρ)) := by
  induction h₀ generalizing v₁ A₁ with
  | symbolic hnoBor _ =>
    refine ⟨fun hvc => ?_, fun ρ _ hf => by rw [(h₁.projOutLoans_props.2.2 hnoBor).2.2.2 ρ]; exact hf⟩
    cases hvc with
    | toSym hp hsf _ ht => exact h₁.valCoarsen_of_plain hnoBor hp hsf ht
  | @pair τ₀ τ₁ _ _ _ _ h₀a h₀b _ iha ihb =>
    cases h₁ with
    | symbolic hnoBor _ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnoBor
      obtain ⟨_, hp_a, ht_a, hA_a⟩ := h₀a.projOutLoans_props.2.2 hnoBor.1
      obtain ⟨_, hp_b, ht_b, hA_b⟩ := h₀b.projOutLoans_props.2.2 hnoBor.2
      refine ⟨fun {v_m} hvc => ?_, fun ρ _ hf => by dsimp only at hf; rw [hA_a ρ, hA_b ρ] at hf; exact hf⟩
      have hp_m : v_m.isPlainVal = Bool.true := hvc.isPlainVal_eq.trans (by simp [Val.applySubst, Val.isPlainVal, hp_a, hp_b])
      have ht_m : v_m.ty = .pair τ₀ τ₁ := hvc.ty_eq.trans (by simp [Val.applySubst, Val.ty, ht_a, ht_b])
      exact .toSym hp_m hvc.isSymFree_left (by rw [← v_m.sizeof_ty, ht_m]) ht_m
    | pair h₁a h₁b _ =>
      rw [Val.projOutLoans, Val.projOutLoans, zip_append_eq (h₀a.projOutLoans_length_eq h₁a)] at hmap
      obtain ⟨va_ih, Aa_ih⟩ := iha h₁a (fun p hp => hmap p (List.mem_append_left _ hp))
      obtain ⟨vb_ih, Ab_ih⟩ := ihb h₁b (fun p hp => hmap p (List.mem_append_right _ hp))
      refine ⟨fun hvc => ?_, fun ρ _ hf => ?_⟩
      · cases hvc with | pair ha hb => exact .pair (va_ih ha) (vb_ih hb)
      · dsimp only at hf ⊢; rw [List.map_append] at hf
        obtain ⟨ws₁, ws₂, rfl, hf₁, hf₂⟩ := forall₂_split_append_right hf
        exact (Aa_ih ρ ws₁ hf₁).append (Ab_ih ρ ws₂ hf₂)
  | shared _ _ _ =>
    cases h₁ with
    | symbolic hnb _ => simp [Ty.hasBorrows] at hnb
    | shared _ _ _ =>
      have hl : sub.loan _ = _ := hmap (_, _) List.mem_cons_self
      refine ⟨fun hvc => by simpa [Val.applySubst, hl] using hvc, fun ρ' _ hf => ?_⟩
      dsimp only at hf ⊢; split at hf <;> rename_i hρ <;> simp only [hρ, ↓reduceIte, Bool.false_eq_true] at hf ⊢
      · cases hf with
        | cons hw hnil =>
          cases hnil; simp only [Val.applySubst, hl] at hw
          cases hw with | loanShr _ hu => cases hu with | toSym hp hsf hs ht => exact .cons (.loanShr _ (.toSym hp hsf hs ht)) .nil
      · exact hf
  | «mut» _ _ _ =>
    cases h₁ with
    | symbolic hnb _ => simp [Ty.hasBorrows] at hnb
    | «mut» _ _ _ =>
      have hl : sub.loan _ = _ := hmap (_, _) List.mem_cons_self
      refine ⟨fun hvc => ?_, fun ρ' _ hf => ?_⟩
      · simp only [Val.applySubst, hl] at hvc
        cases hvc with | borrowMut _ hu => cases hu with | toSym hp hsf hs ht => exact .borrowMut _ (.toSym hp hsf hs ht)
      · dsimp only at hf ⊢; split at hf <;> rename_i hρ <;> simp only [hρ, ↓reduceIte, Bool.false_eq_true] at hf ⊢
        · simpa [Val.applySubst, hl] using hf
        · exact hf

theorem exists_ret_frame_subst
    {fd' : FunDecl} {absIds₀ rebIds : List AbsId} {A_ext₀ A_reb A_in_mid A_out_ret₀ A_out : RegionVar → List Val}
    {paramVals₀ vs_m : List Val} {Ω_init Ω' Ω_n_mid Ω_n : State} {v_out₀ v_out : Val}
    {B₀ : Nat} {sub : IdSubst}
    (hinit : InitSym fd' absIds₀ A_ext₀ paramVals₀ Ω_init)
    (hret₀ : ProjOutput Ω_init fd'.retTy v_out₀ A_out_ret₀)
    (hret' : ProjOutput Ω' fd'.retTy v_out₀ A_out_ret₀)
    (hout : ProjOutput Ω_n fd'.retTy v_out A_out)
    (hfreshLoan_iff : ∀ ℓ, Ω_n_mid.FreshLoan ℓ ↔ Ω_n.FreshLoan ℓ)
    (hwt : List.Forall₂ (WellTypedArg Ω_n_mid fd'.regions) vs_m (fd'.params.map Prod.snd))
    (hdisjOut_m : ∀ v ∈ vs_m, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false)
    (hvars_mid : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst), Ω_n_mid (.var x) = none)
    (hinj : sub.Injective) (hvar : sub.var = id) (hloan_sub : sub.loan = (fun ℓ => 2 * ℓ + B₀))
    (hvout_lt : v_out.maxLoan < B₀)
    (hloan_ge : ∀ ℓ ≥ B₀, Ω_n_mid.FreshLoan ℓ ∧ ∀ v ∈ vs_m, v.containsLoan ℓ = Bool.false)
    (hsym_mid : ∀ σ, Ω_n_mid.FreshSym (sub.sym σ) ∧ (sub.sym σ) % 2 = 0)
    (habs_reb : ∀ a, Ω_n_mid.FreshAbsId (sub.absId a) ∧ ∀ r ∈ rebIds, r ≠ sub.absId a)
    (hunn_mid : ∀ u, Ω_n_mid (.unnamed (sub.unnamed u)) = none)
    (hspec₀ : ∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext₀ ρ).map (Val.applySubst sub))
      (A_in_mid ρ) (projInputsBorrows ρ vs_m (fd'.params.map Prod.snd)))
    (hodd : ∀ ρ w σ, w ∈ A_reb ρ → w.containsSym σ = Bool.true → σ % 2 = 1) :
    ∃ sub_ret : IdSubst,
      sub_ret.Injective ∧
      sub_ret.sym = sub.sym ∧ sub_ret.absId = sub.absId ∧ sub_ret.unnamed = sub.unnamed ∧ sub_ret.var = id ∧
      CallFrameSubst sub_ret Ω_init (Ω_n_mid.pushAbsList (mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb)) ∧
      Ω'.applySubst sub_ret = Ω'.applySubst sub ∧
      (∀ ρ, (A_ext₀ ρ).map (Val.applySubst sub_ret) = (A_ext₀ ρ).map (Val.applySubst sub)) ∧
      (∀ ℓ, (v_out₀.applySubst sub_ret).containsLoan ℓ = Bool.true → (ℓ : Nat) < B₀ ∧ Ω_n_mid.FreshLoan ℓ) ∧
      (∀ {v_m}, ValCoarsen v_m (v_out₀.applySubst sub_ret) → ValCoarsen v_m v_out) ∧
      (∀ ρ ws_m, List.Forall₂ ValCoarsen ws_m ((A_out_ret₀ ρ).map (Val.applySubst sub_ret)) → List.Forall₂ ValCoarsen ws_m (A_out ρ)) := by
  have hlen := hret₀.projOutLoans_length_eq hout
  have hy_lt : ∀ y ∈ v_out.projOutLoans, (y : Nat) < B₀ := fun y hy =>
    Classical.byContradiction (fun hge => Bool.noConfusion
      ((Val.containsLoan_false_of_maxLoan_lt (Nat.lt_of_lt_of_le hvout_lt (Nat.not_lt.mp hge))).symm.trans
        ((hout.projOutLoans_props.1 y).mp hy)))
  have hfresh_ov : ∀ y ∈ v_out.projOutLoans, ∀ x, sub.loan x ≠ y := fun y hy x hEq =>
    absurd (Nat.lt_of_le_of_lt (by rw [hloan_sub]; exact Nat.le_add_left B₀ (2 * x)) (hEq ▸ hy_lt y hy)) (Nat.lt_irrefl B₀)
  obtain ⟨hov_mem, hov_not, hov_cases, hov_inj⟩ :=
    overrideLoans_props sub.loan hlen hret₀.projOutLoans_props.2.1 hout.projOutLoans_props.2.1 hinj.loan hfresh_ov
  let sub_ret : IdSubst := { sub with loan := overrideLoans sub.loan (v_out₀.projOutLoans.zip v_out.projOutLoans) }
  have hinj_ret : sub_ret.Injective := { hinj with loan := hov_inj }
  have hloan_ret : ∀ ℓ, Ω_n_mid.FreshLoan (sub_ret.loan ℓ) ∧ ∀ v ∈ vs_m, v.containsLoan (sub_ret.loan ℓ) = Bool.false := by
    intro ℓ; dsimp only [sub_ret]; rcases hov_cases ℓ with ⟨y, hy, hEq⟩ | hEq
    · rw [hEq]; have hyc := (hout.projOutLoans_props.1 y).mp hy
      exact ⟨(hfreshLoan_iff y).mpr (hout.ext_props.1 y hyc), fun v hv => hdisjOut_m v hv y hyc⟩
    · rw [hEq]; exact hloan_ge (sub.loan ℓ) (by rw [hloan_sub]; exact Nat.le_add_left B₀ (2 * ℓ))
  have hext_eq : ∀ ρ, (A_ext₀ ρ).map (Val.applySubst sub_ret) = (A_ext₀ ρ).map (Val.applySubst sub) := fun ρ =>
    List.map_congr_left (fun w hw => Val.applySubst_congr_on_loans rfl (fun ℓ hc =>
      hov_not ℓ (fun hm => hret₀.ext_props.1 ℓ ((hret₀.projOutLoans_props.1 ℓ).mp hm)
        ((hinit.extBorrow_props hwt).2 ℓ ⟨ρ, w, hw, hc⟩).1.containsLoan)))
  have hcall_ret := callFrameSubst_of_reborrow (rebPs := rebIds.zip fd'.regions) hinit hwt hvars_mid
    hinj_ret hvar hsym_mid (fun a => ⟨(habs_reb a).1, fun p hp => (habs_reb a).2 p.1 (List.of_mem_zip hp).1⟩)
    hunn_mid hodd (fun ρ => by rw [hext_eq ρ]; exact hspec₀ ρ) hloan_ret
  have hΩ'_eq : Ω'.applySubst sub_ret = Ω'.applySubst sub :=
    State.applySubst_congr_on_loans hinj_ret rfl rfl rfl rfl
      (fun ℓ hnf => hov_not ℓ (fun hm => hnf (hret'.ext_props.1 ℓ ((hret₀.projOutLoans_props.1 ℓ).mp hm))))
  have hvout_loans : ∀ ℓ, (v_out₀.applySubst sub_ret).containsLoan ℓ = Bool.true → (ℓ : Nat) < B₀ ∧ Ω_n_mid.FreshLoan ℓ := by
    intro ℓ hc
    obtain ⟨ℓ₀, rfl, hc₀⟩ := Val.containsLoan_of_applySubst hc
    obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp ((hret₀.projOutLoans_props.1 ℓ₀).mpr hc₀)
    have hltY : idx < v_out.projOutLoans.length := by omega
    have hmemZ : (v_out₀.projOutLoans[idx], v_out.projOutLoans[idx]) ∈ v_out₀.projOutLoans.zip v_out.projOutLoans :=
      List.mem_iff_getElem.mpr ⟨idx, by simp; omega, by simp⟩
    have hEq : sub_ret.loan ℓ₀ = v_out.projOutLoans[idx] := by simpa [sub_ret, hget] using hov_mem _ hmemZ
    exact ⟨hEq ▸ hy_lt _ (List.getElem_mem hltY), (hloan_ret ℓ₀).1⟩
  obtain ⟨htr_v, htr_A⟩ := hret₀.coarsen_transfer hout (sub := sub_ret) hov_mem
  exact ⟨sub_ret, hinj_ret, rfl, rfl, rfl, hvar, hcall_ret, hΩ'_eq, hext_eq, hvout_loans, htr_v, htr_A⟩
theorem merge_post_call_ext_props
    {B₀ : Nat} {sub : IdSubst} {A_ext₀ A_reb A_in_mid in_bor out_ret : RegionVar → List Val}
    {Ω₀ Ω_rem : State} {ρ : RegionVar} {ρs' : List RegionVar} {rs' ins' : List AbsId} {As_done : List RegionAbs}
    (hloan_ext : AbsMapLoanProps A_ext₀)
    (hinj_loan : Function.Injective sub.loan)
    (hloan_sub : ∀ ℓ, B₀ ≤ (sub.loan ℓ : Nat))
    (hspec : ∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext₀ ρ).map (Val.applySubst sub)) (A_in_mid ρ) (in_bor ρ))
    (hin_lt : ∀ ρ ℓ, B₀ ≤ (ℓ : Nat) → (in_bor ρ).any (·.containsLoan ℓ) = Bool.false)
    (hout_lt : ∀ ρ ℓ, B₀ ≤ (ℓ : Nat) → (out_ret ρ).any (·.containsLoan ℓ) = Bool.false)
    (hρ_not : ρ ∉ ρs')
    (hΩ₀_lt : ∀ ℓ, B₀ ≤ (ℓ : Nat) → Ω₀.FreshLoan ℓ)
    (hdone_lt : ∀ ℓ, B₀ ≤ (ℓ : Nat) → ∀ B ∈ As_done, B.containsLoan ℓ = Bool.false)
    (henv_rem : ∀ id, Ω_rem id = Ω₀ id)
    (habs_rem : Ω_rem.abs = Ω₀.abs ++ mkRegionAbsList (rs'.zip ρs') (fun _ => []) A_reb ++
      (mkRegionAbsList (ins'.zip ρs') (fun ρ' => [ρ']) (fun ρ' => out_ret ρ' ++ (A_ext₀ ρ').map (Val.applySubst sub)) ++ As_done))
    {ℓ : Loan} (hcon : ((A_ext₀ ρ).map (Val.applySubst sub)).any (·.containsLoan ℓ) = Bool.true) :
    B₀ ≤ (ℓ : Nat) ∧ Ω_rem.FreshLoan ℓ ∧
    (in_bor ρ).any (·.containsLoan ℓ) = Bool.false ∧ (out_ret ρ).any (·.containsLoan ℓ) = Bool.false ∧
    ((A_ext₀ ρ).map (Val.applySubst sub)).countP (·.containsLoan ℓ) ≤ 1 := by
  obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  obtain ⟨ℓ₀, rfl, hcu⟩ := Val.containsLoan_of_applySubst hcw
  have hge : B₀ ≤ (sub.loan ℓ₀ : Nat) := hloan_sub ℓ₀
  have hcnt : ((A_ext₀ ρ).map (Val.applySubst sub)).countP (·.containsLoan (sub.loan ℓ₀)) ≤ 1 := by
    have hEqC : ((A_ext₀ ρ).map (Val.applySubst sub)).countP (·.containsLoan (sub.loan ℓ₀)) =
        (A_ext₀ ρ).countP (·.containsLoan ℓ₀) := by
      simp [List.countP_map, Function.comp_def, Val.containsLoan_applySubst hinj_loan]
    exact hEqC ▸ hloan_ext.2.1 ℓ₀ ρ
  refine ⟨hge, ?_, hin_lt ρ _ hge, hout_lt ρ _ hge, hcnt⟩
  rintro (⟨id, z, hid, hcz⟩ | ⟨B, hB, hcB⟩)
  · exact hΩ₀_lt _ hge (Or.inl ⟨id, z, henv_rem id ▸ hid, hcz⟩)
  · rw [habs_rem] at hB
    rcases List.mem_append.mp hB with hB₁ | hB₂
    · rcases List.mem_append.mp hB₁ with hB₀ | hBr
      · exact hΩ₀_lt _ hge (Or.inr ⟨B, hB₀, hcB⟩)
      · simp only [mkRegionAbsList, List.mem_map] at hBr; obtain ⟨⟨_, ρ'⟩, hzp, rfl⟩ := hBr
        have hneR : ρ ≠ ρ' := fun hE => hρ_not (hE ▸ (List.of_mem_zip hzp).2)
        have hdisjE : ((A_ext₀ ρ').map (Val.applySubst sub)).any (·.containsLoan (sub.loan ℓ₀)) = Bool.false := by
          rw [List.any_map]; simp only [Function.comp_def, Val.containsLoan_applySubst hinj_loan]
          exact hloan_ext.2.2 ℓ₀ ρ ρ' hneR (List.any_eq_true.mpr ⟨u, hu, hcu⟩)
        simp only [RegionAbs.containsLoan] at hcB
        rw [((hspec ρ').loan_bor_props.1 _).2.2.2.2.2.2.2.2.1, hin_lt ρ' _ hge, hdisjE] at hcB; cases hcB
    · rcases List.mem_append.mp hB₂ with hBi | hBd
      · simp only [mkRegionAbsList, List.mem_map] at hBi; obtain ⟨⟨_, ρ'⟩, hzp, rfl⟩ := hBi
        have hneR : ρ ≠ ρ' := fun hE => hρ_not (hE ▸ (List.of_mem_zip hzp).2)
        have hdisjE : ((A_ext₀ ρ').map (Val.applySubst sub)).any (·.containsLoan (sub.loan ℓ₀)) = Bool.false := by
          rw [List.any_map]; simp only [Function.comp_def, Val.containsLoan_applySubst hinj_loan]
          exact hloan_ext.2.2 ℓ₀ ρ ρ' hneR (List.any_eq_true.mpr ⟨u, hu, hcu⟩)
        simp only [RegionAbs.containsLoan, List.any_append, hout_lt ρ' _ hge, hdisjE] at hcB; cases hcB
      · exact Bool.noConfusion ((hdone_lt _ hge B hBd).symm.trans hcB)

private theorem nodup_map_ite_one_sum_le {α : Type _} [BEq α] [LawfulBEq α]
    {xs : List α} (hnod : xs.Nodup) (x₀ : α) :
    (xs.map (fun x => if x == x₀ then 1 else 0)).sum ≤ 1 := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨hnot, hnod'⟩ := List.nodup_cons.mp hnod
    simp only [List.map_cons, List.sum_cons]
    by_cases h : hd = x₀
    · subst h
      have hz : (tl.map (fun x => if x == hd then 1 else 0)).sum = 0 :=
        list_sum_eq_zero_iff.mpr (fun _ hm => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
          have hne : x ≠ hd := fun hE => hnot (hE ▸ hx)
          simp [beq_false_of_ne hne])
      simp [hz]
    · have := ih hnod'; simp [beq_false_of_ne h]; omega

private theorem ProjOutput.sym_count_bound {Ω : State} {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val}
    (hout : ProjOutput Ω τ v_out A_out) {regions : List RegionVar} (hnodupR : regions.Nodup) (σ : SymId) :
    (v_out.countSym σ = 0 ∧ ∀ ρ, ((A_out ρ).map (Val.countSym σ)).sum = 0) ∨
    (Ω.FreshSym σ ∧ v_out.countSym σ + (regions.map (fun ρ => ((A_out ρ).map (Val.countSym σ)).sum)).sum ≤ 1) := by
  have hz_reg : (regions.map (fun _ => 0)).sum = 0 := list_sum_eq_zero_iff.mpr (by simp)
  induction hout with
  | @symbolic _ σ₀ _ hfresh =>
    by_cases h : σ = σ₀
    · subst h; exact Or.inr ⟨hfresh, by simp [Val.countSym, hz_reg]⟩
    · exact Or.inl ⟨by simp [Val.countSym, beq_false_of_ne h], fun _ => rfl⟩
  | @shared ρ₀ τ₀ σ₀ ℓ₀ _ hfresh _ =>
    by_cases h : σ = σ₀
    · subst h; refine Or.inr ⟨hfresh, ?_⟩
      have hmap : regions.map (fun ρ => (((if ρ == ρ₀ then [Val.loanShr ℓ₀ (.sym σ τ₀)] else []).map (Val.countSym σ))).sum) =
          regions.map (fun ρ => if ρ == ρ₀ then 1 else 0) :=
        List.map_congr_left (fun ρ _ => by split <;> simp [Val.countSym])
      rw [hmap]; simpa [Val.countSym] using nodup_map_ite_one_sum_le hnodupR ρ₀
    · exact Or.inl ⟨rfl, fun ρ => by dsimp only; split <;> simp [Val.countSym, beq_false_of_ne h]⟩
  | @«mut» ρ₀ τ₀ σ₀ ℓ₀ _ hfresh _ =>
    have hz : ∀ ρ, (((if ρ == ρ₀ then [Val.loanMut ℓ₀ τ₀] else []).map (Val.countSym σ))).sum = 0 :=
      fun ρ => by split <;> rfl
    have hmap : regions.map (fun ρ => (((if ρ == ρ₀ then [Val.loanMut ℓ₀ τ₀] else []).map (Val.countSym σ))).sum) =
        regions.map (fun _ => 0) := List.map_congr_left (fun ρ _ => hz ρ)
    by_cases h : σ = σ₀
    · subst h; refine Or.inr ⟨hfresh, ?_⟩; rw [hmap, hz_reg]; simp [Val.countSym]
    · exact Or.inl ⟨by simp [Val.countSym, beq_false_of_ne h], hz⟩
  | @pair _ _ v₀ v₁ A₀ A₁ _ _ hdisj ih₀ ih₁ =>
    by_cases hcon₀ : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ
    · obtain ⟨hv₁, hA₁⟩ := hdisj.1 σ hcon₀
      have hv₁z : v₁.countSym σ = 0 := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v₁).mp hv₁
      have hA₁z : ∀ ρ, ((A₁ ρ).map (Val.countSym σ)).sum = 0 := fun ρ => list_sum_eq_zero_iff.mpr
        (fun _ hm => let ⟨w, hw, hEq⟩ := List.mem_map.mp hm
          hEq ▸ (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ w).mp
            (Bool.eq_false_iff.mpr (fun hc => hA₁ ⟨ρ, w, hw, hc⟩)))
      simpa [Val.countSym, List.map_append, List.sum_append, hv₁z, hA₁z] using ih₀
    · rw [not_or] at hcon₀
      have hv₀z : v₀.countSym σ = 0 := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v₀).mp
        (Bool.eq_false_iff.mpr hcon₀.1)
      have hA₀z : ∀ ρ, ((A₀ ρ).map (Val.countSym σ)).sum = 0 := fun ρ => list_sum_eq_zero_iff.mpr
        (fun _ hm => let ⟨w, hw, hEq⟩ := List.mem_map.mp hm
          hEq ▸ (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ w).mp
            (Bool.eq_false_iff.mpr (fun hc => hcon₀.2 ⟨ρ, w, hw, hc⟩)))
      simpa [Val.countSym, List.map_append, List.sum_append, hv₀z, hA₀z] using ih₁

theorem GlobalSymUnique.of_instSig_post
    {Ω_n_mid Ω_n : State} {regions : List RegionVar} {paramTys : List Ty} {vs_m : List Val}
    {retVar : Var} {retTy : Ty} {sigAbsIds : List AbsId} {A_in A_out : RegionVar → List Val}
    {As : List RegionAbs} {v_out : Val}
    (hg_n : GlobalSymUnique Ω_n)
    (hret_none : Ω_n (.var retVar) = none)
    (hnodupR : regions.Nodup)
    (hAs_eq : As = (sigAbsIds.zip regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ }))
    (hlen : sigAbsIds.length = regions.length)
    (hwt_m : List.Forall₂ (WellTypedArg Ω_n_mid regions) vs_m paramTys)
    (hin_m : ∀ ρ ∈ regions, ProjInputs ρ vs_m paramTys (A_in ρ))
    (hout : ProjOutput Ω_n retTy v_out A_out) :
    GlobalSymUnique ((Ω_n.pushAbsList As).set (.var retVar) v_out) := by
  let Ω_t := (Ω_n.pushAbsList As).set (.var retVar) v_out
  change GlobalSymUnique Ω_t
  intro σ
  have hid_eq : ∀ id, Ω_t.idTotalSymCount id σ =
      if id = .var retVar then v_out.countSym σ else Ω_n.idTotalSymCount id σ := by
    intro id; by_cases h : id = .var retVar
    · subst h; simp [Ω_t, State.idTotalSymCount]
    · simp only [h, ↓reduceIte, Ω_t, State.idTotalSymCount, State.set_ne _ _ h]; rfl
  have hAs_sum : (As.map (RegionAbs.countSym σ)).sum =
      (regions.map (fun ρ => ((A_out ρ).map (Val.countSym σ)).sum)).sum := by
    subst hAs_eq
    have hcongr : ((sigAbsIds.zip regions).map (fun (id, ρ) =>
        ({ absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ } : RegionAbs))).map
          (RegionAbs.countSym σ) =
        ((sigAbsIds.zip regions).map Prod.snd).map (fun ρ => ((A_out ρ).map (Val.countSym σ)).sum) := by
      simp only [List.map_map]; refine List.map_congr_left (fun ⟨_, ρ⟩ hp => ?_)
      have hin_z : (((A_in ρ).flatMap Val.flattenProjInput).map (Val.countSym σ)).sum = 0 := by
        rw [ProjInputs.flatMap_flattenProjInput_eq hwt_m (hin_m ρ (List.of_mem_zip hp).2)]
        exact list_sum_eq_zero_iff.mpr (fun _ hm => let ⟨w, hw, hEq⟩ := List.mem_map.mp hm
          hEq ▸ (projInputsBorrows_val_props hw).1 σ)
      simp [RegionAbs.countSym, List.map_append, List.sum_append, hin_z]
    rw [hcongr, List.map_snd_zip (by omega)]
  have habs_eq : Ω_t.absCountSym σ = Ω_n.absCountSym σ + (regions.map (fun ρ => ((A_out ρ).map (Val.countSym σ)).sum)).sum := by
    simp [Ω_t, State.absCountSym, State.set, State.pushAbsList, List.map_append, List.sum_append, hAs_sum]
  rcases hout.sym_count_bound hnodupR σ with ⟨hvz, hAz⟩ | ⟨hf, hle⟩
  · have hid_all : ∀ id, Ω_t.idTotalSymCount id σ = Ω_n.idTotalSymCount id σ := by
      intro id; rw [hid_eq]; split
      · rename_i h; subst h; simp [hvz, State.idTotalSymCount, hret_none]
      · rfl
    have habs_all : Ω_t.absCountSym σ = Ω_n.absCountSym σ := by
      rw [habs_eq, list_sum_eq_zero_iff.mpr (fun _ hm => let ⟨ρ, _, hEq⟩ := List.mem_map.mp hm; hEq ▸ hAz ρ)]; omega
    simpa [hid_all, habs_all] using hg_n σ
  · obtain ⟨hid_z, habs_z⟩ := (State.freshSym_iff_total_counts_zero Ω_n σ).mp hf
    rw [habs_z, Nat.zero_add] at habs_eq
    refine ⟨fun id => ?_, fun id₁ id₂ hne => ?_, by omega, fun id => ?_⟩
    · rw [hid_eq]; split
      · omega
      · simp [hid_z]
    · rw [hid_eq, hid_eq]; by_cases h₁ : id₁ = .var retVar
      · right; have h₂ : id₂ ≠ .var retVar := fun hE => hne (h₁.trans hE.symm); simp [h₂, hid_z]
      · left; simp [h₁, hid_z]
    · rw [hid_eq]; split
      · by_cases hv0 : v_out.countSym σ = 0
        · exact Or.inl hv0
        · exact Or.inr (by omega)
      · exact Or.inl (hid_z id)

theorem ValCoarsen.trans {v₁ v₂ v₃ : Val}
    (h₁₂ : ValCoarsen v₁ v₂) (h₂₃ : ValCoarsen v₂ v₃) : ValCoarsen v₁ v₃ := by
  induction h₂₃ generalizing v₁ with
  | toSym hp₂ _ _ ht₂ =>
    have hp₁ := h₁₂.isPlainVal_eq.trans hp₂
    have ht₁ := h₁₂.ty_eq.trans ht₂
    exact .toSym hp₁ h₁₂.isSymFree_left (by rw [← v₁.sizeof_ty, ht₁]) ht₁
  | lit _ => cases h₁₂; exact .lit _
  | bot _ => cases h₁₂; exact .bot _
  | ignored _ => cases h₁₂; exact .ignored _
  | loanMut _ _ => cases h₁₂; exact .loanMut _ _
  | borrowShr _ _ => cases h₁₂; exact .borrowShr _ _
  | borrowRes _ _ => cases h₁₂; exact .borrowRes _ _
  | left _ _ ih => cases h₁₂ with | left _ h₁ => exact .left _ (ih h₁)
  | right _ _ ih => cases h₁₂ with | right _ h₁ => exact .right _ (ih h₁)
  | pair _ _ iha ihb => cases h₁₂ with | pair ha hb => exact .pair (iha ha) (ihb hb)
  | borrowMut _ _ ih => cases h₁₂ with | borrowMut _ h₁ => exact .borrowMut _ (ih h₁)
  | loanShr _ _ ih => cases h₁₂ with | loanShr _ h₁ => exact .loanShr _ (ih h₁)

theorem forall₂_valCoarsen_trans {xs ys zs : List Val}
    (h₁ : List.Forall₂ ValCoarsen xs ys) (h₂ : List.Forall₂ ValCoarsen ys zs) :
    List.Forall₂ ValCoarsen xs zs := by
  induction h₁ generalizing zs with
  | nil => cases h₂; exact .nil
  | cons hx _ ih => cases h₂ with | cons hy htl => exact .cons (hx.trans hy) (ih htl)

theorem post_call_allUniqueAbs
    {Ω_n_mid Ω₀ : State} {regions : List RegionVar} {rebIds absIds₀ sigAbsIds : List AbsId}
    {sub : IdSubst} {f₁ g₁ f₂ g₂ f₃ g₃}
    (habs₀ : Ω₀.abs = Ω_n_mid.abs) (hu_mid : Ω_n_mid.AllUniqueAbs)
    (hlen_r : rebIds.length = regions.length) (hnodup_reb : rebIds.Nodup)
    (hreb_mid : ∀ r ∈ rebIds, Ω_n_mid.FreshAbsId r ∧ ∀ s ∈ sigAbsIds, s ≠ r)
    (hlen_i : absIds₀.length = regions.length) (hnodup_i : absIds₀.Nodup)
    (hinj_abs : Function.Injective sub.absId)
    (habs_mid : ∀ a, Ω_n_mid.FreshAbsId (sub.absId a) ∧ (∀ r ∈ rebIds, r ≠ sub.absId a) ∧ (∀ s ∈ sigAbsIds, s ≠ sub.absId a))
    (hlen_s : sigAbsIds.length = regions.length) (hnodup_sig : sigAbsIds.Nodup)
    (hfresh_sig : ∀ s ∈ sigAbsIds, Ω_n_mid.FreshAbsId s) :
    ((((Ω₀.pushAbsList (mkRegionAbsList (rebIds.zip regions) f₁ g₁)).pushAbsList
      (mkRegionAbsList ((absIds₀.map sub.absId).zip regions) f₂ g₂)).pushAbsList []).pushAbsList
      (mkRegionAbsList (sigAbsIds.zip regions) f₃ g₃)).AllUniqueAbs := by
  have hmk : ∀ ps rgs fn, (mkRegionAbsList ps rgs fn).map RegionAbs.absId = ps.map Prod.fst :=
    fun _ _ _ => by simp [mkRegionAbsList, List.map_map]
  change (((((Ω₀.abs ++ mkRegionAbsList (rebIds.zip regions) f₁ g₁) ++
    mkRegionAbsList ((absIds₀.map sub.absId).zip regions) f₂ g₂) ++ []) ++
    mkRegionAbsList (sigAbsIds.zip regions) f₃ g₃).map RegionAbs.absId).Nodup
  rw [List.append_nil, habs₀, List.map_append, List.map_append, List.map_append,
    hmk, hmk, hmk, List.map_fst_zip (by omega), List.map_fst_zip (by simp [hlen_i]),
    List.map_fst_zip (by omega), List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hu_mid, hnodup_reb, fun x hx y hy hxy => ?_⟩,
    nodup_map_of_injective hinj_abs hnodup_i, fun x hx y hy hxy => ?_⟩,
    hnodup_sig, fun x hx y hy hxy => ?_⟩
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx; exact (hreb_mid y hy).1 ⟨B, hB, hxy⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with hx₀ | hx₁
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx₀; exact (habs_mid a).1 ⟨B, hB, hxy⟩
    · exact (habs_mid a).2.1 x hx₁ hxy
  · rcases List.mem_append.mp hx with hx₀₁ | hx₂
    · rcases List.mem_append.mp hx₀₁ with hx₀ | hx₁
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx₀; exact hfresh_sig y hy ⟨B, hB, hxy⟩
      · exact (hreb_mid x hx₁).2 y hy hxy.symm
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx₂; exact (habs_mid a).2.2 y hy hxy.symm

theorem post_call_loan_bounds
    {B₀ : Nat} {sub_ret : IdSubst} {Ω_init Ω_n_mid : State} {retVar : Var} {retTy : Ty}
    {v_out₀ : Val} {A_out_ret₀ : RegionVar → List Val} {vs_m : List Val} (paramTys : List Ty)
    (hinj_loan : Function.Injective sub_ret.loan)
    (hret₀ : ProjOutput Ω_init retTy v_out₀ A_out_ret₀)
    (hvout_loans : ∀ ℓ, (v_out₀.applySubst sub_ret).containsLoan ℓ = Bool.true → (ℓ : Nat) < B₀ ∧ Ω_n_mid.FreshLoan ℓ)
    (hloan_ge : ∀ ℓ ≥ B₀, Ω_n_mid.FreshLoan ℓ ∧ ∀ v ∈ vs_m, v.containsLoan ℓ = Bool.false) :
    (∀ ρ ℓ, B₀ ≤ (ℓ : Nat) → (projInputsBorrows ρ vs_m paramTys).any (·.containsLoan ℓ) = Bool.false) ∧
    (∀ ρ ℓ, B₀ ≤ (ℓ : Nat) → ((A_out_ret₀ ρ).map (Val.applySubst sub_ret)).any (·.containsLoan ℓ) = Bool.false) ∧
    (∀ ℓ, B₀ ≤ (ℓ : Nat) → (Ω_n_mid.set (.var retVar) (v_out₀.applySubst sub_ret)).FreshLoan ℓ) := by
  refine ⟨fun ρ ℓ hge => List.any_eq_false.mpr (fun w hw hcw => ?_),
    fun ρ ℓ hge => List.any_eq_false.mpr (fun w hw hcw => ?_), ?_⟩
  · obtain ⟨v, hv, hcv⟩ := (projInputsBorrows_val_props hw).2.2.2.2 ℓ hcw
    exact Bool.noConfusion (((hloan_ge ℓ hge).2 v hv).symm.trans hcv)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw; obtain ⟨ℓ₀, rfl, hcu⟩ := Val.containsLoan_of_applySubst hcw
    have hv₀ := (hret₀.containsLoan_abs_iff ℓ₀).mp ⟨ρ, u, hu, hcu⟩
    rw [← Val.containsLoan_applySubst hinj_loan] at hv₀
    exact absurd (hvout_loans _ hv₀).1 (Nat.not_lt.mpr hge)
  · rintro ℓ hge (⟨id, w, hid, hcw⟩ | ⟨B, hB, hcB⟩)
    · by_cases hEq : id = .var retVar
      · subst hEq; rw [State.set_self] at hid; injection hid with hw; subst hw
        exact absurd (hvout_loans ℓ hcw).1 (Nat.not_lt.mpr hge)
      · rw [State.set_ne _ _ hEq] at hid; exact (hloan_ge ℓ hge).1 (Or.inl ⟨id, w, hid, hcw⟩)
    · exact (hloan_ge ℓ hge).1 (Or.inr ⟨B, hB, hcB⟩)

/-! ## HLLC Environment Tracking for Call Framing (`BridgeCallSim` Support) -/

/-- A region abstraction `A` whose backward closure `f` acts as the identity on all well-typed
    tuple inputs `ValHasType [] arg (mkTupleTy A.loanMutTys)`. -/
def IsIdentityClosureFor (A : RegionAbs) (f : HLLC.Val) : Prop :=
  A.borrowMutTys = A.loanMutTys ∧
  (∃ x body, f = .lam x body) ∧
  ∀ arg : HLLC.Val, HLLC.ValHasType [] arg (mkTupleTy A.loanMutTys) →
    EvalPureHLLC (.app (.val f) (.val arg)) (some arg)

theorem IsIdentityClosureFor.unit_lam {A : RegionAbs} (x : Var)
    (hl : A.loanMutTys = []) (hb : A.borrowMutTys = []) :
    IsIdentityClosureFor A (.lam x (.val (.lit .unit))) := by
  refine ⟨hb.trans hl.symm, ⟨x, _, rfl⟩, fun arg harg => ?_⟩
  rw [hl] at harg
  cases harg
  exact .val (.appVal (.val 1 _) (.val 1 _) (by simp [HLLC.Expr.subst]; exact .val 0 _))

theorem IsIdentityClosureFor.of_letTuple_lam {A : RegionAbs}
    (heq : A.borrowMutTys = A.loanMutTys)
    (param : Var) (xs : List Var) (body : HLLC.Expr) (tmpBase : Nat)
    (hlen : xs.length = A.loanMutTys.length)
    (hxs : ∀ x ∈ xs, ∀ j, tmpBase ≤ j → x ≠ tmpVar j)
    (hbody_param : body.hasVar param = Bool.false)
    (hbody_tmp : ∀ j, tmpBase ≤ j → body.hasVar (tmpVar j) = Bool.false)
    (heval : ∀ lvs : List HLLC.Val, List.Forall₂ (HLLC.ValHasType []) lvs A.loanMutTys →
      EvalPureHLLC (body.substMany (HLLCEnv.setList [] (xs.zip lvs))) (some (mkTupleVal lvs))) :
    IsIdentityClosureFor A (.lam param (letTuple xs (.var param) body tmpBase)) := by
  refine ⟨heq, ⟨param, _, rfl⟩, fun arg harg => ?_⟩
  obtain ⟨lvs, rfl, hlvs⟩ := exists_of_valHasType_mkTupleTy A.loanMutTys harg
  have hpure := heval lvs hlvs
  have hlen_lvs : xs.length = lvs.length := hlen.trans hlvs.length_eq.symm
  have hsub_eq : (letTuple xs (.var param) body tmpBase).subst param (mkTupleVal lvs) =
      (letTuple xs (.var param) body tmpBase).substMany (HLLCEnv.set [] param (mkTupleVal lvs)) := rfl
  have heq₁ := StepEquiv.substMany_letTuple (prog := []) xs lvs
    (e_tup := .var param) (body := body) (ρ := HLLCEnv.set [] param (mkTupleVal lvs)) (tmpBase := tmpBase)
    (by rw [Expr.substMany_var, HLLCEnv.lookup?_set]; simp; exact .val 0 _) hlen_lvs hxs hbody_tmp
  have heq₂ : body.substMany (HLLCEnv.setList (HLLCEnv.set [] param (mkTupleVal lvs)) (xs.zip lvs)) =
      body.substMany (HLLCEnv.setList [] (xs.zip lvs)) := by
    refine Expr.substMany_congr_lookup (fun y hy => HLLCEnv.lookup?_setList_congr ?_)
    have hyp : y ≠ param := fun h => by subst h; rw [hbody_param] at hy; cases hy
    rw [HLLCEnv.lookup?_set]; simp [hyp]
  rw [heq₂] at heq₁
  have hpure' := heq₁.evalPureHLLC_some_iff.mpr hpure
  cases hpure' with | @val m _ hstep =>
  rw [← hsub_eq] at hstep
  exact .val (.appVal (.val m _) (.val m _) hstep)

private theorem frame_mutBorrow_single_hllc {S : EnvState} {Ω₁ : State} {h : Hole}
    {ℓ₀ ℓ₁ : Loan} {v₀ : Val} {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    (hlook : S.lookup h = some (.borrowMut ℓ₀ v₀))
    (hnotAbs : h.insideAbs = Bool.false)
    (hplain : v₀.isPlainVal = Bool.true)
    (hsf : v₀.isSymFree = Bool.true)
    (hsize : v₀.sizeof = τ.sizeof)
    (hty : v₀.ty = τ)
    (hfl : S.FreshLoan ℓ₁)
    (hupd : S.Ω.update h (.borrowMut ℓ₁ v₀) = some Ω₁)
    (hfa : Ω₁ (.unnamed u) = none)
    (hfab : Ω₁.FreshAbsId absId) :
    let A : RegionAbs :=
      { absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }
    ∃ ρ' f,
      StateRelEnv S { Ω := Ω₁.pushAbs A, ρ := ρ' } ∧
      (∀ x : Var, ρ'.lookup? (progVar x) = S.ρ.lookup? (progVar x)) ∧
      (∀ B ∈ S.Ω.abs, ρ'.lookup? (backVar B.absId) = S.ρ.lookup? (backVar B.absId)) ∧
      ρ'.lookup? (backVar A.absId) = some f ∧
      IsIdentityClosureFor A f := by
  intro A
  obtain ⟨hv₀, hev₀⟩ := EvalVal.exists_some_of_isPlainVal S.Ω hplain (fun σ hmem => by
    have hc := Val.containsSym_iff_mem_allSyms.mpr hmem
    rw [Val.containsSym_eq_false_of_isSymFree hsf σ] at hc; cases hc)
  have hty_eq : EqUpToRegions (stateValTy S.Ω v₀) τ :=
    eqUpToRegions_eraseRegions_left_iff.mpr (hty ▸ .refl _)
  let S_mid := S.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S.ρ.set (anonVar u) hv₀)
  have hstep₁ : StateRelEnv S S_mid :=
    StateRelEnv.reborrowMutBorrow (hv? := some hv₀) hlook hfl hupd hfa
      (by cases hm : holeToExprStateHLLC S.Ω h with
          | some _ => exact .someHole hm (EvalValWithPrev.of_evalVal_some hev₀ _)
          | none => exact .noneHole hm (EvalValDefault.of_evalVal_some hev₀))
      hsize (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) hty_eq
  have hsrc : ToAbsSourceExpr S_mid.Ω S_mid.ρ u (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) (.val hv₀) :=
    .bound (by simp [S_mid])
  have htoAbs : ToAbsEnv (.val hv₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) [A]
      (S_mid.ρ.erase (anonVar u)) 0 _ :=
    ToAbsEnv.mutBorrow absId regions rfl (ToAbs.mutLoan (absId + 1) regions ℓ₁ τ) (by simp) rfl
  have hstep₂ := StateRelEnv.toAbs (S_l := S_mid) (u := u) (State.set_self Ω₁ (.unnamed u) _)
    hsrc htoAbs htoAbs.nodup_absId (by intro B hB; simp at hB; subst hB; exact hfab.set (.unnamed u) _)
  dsimp only [S_mid, EnvState.stepTo] at hstep₂
  rw [State.erase_set_of_none hfa] at hstep₂
  have habs₁ : Ω₁.abs = S.Ω.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd
  refine ⟨_, .lam (tmpVar 0) (letTuple [tmpVar 1] (.var (tmpVar 0)) (.var (tmpVar 1)) 2),
    hstep₁.trans hstep₂, fun x => ?_, fun B hB => ?_, ?_, ?_⟩
  · simp [applyToAbsMutBorrowEnv, progVar_ne_backVar, progVar_ne_anonVar]
  · have hne : B.absId ≠ absId := fun hEq => hfab ⟨B, habs₁ ▸ hB, hEq⟩
    simp [applyToAbsMutBorrowEnv, mt backVar_inj.mp hne, (anonVar_ne_backVar u B.absId).symm]
  · dsimp [applyToAbsMutBorrowEnv, A]; rw [HLLCEnv.lookup?_set]
    simp [Val.activeLoansMutTyped, reconstructBorrowedVal, lookupLoanVarExpr, lookupLoanExpr]
  · refine IsIdentityClosureFor.of_letTuple_lam (A := A) rfl (tmpVar 0) [tmpVar 1]
      (.var (tmpVar 1)) 2 rfl
      (fun x hx j hj hE => by simp at hx; subst hx; have := tmpVar_inj.mp hE; omega)
      rfl (fun j hj => beq_false_of_ne (fun hE => by have := tmpVar_inj.mp hE; omega))
      (fun lvs hlvs => ?_)
    cases hlvs with
    | cons _ htl =>
      cases htl
      simp [HLLCEnv.setList, mkTupleVal, Expr.substMany_var]
      exact .val (.val 0 _)

private theorem frame_sharedBorrow_single_hllc {S : EnvState} {Ω₁ : State} {h_loan h : Hole}
    {ℓ₀ ℓ₁ : Loan} {v_shr : Val} {σ₁ : SymId} {τ : Ty} {absId : AbsId} {regions : List RegionVar}
    (hloan : S.lookup h_loan = some (.loanShr ℓ₀ v_shr))
    (hplain : v_shr.isPlainVal = Bool.true)
    (hlook : S.lookup h = some (.borrowShr ℓ₀ τ))
    (hnotAbs : h.insideAbs = Bool.false)
    (hfl : S.FreshLoan ℓ₁) (hfs : S.FreshSym σ₁) (hfab : S.FreshAbsId absId)
    (hupd : S.Ω.update h (.borrowShr ℓ₁ τ) = some Ω₁)
    (hsize : v_shr.sizeof = τ.sizeof) (hty : v_shr.ty = τ)
    (huniq_loan : h_loan.UniqueAbsIn S.Ω) :
    let A : RegionAbs :=
      { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ₁ (.sym σ₁ τ)] }
    ∃ ρ' f,
      StateRelEnv S { Ω := Ω₁.pushAbs A, ρ := ρ' } ∧
      (∀ x : Var, ρ'.lookup? (progVar x) = S.ρ.lookup? (progVar x)) ∧
      (∀ B ∈ S.Ω.abs, ρ'.lookup? (backVar B.absId) = S.ρ.lookup? (backVar B.absId)) ∧
      ρ'.lookup? (backVar A.absId) = some f ∧
      IsIdentityClosureFor A f := by
  intro A
  have hpart : SharedReborrowVal S.Ω v_shr v_shr (.sym σ₁ τ) [] :=
    SharedReborrowVal.sym hplain hfs hsize hty
  have hupd_self : S.Ω.update h_loan (.loanShr ℓ₀ v_shr) = some S.Ω :=
    State.update_self_of_lookup_uniqueAbsIn huniq_loan hloan
  have hrew : RewriteBorrowShr ℓ₀ ℓ₁ S.Ω Ω₁ :=
    RewriteBorrowShr.step (.refl S.Ω) hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
  have hno_bs : ∀ ℓ, v_shr.containsBorrowShrRes ℓ = Bool.false := fun ℓ => by
    clear hloan hsize hty hpart hupd_self
    induction v_shr <;> simp_all [Val.isPlainVal, Val.containsBorrowShrRes]
  have hnil : v_shr.allLoansShr = [] := by
    clear hloan hsize hty hpart hupd_self hno_bs
    induction v_shr <;> simp_all [Val.isPlainVal, Val.allLoansShr]
  obtain ⟨hv?, heval⟩ := EvalHoleOrVal.exists S.ρ h_loan v_shr (fun ℓ hc => by rw [hno_bs ℓ] at hc; cases hc)
  have hstep := StateRelEnv.reborrowSharedBorrow (regions := regions)
    hloan hpart hfl hfab hupd_self hrew heval
    (hnil ▸ List.nodup_nil) (by intro _ _ ℓ' hm; rw [hnil] at hm; nomatch hm) huniq_loan
  rw [hty] at hstep
  refine ⟨_, _, hstep, fun x => ?_, fun B hB => ?_, by simp [A], IsIdentityClosureFor.unit_lam (tmpVar 0) rfl rfl⟩
  · simp only [HLLCEnv.lookup?_set, progVar_ne_backVar, ↓reduceIte]
    cases hv? <;> simp [bindValSymsOptEnv, bindValSymsEnv, progVar_ne_symVar]
  · have hne : B.absId ≠ absId := fun hEq => hfab ⟨B, hB, hEq⟩
    simp only [HLLCEnv.lookup?_set, mt backVar_inj.mp hne, ↓reduceIte]
    cases hv? <;> simp [bindValSymsOptEnv, bindValSymsEnv, (symVar_ne_backVar σ₁ B.absId).symm]

theorem FrameParamRel.lift_env {Ω₁ Ω₂ : State} (hrel : FrameParamRel Ω₁ Ω₂)
    {ρ₁ : HLLCEnv} (hwf : ({ Ω := Ω₁, ρ := ρ₁ } : EnvState).WF) :
    ∃ (ρ₂ : HLLCEnv) (As_new : List RegionAbs),
      StateRelEnv { Ω := Ω₁, ρ := ρ₁ } { Ω := Ω₂, ρ := ρ₂ } ∧
      Ω₂.abs = Ω₁.abs ++ As_new ∧
      (∀ x : Var, ρ₂.lookup? (progVar x) = ρ₁.lookup? (progVar x)) ∧
      (∀ B ∈ Ω₁.abs, ρ₂.lookup? (backVar B.absId) = ρ₁.lookup? (backVar B.absId)) ∧
      (∀ A ∈ As_new, ∃ f, ρ₂.lookup? (backVar A.absId) = some f ∧ IsIdentityClosureFor A f) := by
  induction hrel generalizing ρ₁ with
  | refl Ω =>
    exact ⟨ρ₁, [], .refl _, by simp, fun _ => rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨ρ_m, As₁, hr₁, habs₁, hp₁, hb₁, hi₁⟩ := ih₁ hwf
    obtain ⟨ρ₂, As₂, hr₂, habs₂, hp₂, hb₂, hi₂⟩ := ih₂ (hr₁.preserves_wf hwf)
    refine ⟨ρ₂, As₁ ++ As₂, hr₁.trans hr₂, by rw [habs₂, habs₁, List.append_assoc],
      fun x => (hp₂ x).trans (hp₁ x),
      fun B hB => (hb₂ B (by rw [habs₁]; exact List.mem_append_left _ hB)).trans (hb₁ B hB),
      fun A hA => ?_⟩
    rcases List.mem_append.mp hA with h₁ | h₂
    · obtain ⟨f, hf, hif⟩ := hi₁ A h₁
      exact ⟨f, (hb₂ A (by rw [habs₁]; exact List.mem_append_right _ h₁)).trans hf, hif⟩
    · exact hi₂ A h₂
  | @toSymbolic Ω_l Ω_r h v σ τ hnotAbs hlook hplain hfresh hupd hsize hty huniq =>
    obtain ⟨hv, hev⟩ := EvalVal.exists_some_of_isPlainVal Ω_l hplain (fun σ' hmem =>
      hwf.sym_bound σ' (fun hf => hf (EnvState.containsSym_of_lookup hlook
        (Val.containsSym_iff_mem_allSyms.mpr hmem))))
    have hstep := StateRelEnv.toSymbolic (S_l := { Ω := Ω_l, ρ := ρ₁ })
      hlook hplain hfresh hupd hev hsize hty huniq
    refine ⟨ρ₁.set (symVar σ) hv, [], hstep,
      by simp [State.update_abs_eq_of_not_insideAbs hnotAbs hupd],
      fun x => by simp [progVar_ne_symVar],
      fun B _ => by simp [(symVar_ne_backVar σ B.absId).symm],
      fun _ h => nomatch h⟩
  | @mutBorrow Ω Ω_a Ω_b Ω_c h ℓ₀ ℓ_ext ℓ_in v₀ σ_in τ u₁ u₂ absId_reb absId_in r_reb r_in
      hlook hnotAbs hplain hsize hty hfl₁ hupd₁ hfa₁ hfab₁ hfl₂ hupd₂ hfa₂ hfab₂ hfs₂ hupd₃ hsf =>
    obtain ⟨ρ_a, f_a, hr₁, hp₁, hb₁, hl_a, hi_a⟩ :=
      frame_mutBorrow_single_hllc (S := { Ω := Ω, ρ := ρ₁ }) (regions := r_reb)
        hlook hnotAbs hplain hsf hsize hty hfl₁ hupd₁ hfa₁ hfab₁
    let A_reb : RegionAbs := { absId := absId_reb, regions := r_reb, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_ext τ] }
    let A_in : RegionAbs := { absId := absId_in, regions := r_in, vals := [.borrowMut ℓ_ext (.ignored τ), .loanMut ℓ_in τ] }
    have hlook₂ : (Ω_a.pushAbs A_reb).lookup h = some (.borrowMut ℓ_ext v₀) := by
      rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
          State.lookup_self_of_update_not_insideAbs hnotAbs hlook hupd₁]
    obtain ⟨ρ_b, f_b, hr₂, hp₂, hb₂, hl_b, hi_b⟩ :=
      frame_mutBorrow_single_hllc (S := { Ω := Ω_a.pushAbs A_reb, ρ := ρ_a }) (regions := r_in)
        hlook₂ hnotAbs hplain hsf hsize hty hfl₂ hupd₂ hfa₂ hfab₂
    have hlook₃ : (Ω_b.pushAbs A_in).lookup (.step h .borrowMut) = some v₀ := by
      have hh : (Ω_b.pushAbs A_in).lookup h = some (.borrowMut ℓ_in v₀) := by
        rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
            State.lookup_self_of_update_not_insideAbs hnotAbs hlook₂ hupd₂]
      simp [State.lookup, hh]
    obtain ⟨hv₀, hev₀⟩ := EvalVal.exists_some_of_isPlainVal (Ω_b.pushAbs A_in) hplain (fun σ' hm => by
      have hc := Val.containsSym_iff_mem_allSyms.mpr hm
      rw [Val.containsSym_eq_false_of_isSymFree hsf σ'] at hc; cases hc)
    have hr₃ := StateRelEnv.toSymbolic (S_l := { Ω := Ω_b.pushAbs A_in, ρ := ρ_b })
      hlook₃ hplain hfs₂ hupd₃ hev₀ hsize hty
      (Hole.uniqueAbsIn_of_insideAbs_false (by simpa [Hole.insideAbs] using hnotAbs))
    have habs_a := State.update_abs_eq_of_not_insideAbs hnotAbs hupd₁
    have habs_b := State.update_abs_eq_of_not_insideAbs hnotAbs hupd₂
    have habs_c := State.update_abs_eq_of_not_insideAbs (by simpa [Hole.insideAbs] using hnotAbs) hupd₃
    refine ⟨ρ_b.set (symVar σ_in) hv₀, [A_reb, A_in], (hr₁.trans hr₂).trans hr₃,
      by simp [habs_c, State.pushAbs, habs_b, habs_a, A_reb, A_in],
      fun x => by simp [progVar_ne_symVar, hp₂, hp₁],
      fun B hB => by
        simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar σ_in B.absId).symm, ↓reduceIte]
        exact (hb₂ B (by simp [State.pushAbs, habs_a, hB])).trans (hb₁ B hB),
      fun A hA => ?_⟩
    rcases List.mem_cons.mp hA with rfl | hA'
    · refine ⟨f_a, ?_, hi_a⟩
      simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar σ_in A_reb.absId).symm, ↓reduceIte]
      exact (hb₂ A_reb (by simp [State.pushAbs])).trans hl_a
    · obtain rfl := List.mem_singleton.mp hA'
      refine ⟨f_b, ?_, hi_b⟩
      simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar σ_in A_in.absId).symm, ↓reduceIte]
      exact hl_b
  | @sharedBorrow Ω Ω_a Ω_b h_loan h ℓ₀ ℓ_ext ℓ_in v_shr σ_ext σ_in τ absId_reb absId_in r_reb r_in
      hloan hplain hlook hnotAbs hsize hty hfl₁ hfs₁ hfab₁ hupd₁ hfl₂ hfs₂ hfab₂ hupd₂ huniq_loan =>
    obtain ⟨ρ_a, f_a, hr₁, hp₁, hb₁, hl_a, hi_a⟩ :=
      frame_sharedBorrow_single_hllc (S := { Ω := Ω, ρ := ρ₁ }) (regions := r_reb)
        hloan hplain hlook hnotAbs hfl₁ hfs₁ hfab₁ hupd₁ hsize hty huniq_loan
    let A_reb : RegionAbs := { absId := absId_reb, regions := r_reb, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ_ext (.sym σ_ext τ)] }
    let A_in : RegionAbs := { absId := absId_in, regions := r_in, vals := [.borrowShr ℓ_ext τ, .loanShr ℓ_in (.sym σ_in τ)] }
    have habs_a := State.update_abs_eq_of_not_insideAbs hnotAbs hupd₁
    have hfab₁' : Ω_a.FreshAbsId absId_reb := fun ⟨B, hB, hE⟩ => hfab₁ ⟨B, habs_a ▸ hB, hE⟩
    have hfind_reb : (Ω_a.pushAbs A_reb).findAbs? absId_reb = some A_reb :=
      State.findAbs?_pushAbs_self hfab₁'
    have hloan₂ : (Ω_a.pushAbs A_reb).lookup (.abs absId_reb 1) = some (.loanShr ℓ_ext (.sym σ_ext τ)) := by
      simp [State.lookup, hfind_reb, A_reb]
    have hlook₂ : (Ω_a.pushAbs A_reb).lookup h = some (.borrowShr ℓ_ext τ) := by
      rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs,
          State.lookup_self_of_update_not_insideAbs hnotAbs hlook hupd₁]
    obtain ⟨ρ_b, f_b, hr₂, hp₂, hb₂, hl_b, hi_b⟩ :=
      frame_sharedBorrow_single_hllc (S := { Ω := Ω_a.pushAbs A_reb, ρ := ρ_a }) (regions := r_in)
        hloan₂ rfl hlook₂ hnotAbs hfl₂ hfs₂ hfab₂ hupd₂ rfl rfl
        (State.UniqueAbsAt.pushAbs_of_freshAbsId (A := A_reb) hfab₁')
    have habs_b := State.update_abs_eq_of_not_insideAbs hnotAbs hupd₂
    refine ⟨ρ_b, [A_reb, A_in], hr₁.trans hr₂,
      by simp [State.pushAbs, habs_b, habs_a, A_reb, A_in],
      fun x => (hp₂ x).trans (hp₁ x),
      fun B hB => (hb₂ B (by simp [State.pushAbs, habs_a, hB])).trans (hb₁ B hB),
      fun A hA => ?_⟩
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact ⟨f_a, (hb₂ A_reb (by simp [State.pushAbs])).trans hl_a, hi_a⟩
    · obtain rfl := List.mem_singleton.mp hA'
      exact ⟨f_b, hl_b, hi_b⟩

end LeanDev.LLBCSharp
