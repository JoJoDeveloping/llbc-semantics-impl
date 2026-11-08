import LeanDev.LLBCSharp.Reorg.Preservation
import LeanDev.LLBCSharp.CallFraming.IfSymbolic
import LeanDev.LLBCSharp.CallFraming.MatchSymbolic
import LeanDev.LLBCSharp.CallFraming.CallSymbolic

namespace LeanDev.LLBCSharp

/-! ## 5. Inductive Forward Simulation (`LLBC# → LLBC+ → LLBC`, Lemma D.5 & Theorem 4.1) -/

private theorem Val.containsSymWithTy_false_of_isConcrete {v : Val}
    (hc : v.isConcrete = Bool.true) (σ : SymId) (τ : Ty) :
    v.containsSymWithTy σ τ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
  | sym _ _ => simp [Val.isConcrete] at hc
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih (by simpa [Val.isConcrete] using hc)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isConcrete, Bool.and_eq_true] at hc
    simp [Val.containsSymWithTy, ih₀ hc.1, ih₁ hc.2]

private theorem EnvState.SemWF.of_isConcrete_wf {S : EnvState} (prog : HLLC.Prog)
    (hc : S.isConcrete) (hwf : S.WF) : S.SemWF prog where
  wf := hwf
  sym_wt σ τ hs := by
    rcases hs with ⟨id, v, hg, hcon⟩ | ⟨A, hA, _⟩
    · rw [Val.containsSymWithTy_false_of_isConcrete (hc.2 id v hg) σ τ] at hcon; cases hcon
    · rw [hc.1] at hA; cases hA
  abs_wt A hA := by rw [hc.1] at hA; cases hA

private def LoopContMemSpec (prog : Prog) (prog_hllc : HLLC.Prog) (s : Stmt)
    (S : List (Outcome × State)) (r₀ : Outcome) (Ω₁_r : State) : Prop :=
  (r₀ = .brk 0 ∧ (.unit, Ω₁_r) ∈ S) ∨
  (∃ i, r₀ = .brk (i + 1) ∧ (.brk i, Ω₁_r) ∈ S) ∨
  (r₀ = .cont 0 ∧ ∃ S_loop K_loop e_loop,
    SymEvalStmtHLLC prog prog_hllc Ω₁_r (.loop s) S_loop K_loop e_loop ∧
    ∀ res ∈ S_loop, res ∈ S) ∨
  (∃ i, r₀ = .cont (i + 1) ∧ (.cont i, Ω₁_r) ∈ S) ∨
  (r₀ = .panic ∧ (.panic, Ω₁_r) ∈ S) ∨
  (r₀ = .ret ∧ (.ret, Ω₁_r) ∈ S)

private theorem LoopContMemSpec.mono {prog : Prog} {prog_hllc : HLLC.Prog} {s : Stmt}
    {S₁ S₂ : List (Outcome × State)} {r₀ : Outcome} {Ω₁_r : State}
    (h : LoopContMemSpec prog prog_hllc s S₁ r₀ Ω₁_r)
    (hsub : ∀ res ∈ S₁, res ∈ S₂) :
    LoopContMemSpec prog prog_hllc s S₂ r₀ Ω₁_r := by
  rcases h with ⟨h₁, h₂⟩ | ⟨i, h₁, h₂⟩ | ⟨h₁, S_loop, K_loop, e_loop, h₂, h₃⟩ |
    ⟨i, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁, hsub _ h₂⟩
  · exact Or.inr (Or.inl ⟨i, h₁, hsub _ h₂⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h₁, S_loop, K_loop, e_loop, h₂, fun res hr => hsub _ (h₃ res hr)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h₁, hsub _ h₂⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁, hsub _ h₂⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, hsub _ h₂⟩))))

/-- Branch lookup lemma for `SymEvalLoopContHLLC`: every branch `(r₀, Ω₁_r) ∈ S_body` is handled
    by the corresponding loop continuation rule in `SymEvalLoopContHLLC prog prog_hllc S_body s S K K_exit`. -/
theorem SymEvalLoopContHLLC.mem_cases {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_body S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr}
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_body s S K K_exit)
    {r₀ : Outcome} {Ω₁_r : State} (hmem : (r₀, Ω₁_r) ∈ S_body) :
    LoopContMemSpec prog prog_hllc s S r₀ Ω₁_r := by
  induction S_body generalizing S K K_exit with
  | nil => nomatch hmem
  | cons hd rest ih =>
    cases hcont with
    | consBreakInner hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd; exact Or.inl ⟨rfl, List.mem_cons_self⟩
      · exact (ih hrest htl).mono (fun _ h => List.mem_cons_of_mem _ h)
    | consBreakOuter hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd; exact Or.inr (Or.inl ⟨_, rfl, List.mem_cons_self⟩)
      · exact (ih hrest htl).mono (fun _ h => List.mem_cons_of_mem _ h)
    | consContinueInner hloop hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd; exact Or.inr (Or.inr (Or.inl ⟨rfl, _, _, _, hloop, fun _ hr => List.mem_append_left _ hr⟩))
      · exact (ih hrest htl).mono (fun _ h => List.mem_append_right _ h)
    | consContinueOuter hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, List.mem_cons_self⟩)))
      · exact (ih hrest htl).mono (fun _ h => List.mem_cons_of_mem _ h)
    | consPanic hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_cons_self⟩))))
      · exact (ih hrest htl).mono (fun _ h => List.mem_cons_of_mem _ h)
    | consReturn hrest =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, List.mem_cons_self⟩))))
      · exact (ih hrest htl).mono (fun _ h => List.mem_cons_of_mem _ h)

/-- Call-framed step-indexed outcome (`FramedSimStepOutcome`): matches `ih_fuel` in `callSymbolic_preserves`. -/
def FramedSimStepOutcome (prog : Prog) (n : Nat) (S_l : EnvState)
    (Ω_f : State) (sub : IdSubst) (s : Stmt) (S : List (Outcome × State)) : Prop :=
  StepEvalStmtEnv .llbcPlus prog n S_l s .div ∨
  (∃ S₁_l, StepEvalStmtEnv .llbcPlus prog n S_l s (.done .panic S₁_l)) ∨
  (∃ r S₁_l Ω', r ≠ .panic ∧ (r, Ω') ∈ S ∧
    StepEvalStmtEnv .llbcPlus prog n S_l s (.done r S₁_l) ∧
    FramedRelEnv S₁_l Ω_f sub Ω')

theorem FramedSimStepOutcome.mono_branches {prog : Prog} {n : Nat} {S_l : EnvState}
    {Ω_f : State} {sub : IdSubst} {s : Stmt} {S₁ S₂ : List (Outcome × State)}
    (h : FramedSimStepOutcome prog n S_l Ω_f sub s S₁)
    (hsub : ∀ res ∈ S₁, res ∈ S₂) :
    FramedSimStepOutcome prog n S_l Ω_f sub s S₂ := by
  rcases h with hdiv | hpanic | ⟨r, S₁_l, Ω', hr, hmem, heval, hrel⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl hpanic)
  · exact Or.inr (Or.inr ⟨r, S₁_l, Ω', hr, hsub (r, Ω') hmem, heval, hrel⟩)

theorem FramedSimStepOutcome.of_reorgStar {prog : Prog} {k : Nat} {S₀_l S₁_l : EnvState}
    {Ω_f : State} {sub : IdSubst} {s : Stmt} {S : List (Outcome × State)}
    (hreorg : ReorgStarEnv .llbcPlus S₀_l S₁_l)
    (h : FramedSimStepOutcome prog (k + 1) S₁_l Ω_f sub s S) :
    FramedSimStepOutcome prog (k + 1) S₀_l Ω_f sub s S := by
  rcases h with hdiv | ⟨S₂_l, hpanic⟩ | ⟨r, S₂_l, Ω', hr, hmem, heval, hrel⟩
  · exact Or.inl (hdiv.reorgStar hreorg)
  · exact Or.inr (Or.inl ⟨S₂_l, hpanic.reorgStar hreorg⟩)
  · exact Or.inr (Or.inr ⟨r, S₂_l, Ω', hr, hmem, heval.reorgStar hreorg, hrel⟩)

/-- Lift a call-framed `ReorgHLLCM` step `Ω₀ → Ω₁` onto any `SemWF` bundled state `S` with
    `S.Ω = Ω_f ∪ Ω₀[sub]`, producing a bundled `ReorgEnv` step to `Ω_f ∪ Ω₁[sub]`. -/
private theorem ReorgHLLCM.exists_reorgEnv_of_callFrame
    {sub : IdSubst} {Ω_init Ω_f Ω₀ Ω₁ : State} {m : SymMode} {e₁ e₀ : HLLC.Expr}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hreorg : ReorgHLLCM m Ω₀ Ω₁ e₁ e₀)
    (hdom : ∀ x : Var, Ω₀ (.var x) = Option.none ↔ Ω_init (.var x) = Option.none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀)
    {S : EnvState} (hΩ : S.Ω = Ω_f.union (Ω₀.applySubst sub)) (hsem : S.SemWF []) :
    ∃ ρ', ReorgEnv m S (S.stepTo (Ω_f.union (Ω₁.applySubst sub)) ρ') := by
  have hinj := hcall.inj
  induction hreorg generalizing S with
  | @endMutBorrow Ω Ω_mid Ω' h_loan h_borrow ℓ τ v _ hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty =>
    rcases S with ⟨Ω_S, ρ_S⟩; dsimp only at hΩ; subst hΩ
    have hdisj := hcall.disjoint hdom
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hbor_sub := State.lookup_applySubst_of_eq hinj hbor
    have hbor_u : ({ Ω := Ω_f.union (Ω.applySubst sub), ρ := ρ_S } : EnvState).lookup (h_borrow.applySubst sub) =
        some (.borrowMut (sub.loan ℓ) (v.applySubst sub)) :=
      State.lookup_union_right hdisj hbor_sub
    obtain ⟨ρ', happly⟩ := ApplyReorgEndMutEnv.exists_of_wf hsem.wf
      (Ω_f.union (Ω'.applySubst sub)) (h_loan.applySubst sub) τ hbor_u
    exact ⟨ρ', ReorgEnv.endMutBorrow (State.lookup_union_right hdisj hloan_sub) hbor_u
      (by simpa using hnotInBor) (by simpa using hnotInAbs) (by simpa using hvalid)
      (by simpa [Val.applySubst, Val.applySubst_ty] using State.update_union_right hdisj hbor_sub (State.update_applySubst hinj hupd₁))
      (State.update_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hloan_sub) (State.update_applySubst hinj hupd₂))
      happly (by simpa using hsize) (by simpa using hplain_abs)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame hcall huniq)
      (by simpa [stateValTy_eq, Val.applySubst_ty] using hty)⟩
  | @endSharedReservedBorrow Ω Ω' h h_loan ℓ v v' _ hlook hv hnotInBor hnotInAbs hloan hupd =>
    rcases S with ⟨Ω_S, ρ_S⟩; dsimp only at hΩ; subst hΩ
    have hdisj := hcall.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hv' : ∃ τ_b, v.applySubst sub = .borrowShr (sub.loan ℓ) τ_b ∨
        v.applySubst sub = .borrowRes (sub.loan ℓ) τ_b := by
      obtain ⟨τ_b, rfl | rfl⟩ := hv
      · exact ⟨τ_b, .inl rfl⟩
      · exact ⟨τ_b, .inr rfl⟩
    exact ⟨ρ_S, ReorgEnv.endSharedReservedBorrow (State.lookup_union_right hdisj hlook_sub) hv'
      (by simpa using hnotInBor) (by simpa using hnotInAbs)
      (State.lookup_union_right hdisj (State.lookup_applySubst_of_eq hinj hloan))
      (by simpa [Val.applySubst, Val.applySubst_ty] using State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd))⟩
  | @endSharedLoan Ω Ω' h ℓ v _ hlook hnoBor hupd hfres_abs huniq =>
    rcases S with ⟨Ω_S, ρ_S⟩; dsimp only at hΩ; subst hΩ
    have hdisj := hcall.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hfl_f := CallFrameSubst.freshLoan_of_lookup_loanShr_exact hcall hinv hlook
    have hnoBor_u := State.not_containsBorrowShrRes_union
      (State.not_containsBorrowShrRes_of_freshLoan hfl_f)
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
    exact ⟨ρ_S, ReorgEnv.endSharedLoan (State.lookup_union_right hdisj hlook_sub) hnoBor_u
      (State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd))
      (fun hin => State.FreshLoan.union hfl_f ((hfres_abs (by simpa using hin)).applySubst hinj))
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame hcall huniq)⟩
  | @activateReserved Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v _ hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty =>
    rcases S with ⟨Ω_S, ρ_S⟩; dsimp only at hΩ; subst hΩ
    have hdisj := hcall.disjoint hdom
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hbor_sub := State.lookup_applySubst_of_eq hinj hbor
    have hdisj_loan := Hole.DisjointFrom.of_lookup_right hdisj hloan_sub
    have hfl_f := CallFrameSubst.freshLoan_of_lookup_loanShr_exact hcall hinv hloan
    obtain ⟨ρ', _, hstep⟩ := ReorgEnv.exists_activateReserved_of_wf (m := m) hsem.wf
      (State.lookup_union_right hdisj hloan_sub) (State.lookup_union_right hdisj hbor_sub)
      (by simpa using hloanNotAbs) (by simpa using hborNotAbs)
      (by simpa using hvalid) (by simpa using hnotInShr)
      (State.update_union_right hdisj hbor_sub (State.update_applySubst hinj hclear₁))
      (State.update_union_right_of_disjointFrom hdisj_loan (State.update_applySubst hinj hclear₂))
      (State.FreshLoan.union hfl_f (hnoLoan.applySubst hinj))
      (State.update_union_right hdisj hbor_sub (State.update_applySubst hinj hupd₁))
      (State.update_union_right_of_disjointFrom hdisj_loan (State.update_applySubst hinj hupd₂))
      (by simpa using hsize) (by simpa [stateValTy_eq, Val.applySubst_ty] using hty)
    exact ⟨ρ', hstep⟩
  | @expandPair Ω Ω' h σ σ₀ σ₁ τ₀ τ₁ _ hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    rcases S with ⟨Ω_S, ρ_S⟩; dsimp only at hΩ; subst hΩ
    have hdisj := hcall.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    obtain ⟨hv_p, hlook_ρ, hwt_p⟩ := hsem.sym_wt (sub.sym σ) (.pair τ₀ τ₁)
      (State.containsSymWithTy_of_lookup hlook_u (by simp [Val.applySubst, Val.containsSymWithTy]))
    cases hwt_p with
    | pair _ _ =>
      exact ⟨_, ReorgEnv.expandPair hm hlook_u hlook_ρ
        (State.FreshSym.union (hcall.freshSym σ₀) (hfresh₀.applySubst hinj))
        (State.FreshSym.union (hcall.freshSym σ₁) (hfresh₁.applySubst hinj))
        (fun heq => hne (hinj.sym heq))
        (State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd))
        (Hole.uniqueAbsIn_frame_applySubst_of_callFrame hcall huniq)⟩
  | @endAbstraction Ω Ω' A pairs shrPairs _ _ hm hA hrel _ huniq =>
    rcases S with ⟨Ω_S, ρ_S⟩; dsimp only at hΩ; subst hΩ
    have hA_u : ({ Ω := Ω_f.union (Ω.applySubst sub), ρ := ρ_S } : EnvState).findAbs? (A.applySubst sub).absId =
        some (A.applySubst sub) := by
      simp [EnvState.findAbs?, RegionAbs.applySubst_absId,
        State.findAbs?_union_right (hcall.freshAbsId A.absId), State.findAbs?_applySubst hinj.absId, hA]
    have hrel_u := hrel.frame_applySubst_of_callFrame hcall
    rw [State.applySubst_removeAbs hinj.absId, ← State.union_removeAbs_right (hcall.freshAbsId A.absId),
      ← RegionAbs.applySubst_absId, ← RegionAbs.applySubst_vals] at hrel_u
    obtain ⟨ρ', happly⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hsem.wf hA_u hrel_u
    have huniq_u : ({ Ω := Ω_f.union (Ω.applySubst sub), ρ := ρ_S } : EnvState).UniqueAbsAt (A.applySubst sub).absId := by
      simpa [EnvState.UniqueAbsAt, RegionAbs.applySubst_absId,
        State.uniqueAbsAt_union_right (hcall.freshAbsId A.absId)] using
        (State.uniqueAbsAt_applySubst hinj Ω A.absId).mpr huniq
    exact ⟨ρ', ReorgEnv.endAbstraction hm hA_u hrel_u happly huniq_u⟩
  | seq h₁ _ ih₁ ih₂ =>
    obtain ⟨ρ₁, h₁_env⟩ := ih₁ hdom hinv hΩ hsem
    obtain ⟨ρ₂, h₂_env⟩ := ih₂ (S := S.stepTo _ ρ₁) (fun x => (h₁.var_none_iff x).trans (hdom x))
      (fun ℓ hnot => ExtBorrowInv.of_reorgHLLCM h₁ (hinv ℓ hnot)) rfl (h₁_env.preserves_semWF hsem)
    exact ⟨ρ₂, ReorgEnv.seq h₁_env h₂_env⟩
  | none =>
    exact ⟨S.ρ, hΩ ▸ ReorgEnv.none⟩

/-- Total existence of `ApplyAssignWriteEnv` after evaluating an rvalue `EvalRvalEnv` from a `WF` state. -/
private theorem ApplyAssignWriteEnv.exists_of_evalRval
    {m : SymMode} {S₀ S' : EnvState} {Ω'' : State} {p : Place} {rv : Rval}
    {h : Hole} {v v_p : Val} {u : Unnamed}
    (hS₀ : S₀.WF) (hrv : EvalRvalEnv m S₀ rv v S')
    (hres : ResolvePlace S'.Ω .mut p h) (hlook : S'.Ω.lookup h = some v_p)
    (hupd : S'.Ω.update h v = some Ω'') (hfresh : Ω'' (.unnamed u) = none) :
    ∃ ρ', ApplyAssignWriteEnv S'.Ω Ω'' p h v_p u S'.ρ ρ' := by
  obtain ⟨hS', _⟩ := hrv.evalVal_some hS₀
  have hfresh₁ : S'.Ω (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
  have hwf₁ : (S'.Ω.set (.unnamed u) v).WF :=
    (EvalRval.preserves_wf hS₀.wf_Ω hrv.toEvalRval).2 (.unnamed u) hfresh₁
  have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
  have hnotShr := hres.insideSharedValue_false_of_ne_imm (by decide)
  have hno_shr := hrv.toEvalRval.no_loanShr_and_clean.1
  have hWF_fin : (Ω''.set (.unnamed u) v_p).WF :=
    State.WF.of_assign_write hwf₁ hlook hupd hfresh
      (Or.inr (ResolvePlace.ne_step_loanShr_of_mut hres)) hnotAbs hnotShr
  obtain ⟨hu_fin, _, hf_eq⟩ := assign_write_loanShr hS'.wf_Ω.allUniqueAbs hS'.uniqueLoanShr
    hS'.loanShrClean hlook hupd hfresh hnotShr
    (fun ℓ => Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_shr ℓ))
    (Val.badLoanShrClean_eq_zero_of_no_loanShr hno_shr)
  have href_ex : ∀ ρ_in : HLLCEnv, (∀ σ, ρ_in.lookup? (symVar σ) = S'.ρ.lookup? (symVar σ)) →
      ∃ ρ', RefreshIdentEnv (Ω''.set (.unnamed u) v_p) (.var p.rootVar) ρ_in ρ' :=
    fun ρ_in hsym => RefreshIdentEnv.exists _ _ ρ_in (fun w hw _ =>
      EvalValWithPrev.exists ρ_in w _ (fun ℓ hc => by
        have hbor := containsBorrowShrRes_of_lookup (h := .id (.var p.rootVar)) hw hc
        obtain ⟨z, hf₂⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hu_fin ℓ)
          (hWF_fin.borrowShrResHasLoan ℓ hbor)
        obtain ⟨hv_z, hev₁⟩ := hS'.evalVal_of_findSharedLoanVal? ((hf_eq ℓ).symm.trans hf₂)
        exact ⟨z, some hv_z, hf₂, (hev₁.congr_findSharedLoanVal?_eq hf_eq).congr_sym_all hsym⟩))
  cases hb : v_p.isBot with
  | true =>
    obtain ⟨ρ', href⟩ := href_ex S'.ρ (fun _ => rfl)
    exact ⟨ρ', .isBot hb href⟩
  | false =>
    obtain ⟨hv_p?, hev_vp⟩ := hS'.exists_evalHoleOrVal h v_p
      (fun _ hc => containsBorrowShrRes_of_lookup hlook hc)
    obtain ⟨ρ', href⟩ := href_ex (S'.ρ.setOpt (anonVar u) hv_p?)
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne S'.ρ (anonVar_ne_symVar u σ).symm hv_p?)
    exact ⟨ρ', .notBot hb hev_vp href⟩

private theorem State.empty_union_left (Ω : State) : State.empty.union Ω = Ω :=
  State.ext (fun i => State.union_apply_of_left_none (State.empty_apply i)) rfl

private theorem State.empty_not_contains {P : Val → Bool} {Q : RegionAbs → Bool} :
    ¬ ((∃ id v, State.empty id = some v ∧ P v = true) ∨ (∃ A ∈ State.empty.abs, Q A = true)) := by
  rintro (⟨id, _, hg, _⟩ | ⟨_, hm, _⟩)
  · rw [State.empty_apply] at hg; cases hg
  · simp [State.empty] at hm

private theorem CallFrameSubst.id_empty (Ω_init : State) :
    CallFrameSubst IdSubst.idSubst Ω_init State.empty where
  inj := IdSubst.Injective.idSubst
  var_eq := rfl
  freshSym _ := State.empty_not_contains
  freshAbsId _ := by rintro ⟨_, hm, _⟩; simp [State.empty] at hm
  freshUnnamed _ := rfl
  disj_var _ := .inl rfl
  extBorrow _ hnf := False.elim (hnf State.empty_not_contains)
  noLoanShr_f_of_borrowMut _ _ := State.empty_not_contains
  noLoanMut_f_of_borrowShrRes _ _ := State.empty_not_contains
  noBorrowMut_f _ _ := State.empty_not_contains
  noBorrowShrRes_f_of_borrowMut _ _ := State.empty_not_contains

/-! ### Single-Step Preservation Helpers for `forward_simulation_framed`

Concrete preservation via `ReorgEnv.preserves_rel`, `EvalOpEnv.preserves_rel`,
`ReadPlace.matchBranch_preserves_rel`, `ReadPlace.copy_preserves_rel`, `EvalRvalEnv.preserves_rel`,
and `AssignWriteEnv.preserves_rel`, and symbolic branching via `ifSymbolic_preserves` and
`matchSymbolic_preserves`, repackaged in the shape consumed by `forward_simulation_framed`. -/

private theorem sim_reorg_preserves {S_l S_r S₁_r : EnvState}
    (hS_l : S_l.isConcrete) (hS_wf : S_l.WF) (hrel : StateRelEnv S_l S_r)
    (hreorg_r : ReorgEnv .llbcSharp S_r S₁_r) :
    ∃ S₁_l, ReorgStarEnv .llbcPlus S_l S₁_l ∧ StateRelEnv S₁_l S₁_r := by
  obtain ⟨S₁_l, hreorg_l, hrel₁⟩ :=
    ReorgEnv.preserves_rel (.of_isConcrete_wf [] hS_l hS_wf) hrel (ReorgEnv.llbcPlus_iff_llbcSharp.mpr hreorg_r)
  exact ⟨S₁_l, .step hreorg_l (.refl S₁_l), hrel₁⟩

private theorem sim_ifTrue_preserves {S_l S_r S'_r : EnvState} {op : Operand}
    (hS_wf : S_l.WF) (hrel : StateRelEnv S_l S_r) (hcond : EvalOpEnv .llbcSharp S_r op .true S'_r) :
    ∃ S₁_l S'_l,
      ReorgStarEnv .llbcPlus S_l S₁_l ∧ EvalOpEnv .llbcPlus S₁_l op .true S'_l ∧ StateRelEnv S'_l S'_r := by
  obtain ⟨v_l, S'_l, hcond_l, hval_rel⟩ :=
    EvalOpEnv.preserves_rel hS_wf hrel (EvalOpEnv.llbcPlus_iff_llbcSharp.mpr hcond)
  obtain ⟨hS'_wf, _, hev_l⟩ := hcond_l.evalVal_some hS_wf
  obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv hS'_wf ⟨_, hev_l⟩
  exact ⟨S_l, S'_l, .refl S_l, hcond_l, hrel'⟩

private theorem sim_ifFalse_preserves {S_l S_r S'_r : EnvState} {op : Operand}
    (hS_wf : S_l.WF) (hrel : StateRelEnv S_l S_r) (hcond : EvalOpEnv .llbcSharp S_r op .false S'_r) :
    ∃ S₁_l S'_l,
      ReorgStarEnv .llbcPlus S_l S₁_l ∧ EvalOpEnv .llbcPlus S₁_l op .false S'_l ∧ StateRelEnv S'_l S'_r := by
  obtain ⟨v_l, S'_l, hcond_l, hval_rel⟩ :=
    EvalOpEnv.preserves_rel hS_wf hrel (EvalOpEnv.llbcPlus_iff_llbcSharp.mpr hcond)
  obtain ⟨hS'_wf, _, hev_l⟩ := hcond_l.evalVal_some hS_wf
  obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv hS'_wf ⟨_, hev_l⟩
  exact ⟨S_l, S'_l, .refl S_l, hcond_l, hrel'⟩

private theorem sim_ifSymbolic_preserves {S_l S_r S'_r : EnvState} {op : Operand} {v : Val} {σ : SymId}
    (hS_l : S_l.isConcrete) (hS_wf : S_l.WF) (hrel : StateRelEnv S_l S_r)
    (hcond : EvalOpEnv .llbcSharp S_r op v S'_r) (hsym : v.stripLoans = .sym σ .bool) :
    ∃ S₁_l S'_l,
      ReorgStarEnv .llbcPlus S_l S₁_l ∧
      ((EvalOpEnv .llbcPlus S₁_l op .true S'_l ∧ StateRelEnv S'_l (S'_r.substSymEnv σ .true)) ∨
       (EvalOpEnv .llbcPlus S₁_l op .false S'_l ∧ StateRelEnv S'_l (S'_r.substSymEnv σ .false))) := by
  obtain ⟨S₁_l, S'_l, hreorg_l, ⟨_, hcond_t, hrel_t⟩ | ⟨_, hcond_f, hrel_f⟩⟩ :=
    ifSymbolic_preserves hS_l hS_wf hrel hcond hsym
  · exact ⟨S₁_l, S'_l, hreorg_l, .inl ⟨hcond_t, hrel_t⟩⟩
  · exact ⟨S₁_l, S'_l, hreorg_l, .inr ⟨hcond_f, hrel_f⟩⟩

private theorem sim_matchSum_preserves {S_l S_r : EnvState} {p : Place} {s₀ s₁ s : Stmt} {v_r : Val}
    (hS_wf : S_l.WF) (hrel : StateRelEnv S_l S_r) (hread : ReadPlace S_r.Ω .imm p v_r)
    (hbranch : MatchBranch v_r s₀ s₁ s) :
    ∃ S₁_l v_l,
      ReorgStarEnv .llbcPlus S_l S₁_l ∧ ReadPlace S₁_l.Ω .imm p v_l ∧
      MatchBranch v_l s₀ s₁ s ∧ StateRelEnv S₁_l S_r := by
  obtain ⟨v_l, hread_l, hbranch_l⟩ := ReadPlace.matchBranch_preserves_rel hS_wf hrel hread hbranch
  exact ⟨S_l, v_l, .refl S_l, hread_l, hbranch_l, hrel⟩

private theorem sim_matchSymbolic_preserves {S_l S_r : EnvState} {p : Place} {v_r : Val}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
    (hS_l : S_l.isConcrete) (hS_wf : S_l.WF) (hrel : StateRelEnv S_l S_r)
    (hread : ReadPlace S_r.Ω .imm p v_r) (hsym : v_r.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : S_r.FreshSym σ₀) (hfresh₁ : S_r.FreshSym σ₁) :
    ∃ S₁_l v_l,
      ReorgStarEnv .llbcPlus S_l S₁_l ∧ ReadPlace S₁_l.Ω .imm p v_l ∧
      ((∃ hv₀, MatchBranch v_l s₀ s₁ s₀ ∧
          StateRelEnv S₁_l (S_r.substSymBindEnv σ (.left (.sym σ₀ τ₀) τ₁) σ₀ hv₀)) ∨
       (∃ hv₁, MatchBranch v_l s₀ s₁ s₁ ∧
          StateRelEnv S₁_l (S_r.substSymBindEnv σ (.right (.sym σ₁ τ₁) τ₀) σ₁ hv₁))) := by
  obtain ⟨S₁_l, v_l, hreorg_l, hread_l, ⟨hv₀, _, hbr₀, hrel₀⟩ | ⟨hv₁, _, hbr₁, hrel₁⟩⟩ :=
    matchSymbolic_preserves hS_l hS_wf hrel hread hsym hfresh₀ hfresh₁
  · exact ⟨S₁_l, v_l, hreorg_l, hread_l, .inl ⟨hv₀, hbr₀, hrel₀⟩⟩
  · exact ⟨S₁_l, v_l, hreorg_l, hread_l, .inr ⟨hv₁, hbr₁, hrel₁⟩⟩

private theorem sim_output_preserves {S_l S_r : EnvState} {p : Place} {v_r v'_r : Val} {ρ'_r : HLLCEnv}
    (hS_wf : S_l.WF) (hrel : StateRelEnv S_l S_r) (hread : ReadPlace S_r.Ω .imm p v_r)
    (hcopy : CopyValEnv .llbcSharp S_r v_r v'_r ρ'_r) :
    ∃ S₁_l v_l v'_l ρ'_l,
      ReorgStarEnv .llbcPlus S_l S₁_l ∧ ReadPlace S₁_l.Ω .imm p v_l ∧
      CopyValEnv .llbcPlus S₁_l v_l v'_l ρ'_l ∧ StateRelEnv S₁_l S_r := by
  obtain ⟨v_l, v'_l, ρ'_l, hread_l, hcopy_l, _⟩ :=
    ReadPlace.copy_preserves_rel hS_wf hrel hread (hcopy.mono_mode (fun _ => Or.inl rfl))
  exact ⟨S_l, v_l, v'_l, ρ'_l, .refl S_l, hread_l, hcopy_l, hrel⟩

private theorem sim_assign_preserves {S_l S_r S'_r : EnvState} {Ω''_r : State} {p : Place} {rv : Rval}
    {h_r : Hole} {v_r v_p_r : Val} {u_r : Unnamed} {ρ'_r : HLLCEnv}
    (hS_l : S_l.isConcrete) (hS_wf : S_l.WF) (hrel : StateRelEnv S_l S_r)
    (hrv : EvalRvalEnv .llbcSharp S_r rv v_r S'_r)
    (hres : ResolvePlace S'_r.Ω .mut p h_r) (hlook : S'_r.Ω.lookup h_r = some v_p_r)
    (hoverwrite : v_p_r.canOverwriteInAssign = Bool.true) (hupd : S'_r.Ω.update h_r v_r = some Ω''_r)
    (hfresh : Ω''_r (.unnamed u_r) = none)
    (hwrite : ApplyAssignWriteEnv S'_r.Ω Ω''_r p h_r v_p_r u_r S'_r.ρ ρ'_r)
    (hsize_p : v_p_r.sizeof = p.ty.sizeof) (hsize_v : v_r.sizeof = p.ty.sizeof)
    (hty_bor : h_r.insideBorrowedValue = Bool.true → EqUpToRegions v_r.ty v_p_r.ty) :
    ∃ S₁_l S'_l Ω''_l h_l v_l v_p_l u_l ρ'_l,
      ReorgStarEnv .llbcPlus S_l S₁_l ∧ EvalRvalEnv .llbcPlus S₁_l rv v_l S'_l ∧
      ResolvePlace S'_l.Ω .mut p h_l ∧ S'_l.Ω.lookup h_l = some v_p_l ∧
      v_p_l.canOverwriteInAssign = Bool.true ∧ S'_l.Ω.update h_l v_l = some Ω''_l ∧
      Ω''_l (.unnamed u_l) = none ∧
      ApplyAssignWriteEnv S'_l.Ω Ω''_l p h_l v_p_l u_l S'_l.ρ ρ'_l ∧
      v_p_l.sizeof = p.ty.sizeof ∧ v_l.sizeof = p.ty.sizeof ∧
      (h_l.insideBorrowedValue = Bool.true → EqUpToRegions v_l.ty v_p_l.ty) ∧
      StateRelEnv (S'_l.stepTo (Ω''_l.set (.unnamed u_l) v_p_l) ρ'_l)
        (S'_r.stepTo (Ω''_r.set (.unnamed u_r) v_p_r) ρ'_r) := by
  have hrv_p := EvalRvalEnv.llbcPlus_iff_llbcSharp.mpr hrv
  obtain ⟨v_l, S'_l, hrv_l, hval_rel⟩ := EvalRvalEnv.preserves_rel hS_l hS_wf hrel hrv_p
  obtain ⟨hS'_wf, _, hev_l⟩ := hrv_l.evalVal_some hS_wf
  obtain ⟨_, _, hev_r⟩ := hrv_p.evalVal_some (hrel.preserves_wf hS_wf)
  have hwrite_r : AssignWriteEnv _ _ _ _ :=
    .mk hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor
  obtain ⟨_, hwrite_l, hrel_out⟩ :=
    AssignWriteEnv.preserves_rel hS'_wf hval_rel hwrite_r hrv_p.toEvalRval.canBeRval_true ⟨_, hev_l⟩ ⟨_, hev_r⟩
  cases hwrite_l with
  | mk hres_l hlook_l hover_l hupd_l hfresh_l hwrite_l' hsize_p_l hsize_v_l hty_bor_l =>
    exact ⟨S_l, S'_l, _, _, v_l, _, _, _, .refl S_l, hrv_l, hres_l, hlook_l, hover_l,
      hupd_l, hfresh_l, hwrite_l', hsize_p_l, hsize_v_l, hty_bor_l, hrel_out⟩

/-- Call-framed inductive forward simulation (`LLBC# → LLBC+` on `EnvState`): generalizes Lemma D.5
    over any call-frame substitution `CallFrameSubst sub Ω_init Ω_f` so `callSymbolic_preserves`,
    `loop`, and `loopFixpoint` share one fuel-inductive hypothesis without nested framing loops. -/
theorem forward_simulation_framed
    {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, BorrowChecksHLLC prog prog_hllc fd fd_hllc)
    (n : Nat) :
    ∀ {S_l : EnvState} {Ω_f Ω_init Ω₀ : State} {sub : IdSubst}
      {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr},
      S_l.isConcrete → S_l.WF →
      CallFrameSubst sub Ω_init Ω_f →
      (∀ x : Var, Ω₀ (.var x) = none ↔ Ω_init (.var x) = none) →
      (∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀) →
      FramedRelEnv S_l Ω_f sub Ω₀ →
      SymEvalStmtHLLC prog prog_hllc Ω₀ s S K e →
      FramedSimStepOutcome prog n S_l Ω_f sub s S := by
  induction n with
  | zero =>
    intro S_l _ _ _ _ s _ _ _ _ _ _ _ _ _ _
    exact Or.inl (.zero S_l s)
  | succ k ih_fuel =>
    intro S_l Ω_f Ω_init Ω₀ sub s S K e hS_l hS_wf hcall hdom₀ hinv₀ hframed₀ heval
    refine @SymEvalStmtHLLC.rec prog prog_hllc
      (fun Ω_r s S _ _ _ =>
        ∀ (S_l : EnvState), S_l.isConcrete → S_l.WF →
          (∀ x : Var, Ω_r (.var x) = none ↔ Ω_init (.var x) = none) →
          (∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω_r) →
          FramedRelEnv S_l Ω_f sub Ω_r → FramedSimStepOutcome prog (k + 1) S_l Ω_f sub s S)
      (fun S₀ s₁ S _ _ _ =>
        ∀ (r₀ : Outcome) (S₁_l : EnvState) (Ω₁_r : State), (r₀, Ω₁_r) ∈ S₀ →
          S₁_l.isConcrete → S₁_l.WF →
          (∀ x : Var, Ω₁_r (.var x) = none ↔ Ω_init (.var x) = none) →
          (∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₁_r) →
          FramedRelEnv S₁_l Ω_f sub Ω₁_r →
          (r₀ = .unit → FramedSimStepOutcome prog (k + 1) S₁_l Ω_f sub s₁ S) ∧
          (r₀ ≠ .unit → (r₀, Ω₁_r) ∈ S))
      (fun _ _ _ _ _ _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
      Ω₀ s S K e heval S_l hS_l hS_wf hdom₀ hinv₀ hframed₀
    · -- reorg
      intro Ω₀_r Ω₁_r s S _ _ _ hreorg _ ih S_l hS_l hS_wf hdom₀ hinv₀ ⟨S_fr, hΩ_fr, hrel₀⟩
      have hsem_fr := hrel₀.preserves_semWF (.of_isConcrete_wf [] hS_l hS_wf)
      obtain ⟨ρ', hreorg_env⟩ := ReorgHLLCM.exists_reorgEnv_of_callFrame hcall hreorg hdom₀ hinv₀ hΩ_fr hsem_fr
      obtain ⟨S₁_l, hreorg_l, hrel₁⟩ := sim_reorg_preserves hS_l hS_wf hrel₀ hreorg_env
      have hS₁_l := hreorg_l.isConcrete hS_l
      have hS₁_wf := (hreorg_l.preserves_semWF (.of_isConcrete_wf [] hS_l hS_wf)).wf
      exact (ih S₁_l hS₁_l hS₁_wf (fun x => (hreorg.var_none_iff x).trans (hdom₀ x))
        (fun ℓ hnf => ExtBorrowInv.of_reorgHLLCM hreorg (hinv₀ ℓ hnf)) ⟨_, rfl, hrel₁⟩).of_reorgStar hreorg_l
    · -- skip
      intro Ω₀_r _ S_l _ _ _ _ hframed₀
      exact Or.inr (Or.inr ⟨.unit, S_l, Ω₀_r, by decide, List.mem_singleton.mpr rfl, .skip k S_l, hframed₀⟩)
    · -- seq
      intro Ω₀_r s₀ s₁ S₀ S _ _ _ heval₀ _ ih₀ ih_cont S_l hS_l hS_wf hdom₀ hinv₀ hframed₀
      rcases ih₀ S_l hS_l hS_wf hdom₀ hinv₀ hframed₀ with hdiv₀ | ⟨S₁_l, hpanic₀⟩ | ⟨r₀, S₁_l, Ω₁_r, hr₀_np, hmem₀, heval₀_l, hframed₁⟩
      · exact Or.inl (.seqDiv hdiv₀)
      · exact Or.inr (Or.inl ⟨S₁_l, .seqPropagate (by decide) hpanic₀⟩)
      · have hS₁_l : S₁_l.isConcrete := (heval₀_l.to_llbc_of_isConcrete hS_l).1 _ _ rfl
        have hS₁_wf : S₁_l.WF := heval₀_l.preserves_wf hS_wf
        obtain ⟨hunit, hnonunit⟩ := ih_cont r₀ S₁_l Ω₁_r hmem₀ hS₁_l hS₁_wf
          (fun x => (heval₀.var_none_iff hmem₀ x).trans (hdom₀ x))
          (fun ℓ hnf => ExtBorrowInv.of_symEvalStmtHLLC heval₀ (hinv₀ ℓ hnf) hmem₀) hframed₁
        by_cases hr₀ : r₀ = .unit
        · subst hr₀
          rcases hunit rfl with hdiv₁ | ⟨S₂_l, hpanic₁⟩ | ⟨r, S₂_l, Ω₂_r, hr_np, hmem, heval₁_l, hframed₂⟩
          · exact Or.inl (.seqUnit heval₀_l hdiv₁)
          · exact Or.inr (Or.inl ⟨S₂_l, .seqUnit heval₀_l hpanic₁⟩)
          · exact Or.inr (Or.inr ⟨r, S₂_l, Ω₂_r, hr_np, hmem, .seqUnit heval₀_l heval₁_l, hframed₂⟩)
        · exact Or.inr (Or.inr ⟨r₀, S₁_l, Ω₁_r, hr₀_np, hnonunit hr₀, .seqPropagate hr₀ heval₀_l, hframed₁⟩)
    · -- ifTrue
      intro Ω₀_r Ω'_r op s₀ s₁ S _ _ hcond _ _ ih S_l hS_l hS_wf hdom₀ hinv₀ ⟨S_fr, hΩ_fr, hrel₀⟩
      have hcond_u : EvalOp .llbcSharp S_fr.Ω op .true (Ω_f.union (Ω'_r.applySubst sub)) :=
        hΩ_fr ▸ (hcond.frame_applySubst_of_callFrame hcall hdom₀ hinv₀)
      obtain ⟨ρ'_fr, hcond_env⟩ := hcond_u.exists_env (hrel₀.preserves_wf hS_wf).toRhoWF
      obtain ⟨S₁_l, S'_l, hreorg_l, hcond_l, hrel'⟩ := sim_ifTrue_preserves hS_wf hrel₀ hcond_env
      have hS₁_l := hreorg_l.isConcrete hS_l
      have hS₁_wf := (hreorg_l.preserves_semWF (.of_isConcrete_wf [] hS_l hS_wf)).wf
      apply FramedSimStepOutcome.of_reorgStar hreorg_l
      rcases ih S'_l (hcond_l.to_llbc_of_isConcrete hS₁_l).2.1 (hcond_l.evalVal_some hS₁_wf).1
          (fun x => (hcond.var_none_iff x).trans (hdom₀ x))
          (fun ℓ hnf => ExtBorrowInv.of_evalOp hcond (hinv₀ ℓ hnf)) ⟨_, rfl, hrel'⟩ with
        hdiv | ⟨S₂_l, hpanic⟩ | ⟨r, S₂_l, Ω₂_r, hr_np, hmem, heval_l, hframed₂⟩
      · exact Or.inl (.ifTrue hcond_l hdiv)
      · exact Or.inr (Or.inl ⟨S₂_l, .ifTrue hcond_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, S₂_l, Ω₂_r, hr_np, hmem, .ifTrue hcond_l heval_l, hframed₂⟩)
    · -- ifFalse
      intro Ω₀_r Ω'_r op s₀ s₁ S _ _ hcond _ _ ih S_l hS_l hS_wf hdom₀ hinv₀ ⟨S_fr, hΩ_fr, hrel₀⟩
      have hcond_u : EvalOp .llbcSharp S_fr.Ω op .false (Ω_f.union (Ω'_r.applySubst sub)) :=
        hΩ_fr ▸ (hcond.frame_applySubst_of_callFrame hcall hdom₀ hinv₀)
      obtain ⟨ρ'_fr, hcond_env⟩ := hcond_u.exists_env (hrel₀.preserves_wf hS_wf).toRhoWF
      obtain ⟨S₁_l, S'_l, hreorg_l, hcond_l, hrel'⟩ := sim_ifFalse_preserves hS_wf hrel₀ hcond_env
      have hS₁_l := hreorg_l.isConcrete hS_l
      have hS₁_wf := (hreorg_l.preserves_semWF (.of_isConcrete_wf [] hS_l hS_wf)).wf
      apply FramedSimStepOutcome.of_reorgStar hreorg_l
      rcases ih S'_l (hcond_l.to_llbc_of_isConcrete hS₁_l).2.1 (hcond_l.evalVal_some hS₁_wf).1
          (fun x => (hcond.var_none_iff x).trans (hdom₀ x))
          (fun ℓ hnf => ExtBorrowInv.of_evalOp hcond (hinv₀ ℓ hnf)) ⟨_, rfl, hrel'⟩ with
        hdiv | ⟨S₂_l, hpanic⟩ | ⟨r, S₂_l, Ω₂_r, hr_np, hmem, heval_l, hframed₂⟩
      · exact Or.inl (.ifFalse hcond_l hdiv)
      · exact Or.inr (Or.inl ⟨S₂_l, .ifFalse hcond_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, S₂_l, Ω₂_r, hr_np, hmem, .ifFalse hcond_l heval_l, hframed₂⟩)
    · -- ifSymbolic
      intro Ω₀_r Ω'_r op v σ s₀ s₁ S₀ S₁ _ _ _ _ hcond hsym _ _ _ ih₀ ih₁ S_l hS_l hS_wf hdom₀ hinv₀ ⟨S_fr, hΩ_fr, hrel₀⟩
      have hcond_u : EvalOp .llbcSharp S_fr.Ω op (v.applySubst sub) (Ω_f.union (Ω'_r.applySubst sub)) :=
        hΩ_fr ▸ (hcond.frame_applySubst_of_callFrame hcall hdom₀ hinv₀)
      obtain ⟨ρ'_fr, hcond_env⟩ := hcond_u.exists_env (hrel₀.preserves_wf hS_wf).toRhoWF
      have hsym_u : (v.applySubst sub).stripLoans = .sym (sub.sym σ) .bool := by
        rw [Val.stripLoans_applySubst, hsym]; rfl
      obtain ⟨S₁_l, S'_l, hreorg_l, hbranch⟩ := sim_ifSymbolic_preserves hS_l hS_wf hrel₀ hcond_env hsym_u
      have hS₁_l := hreorg_l.isConcrete hS_l
      have hS₁_wf := (hreorg_l.preserves_semWF (.of_isConcrete_wf [] hS_l hS_wf)).wf
      apply FramedSimStepOutcome.of_reorgStar hreorg_l
      rcases hbranch with ⟨hcond_t, hrel_t⟩ | ⟨hcond_f, hrel_f⟩
      · have hΩ_t : ((S_fr.stepTo (Ω_f.union (Ω'_r.applySubst sub)) ρ'_fr).substSymEnv (sub.sym σ) .true).Ω =
            Ω_f.union ((Ω'_r.substSym σ .true).applySubst sub) :=
          (State.union_substSym_right (hcall.freshSym σ) .true).trans
            (congrArg Ω_f.union (State.substSym_applySubst hcall.inj Ω'_r σ .true))
        apply FramedSimStepOutcome.mono_branches (S₁ := S₀) _ (fun _ h => List.mem_append_left S₁ h)
        rcases ih₀ S'_l (hcond_t.to_llbc_of_isConcrete hS₁_l).2.1 (hcond_t.evalVal_some hS₁_wf).1
            (fun x => (State.substSym_apply_eq_none_iff Ω'_r σ .true (.var x)).trans ((hcond.var_none_iff x).trans (hdom₀ x)))
            (fun ℓ hnf => (ExtBorrowInv.of_evalOp hcond (hinv₀ ℓ hnf)).of_substSym rfl) ⟨_, hΩ_t, hrel_t⟩ with
          hdiv | ⟨S₂_l, hpanic⟩ | ⟨r, S₂_l, Ω₂_r, hr_np, hmem, heval_l, hframed₂⟩
        · exact Or.inl (.ifTrue hcond_t hdiv)
        · exact Or.inr (Or.inl ⟨S₂_l, .ifTrue hcond_t hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, S₂_l, Ω₂_r, hr_np, hmem, .ifTrue hcond_t heval_l, hframed₂⟩)
      · have hΩ_f' : ((S_fr.stepTo (Ω_f.union (Ω'_r.applySubst sub)) ρ'_fr).substSymEnv (sub.sym σ) .false).Ω =
            Ω_f.union ((Ω'_r.substSym σ .false).applySubst sub) :=
          (State.union_substSym_right (hcall.freshSym σ) .false).trans
            (congrArg Ω_f.union (State.substSym_applySubst hcall.inj Ω'_r σ .false))
        apply FramedSimStepOutcome.mono_branches (S₁ := S₁) _ (fun _ h => List.mem_append_right S₀ h)
        rcases ih₁ S'_l (hcond_f.to_llbc_of_isConcrete hS₁_l).2.1 (hcond_f.evalVal_some hS₁_wf).1
            (fun x => (State.substSym_apply_eq_none_iff Ω'_r σ .false (.var x)).trans ((hcond.var_none_iff x).trans (hdom₀ x)))
            (fun ℓ hnf => (ExtBorrowInv.of_evalOp hcond (hinv₀ ℓ hnf)).of_substSym rfl) ⟨_, hΩ_f', hrel_f⟩ with
          hdiv | ⟨S₂_l, hpanic⟩ | ⟨r, S₂_l, Ω₂_r, hr_np, hmem, heval_l, hframed₂⟩
        · exact Or.inl (.ifFalse hcond_f hdiv)
        · exact Or.inr (Or.inl ⟨S₂_l, .ifFalse hcond_f hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, S₂_l, Ω₂_r, hr_np, hmem, .ifFalse hcond_f heval_l, hframed₂⟩)
    · -- matchSum
      intro Ω₀_r p s₀ s₁ s_b v_r S _ _ hread hbranch _ ih S_l hS_l hS_wf hdom₀ hinv₀ ⟨S_fr, hΩ_fr, hrel₀⟩
      have hread_u : ReadPlace S_fr.Ω .imm p (v_r.applySubst sub) :=
        hΩ_fr ▸ ((hread.applySubst_idVar hcall.inj hcall.var_eq).frame_left (hcall.disjoint hdom₀))
      obtain ⟨S₁_l, v_l, hreorg_l, hread_l, hbranch_l, hrel₁⟩ :=
        sim_matchSum_preserves hS_wf hrel₀ hread_u (hbranch.applySubst_idVar sub)
      apply FramedSimStepOutcome.of_reorgStar hreorg_l
      rcases ih S₁_l (hreorg_l.isConcrete hS_l)
          (hreorg_l.preserves_semWF (.of_isConcrete_wf [] hS_l hS_wf)).wf hdom₀ hinv₀ ⟨S_fr, hΩ_fr, hrel₁⟩ with
        hdiv | ⟨S₂_l, hpanic⟩ | ⟨r, S₂_l, Ω₂_r, hr_np, hmem, heval_l, hframed₂⟩
      · exact Or.inl (.matchSum hread_l hbranch_l hdiv)
      · exact Or.inr (Or.inl ⟨S₂_l, .matchSum hread_l hbranch_l hpanic⟩)
      · exact Or.inr (Or.inr ⟨r, S₂_l, Ω₂_r, hr_np, hmem, .matchSum hread_l hbranch_l heval_l, hframed₂⟩)
    · -- matchSymbolic
      intro Ω₀_r p v_r σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ _ _ _ _ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁ S_l hS_l hS_wf hdom₀ hinv₀ ⟨S_fr, hΩ_fr, hrel₀⟩
      have hread_u : ReadPlace S_fr.Ω .imm p (v_r.applySubst sub) :=
        hΩ_fr ▸ ((hread.applySubst_idVar hcall.inj hcall.var_eq).frame_left (hcall.disjoint hdom₀))
      have hsym_u : (v_r.applySubst sub).stripLoans = .sym (sub.sym σ) (.sum τ₀ τ₁) := by
        rw [Val.stripLoans_applySubst, hsym]; rfl
      obtain ⟨S₁_l, v_l, hreorg_l, hread_l, hbranch⟩ := sim_matchSymbolic_preserves hS_l hS_wf hrel₀ hread_u hsym_u
        (hΩ_fr ▸ State.FreshSym.union (hcall.freshSym σ₀) (hfresh₀.applySubst hcall.inj))
        (hΩ_fr ▸ State.FreshSym.union (hcall.freshSym σ₁) (hfresh₁.applySubst hcall.inj))
      have hS₁_l := hreorg_l.isConcrete hS_l
      have hS₁_wf := (hreorg_l.preserves_semWF (.of_isConcrete_wf [] hS_l hS_wf)).wf
      apply FramedSimStepOutcome.of_reorgStar hreorg_l
      rcases hbranch with ⟨hv₀, hbranch_l, hrel_l⟩ | ⟨hv₁, hbranch_r, hrel_r⟩
      · have hΩ_l' : (S_fr.substSymBindEnv (sub.sym σ) (.left (.sym (sub.sym σ₀) τ₀) τ₁) (sub.sym σ₀) hv₀).Ω =
            Ω_f.union ((Ω₀_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)).applySubst sub) := by
          change S_fr.Ω.substSym _ ((Val.left (.sym σ₀ τ₀) τ₁).applySubst sub) = _
          rw [hΩ_fr, State.union_substSym_right (hcall.freshSym σ), State.substSym_applySubst hcall.inj]
        apply FramedSimStepOutcome.mono_branches (S₁ := S₀) _ (fun _ h => List.mem_append_left S₁ h)
        rcases ih₀ S₁_l hS₁_l hS₁_wf
            (fun x => (State.substSym_apply_eq_none_iff Ω₀_r σ _ (.var x)).trans (hdom₀ x))
            (fun ℓ hnf => (hinv₀ ℓ hnf).of_substSym rfl) ⟨_, hΩ_l', hrel_l⟩ with
          hdiv | ⟨S₂_l, hpanic⟩ | ⟨r, S₂_l, Ω₂_r, hr_np, hmem, heval_l, hframed₂⟩
        · exact Or.inl (.matchSum hread_l hbranch_l hdiv)
        · exact Or.inr (Or.inl ⟨S₂_l, .matchSum hread_l hbranch_l hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, S₂_l, Ω₂_r, hr_np, hmem, .matchSum hread_l hbranch_l heval_l, hframed₂⟩)
      · have hΩ_r' : (S_fr.substSymBindEnv (sub.sym σ) (.right (.sym (sub.sym σ₁) τ₁) τ₀) (sub.sym σ₁) hv₁).Ω =
            Ω_f.union ((Ω₀_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)).applySubst sub) := by
          change S_fr.Ω.substSym _ ((Val.right (.sym σ₁ τ₁) τ₀).applySubst sub) = _
          rw [hΩ_fr, State.union_substSym_right (hcall.freshSym σ), State.substSym_applySubst hcall.inj]
        apply FramedSimStepOutcome.mono_branches (S₁ := S₁) _ (fun _ h => List.mem_append_right S₀ h)
        rcases ih₁ S₁_l hS₁_l hS₁_wf
            (fun x => (State.substSym_apply_eq_none_iff Ω₀_r σ _ (.var x)).trans (hdom₀ x))
            (fun ℓ hnf => (hinv₀ ℓ hnf).of_substSym rfl) ⟨_, hΩ_r', hrel_r⟩ with
          hdiv | ⟨S₂_l, hpanic⟩ | ⟨r, S₂_l, Ω₂_r, hr_np, hmem, heval_l, hframed₂⟩
        · exact Or.inl (.matchSum hread_l hbranch_r hdiv)
        · exact Or.inr (Or.inl ⟨S₂_l, .matchSum hread_l hbranch_r hpanic⟩)
        · exact Or.inr (Or.inr ⟨r, S₂_l, Ω₂_r, hr_np, hmem, .matchSum hread_l hbranch_r heval_l, hframed₂⟩)
    · -- output
      intro Ω₀_r p v_r v'_r _ hread hcopy S_l _ hS_wf hdom₀ _ ⟨S_fr, hΩ_fr, hrel₀⟩
      have hread_u : ReadPlace S_fr.Ω .imm p (v_r.applySubst sub) :=
        hΩ_fr ▸ ((hread.applySubst_idVar hcall.inj hcall.var_eq).frame_left (hcall.disjoint hdom₀))
      have hcopy_u : CopyVal .llbcSharp S_fr.Ω (v_r.applySubst sub) (v'_r.applySubst sub) :=
        hΩ_fr ▸ (hcopy.frame_applySubst_of_callFrame hcall)
      cases hread_u with
      | mk hres_u hlook_u hsize_u =>
        obtain ⟨ρ'_r, hcopy_env⟩ := hcopy_u.exists_env (hrel₀.preserves_wf hS_wf).toRhoWF
          (fun _ hc hf => hf (EnvState.containsSym_of_lookup hlook_u hc))
        obtain ⟨S₁_l, v_l, v'_l, _, hreorg_l, hread_l, hcopy_l, hrel₁⟩ :=
          sim_output_preserves hS_wf hrel₀ (.mk hres_u hlook_u hsize_u) hcopy_env
        apply FramedSimStepOutcome.of_reorgStar hreorg_l
        exact Or.inr (Or.inr ⟨.unit, S₁_l, Ω₀_r, by decide, List.mem_singleton.mpr rfl,
          .output hread_l hcopy_l, ⟨S_fr, hΩ_fr, hrel₁⟩⟩)
    · -- assign
      intro Ω₀_r Ω'_r Ω''_r p rv h_r v_r v_p_r u_r _ hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v _ _ _ hty_bor
        S_l hS_l hS_wf hdom₀ hinv₀ ⟨S_fr, hΩ_fr, hrel₀⟩
      have hS_fr_wf := hrel₀.preserves_wf hS_wf
      have hrv_u : EvalRval .llbcSharp S_fr.Ω rv (v_r.applySubst sub) (Ω_f.union (Ω'_r.applySubst sub)) :=
        hΩ_fr ▸ (hrv.frame_applySubst_of_callFrame hcall hdom₀ hinv₀)
      obtain ⟨ρ'_fr, hrv_env⟩ := hrv_u.exists_env hS_fr_wf.toRhoWF
      have hdisj' := hcall.disjoint (fun x => (hrv.var_none_iff x).trans (hdom₀ x))
      have hres_u := (hres.applySubst_idVar hcall.inj hcall.var_eq).frame_left hdisj'
      have hlook_sub := State.lookup_applySubst_of_eq hcall.inj hlook
      have hlook_u := State.lookup_union_right hdisj' hlook_sub
      have hupd_u := State.update_union_right hdisj' hlook_sub (State.update_applySubst hcall.inj hupd)
      have hfresh_u : (Ω_f.union (Ω''_r.applySubst sub)) (.unnamed (sub.unnamed u_r)) = none :=
        (State.union_apply_of_left_none (hcall.freshUnnamed u_r)).trans
          ((State.applySubst_apply hcall.inj Ω''_r (.unnamed u_r)).trans (by rw [hfresh]; rfl))
      obtain ⟨ρ'_out, hwrite_r⟩ := ApplyAssignWriteEnv.exists_of_evalRval hS_fr_wf hrv_env hres_u hlook_u hupd_u hfresh_u
      obtain ⟨S₁_l, S'_l, Ω''_l, h_l, v_l, v_p_l, u_l, ρ'_l, hreorg_l, hrv_l, hres_l, hlook_l, hover_l, hupd_l, hfresh_l, hwrite_l, hsize_p_l, hsize_v_l, hty_bor_l, hrel_fin⟩ :=
        sim_assign_preserves hS_l hS_wf hrel₀ hrv_env hres_u hlook_u (by simpa using hoverwrite) hupd_u hfresh_u hwrite_r
          (by simpa using hsize_p) (by simpa using hsize_v) (fun hb => by simpa [Val.applySubst_ty] using hty_bor (by simpa using hb))
      have hΩ_fin : (Ω_f.union (Ω''_r.applySubst sub)).set (.unnamed (sub.unnamed u_r)) (v_p_r.applySubst sub) =
          Ω_f.union ((Ω''_r.set (.unnamed u_r) v_p_r).applySubst sub) :=
        (State.union_set_right _ _ _ _).symm.trans (congrArg Ω_f.union (State.applySubst_set hcall.inj Ω''_r (.unnamed u_r) v_p_r).symm)
      apply FramedSimStepOutcome.of_reorgStar hreorg_l
      exact Or.inr (Or.inr ⟨.unit, _, Ω''_r.set (.unnamed u_r) v_p_r, by decide, List.mem_singleton.mpr rfl,
        .assign hrv_l hres_l hlook_l hover_l hupd_l hfresh_l hwrite_l hsize_p_l hsize_v_l hty_bor_l, ⟨_, hΩ_fin, hrel_fin⟩⟩)
    · -- ret
      intro Ω₀_r _ S_l _ _ _ _ hframed₀
      exact Or.inr (Or.inr ⟨.ret, S_l, Ω₀_r, by decide, List.mem_singleton.mpr rfl, .ret k S_l, hframed₀⟩)
    · -- panic
      intro _ _ S_l _ _ _ _ _
      exact Or.inr (Or.inl ⟨S_l, .panic k S_l⟩)
    · -- brk
      intro Ω₀_r i _ S_l _ _ _ _ hframed₀
      exact Or.inr (Or.inr ⟨.brk i, S_l, Ω₀_r, by nofun, List.mem_singleton.mpr rfl, .brk k S_l i, hframed₀⟩)
    · -- cont
      intro Ω₀_r i _ S_l _ _ _ _ hframed₀
      exact Or.inr (Or.inr ⟨.cont i, S_l, Ω₀_r, by nofun, List.mem_singleton.mpr rfl, .cont k S_l i, hframed₀⟩)
    · -- loop
      intro Ω₀_r s_body S_body S _ _ _ hbody hcont ih_body _ S_l hS_l hS_wf hdom₀ hinv₀ hframed₀
      rcases ih_body S_l hS_l hS_wf hdom₀ hinv₀ hframed₀ with hdiv_b | ⟨S₁_l, hpanic_b⟩ | ⟨r₀, S₁_l, Ω₁_r, hr₀_np, hmem_b, heval_b, hframed₁⟩
      · exact Or.inl (.loopDiv hdiv_b)
      · exact Or.inr (Or.inl ⟨S₁_l, .loopPanic hpanic_b⟩)
      · rcases hcont.mem_cases hmem_b with
          ⟨rfl, hmem_s⟩ | ⟨i, rfl, hmem_s⟩ | ⟨rfl, S_loop, K_loop, e_loop, hloop_r, hsub_loop⟩ |
          ⟨i, rfl, hmem_s⟩ | ⟨rfl, _⟩ | ⟨rfl, hmem_s⟩
        · exact Or.inr (Or.inr ⟨.unit, S₁_l, Ω₁_r, by decide, hmem_s, .loopBreakInner heval_b, hframed₁⟩)
        · exact Or.inr (Or.inr ⟨.brk i, S₁_l, Ω₁_r, by nofun, hmem_s, .loopBreakOuter heval_b, hframed₁⟩)
        · rcases ih_fuel ((heval_b.to_llbc_of_isConcrete hS_l).1 _ _ rfl) (heval_b.preserves_wf hS_wf) hcall
              (fun x => (hbody.var_none_iff hmem_b x).trans (hdom₀ x))
              (fun ℓ hnf => ExtBorrowInv.of_symEvalStmtHLLC hbody (hinv₀ ℓ hnf) hmem_b) hframed₁ hloop_r with
            hdiv_l | ⟨S₂_l, hpanic_l⟩ | ⟨r, S₂_l, Ω₂_r, hr_np, hmem_l, heval_l, hframed₂⟩
          · exact Or.inl (.loopContinueInner heval_b hdiv_l)
          · exact Or.inr (Or.inl ⟨S₂_l, .loopContinueInner heval_b hpanic_l⟩)
          · exact Or.inr (Or.inr ⟨r, S₂_l, Ω₂_r, hr_np, hsub_loop (r, Ω₂_r) hmem_l, .loopContinueInner heval_b heval_l, hframed₂⟩)
        · exact Or.inr (Or.inr ⟨.cont i, S₁_l, Ω₁_r, by nofun, hmem_s, .loopContinueOuter heval_b, hframed₁⟩)
        · exact False.elim (hr₀_np rfl)
        · exact Or.inr (Or.inr ⟨.ret, S₁_l, Ω₁_r, by decide, hmem_s, .loopReturn heval_b, hframed₁⟩)
    · -- callSymbolic
      intro Ω₀_r Ω_n Ω_abs Ω'_r dest fnName args fd argVals As v_out v_p h u _
        hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v _ _ _ _ _ hty_bor
        S_l hS_l hS_wf hdom₀ hinv₀ ⟨S_fr, hΩ_fr, hrel₀⟩
      obtain ⟨fd_hllc, _, hbc_fd⟩ := hbc fd (List.mem_of_find?_eq_some hfd)
      have hdom_n : ∀ x : Var, Ω_n (.var x) = none ↔ Ω_init (.var x) = none :=
        fun x => (hargs.var_none_iff x).trans (hdom₀ x)
      have hinv_n : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω_n := fun ℓ hnf => by
        obtain ⟨S_cl, hS_not, hcl₀⟩ := (hinv₀ ℓ hnf).2.2.2
        exact (ExtBorrowInv.of_evalArgs_closed hargs (hinv₀ ℓ hnf) hS_not hcl₀).1
      have hargs_u : EvalArgs .llbcSharp S_fr.Ω args (argVals.map (Val.applySubst sub)) (Ω_f.union (Ω_n.applySubst sub)) :=
        hΩ_fr ▸ (hargs.frame_applySubst_of_callFrame hcall hdom₀ hinv₀)
      have hinst_u := hinst.frame_applySubst_of_callFrame hcall hdom_n hinv_n
      have habs_u : Ω_f.union (Ω_abs.applySubst sub) = (Ω_f.union (Ω_n.applySubst sub)).pushAbsList (As.map (RegionAbs.applySubst sub)) := by
        subst habs; exact State.ext (fun _ => rfl) (by simp [State.pushAbsList, State.union, State.applySubst, List.map_append, List.append_assoc])
      have hdisj_abs := hcall.disjoint (show ∀ x : Var, Ω_abs (.var x) = none ↔ Ω_init (.var x) = none by subst habs; exact hdom_n)
      have hlook_sub := State.lookup_applySubst_of_eq hcall.inj hlook
      have hfresh_u : (Ω_f.union (Ω'_r.applySubst sub)) (.unnamed (sub.unnamed u)) = none :=
        (State.union_apply_of_left_none (hcall.freshUnnamed u)).trans
          ((State.applySubst_apply hcall.inj Ω'_r (.unnamed u)).trans (by rw [hfresh]; rfl))
      obtain ⟨ρ', hout⟩ := callSymbolic_preserves hbc_fd
        (fun hS_b hS_b_wf hcall_b hfr_b hev_b => ih_fuel hS_b hS_b_wf hcall_b (fun _ => Iff.rfl) hcall_b.extBorrow hfr_b hev_b)
        hS_l hS_wf hrel₀ hfd hargs_u hinst_u habs_u
        ((hres.applySubst_idVar hcall.inj hcall.var_eq).frame_left hdisj_abs)
        (State.lookup_union_right hdisj_abs hlook_sub) (by simpa using hoverwrite)
        (State.update_union_right hdisj_abs hlook_sub (State.update_applySubst hcall.inj hupd)) hfresh_u
        (by simpa using hsize_p) (by simpa using hsize_v) (fun hb => by simpa [Val.applySubst_ty] using hty_bor (by simpa using hb))
      rcases hout with hdiv | hpanic | ⟨r, S₁_l, S_post, hr_np, heval_l, hrel₁, hmem⟩
      · exact Or.inl hdiv
      · exact Or.inr (Or.inl hpanic)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hmem)
        have hΩ_fin : (Ω_f.union (Ω'_r.applySubst sub)).set (.unnamed (sub.unnamed u)) (v_p.applySubst sub) =
            Ω_f.union ((Ω'_r.set (.unnamed u) v_p).applySubst sub) :=
          (State.union_set_right _ _ _ _).symm.trans (congrArg Ω_f.union (State.applySubst_set hcall.inj Ω'_r (.unnamed u) v_p).symm)
        exact Or.inr (Or.inr ⟨.unit, S₁_l, Ω'_r.set (.unnamed u) v_p, hr_np, List.mem_singleton.mpr rfl, heval_l, ⟨_, hΩ_fin, hrel₁⟩⟩)
    · -- join
      intro Ω₀_r s S₀ S _ _ _ heval _ _ hjoin _ ih S_l hS_l hS_wf hdom₀ hinv₀ hframed₀
      rcases ih S_l hS_l hS_wf hdom₀ hinv₀ hframed₀ with
        hdiv | hpanic | ⟨r, S₁_l, Ω₀_post, hr_np, hmem₀, heval_l, ⟨S_fr₀, hΩ_fr₀, hrel₁⟩⟩
      · exact Or.inl hdiv
      · exact Or.inr (Or.inl hpanic)
      · obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem₀
        obtain ⟨j, hj, hr_eq, hrel_join⟩ := hjoin i hi
        have hrel_j : StateRelHLLC Ω₀_post (S[j]'hj).2 _ _ := congrArg Prod.snd hi_eq ▸ hrel_join
        have hrel_u : StateRel S_fr₀.Ω (Ω_f.union ((S[j]'hj).2.applySubst sub)) :=
          hΩ_fr₀ ▸ StateRelHLLC.frame_applySubst_of_callFrame_state hcall hrel_j
            (fun x => (heval.var_none_iff hmem₀ x).trans (hdom₀ x))
            (fun ℓ hnf => ExtBorrowInv.of_symEvalStmtHLLC heval (hinv₀ ℓ hnf) hmem₀)
        obtain ⟨S_fr₁, hΩ_fr₁, hrel_env⟩ := hrel_u.exists_envState_of_wf (hrel₁.preserves_wf (heval_l.preserves_wf hS_wf))
        have hmem_j : (r, (S[j]'hj).2) ∈ S := by
          have hfst : (S[j]'hj).1 = r := by rw [← hr_eq, hi_eq]
          have hj_pair : S[j]'hj = (r, (S[j]'hj).2) := Prod.ext hfst rfl
          rw [← hj_pair]
          exact List.getElem_mem hj
        exact Or.inr (Or.inr ⟨r, S₁_l, (S[j]'hj).2, hr_np, hmem_j, heval_l, ⟨S_fr₁, hΩ_fr₁, hrel₁.trans hrel_env⟩⟩)
    · -- loopFixpoint
      intro Ω₀_r Ω_inv s_body S_body S_exit S K_body K_exit K e_body _ hinit hbody hlen_body hinv hexit hcont ih_body _
        S_l hS_l hS_wf hdom₀ hinv₀ ⟨S_fr₀, hΩ_fr₀, hrel₀⟩
      have hinit_u : StateRel S_fr₀.Ω (Ω_f.union (Ω_inv.applySubst sub)) :=
        hΩ_fr₀ ▸ StateRelHLLC.frame_applySubst_of_callFrame_state hcall hinit hdom₀ hinv₀
      obtain ⟨S_fr_inv, hΩ_fr_inv, hinit_env⟩ := hinit_u.exists_envState_of_wf (hrel₀.preserves_wf hS_wf)
      have hdom_inv : ∀ x : Var, Ω_inv (.var x) = none ↔ Ω_init (.var x) = none :=
        fun x => (hinit.toStateRel.var_eq_none_iff x).symm.trans (hdom₀ x)
      have hinv_inv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω_inv :=
        fun ℓ hnf => ExtBorrowInv.of_stateRelHLLC hinit (hinv₀ ℓ hnf)
      rcases ih_body S_l hS_l hS_wf hdom_inv hinv_inv ⟨S_fr_inv, hΩ_fr_inv, hrel₀.trans hinit_env⟩ with
        hdiv_b | ⟨S₁_l, hpanic_b⟩ | ⟨r₀, S₁_l, Ω₁_r, hr₀_np, hmem_b, heval_b, ⟨S_fr₁, hΩ_fr₁, hrel₁⟩⟩
      · exact Or.inl (.loopDiv hdiv_b)
      · exact Or.inr (Or.inl ⟨S₁_l, .loopPanic hpanic_b⟩)
      · have hS₁_l : S₁_l.isConcrete := (heval_b.to_llbc_of_isConcrete hS_l).1 _ _ rfl
        have hS₁_wf : S₁_l.WF := heval_b.preserves_wf hS_wf
        have hdom₁ := fun x => (hbody.var_none_iff hmem_b x).trans (hdom_inv x)
        have hinv₁ := fun ℓ hnf => ExtBorrowInv.of_symEvalStmtHLLC hbody (hinv_inv ℓ hnf) hmem_b
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem_b
        rcases hinv i hi with ⟨hr_cont, hrel_back⟩ | ⟨j, hj, hj_eq, _⟩
        · have hr₀_eq : r₀ = .cont 0 := (congrArg Prod.fst hi_eq).symm.trans hr_cont
          subst hr₀_eq
          have hback_j : StateRelHLLC Ω₁_r Ω_inv _ _ := congrArg Prod.snd hi_eq ▸ hrel_back
          have hback_u : StateRel S_fr₁.Ω (Ω_f.union (Ω_inv.applySubst sub)) :=
            hΩ_fr₁ ▸ StateRelHLLC.frame_applySubst_of_callFrame_state hcall hback_j hdom₁ hinv₁
          obtain ⟨S_fr_inv', hΩ_fr_inv', hback_env⟩ := hback_u.exists_envState_of_wf (hrel₁.preserves_wf hS₁_wf)
          have hloop_inv : SymEvalStmtHLLC prog prog_hllc Ω_inv (.loop s_body) S K _ :=
            .loopFixpoint (.refl Ω_inv _) hbody hlen_body hinv hexit hcont
          rcases ih_fuel hS₁_l hS₁_wf hcall hdom_inv hinv_inv ⟨S_fr_inv', hΩ_fr_inv', hrel₁.trans hback_env⟩ hloop_inv with
            hdiv_l | ⟨S₂_l, hpanic_l⟩ | ⟨r, S₂_l, Ω₂_r, hr_np, hmem_l, heval_l, hframed₂⟩
          · exact Or.inl (.loopContinueInner heval_b hdiv_l)
          · exact Or.inr (Or.inl ⟨S₂_l, .loopContinueInner heval_b hpanic_l⟩)
          · exact Or.inr (Or.inr ⟨r, S₂_l, Ω₂_r, hr_np, hmem_l, .loopContinueInner heval_b heval_l, hframed₂⟩)
        · have hmem_exit : (r₀, Ω₁_r) ∈ S_exit := hi_eq ▸ hj_eq ▸ List.getElem_mem hj
          rcases hcont.mem_cases hmem_exit with
            ⟨rfl, hmem_s⟩ | ⟨i', rfl, hmem_s⟩ | ⟨rfl, S_loop, K_loop, e_loop, hloop_r, hsub_loop⟩ |
            ⟨i', rfl, hmem_s⟩ | ⟨rfl, _⟩ | ⟨rfl, hmem_s⟩
          · exact Or.inr (Or.inr ⟨.unit, S₁_l, Ω₁_r, by decide, hmem_s, .loopBreakInner heval_b, ⟨S_fr₁, hΩ_fr₁, hrel₁⟩⟩)
          · exact Or.inr (Or.inr ⟨.brk i', S₁_l, Ω₁_r, by nofun, hmem_s, .loopBreakOuter heval_b, ⟨S_fr₁, hΩ_fr₁, hrel₁⟩⟩)
          · rcases ih_fuel hS₁_l hS₁_wf hcall hdom₁ hinv₁ ⟨S_fr₁, hΩ_fr₁, hrel₁⟩ hloop_r with
              hdiv_l | ⟨S₂_l, hpanic_l⟩ | ⟨r, S₂_l, Ω₂_r, hr_np, hmem_l, heval_l, hframed₂⟩
            · exact Or.inl (.loopContinueInner heval_b hdiv_l)
            · exact Or.inr (Or.inl ⟨S₂_l, .loopContinueInner heval_b hpanic_l⟩)
            · exact Or.inr (Or.inr ⟨r, S₂_l, Ω₂_r, hr_np, hsub_loop (r, Ω₂_r) hmem_l, .loopContinueInner heval_b heval_l, hframed₂⟩)
          · exact Or.inr (Or.inr ⟨.cont i', S₁_l, Ω₁_r, by nofun, hmem_s, .loopContinueOuter heval_b, ⟨S_fr₁, hΩ_fr₁, hrel₁⟩⟩)
          · exact False.elim (hr₀_np rfl)
          · exact Or.inr (Or.inr ⟨.ret, S₁_l, Ω₁_r, by decide, hmem_s, .loopReturn heval_b, ⟨S_fr₁, hΩ_fr₁, hrel₁⟩⟩)
    · -- postReorg
      intro Ω₀_r s S₀ S _ _ _ heval _ _ hreorg _ ih S_l hS_l hS_wf hdom₀ hinv₀ hframed₀
      rcases ih S_l hS_l hS_wf hdom₀ hinv₀ hframed₀ with
        hdiv | hpanic | ⟨r, S₁_l, Ω₀_post, hr_np, hmem₀, heval_l, ⟨S_fr₀, hΩ_fr₀, hrel₁⟩⟩
      · exact Or.inl hdiv
      · exact Or.inr (Or.inl hpanic)
      · obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem₀
        obtain ⟨j, hj, hr_eq, hreorg_r⟩ := hreorg i hi
        have hS₁_l : S₁_l.isConcrete := (heval_l.to_llbc_of_isConcrete hS_l).1 _ _ rfl
        have hS₁_wf : S₁_l.WF := heval_l.preserves_wf hS_wf
        have hreorg_j : ReorgHLLC Ω₀_post (S[j]'hj).2 _ _ := congrArg Prod.snd hi_eq ▸ hreorg_r
        obtain ⟨ρ', hreorg_env⟩ := ReorgHLLCM.exists_reorgEnv_of_callFrame hcall hreorg_j
          (fun x => (heval.var_none_iff hmem₀ x).trans (hdom₀ x))
          (fun ℓ hnf => ExtBorrowInv.of_symEvalStmtHLLC heval (hinv₀ ℓ hnf) hmem₀)
          hΩ_fr₀ (hrel₁.preserves_semWF (.of_isConcrete_wf [] hS₁_l hS₁_wf))
        obtain ⟨S₂_l, hreorg_l, hrel₂⟩ := sim_reorg_preserves hS₁_l hS₁_wf hrel₁ hreorg_env
        have hmem_j : (r, (S[j]'hj).2) ∈ S := by
          have hfst : (S[j]'hj).1 = r := by rw [← hr_eq, hi_eq]
          have hj_pair : S[j]'hj = (r, (S[j]'hj).2) := Prod.ext hfst rfl
          rw [← hj_pair]
          exact List.getElem_mem hj
        exact Or.inr (Or.inr ⟨r, S₂_l, (S[j]'hj).2, hr_np, hmem_j, heval_l.postReorgStar hreorg_l, ⟨_, rfl, hrel₂⟩⟩)
    · -- SymEvalContHLLC.nil
      intro _ _ _ _ hmem; nomatch hmem
    · -- SymEvalContHLLC.consUnit
      intro Ω₀_r rest S₁ S_rest s₁ _ _ _ _ _ _ ih₁ ih_rest r₀ S₁_l Ω₁_r hmem hS₁_l hS₁_wf hdom₁ hinv₁ hframed₁
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact ⟨fun _ => (ih₁ S₁_l hS₁_l hS₁_wf hdom₁ hinv₁ hframed₁).mono_branches (fun _ h => List.mem_append_left S_rest h),
               fun hne => False.elim (hne rfl)⟩
      · obtain ⟨hunit, hnonunit⟩ := ih_rest r₀ S₁_l Ω₁_r htl hS₁_l hS₁_wf hdom₁ hinv₁ hframed₁
        exact ⟨fun hr₀ => (hunit hr₀).mono_branches (fun _ h => List.mem_append_right S₁ h),
               fun hr₀ => List.mem_append_right S₁ (hnonunit hr₀)⟩
    · -- SymEvalContHLLC.consNonUnit
      intro r_hd Ω₀_r rest S_rest s₁ _ _ _ hr_hd _ ih_rest r₀ S₁_l Ω₁_r hmem hS₁_l hS₁_wf hdom₁ hinv₁ hframed₁
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact ⟨fun heq => False.elim (hr_hd heq), fun _ => List.mem_cons_self⟩
      · obtain ⟨hunit, hnonunit⟩ := ih_rest r₀ S₁_l Ω₁_r htl hS₁_l hS₁_wf hdom₁ hinv₁ hframed₁
        exact ⟨fun hr₀ => (hunit hr₀).mono_branches (fun _ h => List.mem_cons_of_mem _ h),
               fun hr₀ => List.mem_cons_of_mem _ (hnonunit hr₀)⟩
    · intros; trivial
    · intros; trivial
    · intros; trivial
    · intros; trivial
    · intros; trivial
    · intros; trivial
    · intros; trivial

/-- **Lemma D.5 (`forward_simulation_llbcSharp_to_llbcPlus_env`, bundled `EnvState` form)**:
    Specializing `forward_simulation_framed` to `Ω_f = State.empty` and `sub = IdSubst.idSubst`. -/
theorem forward_simulation_llbcSharp_to_llbcPlus_env
    {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, BorrowChecksHLLC prog prog_hllc fd fd_hllc)
    (n : Nat)
    {S_l S_sharp : EnvState} {s : Stmt} {S_out : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (hS : S_l.isConcrete)
    (hS_wf : S_l.WF)
    (hrel : StateRelEnv S_l S_sharp)
    (heval : SymEvalStmtHLLC prog prog_hllc S_sharp.Ω s S_out K e) :
    StepEvalStmtEnv .llbcPlus prog n S_l s .div ∨
    (∃ S₁_l, StepEvalStmtEnv .llbcPlus prog n S_l s (.done .panic S₁_l)) ∨
    (∃ r S₁_l S₁_sharp,
      r ≠ .panic ∧
      StepEvalStmtEnv .llbcPlus prog n S_l s (.done r S₁_l) ∧
      StateRelEnv S₁_l S₁_sharp ∧
      (r, S₁_sharp.Ω) ∈ S_out) := by
  have hcall := CallFrameSubst.id_empty S_sharp.Ω
  have hΩ_id : ∀ Ω : State, State.empty.union (Ω.applySubst IdSubst.idSubst) = Ω :=
    fun Ω => by rw [State.applySubst_idSubst, State.empty_union_left]
  rcases forward_simulation_framed hbc n hS hS_wf hcall (fun _ => Iff.rfl) hcall.extBorrow
      ⟨S_sharp, (hΩ_id S_sharp.Ω).symm, hrel⟩ heval with
    hdiv | hpanic | ⟨r, S₁_l, Ω₁_sharp, hr, hmem, hdone, ⟨S₁_sharp, hΩ₁, hrel₁⟩⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl hpanic)
  · rw [hΩ_id] at hΩ₁; subst hΩ₁
    exact Or.inr (Or.inr ⟨r, S₁_l, S₁_sharp, hr, hdone, hrel₁, hmem⟩)

/-- **Lemma D.5 (`forward_simulation_llbcSharp_to_llbcPlus`, Appendix D of arXiv:2404.02680)**:
    If every function in `prog` borrow-checks (`∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, BorrowChecksHLLC prog prog_hllc fd fd_hllc`),
    `StateRel S_l.Ω Ω_sharp`, and `SymEvalStmtHLLC prog prog_hllc Ω_sharp s S_out K e`,
    then for every step index `n : Nat`, `StepEvalStmtEnv .llbcPlus prog n S_l s` diverges, panics,
    or terminates in a state `S₁_l` refining some `(r, Ω₁_sharp) ∈ S_out`. -/
theorem forward_simulation_llbcSharp_to_llbcPlus
    {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, BorrowChecksHLLC prog prog_hllc fd fd_hllc)
    (n : Nat)
    {S_l : EnvState} {Ω_sharp : State} {s : Stmt} {S_out : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (hS : S_l.isConcrete)
    (hS_wf : S_l.WF)
    (hrel : StateRel S_l.Ω Ω_sharp)
    (heval : SymEvalStmtHLLC prog prog_hllc Ω_sharp s S_out K e) :
    StepEvalStmtEnv .llbcPlus prog n S_l s .div ∨
    (∃ S₁_l, StepEvalStmtEnv .llbcPlus prog n S_l s (.done .panic S₁_l)) ∨
    (∃ r S₁_l Ω₁_sharp,
      r ≠ .panic ∧
      StepEvalStmtEnv .llbcPlus prog n S_l s (.done r S₁_l) ∧
      StateRel S₁_l.Ω Ω₁_sharp ∧
      (r, Ω₁_sharp) ∈ S_out) := by
  obtain ⟨S_sharp, hΩ_sharp, hrel_env⟩ := hrel.exists_envState_of_wf hS_wf
  subst hΩ_sharp
  rcases forward_simulation_llbcSharp_to_llbcPlus_env hbc n hS hS_wf hrel_env heval with
    hdiv | hpanic | ⟨r, S₁_l, S₁_sharp, hr, hdone, hrel₁, hmem⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl hpanic)
  · exact Or.inr (Or.inr ⟨r, S₁_l, S₁_sharp.Ω, hr, hdone, hrel₁.toStateRel, hmem⟩)

/-- **Theorem 4.1 (`forward_simulation_llbcSharp_to_llbc`, Section 4 of arXiv:2404.02680)**:
    Specializing Lemma D.5 to a concrete bundled `LLBC` state `S` (`S.isConcrete`), if every function in
    `prog` borrow-checks (`∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, BorrowChecksHLLC prog prog_hllc fd fd_hllc`),
    `StateRel S.Ω Ω_sharp` (`S.Ω ≤ Ω#`), and `SymEvalStmtHLLC prog prog_hllc Ω_sharp s S_out K e`,
    then for every step index `n`:
    1. Either `StepEvalStmtEnv .llbc prog n S s .div`,
    2. Or `∃ S₁, StepEvalStmtEnv .llbc prog n S s (.done .panic S₁)`,
    3. Or `∃ r S₁ Ω₁_sharp, r ≠ .panic ∧ StepEvalStmtEnv .llbc prog n S s (.done r S₁) ∧ StateRel S₁.Ω Ω₁_sharp ∧ (r, Ω₁_sharp) ∈ S_out`. -/
theorem forward_simulation_llbcSharp_to_llbc
    {prog : Prog} {prog_hllc : HLLC.Prog}
    {S : EnvState} {Ω_sharp : State} {s : Stmt} {S_out : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (hbc : ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, BorrowChecksHLLC prog prog_hllc fd fd_hllc)
    (hS : S.isConcrete)
    (hS_wf : S.WF)
    (hrel : StateRel S.Ω Ω_sharp)
    (heval : SymEvalStmtHLLC prog prog_hllc Ω_sharp s S_out K e)
    (n : Nat) :
    StepEvalStmtEnv .llbc prog n S s .div ∨
    (∃ S₁, StepEvalStmtEnv .llbc prog n S s (.done .panic S₁)) ∨
    (∃ r S₁ Ω₁_sharp,
      r ≠ .panic ∧
      StepEvalStmtEnv .llbc prog n S s (.done r S₁) ∧
      StateRel S₁.Ω Ω₁_sharp ∧
      (r, Ω₁_sharp) ∈ S_out) := by
  rcases forward_simulation_llbcSharp_to_llbcPlus hbc n hS hS_wf hrel heval with
    hdiv | ⟨S₁, hpanic⟩ | ⟨r, S₁, Ω₁_sharp, hr, hdone, hrel₁, hmem⟩
  · exact Or.inl ((stepEvalStmtEnv_llbcPlus_iff_llbc hS).mp hdiv)
  · exact Or.inr (Or.inl ⟨S₁, (stepEvalStmtEnv_llbcPlus_iff_llbc hS).mp hpanic⟩)
  · exact Or.inr (Or.inr ⟨r, S₁, Ω₁_sharp, hr, (stepEvalStmtEnv_llbcPlus_iff_llbc hS).mp hdone, hrel₁, hmem⟩)

/-- Bundled `StateRelEnv` variant of `forward_simulation_llbcSharp_to_llbc`. -/
theorem forward_simulation_llbcSharp_to_llbc_env
    {prog : Prog} {prog_hllc : HLLC.Prog}
    {S S_sharp : EnvState} {s : Stmt} {S_out : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (hbc : ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, BorrowChecksHLLC prog prog_hllc fd fd_hllc)
    (hS : S.isConcrete)
    (hS_wf : S.WF)
    (hrel : StateRelEnv S S_sharp)
    (heval : SymEvalStmtHLLC prog prog_hllc S_sharp.Ω s S_out K e)
    (n : Nat) :
    StepEvalStmtEnv .llbc prog n S s .div ∨
    (∃ S₁, StepEvalStmtEnv .llbc prog n S s (.done .panic S₁)) ∨
    (∃ r S₁ S₁_sharp,
      r ≠ .panic ∧
      StepEvalStmtEnv .llbc prog n S s (.done r S₁) ∧
      StateRelEnv S₁ S₁_sharp ∧
      (r, S₁_sharp.Ω) ∈ S_out) := by
  rcases forward_simulation_llbcSharp_to_llbcPlus_env hbc n hS hS_wf hrel heval with
    hdiv | ⟨S₁, hpanic⟩ | ⟨r, S₁, S₁_sharp, hr, hdone, hrel₁, hmem⟩
  · exact Or.inl ((stepEvalStmtEnv_llbcPlus_iff_llbc hS).mp hdiv)
  · exact Or.inr (Or.inl ⟨S₁, (stepEvalStmtEnv_llbcPlus_iff_llbc hS).mp hpanic⟩)
  · exact Or.inr (Or.inr ⟨r, S₁, S₁_sharp, hr, (stepEvalStmtEnv_llbcPlus_iff_llbc hS).mp hdone, hrel₁, hmem⟩)

end LeanDev.LLBCSharp
