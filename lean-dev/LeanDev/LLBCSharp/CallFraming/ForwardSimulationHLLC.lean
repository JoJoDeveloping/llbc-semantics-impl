/-
  HLLC-tracking call-framed forward simulation (`LLBC# → LLBC+` with typed HLLC evaluation
  equivalence): assembly of the per-case lemmas by fuel induction and `SymEvalStmtHLLC.rec`.
-/
import LeanDev.LLBCSharp.CallFraming.FwdSimHLLC.CasesBasic
import LeanDev.LLBCSharp.CallFraming.FwdSimHLLC.CasesSymBranch
import LeanDev.LLBCSharp.CallFraming.FwdSimHLLC.CaseAssign
import LeanDev.LLBCSharp.CallFraming.FwdSimHLLC.CasesRel
import LeanDev.LLBCSharp.CallFraming.FwdSimHLLC.CasesLoop
import LeanDev.LLBCSharp.CallFraming.FwdSimHLLC.CaseCall

namespace LeanDev.LLBCSharp

/-- **HLLC-tracking call-framed forward simulation** (Lemma D.5 with the §5.1 HLLC evaluation
    clauses): for every fuel `n`, every call frame `CallFrameSubst sub Ω_init Ω_f` with
    order-preserving `sub`, and every symbolic evaluation `SymEvalStmtHLLC prog prog_hllc Ω_r s S K e`,
    a concrete `LLBC+` state related to the HLLC-tracked state `S_fr` (`S_fr.Ω = Ω_f ∪ Ω_r[sub]`)
    either diverges, or panics together with the HLLC expression `(e[sub]).substMany S_fr.ρ`, or
    terminates on a non-panic branch `i` whose post-state is related to an HLLC-tracked state
    `S₁_fr` with `TypedEvalEquiv τ_out ((e[sub]).substMany S_fr.ρ) ((K[i][sub]).substMany S₁_fr.ρ)`. -/
theorem forward_simulation_hllc_framed {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) (n : Nat) :
    FwdSimHLLCFuelIH prog prog_hllc n := by
  induction n with
  | zero =>
    intro Ω_f Ω_init sub _ _ Ω_r s S K e _ τ_out S_l S_fr _ _ _
    exact Or.inl (.zero S_l s)
  | succ k ih_fuel =>
    intro Ω_f Ω_init sub hcall hord Ω_r s S K e heval
    refine @SymEvalStmtHLLC.rec prog prog_hllc
      (fun Ω_r s S K e _ => FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω_r s S K e)
      (fun S₀ s₁ S K K₀ _ => FwdSimHLLCContGoal prog prog_hllc (k + 1) Ω_f Ω_init sub S₀ s₁ S K K₀)
      (fun _ _ _ _ _ _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
      Ω_r s S K e heval
    · -- reorg
      intro Ω₀ Ω₁ s S K e₀ e₁ hreorg heval ih
      exact fwdSimHLLC_reorg hbc hcall hord hreorg heval ih
    · -- skip
      intro Ω k_e
      exact fwdSimHLLC_skip hbc hcall Ω k_e
    · -- seq
      intro Ω s₀ s₁ S₀ S K₀ K e₀ heval₀ hcont ih₀ ih_cont
      exact fwdSimHLLC_seq hbc heval₀ hcont ih₀ ih_cont
    · -- ifTrue
      intro Ω Ω' op s₀ s₁ S K e hcond heval htys ih
      exact fwdSimHLLC_ifTrue hbc hcall hcond heval htys ih
    · -- ifFalse
      intro Ω Ω' op s₀ s₁ S K e hcond heval htys ih
      exact fwdSimHLLC_ifFalse hbc hcall hcond heval htys ih
    · -- ifSymbolic
      intro Ω Ω' op v σ s₀ s₁ S₀ S₁ K₀ K₁ e₀ e₁ hcond hsym heval₀ heval₁ htys ih₀ ih₁
      exact fwdSimHLLC_ifSymbolic hbc hcall hord hcond hsym heval₀ heval₁ htys ih₀ ih₁
    · -- matchSum
      intro Ω p s₀ s₁ s v S K e hread hbranch _ ih
      exact fwdSimHLLC_matchSum hcall hread hbranch ih
    · -- matchSymbolic
      intro Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ K₀ K₁ e₀ e₁ hread hsym hfresh₀ hfresh₁ heval₀ heval₁ ih₀ ih₁
      exact fwdSimHLLC_matchSymbolic hbc hcall hord hread hsym hfresh₀ hfresh₁ heval₀ heval₁ ih₀ ih₁
    · -- output
      intro Ω p v v' k_e hread hcopy
      exact fwdSimHLLC_output hbc hcall hread hcopy
    · -- assign
      intro Ω Ω' Ω'' p rv h v v_p u k_e hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_rv hty_v hty_p hty_bor
      exact fwdSimHLLC_assign hbc hcall hord hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_rv hty_v hty_p hty_bor
    · -- ret
      intro Ω k_e
      exact fwdSimHLLC_ret hbc hcall Ω k_e
    · -- panic
      intro Ω k_e
      exact fwdSimHLLC_panic Ω k_e
    · -- brk
      intro Ω i k_e
      exact fwdSimHLLC_brk hbc hcall Ω i k_e
    · -- cont
      intro Ω i k_e
      exact fwdSimHLLC_cont hbc hcall Ω i k_e
    · -- loop
      intro Ω s S_body S K_body K e_body hbody hcont ih_body _
      exact fwdSimHLLC_loop hbc hcall hord hbody hcont ih_body ih_fuel
    · -- callSymbolic
      intro Ω₀ Ω_n Ω_abs Ω' dest fnName args fd argVals As v_out v_p h u k_e hfd hargs hinst habs hres hlook hoverwrite hupd
        hfresh hsize_p hsize_v htys_args _ _ hty_out hty_p hty_bor
      exact fwdSimHLLC_callSymbolic hbc hcall hord hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
        htys_args hty_out hty_p hty_bor ih_fuel
    · -- join
      intro Ω s S₀ S K₀ K e heval hlen₀ hlen hjoin hback ih
      exact fwdSimHLLC_join hbc hcall hord heval hlen₀ hlen hjoin hback ih
    · -- loopFixpoint
      intro Ω₀ Ω_inv s S_body S_exit S K_body K_exit K e_body e_loop hinit hbody hlen_body hinv hexit hcont ih_body _
      exact fwdSimHLLC_loopFixpoint hbc hcall hord hinit hbody hlen_body hinv hexit hcont ih_body ih_fuel
    · -- postReorg
      intro Ω s S₀ S K₀ K e heval hlen₀ hlen hreorg hback ih
      exact fwdSimHLLC_postReorg hbc hcall hord heval hlen₀ hlen hreorg hback ih
    · -- SymEvalContHLLC.nil
      intro s₁
      exact fwdSimHLLCCont_nil s₁
    · -- SymEvalContHLLC.consUnit
      intro Ω rest S₁ S_rest s₁ K₁ K_rest K₀_rest k_unit heval₁ _ ih₁ ih_rest
      exact fwdSimHLLCCont_consUnit heval₁ ih₁ ih_rest
    · -- SymEvalContHLLC.consNonUnit
      intro r Ω rest S_rest s₁ K_rest K₀_rest k_e hr _ ih_rest
      exact fwdSimHLLCCont_consNonUnit hr ih_rest
    · intros; trivial
    · intros; trivial
    · intros; trivial
    · intros; trivial
    · intros; trivial
    · intros; trivial
    · intros; trivial

/-! ## Unframed corollaries -/

private theorem State.empty_union_left' (Ω : State) : State.empty.union Ω = Ω :=
  State.ext (fun i => State.union_apply_of_left_none (State.empty_apply i)) rfl

private theorem State.empty_not_contains' {P : Val → Bool} {Q : RegionAbs → Bool} :
    ¬ ((∃ id v, State.empty id = some v ∧ P v = true) ∨ (∃ A ∈ State.empty.abs, Q A = true)) := by
  rintro (⟨id, _, hg, _⟩ | ⟨_, hm, _⟩)
  · rw [State.empty_apply] at hg; cases hg
  · simp [State.empty] at hm

/-- The identity substitution is a call frame with the empty frame state. -/
theorem CallFrameSubst.idSubst_empty (Ω_init : State) : CallFrameSubst IdSubst.idSubst Ω_init State.empty where
  inj := IdSubst.Injective.idSubst
  var_eq := rfl
  freshSym _ := State.empty_not_contains'
  freshAbsId _ := by rintro ⟨_, hm, _⟩; simp [State.empty] at hm
  freshUnnamed _ := rfl
  disj_var _ := .inl rfl
  extBorrow _ hnf := False.elim (hnf State.empty_not_contains')
  noLoanShr_f_of_borrowMut _ _ := State.empty_not_contains'
  noLoanMut_f_of_borrowShrRes _ _ := State.empty_not_contains'
  noBorrowMut_f _ _ := State.empty_not_contains'
  noBorrowShrRes_f_of_borrowMut _ _ := State.empty_not_contains'

/-- **Forward simulation `LLBC# → LLBC+` with HLLC evaluation clauses** (unframed form, §5.1):
    from a concrete `LLBC+` state `S_l` related to the HLLC-tracked symbolic state `S_fr`, the
    symbolic evaluation `SymEvalStmtHLLC prog prog_hllc S_fr.Ω s S K e` is simulated: divergence,
    or a panic matched by a panic of `e.substMany S_fr.ρ`, or a non-panic branch `i` with a typed
    evaluation equivalence between `e.substMany S_fr.ρ` and `K[i].substMany S₁_fr.ρ`. -/
theorem forward_simulation_llbcSharp_to_hllc {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) (n : Nat)
    {S_l S_fr : EnvState} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr} {τ_out : HLLC.Ty}
    (hS_l : S_l.isConcrete) (hS_wf : S_l.WF) (hsem : S_fr.TypedSemWF prog_hllc) (hrel : StateRelEnv S_l S_fr)
    (heval : SymEvalStmtHLLC prog prog_hllc S_fr.Ω s S K e)
    (hK : ContsWellTyped prog_hllc S K τ_out) (hsynth : ∀ k ∈ K, SynthCont k) :
    StepEvalStmtEnv .llbcPlus prog n S_l s .div ∨
    ((∃ S₁_l, StepEvalStmtEnv .llbcPlus prog n S_l s (.done .panic S₁_l)) ∧
      ∃ m, HLLC.StepEval prog_hllc m (e.substMany S_fr.ρ) .panic) ∨
    (∃ r S₁_l, ∃ i, ∃ (hi : i < S.length) (hiK : i < K.length), ∃ S₁_fr, r ≠ .panic ∧ (S[i]'hi).1 = r ∧
      StepEvalStmtEnv .llbcPlus prog n S_l s (.done r S₁_l) ∧ S₁_fr.Ω = (S[i]'hi).2 ∧
      S₁_fr.TypedSemWF prog_hllc ∧ StateRelEnv S₁_l S₁_fr ∧
      TypedEvalEquiv prog_hllc τ_out (e.substMany S_fr.ρ) ((K[i]'hiK).substMany S₁_fr.ρ)) := by
  have hcall := CallFrameSubst.idSubst_empty S_fr.Ω
  rcases forward_simulation_hllc_framed hbc n hcall IdSubst.OrderPreserving.idSubst heval τ_out S_l S_fr
      ⟨hS_l, hS_wf, fun _ => Iff.rfl, hcall.extBorrow, by rw [State.applySubst_idSubst, State.empty_union_left'],
        hsem, hrel⟩ hK hsynth with
    hdiv | ⟨hpanic, m, hm⟩ | ⟨r, S₁_l, i, hi, hiK, S₁_fr, hr, hri, heval_l, hΩ₁, hsem₁, hrel₁, _, hteq⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl ⟨hpanic, m, by simpa [HLLC.Expr.applySubst_idSubst] using hm⟩)
  · refine Or.inr (Or.inr ⟨r, S₁_l, i, hi, hiK, S₁_fr, hr, hri, heval_l, ?_, hsem₁, hrel₁, ?_⟩)
    · rw [hΩ₁, State.applySubst_idSubst, State.empty_union_left']
    · simpa [HLLC.Expr.applySubst_idSubst] using hteq

/-- **Body-level simulation of a parameterless borrow-checked function** from its base initial
    bundled state `initSymState [] []` (in `.llbc` mode): divergence, or a panic matched by an HLLC
    panic of the closed call `fd.name()`, or a non-panic termination. -/
theorem borrowChecksHLLC_body_sim {prog : Prog} {prog_hllc : HLLC.Prog} {fd : FunDecl}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc)
    (hfd : prog.findFun? fd.name = some fd) (hparams : fd.params = []) (n : Nat)
    (hS : (EnvState.ofState (fd.initSymState [] []) HLLCEnv.empty).isConcrete)
    (hS_wf : (EnvState.ofState (fd.initSymState [] []) HLLCEnv.empty).WF) :
    let S_init := EnvState.ofState (fd.initSymState [] []) HLLCEnv.empty
    StepEvalStmtEnv .llbc prog n S_init fd.body .div ∨
    ((∃ S'_l, StepEvalStmtEnv .llbc prog n S_init fd.body (.done .panic S'_l)) ∧
      ∃ m, HLLC.StepEval prog_hllc m (.call fd.name []) .panic) ∨
    (∃ r S'_l, r ≠ .panic ∧ StepEvalStmtEnv .llbc prog n S_init fd.body (.done r S'_l)) := by
  intro S_init
  obtain ⟨fd_hllc, Ω_f, Ω_init, sub, S₂_fr, S_body, K_body, e_body, hfind_h, hparams_h, hcall, hord, hΩ₂_fr, hsem₂,
    hrel₂, heval, hK, hsynth, hcallee⟩ := callee_entry_hllc_nil_params hbc hfd hparams hS hS_wf
  rcases forward_simulation_hllc_framed hbc n hcall hord heval (eraseReturnTy fd) S_init S₂_fr
      ⟨hS, hS_wf, fun _ => Iff.rfl, hcall.extBorrow, hΩ₂_fr, hsem₂, hrel₂⟩ hK hsynth with
    hdiv | ⟨⟨S'_l, hpanic⟩, m, hm⟩ | ⟨r, S'_l, _, _, _, _, hr, _, hdone, _⟩
  · exact Or.inl ((stepEvalStmtEnv_llbcPlus_iff_llbc hS).mp hdiv)
  · obtain ⟨m', hm'⟩ := hcallee.panic_iff.mpr ⟨m, hm⟩
    exact Or.inr (Or.inl ⟨⟨S'_l, (stepEvalStmtEnv_llbcPlus_iff_llbc hS).mp hpanic⟩, m' + 1,
      .callVal (.nil m') hfind_h (by rw [hparams_h]; rfl) hm'⟩)
  · exact Or.inr (Or.inr ⟨r, S'_l, hr, (stepEvalStmtEnv_llbcPlus_iff_llbc hS).mp hdone⟩)

end LeanDev.LLBCSharp
