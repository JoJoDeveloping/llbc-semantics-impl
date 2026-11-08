/-
  Loop cases of the HLLC-tracking call-framed forward simulation:
  `fwdSimHLLC_loop` (`SymEvalStmtHLLC.loop`) and `fwdSimHLLC_loopFixpoint` (`SymEvalStmtHLLC.loopFixpoint`).
-/
import LeanDev.LLBCSharp.CallFraming.FwdSimHLLC.Core

namespace LeanDev.LLBCSharp

/-! ## 1. Index bookkeeping helpers -/

private theorem mem_of_getElem_fst {S : List (Outcome × State)} {i : Nat} (hi : i < S.length) {r : Outcome}
    (hr : (S[i]'hi).1 = r) : (r, (S[i]'hi).2) ∈ S := by
  have h : S[i]'hi = (r, (S[i]'hi).2) := Prod.ext hr rfl
  rw [← h]; exact List.getElem_mem hi

/-- Leaf typing is inherited along an index map into a typed branch list. -/
private theorem contsWellTyped_of_index_map {prog_hllc : HLLC.Prog} {S' S : List (Outcome × State)}
    {K' K : List HLLC.Expr} {τ : HLLC.Ty}
    (hmap : ∀ (i : Nat) (hi : i < S'.length) (hiK : i < K'.length),
      ∃ (j : Nat) (hj : j < S.length) (hjK : j < K.length), S[j]'hj = S'[i]'hi ∧ K[j]'hjK = K'[i]'hiK)
    (hK : ContsWellTyped prog_hllc S K τ) : ContsWellTyped prog_hllc S' K' τ := by
  intro i hi hiK Γ hw
  obtain ⟨j, hj, hjK, hS, hK'⟩ := hmap i hi hiK
  rw [← hK']; exact hK j hj hjK Γ (by rw [hS]; exact hw)

/-- Synthesis is inherited along an index map into a synthesized branch list. -/
private theorem synthConts_of_index_map {S' S : List (Outcome × State)} {K' K : List HLLC.Expr}
    (hlen : S'.length = K'.length)
    (hmap : ∀ (i : Nat) (hi : i < S'.length) (hiK : i < K'.length),
      ∃ (j : Nat) (hj : j < S.length) (hjK : j < K.length), S[j]'hj = S'[i]'hi ∧ K[j]'hjK = K'[i]'hiK)
    (hsynth : ∀ k ∈ K, SynthCont k) : ∀ k ∈ K', SynthCont k := by
  intro k hk
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
  obtain ⟨j, _, hjK, _, hK⟩ := hmap i (by omega) hi
  rw [← hK]; exact hsynth _ (List.getElem_mem hjK)

/-- The exit continuations of a loop continuation are synthesized when the final ones are. -/
private theorem synthConts_of_loopCont {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr}
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit)
    (hsynth : ∀ k ∈ K, SynthCont k) : ∀ k ∈ K_exit, SynthCont k := by
  induction S_exit generalizing S K K_exit with
  | nil => cases hcont; exact hsynth
  | cons _ _ ih =>
    cases hcont with
    | consBreakInner hrest | consBreakOuter hrest | consContinueOuter hrest | consPanic hrest | consReturn hrest =>
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hsynth _ List.mem_cons_self
      · exact ih hrest (synthConts_tail hsynth) _ hk
    | consContinueInner hloop hrest =>
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hloop.preserves_synthCont (synthConts_append_left hsynth)
      · exact ih hrest (synthConts_append_right hsynth) _ hk

/-- `SymEvalLoopContHLLC.index_cases`, restated with `getElem` indexing. -/
private theorem loopCont_index_cases {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr}
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit)
    (i : Nat) (hi : i < S_exit.length) (hiK : i < K_exit.length) :
    ((S_exit[i]'hi).1 = .brk 0 ∧ ∃ (j : Nat) (hj : j < S.length) (hjK : j < K.length),
      S[j]'hj = (.unit, (S_exit[i]'hi).2) ∧ K[j]'hjK = K_exit[i]'hiK) ∨
    (∃ n, (S_exit[i]'hi).1 = .brk (n + 1) ∧ ∃ (j : Nat) (hj : j < S.length) (hjK : j < K.length),
      S[j]'hj = (.brk n, (S_exit[i]'hi).2) ∧ K[j]'hjK = K_exit[i]'hiK) ∨
    ((S_exit[i]'hi).1 = .cont 0 ∧ ∃ (S_loop : List (Outcome × State)) (K_loop : List HLLC.Expr) (e_loop : HLLC.Expr),
      SymEvalStmtHLLC prog prog_hllc (S_exit[i]'hi).2 (.loop s) S_loop K_loop e_loop ∧
      K_exit[i]'hiK = e_loop ∧
      ∀ (l : Nat) (hl : l < S_loop.length) (hlK : l < K_loop.length),
        ∃ (j : Nat) (hj : j < S.length) (hjK : j < K.length),
          S[j]'hj = S_loop[l]'hl ∧ K[j]'hjK = K_loop[l]'hlK) ∨
    (∃ n, (S_exit[i]'hi).1 = .cont (n + 1) ∧ ∃ (j : Nat) (hj : j < S.length) (hjK : j < K.length),
      S[j]'hj = (.cont n, (S_exit[i]'hi).2) ∧ K[j]'hjK = K_exit[i]'hiK) ∨
    ((S_exit[i]'hi).1 = .panic ∧ ∃ (j : Nat) (hj : j < S.length) (hjK : j < K.length),
      S[j]'hj = (.panic, (S_exit[i]'hi).2) ∧ K[j]'hjK = K_exit[i]'hiK) ∨
    ((S_exit[i]'hi).1 = .ret ∧ ∃ (j : Nat) (hj : j < S.length) (hjK : j < K.length),
      S[j]'hj = (.ret, (S_exit[i]'hi).2) ∧ K[j]'hjK = K_exit[i]'hiK) :=
  hcont.index_cases i hi hiK

/-- A call-framed, typed HLLC-tracked state yields a typing environment for the framed state. -/
private theorem exists_envWellTyped_of_framed {prog_hllc : HLLC.Prog} {sub : IdSubst} (hinj : sub.Injective)
    {Ω_f Ω : State} {S_fr : EnvState} (hΩ : S_fr.Ω = Ω_f.union (Ω.applySubst sub))
    (hsem : S_fr.TypedSemWF prog_hllc) : ∃ Γ, EnvWellTyped Ω Γ :=
  ⟨_, EnvWellTyped.pullback_frame_applySubst hinj (by rw [← hΩ]; exact hsem.wf.wf_Ω.canonicalEnvWellTyped)⟩

/-! ## 2. Exit branches of a loop body through the loop continuation -/

/-- Exit branch `i` of a loop body (post-state `S_exit[i]`, continuation `K_exit[i]`) dispatched through
    the loop continuation `hcont`: `brk`/`cont`/`ret` outcomes are re-indexed into `S`/`K`, and `.cont 0`
    re-enters the loop via the fuel induction hypothesis. -/
private theorem fwdSimHLLC_loopCont_exit {prog : Prog} {prog_hllc : HLLC.Prog} {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    {s : Stmt} {S_exit S : List (Outcome × State)} {K K_exit : List HLLC.Expr}
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit)
    (i : Nat) (hi : i < S_exit.length) (hiK : i < K_exit.length)
    {r₀ : Outcome} {S_l S₁_l S_fr S₁_fr : EnvState} {e : HLLC.Expr} {τ_out : HLLC.Ty}
    (hr₀_np : r₀ ≠ .panic) (hri : (S_exit[i]'hi).1 = r₀)
    (heval_b : StepEvalStmtEnv .llbcPlus prog (k + 1) S_l s (.done r₀ S₁_l))
    (hctx₁ : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S₁_l S₁_fr (S_exit[i]'hi).2)
    (hK : ContsWellTyped prog_hllc S K τ_out) (hsynth : ∀ k ∈ K, SynthCont k)
    (ih_fuel : FwdSimHLLCFuelIH prog prog_hllc k)
    (hteq : TypedEvalEquiv prog_hllc τ_out ((e.applySubst sub).substMany S_fr.ρ)
      (((K_exit[i]'hiK).applySubst sub).substMany S₁_fr.ρ))
    (hback : ∀ B ∈ Ω_f.abs, S₁_fr.ρ.lookup? (backVar B.absId) = S_fr.ρ.lookup? (backVar B.absId)) :
    FramedSimStepOutcomeHLLC prog prog_hllc (k + 1) S_l S_fr Ω_f sub (.loop s) S K e τ_out := by
  rcases loopCont_index_cases hcont i hi hiK with
    ⟨hr, j, hj, hjK, hS, hK'⟩ | ⟨n, hr, j, hj, hjK, hS, hK'⟩ | ⟨hr, S_loop, K_loop, e_loop, hloop_r, hk, hsub⟩ |
    ⟨n, hr, j, hj, hjK, hS, hK'⟩ | ⟨hr, _⟩ | ⟨hr, j, hj, hjK, hS, hK'⟩
  · obtain rfl : r₀ = .brk 0 := hri.symm.trans hr
    exact Or.inr (Or.inr ⟨.unit, S₁_l, j, hj, hjK, S₁_fr, by decide, by rw [hS], .loopBreakInner heval_b,
      by rw [hS]; exact hctx₁.Ω_eq, hctx₁.sem, hctx₁.rel, hback, by rw [hK']; exact hteq⟩)
  · obtain rfl : r₀ = .brk (n + 1) := hri.symm.trans hr
    exact Or.inr (Or.inr ⟨.brk n, S₁_l, j, hj, hjK, S₁_fr, by nofun, by rw [hS], .loopBreakOuter heval_b,
      by rw [hS]; exact hctx₁.Ω_eq, hctx₁.sem, hctx₁.rel, hback, by rw [hK']; exact hteq⟩)
  · obtain rfl : r₀ = .cont 0 := hri.symm.trans hr
    have hteq' : TypedEvalEquiv prog_hllc τ_out ((e.applySubst sub).substMany S_fr.ρ)
        ((e_loop.applySubst sub).substMany S₁_fr.ρ) := by rw [← hk]; exact hteq
    have h₂ := ih_fuel hcall hord hloop_r τ_out S₁_l S₁_fr hctx₁ (contsWellTyped_of_index_map hsub hK)
      (synthConts_of_index_map hloop_r.length_eq hsub hsynth)
    have h₃ : FramedSimStepOutcomeHLLC prog prog_hllc (k + 1) S_l S₁_fr Ω_f sub (.loop s) S K e_loop τ_out :=
      (h₂.map_index hsub).map_stmt fun _ h => .loopContinueInner heval_b h
    exact h₃.map_expr hteq' hback
  · obtain rfl : r₀ = .cont (n + 1) := hri.symm.trans hr
    exact Or.inr (Or.inr ⟨.cont n, S₁_l, j, hj, hjK, S₁_fr, by nofun, by rw [hS], .loopContinueOuter heval_b,
      by rw [hS]; exact hctx₁.Ω_eq, hctx₁.sem, hctx₁.rel, hback, by rw [hK']; exact hteq⟩)
  · exact absurd (hri.symm.trans hr) hr₀_np
  · obtain rfl : r₀ = .ret := hri.symm.trans hr
    exact Or.inr (Or.inr ⟨.ret, S₁_l, j, hj, hjK, S₁_fr, by decide, by rw [hS], .loopReturn heval_b,
      by rw [hS]; exact hctx₁.Ω_eq, hctx₁.sem, hctx₁.rel, hback, by rw [hK']; exact hteq⟩)

/-! ## 3. The `loop` case -/

theorem fwdSimHLLC_loop {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    {Ω : State} {s : Stmt} {S_body S : List (Outcome × State)} {K_body K : List HLLC.Expr} {e_body : HLLC.Expr}
    (hbody : SymEvalStmtHLLC prog prog_hllc Ω s S_body K_body e_body)
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_body s S K K_body)
    (ih_body : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω s S_body K_body e_body)
    (ih_fuel : FwdSimHLLCFuelIH prog prog_hllc k) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω (.loop s) S K e_body := by
  intro τ_out S_l S_fr hctx hK hsynth
  have hsig := progSigsMatch_of_forall₂_borrowChecksHLLC hbc
  rcases ih_body τ_out S_l S_fr hctx (symEvalLoopContHLLC_hasType hsig hcont hK) (synthConts_of_loopCont hcont hsynth)
    with hdiv_b | ⟨⟨S₁_l, hpanic_b⟩, hp⟩ |
      ⟨r₀, S₁_l, i, hi, hiK, S₁_fr, hr₀_np, hri, heval_b, hΩ₁, hsem₁, hrel₁, hback₁, hteq_b⟩
  · exact Or.inl (.loopDiv hdiv_b)
  · exact Or.inr (Or.inl ⟨⟨S₁_l, .loopPanic hpanic_b⟩, hp⟩)
  · exact fwdSimHLLC_loopCont_exit hcall hord hcont i hi hiK hr₀_np hri heval_b
      (hctx.of_done hbody (mem_of_getElem_fst hi hri) ((heval_b.to_llbc_of_isConcrete hctx.conc).1 _ _ rfl)
        (heval_b.preserves_wf hctx.wf) hΩ₁ hsem₁ hrel₁)
      hK hsynth ih_fuel hteq_b hback₁

/-! ## 4. The `loopFixpoint` case -/

theorem fwdSimHLLC_loopFixpoint {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    {Ω₀ Ω_inv : State} {s : Stmt} {S_body S_exit S : List (Outcome × State)}
    {K_body K_exit K : List HLLC.Expr} {e_body e_loop : HLLC.Expr}
    (hinit : StateRelHLLC Ω₀ Ω_inv
      (buildLoopExpr Ω_inv.loopAccVars (S_exit.map (fun p => p.2.loopAccVars)) e_body K_exit) e_loop)
    (hbody : SymEvalStmtHLLC prog prog_hllc Ω_inv s S_body K_body e_body)
    (hlen_body : S_body.length = K_body.length)
    (hinv : ∀ (i : Nat) (hi : i < S_body.length),
      ((S_body[i]'hi).1 = .cont 0 ∧
        StateRelHLLC (S_body[i]'hi).2 Ω_inv (.inl (accTupleExpr Ω_inv.loopAccVars)) (K_body[i]'(by omega))) ∨
      (∃ (j : Nat) (hj : j < S_exit.length),
        S_body[i]'hi = S_exit[j]'hj ∧
        K_body[i]'(by omega) = .inr (sumInj j S_exit.length (accTupleExpr (S_exit[j]'hj).2.loopAccVars))))
    (hexit : ∀ r Ω', (r, Ω') ∈ S_exit → (r, Ω') ∈ S_body)
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit)
    (ih_body : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω_inv s S_body K_body e_body)
    (ih_fuel : FwdSimHLLCFuelIH prog prog_hllc k) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω₀ (.loop s) S K e_loop := by
  intro τ_out S_l S_fr hctx hK hsynth
  have hprog := progWellTyped_of_borrowChecksHLLC hbc
  have hprog_fo := progFirstOrder_of_borrowChecksHLLC hbc
  have hsig := progSigsMatch_of_forall₂_borrowChecksHLLC hbc
  have hlen_exit : S_exit.length = K_exit.length := hcont.length_eq.1
  -- The whole loop derivation, restarted at the invariant state.
  have hloop_inv : SymEvalStmtHLLC prog prog_hllc Ω_inv (.loop s) S K
      (buildLoopExpr Ω_inv.loopAccVars (S_exit.map fun p => p.2.loopAccVars) e_body K_exit) :=
    .loopFixpoint (.refl Ω_inv _) hbody hlen_body hinv hexit hcont
  have hwt_loop := contWellTyped_of_contsWellTyped hsig hloop_inv hK
  have hk_loop := hloop_inv.preserves_synthCont hsynth
  -- Leaf typing and synthesis of the body at the loop body type.
  have hwt_cont : ContWellTyped prog_hllc Ω_inv (.inl (accTupleExpr Ω_inv.loopAccVars)) (loopBodyTy Ω_inv S_exit) :=
    fun _ hw => .inl (accTupleExpr_loopHasType hw)
  have hk_cont : SynthCont (HLLC.Expr.inl (accTupleExpr Ω_inv.loopAccVars)) :=
    (SynthCont.accTupleExpr _ fun _ hx idx => State.loopAccVars_ne_tmpVar _ hx idx).inl
  have hK_body : ContsWellTyped prog_hllc S_body K_body (loopBodyTy Ω_inv S_exit) := by
    intro i hi hiK Γ_i hw_i
    rcases hinv i hi with ⟨_, hrel_cont⟩ | ⟨j, hj, hS_eq, hK_eq⟩
    · exact stateRelHLLC_hasType hrel_cont hwt_cont hw_i
    · rw [hK_eq]
      have hw_j : EnvWellTyped (S_exit[j]'hj).2 Γ_i := by rwa [← hS_eq]
      have hj' : j < (S_exit.map fun p => mkTupleTy (loopStateAccTys p.2)).length := by simp [hj]
      have hacc : HLLC.HasType prog_hllc Γ_i (accTupleExpr (S_exit[j]'hj).2.loopAccVars)
          ((S_exit.map fun p => mkTupleTy (loopStateAccTys p.2))[j]'hj') := by
        simpa only [List.getElem_map] using accTupleExpr_loopHasType hw_j
      refine .inr ?_
      simpa only [List.length_map] using sumInj_loopHasType hj' hacc
  have hsynth_body : ∀ k ∈ K_body, SynthCont k := by
    intro k hk
    obtain ⟨i, hiK, rfl⟩ := List.getElem_of_mem hk
    rcases hinv i (by omega) with ⟨_, hrel_cont⟩ | ⟨j, _, _, hK_eq⟩
    · exact hrel_cont.preserves_synthCont hk_cont
    · rw [hK_eq]
      exact ((SynthCont.accTupleExpr _ fun _ hx idx => State.loopAccVars_ne_tmpVar _ hx idx).sumInj j _).inr
  have hwt_body : ContWellTyped prog_hllc Ω_inv e_body (loopBodyTy Ω_inv S_exit) :=
    contWellTyped_of_contsWellTyped hsig hbody hK_body
  have hK_exit := symEvalLoopContHLLC_hasType hsig hcont hK
  have hsynth_exit := synthConts_of_loopCont hcont hsynth
  -- Move the HLLC-tracked state to the invariant.
  obtain ⟨S_fr_inv, hΩ_inv, hsem_inv, hrel_inv, hback_inv, hteq_init⟩ :=
    StateRelHLLC.typedEval_hllc_of_callFrame_keep_abs hprog hprog_fo hcall hord hinit hctx.dom hctx.inv
      hctx.Ω_eq hctx.sem hk_loop hwt_loop
  have hctx_inv : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S_l S_fr_inv Ω_inv :=
    ⟨hctx.conc, hctx.wf, fun x => (hinit.toStateRel.var_eq_none_iff x).symm.trans (hctx.dom x),
     fun ℓ hnf => ExtBorrowInv.of_stateRelHLLC hinit (hctx.inv ℓ hnf), hΩ_inv, hsem_inv, hctx.rel.trans hrel_inv⟩
  have hwt_inv : ∃ Γ, EnvWellTyped Ω_inv Γ := exists_envWellTyped_of_framed hcall.inj hΩ_inv hsem_inv
  have hwt_exits : ∀ (j : Nat) (hj : j < S_exit.length), ∃ Γ, EnvWellTyped (S_exit[j]'hj).2 Γ := fun j hj =>
    symEvalStmtHLLC_preserves_envWellTyped hbody hwt_inv (S_exit[j]'hj).1 (S_exit[j]'hj).2
      (hexit _ _ (by rw [Prod.eta]; exact List.getElem_mem hj))
  refine FramedSimStepOutcomeHLLC.map_expr ?_ hteq_init.symm hback_inv
  rcases ih_body (loopBodyTy Ω_inv S_exit) S_l S_fr_inv hctx_inv hK_body hsynth_body with
    hdiv_b | ⟨⟨S₁_l, hpanic_b⟩, _, hp⟩ |
      ⟨r₀, S₁_l, i, hi, hiK, S₁_fr, hr₀_np, hri, heval_b, hΩ₁, hsem₁, hrel₁, hback₁, hteq_b⟩
  · exact Or.inl (.loopDiv hdiv_b)
  · exact Or.inr (Or.inl ⟨⟨S₁_l, .loopPanic hpanic_b⟩,
      stepEval_buildLoopExpr_applySubst_panic sub _ K_exit (fun _ hx idx _ => State.loopAccVars_ne_tmpVar Ω_inv hx idx)
        (fun _ hy => hsem_inv.wf.lookup?_loopAccVars_applySubst_some hcall.inj hΩ_inv hy)
        ((hwt_body.exprNoTmpVars hwt_inv).applySubst sub) hp⟩)
  · have hctx₁ : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S₁_l S₁_fr (S_body[i]'hi).2 :=
      hctx_inv.of_done hbody (mem_of_getElem_fst hi hri) ((heval_b.to_llbc_of_isConcrete hctx.conc).1 _ _ rfl)
        (heval_b.preserves_wf hctx.wf) hΩ₁ hsem₁ hrel₁
    rcases hinv i hi with ⟨hr_cont, hrel_back⟩ | ⟨j, hj, hS_eq, hK_eq⟩
    · -- `continue`: back to the invariant, then re-enter the loop with less fuel.
      obtain rfl : r₀ = .cont 0 := hri.symm.trans hr_cont
      obtain ⟨S_fr_next, hΩ_next, hsem_next, hrel_next, hback_next, hteq_next⟩ :=
        StateRelHLLC.typedEval_hllc_of_callFrame_keep_abs hprog hprog_fo hcall hord hrel_back hctx₁.dom hctx₁.inv
          hΩ₁ hsem₁ hk_cont hwt_cont
      have hteq_loop := loopFixpoint_continue_typedEvalEquiv hprog hprog_fo hlen_exit hcall hΩ_inv hsem_inv hΩ_next
        hsem_next hwt_inv hwt_exits hwt_body (fun j hj => hK_exit j hj _) hk_loop hwt_loop
        (hteq_next.trans hteq_b.symm)
      have hctx_next : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S₁_l S_fr_next Ω_inv :=
        ⟨hctx₁.conc, hctx₁.wf, hctx_inv.dom, hctx_inv.inv, hΩ_next, hsem_next, hrel₁.trans hrel_next⟩
      have h₂ : FramedSimStepOutcomeHLLC prog prog_hllc (k + 1) S_l S_fr_next Ω_f sub (.loop s) S K
          (buildLoopExpr Ω_inv.loopAccVars (S_exit.map fun p => p.2.loopAccVars) e_body K_exit) τ_out :=
        (ih_fuel hcall hord hloop_inv τ_out S₁_l S_fr_next hctx_next hK hsynth).map_stmt
          fun _ h => .loopContinueInner heval_b h
      exact h₂.map_expr hteq_loop.symm fun B hB => (hback_next B hB).trans (hback₁ B hB)
    · -- exit branch `j`: dispatch through the loop continuation.
      have hri' : (S_exit[j]'hj).1 = r₀ := by rw [← hS_eq]; exact hri
      have hΩ₁' : S₁_fr.Ω = Ω_f.union ((S_exit[j]'hj).2.applySubst sub) := by rw [hΩ₁, hS_eq]
      have hteq_exit := loopFixpoint_exit_typedEvalEquiv hprog hprog_fo hj hlen_exit hcall hΩ_inv hsem_inv hwt_inv
        hΩ₁' hsem₁ (hwt_exits j hj) hwt_body (hsynth_exit _ (List.getElem_mem _)) (hK_exit j hj _)
        (by rw [← hK_eq]; exact hteq_b.symm)
      have hctx₁' : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S₁_l S₁_fr (S_exit[j]'hj).2 := by
        rw [← hS_eq]; exact hctx₁
      exact fwdSimHLLC_loopCont_exit hcall hord hcont j hj (by omega) hr₀_np hri' heval_b hctx₁' hK hsynth ih_fuel
        hteq_exit.symm hback₁

end LeanDev.LLBCSharp
