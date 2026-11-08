/-
  HLLC-tracking call-framed forward simulation: the state-relation cases
  (`reorg`, `join`, `postReorg` constructors of `SymEvalStmtHLLC`).
-/
import LeanDev.LLBCSharp.CallFraming.FwdSimHLLC.Core

namespace LeanDev.LLBCSharp

/-! ## Local helpers -/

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

/-- A concrete, well-formed `LLBC+` state follows an `LLBC#` reorganization of a related state
    (in one `ReorgStarEnv` step), staying related. -/
private theorem reorg_preserves_rel_concrete {S_l S_r S₁_r : EnvState}
    (hS_l : S_l.isConcrete) (hS_wf : S_l.WF) (hrel : StateRelEnv S_l S_r)
    (hreorg_r : ReorgEnv .llbcSharp S_r S₁_r) :
    ∃ S₁_l, ReorgStarEnv .llbcPlus S_l S₁_l ∧ S₁_l.isConcrete ∧ S₁_l.WF ∧ StateRelEnv S₁_l S₁_r := by
  obtain ⟨S₁_l, hreorg_l, hrel₁⟩ :=
    ReorgEnv.preserves_rel (.of_isConcrete_wf [] hS_l hS_wf) hrel (ReorgEnv.llbcPlus_iff_llbcSharp.mpr hreorg_r)
  exact ⟨S₁_l, .step hreorg_l (.refl S₁_l), (hreorg_l.to_llbc_of_isConcrete hS_l).1,
    (hreorg_l.preserves_semWF (.of_isConcrete_wf [] hS_l hS_wf)).wf, hrel₁⟩

/-! ## `reorg` -/

theorem fwdSimHLLC_reorg {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e₀ e₁ : HLLC.Expr}
    (hreorg : ReorgHLLC Ω₀ Ω₁ e₁ e₀) (heval : SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e₁)
    (ih : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω₁ s S K e₁) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω₀ s S K e₀ := by
  intro τ_out S_l S_fr hctx hK hsynth
  have hprog := progWellTyped_of_borrowChecksHLLC hbc
  have hprog_fo := progFirstOrder_of_borrowChecksHLLC hbc
  have hsig := progSigsMatch_of_forall₂_borrowChecksHLLC hbc
  -- HLLC side: the reorganization on the call-framed tracked state.
  obtain ⟨S'_fr, hΩ', hsem', hreorg_env, hteq⟩ :=
    ReorgHLLCM.typedEval_hllc_of_callFrame hprog hprog_fo hcall hord hreorg hctx.dom hctx.inv hctx.Ω_eq hctx.sem
      (heval.preserves_synthCont hsynth) (contWellTyped_of_contsWellTyped hsig heval hK)
  -- LLBC+ side: the concrete state follows.
  obtain ⟨S₁_l, hreorg_l, hS₁_l, hS₁_wf, hrel₁⟩ := reorg_preserves_rel_concrete hctx.conc hctx.wf hctx.rel hreorg_env
  have hctx₁ : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S₁_l S'_fr Ω₁ :=
    ⟨hS₁_l, hS₁_wf, fun x => (hreorg.var_none_iff x).trans (hctx.dom x),
     fun ℓ hnf => ExtBorrowInv.of_reorgHLLCM hreorg (hctx.inv ℓ hnf), hΩ', hsem', hrel₁⟩
  have hback : ∀ B ∈ Ω_f.abs, S'_fr.ρ.lookup? (backVar B.absId) = S_fr.ρ.lookup? (backVar B.absId) :=
    fun B hB => hreorg_env.lookup?_backVar_of_union hctx.Ω_eq hΩ' hctx.sem.wf.wf_Ω.allUniqueAbs hB
  exact ((ih τ_out S₁_l S'_fr hctx₁ hK hsynth).map_expr hteq.symm hback).of_reorgStar hreorg_l

/-! ## `join` -/

theorem fwdSimHLLC_join {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e : HLLC.Expr}
    (heval : SymEvalStmtHLLC prog prog_hllc Ω s S₀ K₀ e)
    (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
    (hjoin : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
      (S₀[i]'hi).1 = (S[j]'hj).1 ∧ StateRelHLLC (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
    (_hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀' k₁ k₀, (r, Ω₀') ∈ S₀ ∧ StateRelHLLC Ω₀' Ω₁ k₁ k₀)
    (ih : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω s S₀ K₀ e) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω s S K e := by
  intro τ_out S_l S_fr hctx hK hsynth
  have hprog := progWellTyped_of_borrowChecksHLLC hbc
  have hprog_fo := progFirstOrder_of_borrowChecksHLLC hbc
  -- Leaf typing and synthesis of the pre-join continuations.
  have hK₀ : ContsWellTyped prog_hllc S₀ K₀ τ_out := by
    intro i hi _ Γ hw
    obtain ⟨j, hj, _, hrel⟩ := hjoin i hi
    exact stateRelHLLC_hasType hrel (hK j hj (by omega)) hw
  have hsynth₀ : ∀ k ∈ K₀, SynthCont k := by
    intro k₀ hk₀
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk₀
    obtain ⟨j, hj, _, hrel⟩ := hjoin i (by omega)
    exact hrel.preserves_synthCont (synthConts_at hsynth j (by omega))
  rcases ih τ_out S_l S_fr hctx hK₀ hsynth₀ with
    hdiv | hpanic | ⟨r, S₁_l, i, hi, hiK, S₁_fr, hr, hri, heval_l, hΩ₁, hsem₁, hrel₁, hb₁, hteq₁⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl hpanic)
  · obtain ⟨j, hj, hr_eq, hrel_j⟩ := hjoin i hi
    have hmem : (r, (S₀[i]'hi).2) ∈ S₀ := by
      have hpair : S₀[i]'hi = (r, (S₀[i]'hi).2) := Prod.ext hri rfl
      rw [← hpair]; exact List.getElem_mem hi
    obtain ⟨S'_fr, hΩ', hsem', hrel', hback', hteq'⟩ :=
      StateRelHLLC.typedEval_hllc_of_callFrame_keep_abs hprog hprog_fo hcall hord hrel_j
        (fun x => (heval.var_none_iff hmem x).trans (hctx.dom x))
        (fun ℓ hnf => ExtBorrowInv.of_symEvalStmtHLLC heval (hctx.inv ℓ hnf) hmem)
        hΩ₁ hsem₁ (synthConts_at hsynth j (by omega)) (hK.at j hj (by omega))
    exact Or.inr (Or.inr ⟨r, S₁_l, j, hj, by omega, S'_fr, hr, hr_eq.symm.trans hri, heval_l, hΩ', hsem',
      hrel₁.trans hrel', fun B hB => (hback' B hB).trans (hb₁ B hB), hteq₁.trans hteq'.symm⟩)

/-! ## `postReorg` -/

theorem fwdSimHLLC_postReorg {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e : HLLC.Expr}
    (heval : SymEvalStmtHLLC prog prog_hllc Ω s S₀ K₀ e)
    (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
    (hreorg : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
      (S₀[i]'hi).1 = (S[j]'hj).1 ∧ ReorgHLLC (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
    (_hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀' k₁ k₀, (r, Ω₀') ∈ S₀ ∧ ReorgHLLC Ω₀' Ω₁ k₁ k₀)
    (ih : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω s S₀ K₀ e) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω s S K e := by
  intro τ_out S_l S_fr hctx hK hsynth
  have hprog := progWellTyped_of_borrowChecksHLLC hbc
  have hprog_fo := progFirstOrder_of_borrowChecksHLLC hbc
  -- Leaf typing and synthesis of the pre-reorganization continuations.
  have hK₀ : ContsWellTyped prog_hllc S₀ K₀ τ_out := by
    intro i hi _ Γ hw
    obtain ⟨j, hj, _, hrg⟩ := hreorg i hi
    exact reorgHLLC_hasType hrg (hK j hj (by omega)) hw
  have hsynth₀ : ∀ k ∈ K₀, SynthCont k := by
    intro k₀ hk₀
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk₀
    obtain ⟨j, hj, _, hrg⟩ := hreorg i (by omega)
    exact hrg.preserves_synthCont (synthConts_at hsynth j (by omega))
  rcases ih τ_out S_l S_fr hctx hK₀ hsynth₀ with
    hdiv | hpanic | ⟨r, S₁_l, i, hi, hiK, S₁_fr, hr, hri, heval_l, hΩ₁, hsem₁, hrel₁, hb₁, hteq₁⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl hpanic)
  · obtain ⟨j, hj, hr_eq, hrg_j⟩ := hreorg i hi
    have hmem : (r, (S₀[i]'hi).2) ∈ S₀ := by
      have hpair : S₀[i]'hi = (r, (S₀[i]'hi).2) := Prod.ext hri rfl
      rw [← hpair]; exact List.getElem_mem hi
    -- HLLC side: the post-reorganization on the call-framed tracked state.
    obtain ⟨S'_fr, hΩ', hsem', hreorg_env, hteq'⟩ :=
      ReorgHLLCM.typedEval_hllc_of_callFrame hprog hprog_fo hcall hord hrg_j
        (fun x => (heval.var_none_iff hmem x).trans (hctx.dom x))
        (fun ℓ hnf => ExtBorrowInv.of_symEvalStmtHLLC heval (hctx.inv ℓ hnf) hmem)
        hΩ₁ hsem₁ (synthConts_at hsynth j (by omega)) (hK.at j hj (by omega))
    -- LLBC+ side: the concrete post-state follows.
    obtain ⟨S₂_l, hreorg_l, _, _, hrel₂⟩ := reorg_preserves_rel_concrete
      ((heval_l.to_llbc_of_isConcrete hctx.conc).1 _ _ rfl) (heval_l.preserves_wf hctx.wf) hrel₁ hreorg_env
    have hback' : ∀ B ∈ Ω_f.abs, S'_fr.ρ.lookup? (backVar B.absId) = S₁_fr.ρ.lookup? (backVar B.absId) :=
      fun B hB => hreorg_env.lookup?_backVar_of_union hΩ₁ hΩ' hsem₁.wf.wf_Ω.allUniqueAbs hB
    exact Or.inr (Or.inr ⟨r, S₂_l, j, hj, by omega, S'_fr, hr, hr_eq.symm.trans hri,
      heval_l.postReorgStar hreorg_l, hΩ', hsem', hrel₂,
      fun B hB => (hback' B hB).trans (hb₁ B hB), hteq₁.trans hteq'.symm⟩)

end LeanDev.LLBCSharp
