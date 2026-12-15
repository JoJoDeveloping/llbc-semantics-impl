import LeanDev.LLBCSharp.IrisWP.StmtSoundNested
import LeanDev.LLBCSharp.IrisWP.StmtSoundProj
import LeanDev.LLBCSharp.IrisWP.StmtSound
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift

/-!
# Stage 1b Nested Statement, Loop, and Driver Soundness (`StmtSoundNestedDriver`)

Proves the Stage 1b mutual soundness driver (`stmt_sound_nested_mutual` and `stmt_sound_nested`)
directly over `SymEvalStmtITree`, `SymEvalContITree`, and `SymEvalLoopContITree` with
`OwnStateNested` / `OwnStateNestedBaseFrameAt` and `NestedReorgBaseWF`, parameterized over:
- `CtxWF : NestedResCtx GF → Prop`, and
- `StmtNestedHooks` (`ReorgNestedSoundProp`, `StateRelNestedSoundProp`,
  `EvalAssignNestedSoundProp`, `CallNestedSoundProp`, `CallDagSoundProp`,
  `CallNestedWithPanicSoundProp`, `CallDagWithPanicSoundProp`,
  `ExpandSymSumNestedSoundProp`).

All non-hook branches (`skip`, `seq`, `ifTrue`, `ifFalse`, `ifSymbolic`, `matchSum`,
`matchSymbolic`, `output`, `ret`, `panic`, `abort`, `brk`, `cont`, `loop`, `join`, `loopFixpoint`,
`postReorg`, `congr`, plus `SymEvalContITree` and `SymEvalLoopContITree`) are proved directly
against `OwnStateNested` and `NestedReorgBaseWF`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure `NestedReorgBaseWF`, `ExtSymCtxPin`, & Projection Helpers -/

section PureNestedDriverWF

private theorem val_containsSym_of_valContainsSymWithTy_drv {v : Val} {σ : SymId}
    {τ : LLBCSharp.Ty} (h : valContainsSymWithTy v σ τ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h
    simp [Val.containsSym, h.1]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [valContainsSymWithTy, Bool.or_eq_true] at h
    simp only [Val.containsSym, Bool.or_eq_true]
    exact h.elim (fun h₀ => .inl (ih₀ h₀)) (fun h₁ => .inr (ih₁ h₁))
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih => exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [valContainsSymWithTy] at h

private theorem val_canMove_containsLoanMut_false :
    ∀ {v : Val}, v.canMove = Bool.true → ∀ ℓ, v.containsLoanMut ℓ = Bool.false
  | .lit _, _, _ | .rawPtr _ _ _, _, _ | .borrowShr _ _, _, _
  | .sym _ _, _, _ | .symB _ _, _, _ => rfl
  | .bot _, h, _ | .loanMut _ _, h, _ | .loanShr _ _, h, _
  | .borrowRes _ _, h, _ | .ignored _, h, _ => by
    simp [Val.canMove, Val.canTakeMutBor] at h
  | .left v _, h, ℓ | .right v _, h, ℓ | .borrowMut _ v, h, ℓ =>
    val_canMove_containsLoanMut_false (v := v) h ℓ
  | .pair v₀ v₁, h, ℓ => by
    change (v₀.canTakeMutBor && v₁.canTakeMutBor) = true at h
    simp only [Bool.and_eq_true] at h
    simp only [Val.containsLoanMut,
      val_canMove_containsLoanMut_false h.1 ℓ,
      val_canMove_containsLoanMut_false h.2 ℓ, Bool.or_self]

private theorem val_lookup_update_bot_containsLoanMut_eq (z : Val) :
    ∀ {z' u : Val} {vh : ValHole} {τ_b : LLBCSharp.Ty} {ℓ : Loan},
      z.lookup vh = some u → z.update vh (.bot τ_b) = some z' →
      u.containsLoanMut ℓ = Bool.false →
      z.containsLoanMut ℓ = z'.containsLoanMut ℓ := by
  induction z with
  | pair a b iha ihb =>
    intro z' u vh τ_b ℓ hvl hvu hno
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hvl; simp [Val.update] at hvu; subst hvl hvu; exact hno
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · obtain ⟨a', ha', heq⟩ := hvu; subst heq
        simp only [Val.containsLoanMut, iha hvl ha' hno]
      · obtain ⟨b', hb', heq⟩ := hvu; subst heq
        simp only [Val.containsLoanMut, ihb hvl hb' hno]
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    intro z' u vh τ_b ℓ hvl hvu hno
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hvl; simp [Val.update] at hvu; subst hvl hvu; exact hno
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      obtain ⟨a', ha', heq⟩ := hvu; subst heq
      exact ih (z' := a') hvl ha' hno
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _
  | sym _ _ | symB _ _ =>
    intro z' u vh τ_b ℓ hvl hvu hno
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hvl; simp [Val.update] at hvu; subst hvl hvu; exact hno
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> simp [Val.lookup] at hvl

private theorem state_update_nonAbs_containsLoanMut_of_bot {Ω Ω' : State} {h : Hole} {u : Val}
    {τ_b : LLBCSharp.Ty} (hna : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h (.bot τ_b) = some Ω')
    (hno_u : ∀ ℓ, u.containsLoanMut ℓ = Bool.false) :
    ∀ ℓ, Ω'.containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := by
  intro ℓ
  obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hna hlook hupd
  have hcm_u : v_r.containsLoanMut ℓ = v_r'.containsLoanMut ℓ :=
    val_lookup_update_bot_containsLoanMut_eq v_r hvl hvu (hno_u ℓ)
  constructor <;> rintro (⟨id', w', hg, hc⟩ | hA)
  · rw [State.set_apply] at hg; split at hg
    · rename_i heq; rw [beq_iff_eq] at heq; subst id'; cases hg
      exact .inl ⟨id₀, v_r, hget, hcm_u ▸ hc⟩
    · exact .inl ⟨id', w', hg, hc⟩
  · exact .inr hA
  · by_cases heq : id' = id₀
    · subst heq; rw [hget] at hg; cases hg
      exact .inl ⟨id', v_r', by simp [State.set_apply], hcm_u.symm ▸ hc⟩
    · exact .inl ⟨id', w', by simpa [State.set_apply, heq] using hg, hc⟩
  · exact .inr hA

private theorem evalOp_containsLoanMut_fwd {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') :
    ∀ ℓ, Ω.containsLoanMut ℓ → Ω'.containsLoanMut ℓ := by
  induction heval with
  | const _ | copy _ _ => exact fun _ hc => hc
  | @move _ _ p h u hr hl hm hu _ =>
    intro ℓ hc
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    exact (state_update_nonAbs_containsLoanMut_of_bot hna hl hu
      (val_canMove_containsLoanMut_false hm) ℓ).mpr hc
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact fun ℓ hc => ih₁ ℓ (ih₀ ℓ hc)

theorem State.PendingProjWF.of_evalOp {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hpend : Ω.PendingProjWF) (heval : EvalOp m Ω op v Ω') :
    Ω'.PendingProjWF := by
  have habs : Ω'.abs = Ω.abs := EvalOp.abs_eq heval
  exact ⟨fun A hA => hpend.loan_ty A (habs ▸ hA),
    fun A hA ℓ τ R hp => by
      obtain ⟨B, hB, hvB, hbw⟩ := hpend.loan_borrow A (habs ▸ hA) ℓ τ R hp
      exact ⟨B, habs ▸ hB, hvB, hbw⟩,
    fun A hA => hpend.borrow_ty A (habs ▸ hA),
    fun A hA ℓ τ R hp => evalOp_containsLoanMut_fwd heval ℓ (hpend.borrow_loan A (habs ▸ hA) ℓ τ R hp)⟩

theorem State.WaitsOnWF.of_substSym {Ω : State} (hwaits : Ω.WaitsOnWF) (σ : SymId) (w : Val) :
    (Ω.substSym σ w).WaitsOnWF :=
  hwaits.of_abs_eq_map (f := RegionAbs.substSym σ w) rfl (fun _ => rfl) (fun _ => rfl)

private theorem val_substSym_containsLoanMut_eq {σ : SymId} {w : Val}
    (hno_w : ∀ ℓ, w.containsLoanMut ℓ = Bool.false) :
    ∀ (u : Val) (ℓ : Loan), (Val.substSym σ w u).containsLoanMut ℓ = u.containsLoanMut ℓ
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _
  | .borrowShr _ _, _ | .borrowRes _ _, _ | .ignored _, _ => rfl
  | .sym s t, ℓ | .symB s t, ℓ => by
    dsimp only [Val.substSym]; split
    · exact hno_w ℓ
    · rfl
  | .left u _, ℓ | .right u _, ℓ | .borrowMut _ u, ℓ | .loanShr _ u, ℓ =>
    val_substSym_containsLoanMut_eq hno_w u ℓ
  | .pair u₀ u₁, ℓ => by
    simp only [Val.substSym, Val.containsLoanMut,
      val_substSym_containsLoanMut_eq hno_w u₀ ℓ,
      val_substSym_containsLoanMut_eq hno_w u₁ ℓ]

theorem State.PendingProjWF.of_substSym {Ω : State} (hpend : Ω.PendingProjWF)
    {σ : SymId} {w : Val} (hno_w : ∀ ℓ, w.containsLoanMut ℓ = Bool.false) :
    (Ω.substSym σ w).PendingProjWF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A' hA' ℓ τ R hp
    obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
    exact hpend.loan_ty A hA ℓ τ R hp
  · intro A' hA' ℓ τ R hp
    obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
    obtain ⟨B, hB, hvB, hbw⟩ := hpend.loan_borrow A hA ℓ τ R hp
    exact ⟨B.substSym σ w, List.mem_map_of_mem hB,
      List.mem_map.mpr ⟨.borrowMut ℓ (.ignored τ), hvB, rfl⟩, hbw⟩
  · intro A' hA' ℓ τ R hp
    obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
    exact hpend.borrow_ty A hA ℓ τ R hp
  · intro A' hA' ℓ τ R hp
    obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
    rcases hpend.borrow_loan A hA ℓ τ R hp with ⟨id, u, hg, hcm⟩ | ⟨B, hB, hcm⟩
    · refine .inl ⟨id, Val.substSym σ w u, ?_, ?_⟩
      · change (Ω.substSym σ w).get? id = _; rw [State.substSym_apply, hg]; rfl
      · rwa [val_substSym_containsLoanMut_eq hno_w u ℓ]
    · refine .inr ⟨B.substSym σ w, List.mem_map_of_mem hB, ?_⟩
      simp only [RegionAbs.containsLoanMut, RegionAbs.substSym, List.any_eq_true]
      obtain ⟨x, hx, hxc⟩ := List.any_eq_true.mp hcm
      exact ⟨Val.substSym σ w x, List.mem_map.mpr ⟨x, hx, rfl⟩,
        by rwa [val_substSym_containsLoanMut_eq hno_w x ℓ]⟩

private theorem val_containsSym_substSym_false_drv {σ σ' : SymId} {w : Val}
    (hw : w.containsSym σ' = Bool.false) :
    ∀ u : Val, u.containsSym σ' = Bool.false → (Val.substSym σ w u).containsSym σ' = Bool.false
  | .lit _, h | .rawPtr _ _ _, h | .bot _, h | .loanMut _ _, h
  | .borrowShr _ _, h | .borrowRes _ _, h | .ignored _, h => h
  | .sym s t, h | .symB s t, h => by
    dsimp only [Val.substSym]; split
    · exact hw
    · exact h
  | .left u _, h | .right u _, h | .borrowMut _ u, h | .loanShr _ u, h =>
    val_containsSym_substSym_false_drv hw u h
  | .pair u₀ u₁, h => by
    simp only [Val.containsSym, Bool.or_eq_false_iff] at h
    simp only [Val.substSym, Val.containsSym,
      val_containsSym_substSym_false_drv hw u₀ h.1,
      val_containsSym_substSym_false_drv hw u₁ h.2, Bool.or_self]

private theorem copyVal_containsSym_false_drv {m : SymMode} {Ω : State} {σ_ext : SymId}
    (hnfr : ¬ Ω.FreshSym σ_ext)
    {v v' : Val} (hcopy : CopyVal m Ω v v') (hv : v.containsSym σ_ext = Bool.false) :
    v'.containsSym σ_ext = Bool.false := by
  induction hcopy with
  | scalar _ | rawPtr _ _ _ | sharedBorrow _ _ => exact hv
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih hv
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hv ⊢
    exact ⟨ih₀ hv.1, ih₁ hv.2⟩
  | sym _ hfr _ =>
    simp only [Val.containsSym]
    exact beq_false_of_ne (fun he => hnfr (he ▸ hfr))

private theorem val_containsSym_update_bot_fwd (z : Val) :
    ∀ {z' : Val} {vh : ValHole} {τ_b : LLBCSharp.Ty} {σ : SymId},
      z.update vh (.bot τ_b) = some z' → z'.containsSym σ = Bool.true → z.containsSym σ = Bool.true := by
  induction z with
  | pair a b iha ihb =>
    intro z' vh τ_b σ hvu hc
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.update] at hvu; subst hvu; cases hc
    · rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      · obtain ⟨a', ha', heq⟩ := hvu; subst heq
        simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
        exact hc.imp_left (iha ha')
      · obtain ⟨b', hb', heq⟩ := hvu; subst heq
        simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
        exact hc.imp_right (ihb hb')
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    intro z' vh τ_b σ hvu hc
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.update] at hvu; subst hvu; cases hc
    · rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      obtain ⟨a', ha', heq⟩ := hvu; subst heq
      exact ih ha' hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _
  | sym _ _ | symB _ _ =>
    intro z' vh τ_b σ hvu hc
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.update] at hvu; subst hvu; cases hc
    · rw [Val.update_prepend] at hvu; cases δ₀ <;> cases hvu

private theorem extSymCtxPin_of_update_nonAbs_bot {S_sym_ext S_sym : SymCtx} {Ω Ω' : State}
    {h : Hole} {u : Val} {τ_b : LLBCSharp.Ty} (hna : h.insideAbs = Bool.false)
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h (.bot τ_b) = some Ω') :
    ExtSymCtxPin S_sym_ext S_sym Ω' := by
  intro σ sr hs
  obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ sr hs
  obtain ⟨id₀, v_r, v_r', _, hid, _, hvu, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hna hlook hupd
  refine ⟨⟨A, by simpa [State.set_abs] using hA, τ, R, hp⟩,
    fun A' hA' => hnl A' (by simpa [State.set_abs] using hA'), ?_, hss⟩
  rintro (⟨id', w', hg', hc'⟩ | ⟨B, hB, hc'⟩)
  · rw [State.set_apply] at hg'; split at hg'
    · rename_i heq; rw [beq_iff_eq] at heq; subst id'; cases hg'
      exact hnv (.inl ⟨id₀, v_r, hid, val_containsSym_update_bot_fwd v_r hvu hc'⟩)
    · exact hnv (.inl ⟨id', w', hg', hc'⟩)
  · exact hnv (.inr ⟨B, by simpa [State.set_abs] using hB, hc'⟩)

private theorem evalOp_preserves_extSymCtxPin_drv {m : SymMode} {S_sym_ext S_sym : SymCtx}
    {Ω Ω' : State} {op : Operand} {v : Val}
    (hev : EvalOp m Ω op v Ω') (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) :
    ExtSymCtxPin S_sym_ext S_sym Ω' ∧ (∀ σ sr, S_sym_ext σ = some sr → v.containsSym σ = Bool.false) := by
  induction hev with
  | @move Ω_a Ω_b p h u hr hl _ hu _ =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    refine ⟨extSymCtxPin_of_update_nonAbs_bot hna hpin hl hu, fun σ sr hs => ?_⟩
    exact Bool.eq_false_iff.mpr fun hc => (hpin σ sr hs).2.2.1 (EnvStateITree.containsValsSym_of_lookup hl hc)
  | @copy Ω_a p u v_c hread hcopy =>
    refine ⟨hpin, fun σ sr hs => ?_⟩
    obtain ⟨⟨A, hA, τ, R, hp⟩, _, hnv, _⟩ := hpin σ sr hs
    cases hread with | @mk h _ hl _ =>
    have hv₀ : u.containsSym σ = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hnv (EnvStateITree.containsValsSym_of_lookup hl hc)
    have hcon : Ω_a.containsSym σ := .inr ⟨A, hA, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hp, by simp [AbsProj.containsSym]⟩⟩
    exact copyVal_containsSym_false_drv (fun hfr => hfr hcon) hcopy hv₀
  | const _ => exact ⟨hpin, fun _ _ _ => rfl⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hpin
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨hpin₁, hv₀⟩ := ih₀ hpin
    obtain ⟨hpin₂, hv₁⟩ := ih₁ hpin₁
    exact ⟨hpin₂, fun σ sr hs => by simp [Val.containsSym, hv₀ σ sr hs, hv₁ σ sr hs]⟩

private theorem extSymCtxPin_of_substSym_drv {S_sym_ext S_sym : SymCtx} {Ω : State}
    {σ : SymId} {w : Val} (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hw : ∀ σ' sr, S_sym_ext σ' = some sr → w.containsSym σ' = Bool.false) :
    ExtSymCtxPin S_sym_ext S_sym (Ω.substSym σ w) := by
  intro σ' sr hs
  obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ' sr hs
  refine ⟨⟨A.substSym σ w, List.mem_map_of_mem hA, τ, R, hp⟩, ?_, ?_, hss⟩
  · intro A' hA' p hp' hpl hpid
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
    exact hnl B hB p hp' hpl hpid
  · intro hc
    rcases hc with ⟨id, v', hg', hvc⟩ | ⟨A', hA', hAc⟩
    · rw [State.substSym_apply] at hg'
      cases hg : Ω id with
      | none => rw [hg] at hg'; cases hg'
      | some u =>
        rw [hg] at hg'; cases hg'
        have hu : u.containsSym σ' = Bool.false :=
          Bool.eq_false_iff.mpr fun hu' => hnv (Or.inl ⟨id, u, hg, hu'⟩)
        rw [val_containsSym_substSym_false_drv (hw σ' sr hs) u hu] at hvc; cases hvc
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      simp only [RegionAbs.containsValsSym, RegionAbs.substSym, List.any_eq_true, List.mem_map] at hAc
      obtain ⟨_, ⟨u, hu_m, rfl⟩, hvc⟩ := hAc
      have hu : u.containsSym σ' = Bool.false :=
        Bool.eq_false_iff.mpr fun hu' => hnv (Or.inr ⟨B, hB, by
          simp only [RegionAbs.containsValsSym, List.any_eq_true]; exact ⟨u, hu_m, hu'⟩⟩)
      rw [val_containsSym_substSym_false_drv (hw σ' sr hs) u hu] at hvc; cases hvc

private theorem not_mem_stateValSymBs_of_evalOp_sym_drv {m : SymMode}
    {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {τ : LLBCSharp.Ty}
    (hΩ : PartialStateWF Ω) (heval : EvalOp m Ω op v Ω') (hsym : v.stripLoans = .sym σ τ) :
    σ ∉ stateValSymBs Ω' := by
  obtain ⟨_, hzero_σ⟩ := EvalOp.isZeroOf_countSym_of_stripLoans_sym hΩ heval hsym
  intro hm
  rcases mem_stateValSymBs_iff.mp hm with ⟨id', v', hg, hc⟩ | ⟨A, hA, v', hv, hc⟩
  · exact not_containsValsSym_of_isZeroOf_countSym hzero_σ
      (.inl ⟨id', v', hg, valContainsSym_of_valContainsSymB hc⟩)
  · exact not_containsValsSym_of_isZeroOf_countSym hzero_σ
      (.inr ⟨A, hA, by
        simp only [RegionAbs.containsValsSym, List.any_eq_true]
        exact ⟨v', hv, valContainsSym_of_valContainsSymB hc⟩⟩)

private theorem val_lookup_update_bot_sym_props (z : Val) :
    ∀ {z' u : Val} {vh : ValHole} {τ_b : LLBCSharp.Ty},
      z.lookup vh = some u → z.update vh (.bot τ_b) = some z' →
      (∀ σ, valContainsSymB σ z' = Bool.true → valContainsSymB σ z = Bool.true) ∧
      (∀ σ τ, valContainsAnySymWithTy z' σ τ = Bool.true → valContainsAnySymWithTy z σ τ = Bool.true) ∧
      (∀ σ τ, valContainsSymBWithTy z' σ τ = Bool.true → valContainsSymBWithTy z σ τ = Bool.true) ∧
      (∀ σ τ, valContainsSymBWithTy z σ τ = Bool.true →
        valContainsSymBWithTy z' σ τ = Bool.true ∨ valContainsSymBWithTy u σ τ = Bool.true) := by
  induction z with
  | pair a b iha ihb =>
    intro z' u vh τ_b hvl hvu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hvl; simp [Val.update] at hvu; subst hvl hvu
      exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h),
        (fun _ _ h => by cases h), (fun _ _ h => .inr h)⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · obtain ⟨a', ha', heq⟩ := hvu; subst heq
        obtain ⟨h1, h2, h3, h4⟩ := iha (z' := a') hvl ha'
        refine ⟨fun σ h => ?_, fun σ τ h => ?_, fun σ τ h => ?_, fun σ τ h => ?_⟩
        · simp only [valContainsSymB, Bool.or_eq_true] at h ⊢; exact h.imp_left (h1 σ)
        · simp only [valContainsAnySymWithTy, Bool.or_eq_true] at h ⊢; exact h.imp_left (h2 σ τ)
        · simp only [valContainsSymBWithTy, Bool.or_eq_true] at h ⊢; exact h.imp_left (h3 σ τ)
        · simp only [valContainsSymBWithTy, Bool.or_eq_true] at h ⊢
          rcases h with ha | hb
          · exact (h4 σ τ ha).imp_left .inl
          · exact .inl (.inr hb)
      · obtain ⟨b', hb', heq⟩ := hvu; subst heq
        obtain ⟨h1, h2, h3, h4⟩ := ihb (z' := b') hvl hb'
        refine ⟨fun σ h => ?_, fun σ τ h => ?_, fun σ τ h => ?_, fun σ τ h => ?_⟩
        · simp only [valContainsSymB, Bool.or_eq_true] at h ⊢; exact h.imp_right (h1 σ)
        · simp only [valContainsAnySymWithTy, Bool.or_eq_true] at h ⊢; exact h.imp_right (h2 σ τ)
        · simp only [valContainsSymBWithTy, Bool.or_eq_true] at h ⊢; exact h.imp_right (h3 σ τ)
        · simp only [valContainsSymBWithTy, Bool.or_eq_true] at h ⊢
          rcases h with ha | hb
          · exact .inl (.inl ha)
          · exact (h4 σ τ hb).imp_left .inr
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    intro z' u vh τ_b hvl hvu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hvl; simp [Val.update] at hvu; subst hvl hvu
      exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h),
        (fun _ _ h => by cases h), (fun _ _ h => .inr h)⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      obtain ⟨a', ha', heq⟩ := hvu; subst heq
      exact ih (z' := a') hvl ha'
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _
  | sym _ _ | symB _ _ =>
    intro z' u vh τ_b hvl hvu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hvl; simp [Val.update] at hvu; subst hvl hvu
      exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h),
        (fun _ _ h => by cases h), (fun _ _ h => .inr h)⟩
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> simp [Val.lookup] at hvl

private theorem stateProjWF_of_evalOp_noSymB_drv {m : SymMode} {Ω Ω' : State}
    {op : Operand} {v : Val} (hproj : StateProjWF Ω) (heval : EvalOp m Ω op v Ω')
    (hv_nsb : ∀ σ τ, valContainsSymBWithTy v σ τ = Bool.false) :
    StateProjWF Ω' := by
  induction heval with
  | const _ | copy _ _ => exact hproj
  | @move _ _ p h u hr hl hm hu _ =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    obtain ⟨id₀, v_r, v_r', _, hid, hvl, hvu, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hna hl hu
    obtain ⟨hsb_r, _, hty_r, hty_r_bwd⟩ := val_lookup_update_bot_sym_props v_r hvl hvu
    refine StateProjWF.of_projs_preserved hproj (by rfl) hproj.inSlotNodup hproj.outSlotNodup ?_ ?_
    · intro σ hm
      rcases mem_stateValSymBs_iff.mp hm with ⟨id', w', hg', hc'⟩ | ⟨A, hA, w', hw', hc'⟩
      · rw [State.set_apply] at hg'; split at hg'
        · rename_i heq; rw [beq_iff_eq] at heq; subst id'; cases hg'
          exact mem_stateValSymBs_iff.mpr (.inl ⟨id₀, v_r, hid, hsb_r σ hc'⟩)
        · exact mem_stateValSymBs_iff.mpr (.inl ⟨id', w', hg', hc'⟩)
      · exact mem_stateValSymBs_iff.mpr (.inr ⟨A, hA, w', hw', hc'⟩)
    · intro σ τ; constructor
      · rintro (⟨id', w', hg', hc'⟩ | ⟨A, hA, w', hw', hc'⟩)
        · rw [State.set_apply] at hg'; split at hg'
          · rename_i heq; rw [beq_iff_eq] at heq; subst id'; cases hg'
            exact .inl ⟨id₀, v_r, hid, hty_r σ τ hc'⟩
          · exact .inl ⟨id', w', hg', hc'⟩
        · exact .inr ⟨A, hA, w', hw', hc'⟩
      · rintro (⟨id', w', hg, hc⟩ | ⟨A, hA, w', hw', hc⟩)
        · by_cases heq : id' = id₀
          · subst heq; rw [hid] at hg; cases hg
            rcases hty_r_bwd σ τ hc with hc' | hcu
            · exact .inl ⟨id', v_r', by simp [State.set_apply], hc'⟩
            · rw [hv_nsb σ τ] at hcu; cases hcu
          · exact .inl ⟨id', w', by simpa [State.set_apply, heq] using hg, hc⟩
        · exact .inr ⟨A, hA, w', hw', hc⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hproj hv_nsb
  | pair h₀ h₁ _ ih₀ ih₁ =>
    have hv₀ : ∀ σ τ, valContainsSymBWithTy _ σ τ = Bool.false := fun σ τ => by
      have h := hv_nsb σ τ
      simp only [valContainsSymBWithTy, Bool.or_eq_false_iff] at h; exact h.1
    have hv₁ : ∀ σ τ, valContainsSymBWithTy _ σ τ = Bool.false := fun σ τ => by
      have h := hv_nsb σ τ
      simp only [valContainsSymBWithTy, Bool.or_eq_false_iff] at h; exact h.2
    exact ih₁ (ih₀ hproj hv₀) hv₁

private theorem val_substSym_valContainsSymB_plain {σ σ' : SymId} {w : Val}
    (hw : ∀ s, valContainsSymB s w = Bool.false) :
    ∀ v : Val, σ ∉ valAllSymBs v →
      valContainsSymB σ' (Val.substSym σ w v) = Bool.true → valContainsSymB σ' v = Bool.true
  | .lit _, _, h | .rawPtr _ _ _, _, h | .bot _, _, h | .loanMut _ _, _, h
  | .borrowShr _ _, _, h | .borrowRes _ _, _, h | .ignored _, _, h => by cases h
  | .sym s t, _, h => by
    dsimp only [Val.substSym] at h; split at h
    · rw [hw] at h; cases h
    · cases h
  | .symB s t, hns, h => by
    have hne : s ≠ σ := fun he => hns (by subst he; simp [valAllSymBs])
    simpa [Val.substSym, beq_false_of_ne hne] using h
  | .left v _, hns, h | .right v _, hns, h | .borrowMut _ v, hns, h | .loanShr _ v, hns, h =>
    val_substSym_valContainsSymB_plain hw v hns h
  | .pair v₀ v₁, hns, h => by
    simp only [valAllSymBs, List.mem_append, not_or] at hns
    simp only [Val.substSym, valContainsSymB, Bool.or_eq_true] at h ⊢
    exact h.imp (val_substSym_valContainsSymB_plain hw v₀ hns.1)
      (val_substSym_valContainsSymB_plain hw v₁ hns.2)

private theorem val_substSym_valContainsAnySymWithTy_plain {Ω : State} {σ σ' : SymId}
    {τ' : LLBCSharp.Ty} {w : Val}
    (hw : ∀ s t, valContainsAnySymWithTy w s t = Bool.true → Ω.FreshSym s) :
    ∀ v : Val, σ ∉ valAllSymBs v →
      valContainsAnySymWithTy (Val.substSym σ w v) σ' τ' = Bool.true →
      valContainsAnySymWithTy v σ' τ' = Bool.true ∨ Ω.FreshSym σ'
  | .lit _, _, h | .rawPtr _ _ _, _, h | .bot _, _, h | .loanMut _ _, _, h
  | .borrowShr _ _, _, h | .borrowRes _ _, _, h | .ignored _, _, h => by cases h
  | .sym s t, _, h => by
    dsimp only [Val.substSym] at h; split at h
    · exact .inr (hw σ' τ' h)
    · exact .inl h
  | .symB s t, hns, h => by
    have hne : s ≠ σ := fun he => hns (by subst he; simp [valAllSymBs])
    exact .inl (by simpa [Val.substSym, beq_false_of_ne hne] using h)
  | .left v _, hns, h | .right v _, hns, h | .borrowMut _ v, hns, h | .loanShr _ v, hns, h =>
    val_substSym_valContainsAnySymWithTy_plain hw v hns h
  | .pair v₀ v₁, hns, h => by
    simp only [valAllSymBs, List.mem_append, not_or] at hns
    simp only [Val.substSym, valContainsAnySymWithTy, Bool.or_eq_true] at h ⊢
    rcases h with h₀ | h₁
    · exact (val_substSym_valContainsAnySymWithTy_plain hw v₀ hns.1 h₀).imp_left .inl
    · exact (val_substSym_valContainsAnySymWithTy_plain hw v₁ hns.2 h₁).imp_left .inr

private theorem val_substSym_valContainsSymBWithTy_plain {σ σ' : SymId} {τ' : LLBCSharp.Ty} {w : Val}
    (hw : ∀ s t, valContainsSymBWithTy w s t = Bool.false) :
    ∀ v : Val, σ ∉ valAllSymBs v →
      valContainsSymBWithTy (Val.substSym σ w v) σ' τ' = valContainsSymBWithTy v σ' τ'
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _
  | .borrowRes _ _, _ | .ignored _, _ => rfl
  | .sym s t, _ => by
    dsimp only [Val.substSym]; split
    · exact hw σ' τ'
    · rfl
  | .symB s t, hns => by
    have hne : s ≠ σ := fun he => hns (by subst he; simp [valAllSymBs])
    simp [Val.substSym, beq_false_of_ne hne]
  | .left v _, hns | .right v _, hns | .borrowMut _ v, hns | .loanShr _ v, hns =>
    val_substSym_valContainsSymBWithTy_plain hw v hns
  | .pair v₀ v₁, hns => by
    simp only [valAllSymBs, List.mem_append, not_or] at hns
    simp only [Val.substSym, valContainsSymBWithTy,
      val_substSym_valContainsSymBWithTy_plain hw v₀ hns.1,
      val_substSym_valContainsSymBWithTy_plain hw v₁ hns.2]

private theorem val_substSym_activeSlotsData_plain {σ : SymId} {w : Val}
    (hw_mut : w.activeLoansMutData = []) (hw_bor : w.activeBorrowsMutData = [])
    {τ_σ : LLBCSharp.Ty} (hw_ty : w.ty = τ_σ) :
    ∀ v : Val, σ ∉ valAllSymBs v → ValHasSymTy σ τ_σ v →
      (Val.substSym σ w v).activeLoansMutData = v.activeLoansMutData ∧
      (Val.substSym σ w v).activeBorrowsMutData = v.activeBorrowsMutData
  | .lit _, _, _ | .rawPtr _ _ _, _, _ | .bot _, _, _ | .loanMut _ _, _, _
  | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ | .ignored _, _, _ => ⟨rfl, rfl⟩
  | .sym s t, _, hsym => by
    dsimp only [Val.substSym]; split
    next hs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      have ht : t = τ_σ := hsym t (by simp [valAllSymTys, hs.1])
      subst ht
      simp [Val.activeLoansMutData, Val.activeBorrowsMutData, hw_mut, hw_bor]
    · exact ⟨rfl, rfl⟩
  | .symB s t, hns, _ => by
    have hne : s ≠ σ := fun he => hns (by subst he; simp [valAllSymBs])
    simp [Val.substSym, beq_false_of_ne hne]
  | .left v _, hns, h | .right v _, hns, h | .loanShr _ v, hns, h =>
    val_substSym_activeSlotsData_plain hw_mut hw_bor hw_ty v hns h
  | .borrowMut ℓ v, hns, h => by
    have hv : ValHasSymTy σ w.ty v := fun t ht => hw_ty ▸ h t (by simp [valAllSymTys, ht])
    simp only [Val.substSym, Val.activeLoansMutData, Val.activeBorrowsMutData,
      Val.ty_eq_of_substSym hv]
    exact ⟨(val_substSym_activeSlotsData_plain hw_mut hw_bor hw_ty v hns h).1, trivial⟩
  | .pair v₀ v₁, hns, h => by
    simp only [valAllSymBs, List.mem_append, not_or] at hns
    have ih₀ := val_substSym_activeSlotsData_plain hw_mut hw_bor hw_ty v₀ hns.1
      fun τ hm => h τ (by simp [valAllSymTys, hm])
    have ih₁ := val_substSym_activeSlotsData_plain hw_mut hw_bor hw_ty v₁ hns.2
      fun τ hm => h τ (by simp [valAllSymTys, hm])
    simp only [Val.substSym, Val.activeLoansMutData, Val.activeBorrowsMutData,
      ih₀.1, ih₀.2, ih₁.1, ih₁.2, _root_.and_self]

private theorem stateProjWF_of_substSym_plain_drv {Ω : State} {σ : SymId} {w : Val}
    (hproj : StateProjWF Ω) (hnsymB : σ ∉ stateValSymBs Ω)
    (hw_sb : ∀ s, valContainsSymB s w = Bool.false)
    (hw_sbt : ∀ s t, valContainsSymBWithTy w s t = Bool.false)
    (hw_mut : w.activeLoansMutData = []) (hw_bor : w.activeBorrowsMutData = [])
    (hty_abs : ∀ A ∈ Ω.abs, ∀ u ∈ A.vals, ValHasSymTy σ w.ty u)
    (_hw_fr : ∀ σ' τ', valContainsAnySymWithTy w σ' τ' = Bool.true → Ω.FreshSym σ') :
    StateProjWF (Ω.substSym σ w) := by
  have hns_env : ∀ id v, Ω id = some v → σ ∉ valAllSymBs v := fun id v hget hm =>
    hnsymB (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨(id, v), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hget, hm⟩))
  have hns_abs : ∀ A ∈ Ω.abs, ∀ u ∈ A.vals, σ ∉ valAllSymBs u := fun A hA u hu hm =>
    hnsymB (List.mem_append_right _ (List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr ⟨u, hu, hm⟩⟩))
  have hslots : ∀ A ∈ Ω.abs, (A.substSym σ w).loansMutData = A.loansMutData ∧
      (A.substSym σ w).borrowsMutData = A.borrowsMutData := by
    intro A hA
    suffices h : ∀ vs : List Val, (∀ u ∈ vs, ValHasSymTy σ w.ty u) → (∀ u ∈ vs, σ ∉ valAllSymBs u) →
        (vs.map (Val.substSym σ w)).flatMap Val.activeLoansMutData = vs.flatMap Val.activeLoansMutData ∧
        (vs.map (Val.substSym σ w)).flatMap Val.activeBorrowsMutData = vs.flatMap Val.activeBorrowsMutData from
      h A.vals (hty_abs A hA) (hns_abs A hA)
    intro vs hty hns; induction vs with
    | nil => exact ⟨rfl, rfl⟩
    | cons u us ih =>
      have hp := val_substSym_activeSlotsData_plain hw_mut hw_bor rfl u (hns u (.head _)) (hty u (.head _))
      have iht := ih (fun v hv => hty v (.tail _ hv)) (fun v hv => hns v (.tail _ hv))
      exact ⟨by simp only [List.map_cons, List.flatMap_cons, hp.1, iht.1],
             by simp only [List.map_cons, List.flatMap_cons, hp.2, iht.2]⟩
  refine StateProjWF.of_projs_preserved hproj ?_ ?_ ?_ ?_ ?_
  · simp [State.substSym, RegionAbs.substSym, List.map_map, Function.comp_def]
  · intro A' hA'; obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
    have hnd := hproj.inSlotNodup A hA
    have heq := (hslots A hA).1; dsimp only [RegionAbs.loansMutData, RegionAbs.substSym] at heq
    simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, RegionAbs.loansMutData, RegionAbs.substSym] at hnd ⊢
    rw [heq]; exact hnd
  · intro A' hA'; obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
    have hnd := hproj.outSlotNodup A hA
    have heq := (hslots A hA).2; dsimp only [RegionAbs.borrowsMutData, RegionAbs.substSym] at heq
    simp only [RegionAbs.outSlotData, RegionAbs.projBorrowsData, RegionAbs.borrowsMutData, RegionAbs.substSym] at hnd ⊢
    rw [heq]; exact hnd
  · intro σ' hm
    rcases mem_stateValSymBs_iff.mp hm with ⟨id, u, hg, hc⟩ | ⟨A', hA', u, hu, hc⟩
    · rw [State.substSym_apply] at hg
      cases hget : Ω id with
      | none => rw [hget] at hg; cases hg
      | some v =>
        rw [hget] at hg; cases hg
        exact mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hget,
          val_substSym_valContainsSymB_plain hw_sb v (hns_env id v hget) hc⟩)
    · obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
      simp only [RegionAbs.substSym, List.mem_map] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      exact mem_stateValSymBs_iff.mpr (.inr ⟨A, hA, v, hv,
        val_substSym_valContainsSymB_plain hw_sb v (hns_abs A hA v hv) hc⟩)
  · intro σ' τ'; constructor
    · rintro (⟨id, u, hg, hct⟩ | ⟨A', hA', u, hu, hct⟩)
      · rw [State.substSym_apply] at hg
        cases hget : Ω id with
        | none => rw [hget] at hg; cases hg
        | some v =>
          rw [hget] at hg; cases hg
          rw [val_substSym_valContainsSymBWithTy_plain hw_sbt v (hns_env id v hget)] at hct
          exact .inl ⟨id, v, hget, hct⟩
      · obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
        simp only [RegionAbs.substSym, List.mem_map] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        rw [val_substSym_valContainsSymBWithTy_plain hw_sbt v (hns_abs A hA v hv)] at hct
        exact .inr ⟨A, hA, v, hv, hct⟩
    · rintro (⟨id, v, hget, hct⟩ | ⟨A, hA, v, hv, hct⟩)
      · refine .inl ⟨id, Val.substSym σ w v, ?_, ?_⟩
        · rw [State.substSym_apply, hget]; rfl
        · rwa [val_substSym_valContainsSymBWithTy_plain hw_sbt v (hns_env id v hget)]
      · refine .inr ⟨A.substSym σ w, List.mem_map_of_mem hA, Val.substSym σ w v,
          List.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
        rwa [val_substSym_valContainsSymBWithTy_plain hw_sbt v (hns_abs A hA v hv)]

end PureNestedDriverWF

/-! ## Section 2: `OwnStateNested` Focus, Copy, Read-Place, & Output Helpers -/

section NestedFocusAndRead

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

theorem OwnStateNested.focus_var_and_pool {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {id : Ident} {v_root : Val}
    (hroot : Ω id = some v_root) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜ls_pool.Nodup ∧
        (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
        (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
        (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
          ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym)⌝ ∗
      OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v_root ∗
      shrTokBag γt L S f_pool ls_pool ∗
      (OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v_root -∗
        shrTokBag γt L S f_pool ls_pool -∗
        OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ) := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hres, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hLext, hSext, hdag⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hroot).1 $$ Henv with ⟨Hx, Hrest⟩
  isplitl []
  · ipureintro; exact ⟨hls, hcov, hres, fun ℓ v_shr hf =>
      let ⟨u_pl, hv_s, hSℓ, _, hm⟩ := hval ℓ v_shr hf; ⟨u_pl, hv_s, hSℓ, hm⟩⟩
  isplitl [Hx]; · iexact Hx
  isplitl [Hpool]; · iexact Hpool
  iintro Hx' Hpool'
  iexists edges
  isplitl []
  · ipureintro
    exact ⟨⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hres, hshr_e, hshr_a,
      hqt, hS, hval, hagree, hLext, hSext, hdag⟩, hedges⟩
  isplitr [Habs Hpool' Hsb]
  · have hins := (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)
      (Φ := OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv)
      (m := Ω.env) (i := id) (x := v_root)).mpr
    have h_env_ins : Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω.env id v_root = Ω.env :=
      congrArg State.env (state_set_eq_self hroot)
    rw [h_env_ins] at hins
    iapply hins; iframe Hx' Hrest
  · iframe Habs Hpool' Hsb

def OwnExactMatchesLLBCDrv (L : Loan → LLBC.Loan) (S : ShrCtx) (ρ : DataEnv) :
    Val → LLBC.Val → DataVal → SymCtx → Prop
  | .lit l, u_llbc, hv, _ => u_llbc = .lit (toLLBCLit l) ∧ hv = .lit (toLLBCLit l)
  | .rawPtr bi off _, u_llbc, hv, _ => u_llbc = .rawPtr bi off ∧ hv = .rawPtr bi off
  | .pair v₀ v₁, u_llbc, hv, S_sym =>
      ∃ u₀ u₁ hv₀ hv₁, u_llbc = .pair u₀ u₁ ∧ hv = .pair hv₀ hv₁ ∧
        OwnExactMatchesLLBCDrv L S ρ v₀ u₀ hv₀ S_sym ∧ OwnExactMatchesLLBCDrv L S ρ v₁ u₁ hv₁ S_sym
  | .left v τ₁, u_llbc, hv, S_sym =>
      ∃ u₀ τ₁_l hv₀, u_llbc = .left u₀ τ₁_l ∧ τ₁_l.sizeof = τ₁.sizeof ∧ hv = .inl hv₀ ∧
        OwnExactMatchesLLBCDrv L S ρ v u₀ hv₀ S_sym
  | .right v τ₀, u_llbc, hv, S_sym =>
      ∃ u₀ τ₀_l hv₀, u_llbc = .right u₀ τ₀_l ∧ τ₀_l.sizeof = τ₀.sizeof ∧ hv = .inr hv₀ ∧
        OwnExactMatchesLLBCDrv L S ρ v u₀ hv₀ S_sym
  | .bot τ, u_llbc, _, _ => ∃ τ_l, u_llbc = .bot τ_l ∧ τ_l.sizeof = τ.sizeof
  | .loanMut ℓ τ, u_llbc, _, _ => ∃ τ_l, u_llbc = .loanMut (L ℓ) τ_l ∧ τ_l.sizeof = τ.sizeof
  | .borrowMut ℓ v, u_llbc, hv, S_sym =>
      ∃ u_in, u_llbc = .borrowMut (L ℓ) u_in ∧ OwnExactMatchesLLBCDrv L S ρ v u_in hv S_sym
  | .loanShr ℓ v, u_llbc, hv, S_sym =>
      ∃ v_in, u_llbc = .loanShr (L ℓ) v_in ∧ v_in.isLLBC = Bool.true ∧
        S ℓ = some (v_in.stripShrLoans, hv) ∧ ValMatchesLLBCShr L S ρ v v_in.stripShrLoans hv S_sym
  | .borrowShr ℓ _, u_llbc, hv, _ => ∃ u_s, u_llbc = .borrowShr (L ℓ) ∧ S ℓ = some (u_s, hv)
  | .borrowRes ℓ _, u_llbc, hv, _ => ∃ u_s, u_llbc = .borrowRes (L ℓ) ∧ S ℓ = some (u_s, hv)
  | .sym σ τ, u_llbc, hv, _ => ρ.lookup? (.sym σ) = some hv ∧ OwnPlainValTy τ u_llbc hv ∧ u_llbc.sizeof = τ.sizeof
  | .symB σ τ, u_llbc, hv, S_sym =>
      ∃ shrOrig, ρ.lookup? (.sym σ) = some hv ∧ S_sym σ = some (.owned u_llbc shrOrig) ∧
        SymTyMatchesOwn τ u_llbc hv ∧ SymShrTokMatch shrOrig (symShrLeaves τ u_llbc hv) ∧
        u_llbc.sizeof = τ.sizeof
  | .ignored τ, u_llbc, _, _ =>
      u_llbc.isLLBC = Bool.true ∧ u_llbc.hasOuterLoan = Bool.false ∧
        u_llbc.hasNoLoanShr = Bool.true ∧ u_llbc.sizeof = τ.sizeof

private theorem ownValLoanFrac_ownExactMatchesLLBC {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {fb fl : FracMap} {v : Val} {u_llbc : LLBC.Val} {hv : DataVal},
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl v u_llbc hv S_sym ⊢
        ⌜OwnExactMatchesLLBCDrv L S ρ v u_llbc hv S_sym⌝
  | _, _, .lit _, _, _ | _, _, .rawPtr _ _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBCDrv]; iintro %hp; ipureintro; exact ⟨hp.1, hp.2.1⟩
  | _, _, .bot _, _, _ | _, _, .loanMut _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBCDrv]; iintro ⟨%τ_l, %hp⟩; ipureintro; exact ⟨τ_l, hp.1, hp.2.1⟩
  | _, _, .borrowShr _ _, _, _ | _, _, .borrowRes _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBCDrv]; iintro ⟨%_, %_, %u_s, %_, %hp, _⟩
    ipureintro; exact ⟨u_s, hp.1, hp.2.2.1 ▸ hp.2.1⟩
  | _, _, .sym _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBCDrv]; iintro %hp; ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  | _, _, .symB _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBCDrv]; iintro ⟨%shrOrig, %hp⟩; ipureintro
    exact ⟨shrOrig, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  | _, _, .ignored _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBCDrv]; iintro %hp; ipureintro
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  | _, _, .borrowMut _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBCDrv]; iintro ⟨%u_in, %heq, Hin⟩
    icases ownValLoanFrac_ownExactMatchesLLBC $$ Hin with %hm; ipureintro; exact ⟨u_in, heq, hm⟩
  | _, _, .left _ _, _, _ | _, _, .right _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBCDrv]; iintro ⟨%u₀, %τ_l, %hv₀, %hp, Hsub⟩
    icases ownValLoanFrac_ownExactMatchesLLBC $$ Hsub with %hm
    ipureintro; exact ⟨u₀, τ_l, hv₀, hp.1, hp.2.1, hp.2.2, hm⟩
  | _, _, .pair _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBCDrv]; iintro ⟨%u₀, %u₁, %h₀, %h₁, %_, %_, %_, %_, %hp, H₀, H₁⟩
    icases ownValLoanFrac_ownExactMatchesLLBC $$ H₀ with %hm₀
    icases ownValLoanFrac_ownExactMatchesLLBC $$ H₁ with %hm₁
    ipureintro; exact ⟨u₀, u₁, h₀, h₁, hp.1, hp.2.1, hm₀, hm₁⟩
  | _, _, .loanShr _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBCDrv]; iintro ⟨%_, %_, %_, %v_in, %_, %hp, _, Hpay⟩
    icases OwnShrPayload.isLLBC $$ Hpay with %his
    icases OwnShrPayload.valMatchesLLBC $$ Hpay with %hm
    ipureintro; exact ⟨v_in, hp.2.1, his, hp.2.2.1, hm⟩

private theorem ownValLoanFrac_lookup_peek_drv {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {fb fl : FracMap} {v u : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : ValHole} (hlook : v.lookup vh = some u) (hnotShr : vh.insideSharedValue = Bool.false) :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
      ∃ u_llbc hu fb_u fl_u,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧ dataValLookup? hv vh = some hu⌝ ∗
        OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym ∗
        (OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym -∗ OwnValLoanFrac γt L S ρ fb fl v v_llbc hv S_sym) := by
  iintro Hv
  icases OwnValLoanFrac.lookup_update_acc hlook hnotShr $$ Hv with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hlu, %hlh, %hfb, %hfl, _⟩, Hu, Hclose⟩
  iexists u_llbc, hu, fb_u, fl_u
  isplit; · ipureintro; exact ⟨hlu, hlh⟩
  iframe Hu; iintro Hu'
  icases Hclose $$ %L %S %ρ %u %u_llbc %hu %fb_u %fl_u %v [] Hu' with
    ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
  · ipureintro; exact ⟨Val.update_self_of_lookup hlook, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [LLBC.Val.update_self_of_lookup hlu] at hv_upd'; cases hv_upd'
  rw [dataValUpdate?_self hv vh hlh] at hh_upd'; cases hh_upd'
  rw [← hfb, ← hfl]; iexact Hv'

private theorem ownValLoanFrac_valMatchesLLBC_peek_drv {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {fb fl : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt L S ρ fb fl v v_llbc hv S_sym ∗
      ⌜ValMatchesLLBCOwn L S ρ v v_llbc.stripShrLoans hv S_sym⌝ := by
  iintro H; ihave %hm' := OwnValLoanFrac.valMatchesLLBC $$ H; iframe H; ipureintro; exact hm'

private theorem llbc_copyVal_of_stripShrLoans_drv {u vc : LLBC.Val}
    (his : u.isLLBC = Bool.true) (h : LLBC.CopyVal u.stripShrLoans vc) :
    LLBC.CopyVal u vc := by
  induction u generalizing vc with
  | lit _ | rawPtr _ _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ptr _
  | unsafeCell _ _ _ | unsafeCellShr _ _ _ | adt _ _ _ _ | adtShr _ _ _ => exact h
  | loc _ _ => cases his
  | borrowMut _ _ => cases h
  | loanShr _ _ ih => simp only [LLBC.Val.isLLBC] at his; exact .sharedLoan (ih his h)
  | left _ _ ih =>
    simp only [LLBC.Val.isLLBC] at his; cases h with | sumLeft h₀ => exact .sumLeft (ih his h₀)
  | right _ _ ih =>
    simp only [LLBC.Val.isLLBC] at his; cases h with | sumRight h₀ => exact .sumRight (ih his h₀)
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBC.Val.isLLBC, Bool.and_eq_true] at his
    cases h with | pair h₀ h₁ => exact .pair (ih₀ his.1 h₀) (ih₁ his.2 h₁)

private theorem ownExactMatchesLLBC_copyVal_llbc_drv {m : SymMode} {Ω : State}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {u v_copy : Val} {u_llbc : LLBC.Val} {hu : DataVal}
    (hcopy : CopyVal m Ω u v_copy) (hm : OwnExactMatchesLLBCDrv L S ρ u u_llbc hu S_sym) :
    ∃ v_copy_llbc, LLBC.CopyVal u_llbc v_copy_llbc := by
  induction hcopy generalizing u_llbc hu with
  | scalar _ => rcases hm with ⟨rfl, rfl⟩; exact ⟨_, .scalar _⟩
  | rawPtr bi off _ => rcases hm with ⟨rfl, rfl⟩; exact ⟨_, .rawPtr bi off⟩
  | sharedBorrow _ _ => rcases hm with ⟨_, rfl, _⟩; exact ⟨_, .sharedBorrow _⟩
  | sharedLoan hcopy_w _ =>
    rcases hm with ⟨_, rfl, his, _, hmw⟩
    obtain ⟨vc, hc⟩ := ValMatchesLLBCShr.copyVal_llbc hcopy_w hmw
    exact ⟨vc, .sharedLoan (llbc_copyVal_of_stripShrLoans_drv his hc)⟩
  | sumLeft _ ih =>
    rcases hm with ⟨_, _, _, rfl, _, rfl, hmw⟩; obtain ⟨vc, hc⟩ := ih hmw; exact ⟨_, .sumLeft hc⟩
  | sumRight _ ih =>
    rcases hm with ⟨_, _, _, rfl, _, rfl, hmw⟩; obtain ⟨vc, hc⟩ := ih hmw; exact ⟨_, .sumRight hc⟩
  | pair _ _ _ ih₀ ih₁ =>
    rcases hm with ⟨_, _, _, _, rfl, rfl, hm₀, hm₁⟩
    obtain ⟨vc₀, hc₀⟩ := ih₀ hm₀; obtain ⟨vc₁, hc₁⟩ := ih₁ hm₁; exact ⟨_, .pair hc₀ hc₁⟩
  | sym _ _ hcopy_ty => rcases hm with ⟨_, hp, _⟩; exact ⟨u_llbc, hp.copy_self hcopy_ty⟩

private theorem ownValCells_copy_base_drv {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {f_pool : FracMap} {ls_pool : List Loan} {w vc : LLBC.Val}
    (hasNo : w.hasNoLoanShr = Bool.true) (hc : LLBC.CopyVal w vc) {a : PL.Addr} :
    ⊢@{IProp GF} LLBC.Iris.ownValCells γt a w -∗ shrTokBag γt L S f_pool ls_pool -∗
      ∃ dcs : List (Iris.DFrac × PL.Cell), ⌜dcs.length = w.sizeof ∧ dcs ≠ []⌝ ∗
        LLBC.Iris.HasValConcretizes vc (dcs.map Prod.snd) ∗ PL.Iris.pointsToSliceHet a dcs ∗
        (PL.Iris.pointsToSliceHet a dcs -∗ LLBC.Iris.ownValCells γt a w ∗ shrTokBag γt L S f_pool ls_pool) := by
  iintro Hu Hpool
  icases LLBC.Iris.ownValCells_copy_acc hc hasNo $$ Hu with ⟨⟨%vs, %hlen, #Hvc, Hsl, Hclose⟩, _⟩
  have hlen_dcs : (vs.map (Iris.DFrac.own 1, ·)).length = w.sizeof := by simpa using hlen
  have hne_dcs : vs.map (Iris.DFrac.own 1, ·) ≠ [] := fun hnil => by
    rw [hnil, List.length_nil] at hlen_dcs; have := w.sizeof_pos; omega
  iexists vs.map (Iris.DFrac.own 1, ·)
  isplitl []; · ipureintro; exact ⟨hlen_dcs, hne_dcs⟩
  isplitl []; · rw [show (vs.map (Iris.DFrac.own 1, ·)).map Prod.snd = vs by simp [List.map_map, Function.comp_def]]; iexact Hvc
  rw [← (PL.Iris.pointsToSlice_eq_het a (Iris.DFrac.own 1) vs).to_eq]
  isplitl [Hsl]; · iexact Hsl
  iintro Hsl; isplitl [Hclose Hsl]; · iapply Hclose $$ Hsl
  · iexact Hpool

private theorem ownPlainValTy_hasNoLoanShr_drv : ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
    OwnPlainValTy τ v hv → v.hasNoLoanShr = Bool.true
  | _, _, _, .bool _ | _, _, _, .int _ | _, _, _, .unit | _, _, _, .rawPtr _ _ _
  | _, _, _, .unsafeCell _ | _, _, _, .adt _ _ => rfl
  | _, _, _, .pair h₀ h₁ => by
    simp [LLBC.Val.hasNoLoanShr, ownPlainValTy_hasNoLoanShr_drv h₀, ownPlainValTy_hasNoLoanShr_drv h₁]
  | _, _, _, .left h₀ _ | _, _, _, .right h₀ _ => by
    simpa [LLBC.Val.hasNoLoanShr] using ownPlainValTy_hasNoLoanShr_drv h₀

private theorem ownValCells_copyShr_sum_drv {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {f_pool : FracMap} {ls_pool : List Loan} {w_llbc vc_llbc : LLBC.Val} {τ_llbc : LLBC.Ty}
    {a : PL.Addr} (hc_w : LLBC.CopyVal w_llbc vc_llbc) (isLeft : Bool)
    (Hrec : LLBC.Iris.ownValCells (GF := GF) γt (a.shift 1) w_llbc -∗ shrTokBag γt L S f_pool ls_pool -∗
      ∃ dcs : List (Iris.DFrac × PL.Cell), ⌜dcs.length = w_llbc.sizeof ∧ dcs ≠ []⌝ ∗
        LLBC.Iris.HasValConcretizes vc_llbc (dcs.map Prod.snd) ∗ PL.Iris.pointsToSliceHet (a.shift 1) dcs ∗
        (PL.Iris.pointsToSliceHet (a.shift 1) dcs -∗ LLBC.Iris.ownValCells γt (a.shift 1) w_llbc ∗ shrTokBag γt L S f_pool ls_pool)) :
    LLBC.Iris.ownValCells (GF := GF) γt a (if isLeft then .left w_llbc τ_llbc else .right w_llbc τ_llbc) -∗
      shrTokBag γt L S f_pool ls_pool -∗
      ∃ dcs : List (Iris.DFrac × PL.Cell),
        ⌜dcs.length = (if isLeft then LLBC.Val.left w_llbc τ_llbc else .right w_llbc τ_llbc).sizeof ∧ dcs ≠ []⌝ ∗
        LLBC.Iris.HasValConcretizes (if isLeft then .left vc_llbc τ_llbc else .right vc_llbc τ_llbc) (dcs.map Prod.snd) ∗
        PL.Iris.pointsToSliceHet a dcs ∗
        (PL.Iris.pointsToSliceHet a dcs -∗
          LLBC.Iris.ownValCells γt a (if isLeft then .left w_llbc τ_llbc else .right w_llbc τ_llbc) ∗
          shrTokBag γt L S f_pool ls_pool) := by
  let tag := if isLeft then PL.Cell.false else PL.Cell.true
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
  · dsimp only [LLBC.Iris.ownValCells, LLBC.Iris.HasValConcretizes]
    iintro ⟨Htag, Hw, %pad, %hpad, Hpad⟩ Hpool
    icases Hrec $$ Hw Hpool with ⟨%dcs₀, ⟨%hlen₀, _⟩, #Hvc₀, Hhet₀, Hclose₀⟩
    iexists ((Iris.DFrac.own 1, tag) :: (dcs₀ ++ pad.map (Iris.DFrac.own 1, ·)))
    isplitl []; · ipureintro; exact ⟨by simp [hlen₀, hpad, LLBC.Val.sizeof]; omega, by nofun⟩
    isplitl []
    · have hm : ((Iris.DFrac.own 1, tag) :: (dcs₀ ++ pad.map (Iris.DFrac.own 1, ·))).map Prod.snd =
          tag :: (dcs₀.map Prod.snd ++ pad) := by simp [List.map_map, Function.comp_def]
      rw [hm]; iexists dcs₀.map Prod.snd, pad; iframe Hvc₀; ipureintro; exact ⟨rfl, by rw [hc_w.sizeof_eq, hpad]⟩
    rw [PL.Iris.pointsToSliceHet_cons, (PL.Iris.pointsToSliceHet_append (a.shift 1) dcs₀ (pad.map (Iris.DFrac.own 1, ·))).to_eq,
      hlen₀, PL.Addr.shift_shift, ← (PL.Iris.pointsToSlice_eq_het (a.shift (1 + w_llbc.sizeof)) (Iris.DFrac.own 1) pad).to_eq]
    isplitl [Htag Hhet₀ Hpad]
    · isplitl [Htag]; · simp only [tag, Bool.false_eq_true, ↓reduceIte]; exact (by iexact Htag)
      · iframe Hhet₀ Hpad
    iintro ⟨Htag, Hhet₀, Hpad⟩; icases Hclose₀ $$ Hhet₀ with ⟨Hw, Hpool⟩
    isplitr [Hpool]
    · isplitl [Htag]; · simp only [tag, Bool.false_eq_true, ↓reduceIte]; exact (by iexact Htag)
      · iframe Hw; iexists pad; iframe Hpad; ipureintro; exact hpad
    · iexact Hpool

private theorem ownValCells_copyShr_acc_drv {γt : LLBC.ThreadId} {m : SymMode} {Ω : State}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {u v_copy : Val} {u_llbc v_copy_llbc : LLBC.Val} {hu : DataVal}
    {f_pool : FracMap} {ls_pool : List Loan}
    (hcopy : CopyVal m Ω u v_copy) (hm : OwnExactMatchesLLBCDrv L S ρ u u_llbc hu S_sym)
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc) (hcnt : ∀ ℓ, u.countLoanShr ℓ ≤ 1)
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → optFracIsPos (f_pool ℓ)) :
    ∀ {a : PL.Addr},
      ⊢@{IProp GF} LLBC.Iris.ownValCells γt a u_llbc -∗
        shrTokBag γt L S f_pool ls_pool -∗
        ∃ dcs : List (Iris.DFrac × PL.Cell),
          ⌜dcs.length = u_llbc.sizeof ∧ dcs ≠ []⌝ ∗
          LLBC.Iris.HasValConcretizes v_copy_llbc (dcs.map Prod.snd) ∗
          PL.Iris.pointsToSliceHet a dcs ∗
          (PL.Iris.pointsToSliceHet a dcs -∗
            LLBC.Iris.ownValCells γt a u_llbc ∗ shrTokBag γt L S f_pool ls_pool) := by
  induction hcopy generalizing u_llbc v_copy_llbc hu f_pool with
  | scalar _ => intro a; rcases hm with ⟨rfl, _⟩; exact ownValCells_copy_base_drv rfl hcopy_llbc
  | rawPtr _ _ _ => intro a; rcases hm with ⟨rfl, _⟩; exact ownValCells_copy_base_drv rfl hcopy_llbc
  | sharedBorrow _ _ => intro a; rcases hm with ⟨_, rfl, _⟩; exact ownValCells_copy_base_drv rfl hcopy_llbc
  | sym _ _ => intro a; rcases hm with ⟨_, hp, _⟩; exact ownValCells_copy_base_drv (ownPlainValTy_hasNoLoanShr_drv hp) hcopy_llbc
  | @sharedLoan ℓ w _ _ _ =>
    intro a; rcases hm with ⟨w_in, rfl, _, hSℓ, hmw⟩
    cases hcopy_llbc with | sharedLoan hc_w =>
    obtain ⟨q_ℓ, hfp⟩ := optFracIsPos_iff.mp (hres ℓ (by simp [Val.containsLoanShr]))
    have hmem : ℓ ∈ ls_pool := hcov ℓ (by simp [hfp])
    dsimp only [LLBC.Iris.ownValCells, LLBC.Val.sizeof]
    iintro #Haddr Hpool
    icases (shrTokBag_extract_single γt L S hfp hmem hls).mp $$ Hpool with ⟨Htok, Hpool_rest⟩
    dsimp only [optShrTok]
    icases Htok with ⟨%_, %u_pl', %_, %hS', Hshr, _⟩
    rw [hSℓ] at hS'; cases hS'
    icases shrLoanTokFrac_extract_uniform γt (L ℓ) q_ℓ w_in.stripShrLoans $$ Hshr with ⟨%q_unif, Hshr_unif, Hclose_unif⟩
    icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a)).mp $$ [Hshr_unif] with ⟨_, Hcells_w⟩
    · iframe Haddr Hshr_unif
    icases LLBC.Iris.shrValCells_copy_acc hc_w.to_stripShrLoans hmw.hasNoLoanShr $$ Hcells_w with
      ⟨%vs, %hlen_vs, #Hvc, Hsl, Hclose_cells⟩
    have hlen_dcs : (vs.map (Iris.DFrac.own q_unif, ·)).length = w_in.sizeof := by
      simp only [List.length_map, hlen_vs, LLBC.Val.sizeof_stripShrLoans]
    have hne_dcs : vs.map (Iris.DFrac.own q_unif, ·) ≠ [] := fun hnil => by
      rw [hnil, List.length_nil] at hlen_dcs; have := w_in.sizeof_pos; omega
    iexists vs.map (Iris.DFrac.own q_unif, ·)
    isplitl []; · ipureintro; exact ⟨hlen_dcs, hne_dcs⟩
    isplitl []; · rw [show (vs.map (Iris.DFrac.own q_unif, ·)).map Prod.snd = vs by simp [List.map_map, Function.comp_def]]; iexact Hvc
    rw [← (PL.Iris.pointsToSlice_eq_het a (Iris.DFrac.own q_unif) vs).to_eq]
    isplitl [Hsl]; · iexact Hsl
    iintro Hsl
    ihave Hcells_w' := Hclose_cells $$ Hsl
    icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a)).mpr $$ [Hcells_w'] with ⟨_, Hshr_unif'⟩
    · iframe Haddr Hcells_w'
    ihave Hshr' := Hclose_unif $$ Hshr_unif'
    isplitr [Hpool_rest Hshr']; · iexact Haddr
    iapply (shrTokBag_extract_single γt L S hfp hmem hls).mpr
    iframe Hpool_rest; dsimp only [optShrTok]
    iexists a, w_in.stripShrLoans, hu; iframe Hshr' Haddr; ipureintro; exact hSℓ
  | @sumLeft w w' τ₁ _ ih =>
    intro a; rcases hm with ⟨w_llbc, τ₁', _, rfl, _, _, hmw⟩
    cases hcopy_llbc with | sumLeft hc_w =>
    exact ownValCells_copyShr_sum_drv hc_w true (ih hmw hc_w (fun ℓ => by simpa [Val.countLoanShr] using hcnt ℓ) hcov
      (fun ℓ hc => hres ℓ (by simpa [Val.containsLoanShr] using hc)))
  | @sumRight w w' τ₀ _ ih =>
    intro a; rcases hm with ⟨w_llbc, τ₀', _, rfl, _, _, hmw⟩
    cases hcopy_llbc with | sumRight hc_w =>
    exact ownValCells_copyShr_sum_drv hc_w false (ih hmw hc_w (fun ℓ => by simpa [Val.countLoanShr] using hcnt ℓ) hcov
      (fun ℓ hc => hres ℓ (by simpa [Val.containsLoanShr] using hc)))
  | @pair u₀ _ u₁ _ _ _ _ ih₀ ih₁ =>
    intro a; rcases hm with ⟨u₀_llbc, u₁_llbc, _, _, rfl, _, hm₀, hm₁⟩
    cases hcopy_llbc with | pair hc₀ hc₁ =>
    let f₀ : FracMap := fun ℓ => if u₀.containsLoanShr ℓ then f_pool ℓ else none
    let f₁ : FracMap := fun ℓ => if u₀.containsLoanShr ℓ then none else f_pool ℓ
    have hf_add : f_pool = FracMap.add f₀ f₁ := by
      funext ℓ; dsimp only [FracMap.add, f₀, f₁]; cases u₀.containsLoanShr ℓ <;> simp [optQpAdd_none_left, optQpAdd_none_right]
    have hcov₀ : ∀ ℓ, (f₀ ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ hs => by
      dsimp only [f₀] at hs; split at hs; exact hcov ℓ hs; cases hs
    have hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ hs => by
      dsimp only [f₁] at hs; split at hs; cases hs; exact hcov ℓ hs
    have hres₀ : ∀ ℓ, u₀.containsLoanShr ℓ = Bool.true → optFracIsPos (f₀ ℓ) := fun ℓ hc => by
      simpa [f₀, hc] using hres ℓ (by simp [Val.containsLoanShr, hc])
    have hres₁ : ∀ ℓ, u₁.containsLoanShr ℓ = Bool.true → optFracIsPos (f₁ ℓ) := fun ℓ hc => by
      have hno₀ : u₀.containsLoanShr ℓ = Bool.false := by
        cases h0 : u₀.containsLoanShr ℓ; · rfl
        · have := Val.containsLoanShr_iff_countLoanShr_pos.mp h0
          have := Val.containsLoanShr_iff_countLoanShr_pos.mp hc
          have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega
      simpa [f₁, hno₀] using hres ℓ (by simp [Val.containsLoanShr, hc])
    dsimp only [LLBC.Iris.ownValCells, LLBC.Iris.HasValConcretizes, LLBC.Val.sizeof]
    iintro ⟨Hv₀, Hv₁⟩ Hpool; rw [hf_add]
    icases (shrTokBag_add γt L S f₀ f₁ ls_pool).mp $$ Hpool with ⟨Hpool₀, Hpool₁⟩
    icases ih₀ hm₀ hc₀ (fun ℓ => by have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega)
      hcov₀ hres₀ $$ Hv₀ Hpool₀ with ⟨%dcs₀, ⟨%hlen₀, _⟩, #Hvc₀, Hhet₀, Hclose₀⟩
    icases ih₁ hm₁ hc₁ (fun ℓ => by have := hcnt ℓ; simp only [Val.countLoanShr] at this; omega)
      hcov₁ hres₁ $$ Hv₁ Hpool₁ with ⟨%dcs₁, ⟨%hlen₁, _⟩, #Hvc₁, Hhet₁, Hclose₁⟩
    iexists (dcs₀ ++ dcs₁)
    have hlen_p : (dcs₀ ++ dcs₁).length = u₀_llbc.sizeof + u₁_llbc.sizeof := by simp [hlen₀, hlen₁]
    have hne_p : dcs₀ ++ dcs₁ ≠ [] := fun hnil => by
      rw [hnil, List.length_nil] at hlen_p; have := u₀_llbc.sizeof_pos; omega
    isplitl []; · ipureintro; exact ⟨hlen_p, hne_p⟩
    isplitl []; · iexists dcs₀.map Prod.snd, dcs₁.map Prod.snd; iframe Hvc₀ Hvc₁; ipureintro; exact List.map_append
    rw [(PL.Iris.pointsToSliceHet_append a dcs₀ dcs₁).to_eq, hlen₀]
    isplitl [Hhet₀ Hhet₁]; · iframe Hhet₀ Hhet₁
    iintro ⟨Hhet₀, Hhet₁⟩
    icases Hclose₀ $$ Hhet₀ with ⟨Hv₀, Hpool₀⟩; icases Hclose₁ $$ Hhet₁ with ⟨Hv₁, Hpool₁⟩
    isplitl [Hv₀ Hv₁]; · iframe Hv₀ Hv₁
    · iapply (shrTokBag_add γt L S f₀ f₁ ls_pool).mpr; iframe Hpool₀ Hpool₁

private theorem ltwp_owned_copyShr_load_drv {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {m : SymMode} {Ω : State} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {loc : LLBC.Iris.RtLoc} {dq : Iris.DFrac} {v_loc u_llbc v_copy_llbc : LLBC.Val}
    {u v_copy : Val} {hu : DataVal} {vh : LLBC.ValHole} {a : PL.Addr} {sz : Nat}
    {f_pool : FracMap} {ls_pool : List Loan} {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_loc.lookup vh = some u_llbc) (hnotShr : vh.insideSharedValue = Bool.false)
    (hcopy : CopyVal m Ω u v_copy) (hm : OwnExactMatchesLLBCDrv L S ρ u u_llbc hu S_sym)
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc) (hsz : u_llbc.sizeof = sz)
    (hcnt : ∀ ℓ, u.countLoanShr ℓ ≤ 1) (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → optFracIsPos (f_pool ℓ)) :
    ⊢@{IProp GF} LLBC.Iris.HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt]{dq} v_loc) -∗
      shrTokBag γt L S f_pool ls_pool -∗
      (∀ vs, ⌜vs.length = sz⌝ -∗ (loc ↦llbc[γt]{dq} v_loc) -∗
        shrTokBag γt L S f_pool ls_pool -∗ LLBC.Iris.HasValConcretizes v_copy_llbc vs -∗ Φ (.val vs)) -∗
      LLBC.Iris.LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) s E Φ := by
  unfold LLBC.Iris.LTWP LLBC.Iris.LLBCThread LLBC.Iris.pointsToLoc
  iintro #Hha Hloc_pt Hpool HΦ ⟨%Ω_rt, %hwf, Hloc, Hcells, Hna⟩
  icases Iris.ghost_map_lookup $$ Hloc Hloc_pt with %hget
  icases LLBC.Iris.ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  icases LLBC.Iris.ownValCellsOpt_lookup_self_acc vh hlook hnotShr $$ Hha Hv with ⟨Hu, Hclose_v⟩
  icases ownValCells_copyShr_acc_drv hcopy hm hcopy_llbc hcnt hls hcov hres $$ Hu Hpool with
    ⟨%dcs, ⟨%hlen, %hne⟩, #Hvc, Hhet, Hclose_u⟩
  have hlen_sz : dcs.length = sz := hlen.trans hsz
  iapply (PL.Iris.twp_load_het hlen_sz hne) $$ Hhet
  iintro Hhet; icases Hclose_u $$ Hhet with ⟨Hu, Hpool⟩
  isplitr [Hloc_pt Hpool HΦ]
  · iexists Ω_rt; iframe Hloc Hna; isplit; · ipureintro; exact hwf
    · iapply Hclose_s $$ Hsz; iapply Hclose_v $$ Hu
  · iapply HΦ $$ %(dcs.map Prod.snd) %(by simpa [List.length_map] using hlen_sz) Hloc_pt Hpool Hvc

private theorem ltwp_owned_output_copyShr_drv {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {m : SymMode} {Ω : State} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {loc : LLBC.Iris.RtLoc} {dq : Iris.DFrac} {v_loc u_llbc v_copy_llbc : LLBC.Val}
    {u v_copy : Val} {hu : DataVal} {vh : LLBC.ValHole} {a : PL.Addr}
    {f_pool : FracMap} {ls_pool : List Loan} {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_loc.lookup vh = some u_llbc) (hnotShr : vh.insideSharedValue = Bool.false)
    (hcopy : CopyVal m Ω u v_copy) (hm : OwnExactMatchesLLBCDrv L S ρ u u_llbc hu S_sym)
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc) (hcnt : ∀ ℓ, u.countLoanShr ℓ ≤ 1)
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → optFracIsPos (f_pool ℓ)) :
    ⊢@{IProp GF} LLBC.Iris.HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt]{dq} v_loc) -∗
      shrTokBag γt L S f_pool ls_pool -∗
      ((loc ↦llbc[γt]{dq} v_loc) -∗ shrTokBag γt L S f_pool ls_pool -∗ Φ .unit) -∗
      LLBC.Iris.LTWP γt (PL.Iris.Expr.output (.val (.val [.ptr a]))) s E Φ := by
  unfold LLBC.Iris.LTWP LLBC.Iris.LLBCThread LLBC.Iris.pointsToLoc
  iintro #Hha Hloc_pt Hpool HΦ ⟨%Ω_rt, %hwf, Hloc, Hcells, Hna⟩
  icases Iris.ghost_map_lookup $$ Hloc Hloc_pt with %hget
  icases LLBC.Iris.ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  icases LLBC.Iris.ownValCellsOpt_lookup_self_acc vh hlook hnotShr $$ Hha Hv with ⟨Hu, Hclose_v⟩
  icases ownValCells_copyShr_acc_drv hcopy hm hcopy_llbc hcnt hls hcov hres $$ Hu Hpool with
    ⟨%dcs, ⟨_, %hne⟩, _, Hhet, Hclose_u⟩
  cases dcs with
  | nil => exact False.elim (hne rfl)
  | cons hd rest =>
    irevert Hhet; rw [PL.Iris.pointsToSliceHet_cons]; iintro ⟨Hc, Hhet_rest⟩
    iapply PL.Iris.twp_output_of_cell $$ Hc; iintro Hc
    ihave Hret := Hclose_u $$ [Hc Hhet_rest]; · iframe Hc Hhet_rest
    icases Hret with ⟨Hu, Hpool⟩
    isplitr [Hloc_pt Hpool HΦ]
    · iexists Ω_rt; iframe Hloc Hna; isplit; · ipureintro; exact hwf
      · iapply Hclose_s $$ Hsz; iapply Hclose_v $$ Hu
    · iapply HΦ $$ Hloc_pt Hpool

private theorem output_shr_subdata_drv {m : SymMode} {Ω : State}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {h h_loan : Hole} {u v_copy w_s : Val} {ℓ_s : Loan}
    {u_pl : LLBC.Val} {hv_s : DataVal} {atLoan : Bool} {vh_sub : ValHole}
    (hl : Ω.lookup h = some u) (hcopy : CopyVal m Ω u v_copy) (huniq : Ω.UniqueLoanShr)
    (hl_loan : Ω.lookup h_loan = some (.loanShr ℓ_s w_s))
    (hmw : ValMatchesLLBCShr L S ρ w_s u_pl hv_s S_sym)
    (hh_eq : if atLoan then h = h_loan ∧ vh_sub = .here else h = (h_loan.step .loanShr).append vh_sub) :
    ∃ u_sub v_sub u_sub_llbc hu_sub,
      CopyVal m Ω u_sub v_sub ∧ ValMatchesLLBCShr L S ρ u_sub u_sub_llbc hu_sub S_sym ∧
      u_pl.lookup (stripShrValHole vh_sub) = some u_sub_llbc ∧
      (∀ ℓ, u_sub.countLoanShr ℓ ≤ 1) ∧ (∀ ℓ, u_sub.containsLoanShr ℓ = Bool.true → Ω.containsLoanShr ℓ) := by
  cases atLoan with
  | true =>
    obtain ⟨rfl, rfl⟩ := hh_eq; rw [hl_loan] at hl; cases hl
    cases hcopy with | sharedLoan hcopy_w =>
    refine ⟨w_s, _, u_pl, hv_s, hcopy_w, hmw, rfl,
      fun ℓ' => by
        have := lookup_countLoanShr_le_one huniq hl_loan ℓ'
        simp only [Val.countLoanShr] at this ⊢; omega,
      fun ℓ hc => (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr (State.AnyValTree.of_lookup hl_loan
        (by have := (Val.containsLoanShr_iff_treeSum_pos ℓ w_s).mp hc; simp only [Val.treeSum, fLoanShr]; omega))⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hh_eq
    have hl_w : w_s.lookup vh_sub = some u := by
      have hstep : Ω.lookup (h_loan.step .loanShr) = some w_s := by dsimp only [State.lookup]; rw [hl_loan]
      rw [← State.lookup_append hstep vh_sub, ← hh_eq]; exact hl
    obtain ⟨u_sub_llbc, hu_sub, hlu_pl, _, hm_sub₀⟩ := ValMatchesLLBCShr.lookup hl_w hmw
    exact ⟨u, v_copy, u_sub_llbc, hu_sub, hcopy, hm_sub₀, hlu_pl, lookup_countLoanShr_le_one huniq hl,
      fun ℓ hc => (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr (State.AnyValTree.of_lookup hl
        ((Val.containsLoanShr_iff_treeSum_pos ℓ u).mp hc))⟩

theorem stmt_output_nested_sound {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E M : CoPset}
    {env : PL.Iris.VarEnv} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId} {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {m : SymMode}
    {Ω : State} {ρ : SemEnv Eff} {p : Place} {v v' : Val} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hrd : ReadPlace Ω .imm p v) (hcopy : CopyVal m Ω v v')
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr) (henv : EnvMatchesBMap bMap env) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗ Φ .unit) -∗
      LLBC.Iris.LTWP γt (LLBC.Iris.toRuntimeStmt env (.output (ofSymbolicPlace p))) s E Φ := by
  cases hrd with | @mk h hr hl hsz =>
  obtain ⟨v_root, hid⟩ := ResolvePlace.rootVar_lookup_isSome hr
  iintro Hst Hcont
  icases OwnStateNested.focus_var_and_pool hid $$ Hst with ⟨⟨%hls, %hcov, %hres, %hval⟩, Hx, Hpool, Hclose_st⟩
  unfold OwnIdEntry OwnVarEntry LLBC.Iris.pointsToVar
  icases Hx with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
  have he_bi := henv.lookup hb
  have hacc := hasShrLoanAccM_of_pool (γt := γt) (GF := GF) (S_sym := S_sym) (bi := bi) (v_root := v_root) (dq := Iris.DFrac.own 1)
    (v_loc := v_llbc) (hv_root := hv_root) (f_root := fracsEnv (.var p.rootVar))
    (fl_root := loanFracsEnv (.var p.rootVar)) (P_extra := iprop(True)) hall huniq hls hcov hres hval
  ihave Hfin : ((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{Iris.DFrac.own 1} v_llbc) -∗
      OwnValLoanFrac γt L S ρ.vars (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root S_sym -∗
      shrTokBag γt L S f_pool ls_pool -∗ Φ .unit $$ [Hclose_st Hcont]
  · iintro Hpt Hv Hpool; iapply Hcont; iapply Hclose_st $$ [Hpt Hv] Hpool
    iexists bi, v_llbc, hv_root; isplit; · ipureintro; exact ⟨hb, hρ_root⟩
    · iframe Hpt Hv
  rw [LLBC.Iris.toRuntimeStmt_output,
    ← show PL.Iris.EctxItem.output.fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) =
      (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).output from rfl]
  iapply (LLBC.Iris.ltwp_bind_fillItem .output)
  iapply (ltwp_resolvePlaceM_cps hr hacc hid he_bi) $$ Hpt Hv [Hpool]; · iframe Hpool
  iintro %a Hfocus; dsimp only [PL.Iris.EctxItem.fillItem, PlaceFocusM]
  icases Hfocus with (⟨⟨%hr_root, %hns_vh⟩, #Hha, Hpt, Hv, Hpool, _⟩ |
    ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
      ⟨%hl_loan, %hS_s, %hmw, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose_foc⟩)
  · have hv_lk : v_root.lookup (holeToValHole h) = some v := by
      have hl' := hl; rw [State.lookup_eq_root_valLookup, hr_root] at hl'
      simpa [Hole.ofRoot, State.lookup, hid] using hl'
    icases (ownValLoanFrac_lookup_peek_drv hv_lk hns_vh) $$ Hv with
      ⟨%u_llbc, %hu, %fb_u, %fl_u, ⟨%hlu, _⟩, Hu, Hrestore_v⟩
    ihave %hex_u := ownValLoanFrac_ownExactMatchesLLBC $$ Hu
    ihave Hv := Hrestore_v $$ Hu
    obtain ⟨vc_llbc, hcopy_llbc⟩ := ownExactMatchesLLBC_copyVal_llbc_drv hcopy hex_u
    have hres_v : ∀ ℓ, v.containsLoanShr ℓ = Bool.true → optFracIsPos (f_pool ℓ) := fun ℓ hc => hres ℓ
      ((State.containsLoanShr_iff_anyValTree Ω ℓ).mpr (State.AnyValTree.of_lookup hl ((Val.containsLoanShr_iff_treeSum_pos ℓ v).mp hc)))
    iapply (ltwp_owned_output_copyShr_drv hlu (by rw [toLLBCValHole_insideSharedValue]; exact hns_vh)
      hcopy hex_u hcopy_llbc (lookup_countLoanShr_le_one huniq hl) hls hcov hres_v) $$ Hha Hpt Hpool
    iintro Hpt Hpool; iapply Hfin $$ Hpt Hv Hpool
  · obtain ⟨u_sub, v_sub, u_sub_llbc, hu_sub, hcopy_sub, hm_sub, hlu_pl, _, _⟩ :=
      output_shr_subdata_drv hl hcopy huniq hl_loan hmw hh_eq
    obtain ⟨vc_llbc, hcopy_llbc⟩ := ValMatchesLLBCShr.copyVal_llbc hcopy_sub hm_sub
    iapply LLBC.Iris.ltwp_of_twp
    iapply (twp_shr_output_copyShr hlu_pl (stripShrValHole_insideSharedValue_false vh_sub) hcopy_sub hm_sub hcopy_llbc)
      $$ Haddr_s Hsha Hshr_s
    iintro Hshr_s; icases Hclose_foc $$ Hshr_s with ⟨Hpt, Hv, Hpool, _⟩
    iapply Hfin $$ Hpt Hv Hpool

theorem ltwp_readPlace_focus_nested_cps {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E M : CoPset}
    {env : PL.Iris.VarEnv} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId} {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {p : Place} {v : Val} {Ψ : PL.Iris.RtVal → Iris.IProp GF}
    (hrd : ReadPlace Ω .imm p v) (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (henv : EnvMatchesBMap bMap env) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (∀ a, ⌜ReadRootFacts L S S_sym ρ.vars Ω p.rootVar⌝ -∗
        ((∃ (loc : LLBC.Iris.RtLoc) (dq : Iris.DFrac) (v_loc : LLBC.Val) (vh : LLBC.ValHole)
            (u_llbc : LLBC.Val) (hu : DataVal),
          ⌜v_loc.lookup vh = some u_llbc ∧ vh.insideSharedValue = Bool.false ∧
            OwnExactMatchesLLBCDrv L S ρ.vars v.stripLoans u_llbc hu S_sym⌝ ∗
          LLBC.Iris.HasHoleAddr loc v_loc vh a ∗ (loc ↦llbc[γt]{dq} v_loc) ∗
          ((loc ↦llbc[γt]{dq} v_loc) -∗ OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
            fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ)) ∨
         (∃ (ℓ : LLBC.Loan) (q : Qp) (a_r : PL.Addr) (u_pl : LLBC.Val) (vh : LLBC.ValHole)
            (u_llbc : LLBC.Val) (hu : DataVal),
          ⌜u_pl.lookup vh = some u_llbc ∧ vh.insideSharedValue = Bool.false ∧
            ValMatchesLLBCShr L S ρ.vars v.stripLoans u_llbc hu S_sym⌝ ∗
          (ℓ ↦addr a_r) ∗ LLBC.Iris.HasShrHoleAddr a_r u_pl vh a ∗ (ℓ ↦shr[γt]{q} u_pl) ∗
          ((ℓ ↦shr[γt]{q} u_pl) -∗ OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
            fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ))) -∗
        Ψ (.val [.ptr a])) -∗
      LLBC.Iris.LTWP γt (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) s E Ψ := by
  cases hrd with | @mk h hr hl hsz =>
  obtain ⟨h', hin', hl'⟩ := ResolvePlaceIn.stripSharedLoans (.sub hr) hl
  obtain ⟨v_root, hid⟩ := ResolvePlace.rootVar_lookup_isSome hr
  iintro Hst HΨ
  icases OwnStateNested.focus_var_and_pool hid $$ Hst with ⟨⟨%hls, %hcov, %hres, %hval⟩, Hx, Hpool, Hclose_st⟩
  unfold OwnIdEntry OwnVarEntry LLBC.Iris.pointsToVar
  icases Hx with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
  icases ownValLoanFrac_valMatchesLLBC_peek_drv $$ Hv with ⟨Hv, %hm_root⟩
  have he_bi := henv.lookup hb
  have hrf : ReadRootFacts L S S_sym ρ.vars Ω p.rootVar := ⟨v_root, v_llbc.stripShrLoans, hv_root, hid, hρ_root, hm_root, hval⟩
  have hacc := hasShrLoanAccM_of_pool (γt := γt) (GF := GF) (S_sym := S_sym) (bi := bi) (v_root := v_root) (dq := Iris.DFrac.own 1)
    (v_loc := v_llbc) (hv_root := hv_root) (f_root := fracsEnv (.var p.rootVar))
    (fl_root := loanFracsEnv (.var p.rootVar)) (P_extra := iprop(True)) hall huniq hls hcov hres hval
  ihave Hfin : ((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{Iris.DFrac.own 1} v_llbc) -∗
      OwnValLoanFrac γt L S ρ.vars (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root S_sym -∗
      shrTokBag γt L S f_pool ls_pool -∗
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ $$ [Hclose_st]
  · iintro Hpt Hv Hpool; iapply Hclose_st $$ [Hpt Hv] Hpool
    iexists bi, v_llbc, hv_root; isplit; · ipureintro; exact ⟨hb, hρ_root⟩
    · iframe Hpt Hv
  iapply (ltwp_resolvePlaceInM_cps hin' hacc hid he_bi) $$ Hpt Hv [Hpool]; · iframe Hpool
  iintro %a Hfocus; dsimp only [PlaceFocusM]
  icases Hfocus with (⟨⟨%hr_root, %hns_vh⟩, #Hha, Hpt, Hv, Hpool, _⟩ |
    ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
      ⟨%hl_loan, %hS_s, %hmw, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose_foc⟩)
  · have hv_lk : v_root.lookup (holeToValHole h') = some v.stripLoans := by
      have hl'' := hl'; rw [State.lookup_eq_root_valLookup, hr_root] at hl''
      simpa [Hole.ofRoot, State.lookup, hid] using hl''
    icases (ownValLoanFrac_lookup_peek_drv hv_lk hns_vh) $$ Hv with
      ⟨%u_llbc, %hu, %fb_u, %fl_u, ⟨%hlu, _⟩, Hu, Hrestore_v⟩
    ihave %hex_u := ownValLoanFrac_ownExactMatchesLLBC $$ Hu
    ihave Hv := Hrestore_v $$ Hu
    iapply HΨ $$ %a %hrf; ileft
    iexists (LLBC.Iris.RtLoc.block bi), (Iris.DFrac.own 1), v_llbc, toLLBCValHole (holeToValHole h'), u_llbc, hu
    isplit; · ipureintro; exact ⟨hlu, by rw [toLLBCValHole_insideSharedValue]; exact hns_vh, hex_u⟩
    isplitl []; · iexact Hha
    isplitl [Hpt]; · iexact Hpt
    iintro Hpt; iapply Hfin $$ Hpt Hv Hpool
  · cases atLoan with
    | true =>
      obtain ⟨rfl, _⟩ := hh_eq; rw [hl_loan] at hl'
      exact absurd (Option.some.inj hl') (fun he => by
        have : ∀ (x : Val), x.stripLoans ≠ .loanShr ℓ_s w_s := fun x => by
          induction x with
          | loanShr _ u ih => exact ih
          | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
          | sym _ _ | symB _ _ | ignored _ | pair _ _ | left _ _ | right _ _ | borrowMut _ _ =>
            simp [Val.stripLoans]
        exact this v he.symm)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hh_eq
      have hl_w : w_s.lookup vh_sub = some v.stripLoans := by
        have hstep : Ω.lookup (h_loan.step .loanShr) = some w_s := by dsimp only [State.lookup]; rw [hl_loan]
        rw [← State.lookup_append hstep vh_sub, ← hh_eq]; exact hl'
      obtain ⟨u_llbc, hu, hlu, _, hm_u⟩ := ValMatchesLLBCShr.lookup hl_w hmw
      iapply HΨ $$ %a %hrf; iright
      iexists (L ℓ_s), q_s, a_r, u_pl, stripShrValHole vh_sub, u_llbc, hu
      isplit; · ipureintro; exact ⟨hlu, stripShrValHole_insideSharedValue_false vh_sub, hm_u⟩
      isplitl []; · iexact Haddr_s
      isplitl []; · iexact Hsha
      isplitl [Hshr_s]; · iexact Hshr_s
      iintro Hshr_s; icases Hclose_foc $$ Hshr_s with ⟨Hpt, Hv, Hpool, _⟩
      iapply Hfin $$ Hpt Hv Hpool

end NestedFocusAndRead

/-! ## Section 3: `ite` / `matchSum` Soundness & `OwnStateNested.substSym` Helpers -/

section NestedControlAndSubst

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem lwp_ite_true_drv {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {n : Int} (hn : n ≠ 0) {e₀ e₁ : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ▷ LLBC.Iris.LWP γt e₀ s E Φ ⊢ LLBC.Iris.LWP γt (.ite (.val (.val (.int n))) e₀ e₁) s E Φ := by
  unfold LLBC.Iris.LWP; iintro H Hth; iapply (PL.Iris.wp_ite_true hn); iintro !>; iapply H $$ Hth

private theorem lwp_ite_false_drv {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {e₀ e₁ : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ▷ LLBC.Iris.LWP γt e₁ s E Φ ⊢ LLBC.Iris.LWP γt (.ite (.val (.val (.int 0))) e₀ e₁) s E Φ := by
  unfold LLBC.Iris.LWP; iintro H Hth; iapply PL.Iris.wp_ite_false; iintro !>; iapply H $$ Hth

private theorem state_substSym_eq_self_of_freshSym_drv {Ω : State} {σ : SymId} {w : Val}
    (hfr : Ω.FreshSym σ) : Ω.substSym σ w = Ω := by
  cases Ω with | mk env abs =>
  simp only [State.substSym, State.mk.injEq]
  constructor
  · apply (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := StateF)).mp; intro id
    simp only [Iris.Std.LawfulPartialMap.get?_map]
    cases hget : Iris.Std.PartialMap.get? (M := StateF) env id with
    | none => rfl
    | some v =>
      have hnc : v.containsSym σ = Bool.false :=
        Bool.eq_false_iff.mpr fun h => hfr (.inl ⟨id, v, hget, h⟩)
      simp [Val.substSym_eq_self_of_containsSym_false hnc]
  · induction abs with
    | nil => rfl
    | cons A As ih =>
      have hncA : ∀ v ∈ A.vals, v.containsSym σ = Bool.false := fun v hv =>
        Bool.eq_false_iff.mpr fun h => hfr (.inr ⟨A, .head _, by
          simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inl ⟨v, hv, h⟩⟩)
      have hA_eq : A.substSym σ w = A := by
        cases A with | mk absId regions vals projs waitsOn =>
        dsimp [RegionAbs.substSym]; congr 1
        have hnc_list : ∀ v ∈ vals, v.containsSym σ = Bool.false := hncA
        clear hfr hncA ih
        induction vals with
        | nil => rfl
        | cons v vs ihv =>
          simp only [List.map_cons, Val.substSym_eq_self_of_containsSym_false (hnc_list v (.head _)),
            ihv (fun u hu => hnc_list u (.tail _ hu))]
      simp only [List.map_cons, hA_eq]
      congr 1; exact ih (fun h => hfr (by
        rcases h with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
        · exact .inl ⟨id, v, hg, hc⟩
        · exact .inr ⟨B, .tail _ hB, hc⟩))

private theorem copyVal_ite_stripLoans_drv {m : SymMode} {Ω : State} {u v : Val}
    (hc : CopyVal m Ω u v) :
    (∀ b : Bool, v.stripLoans = .lit (.bool b) → u.stripLoans = .lit (.bool b)) ∧
    (∀ σ, v.stripLoans = .sym σ .bool → ∃ σ₀, u.stripLoans = .sym σ₀ .bool ∧ Ω.FreshSym σ) := by
  induction hc with
  | scalar _ => exact ⟨fun _ h => h, fun _ h => by simp [Val.stripLoans] at h⟩
  | @sym σ σ' _ _ hfr _ =>
    exact ⟨fun _ h => by simp [Val.stripLoans] at h, fun _ h => by
      simp only [Val.stripLoans, Val.sym.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨σ, rfl, hfr⟩⟩
  | sharedLoan _ ih => exact ⟨fun b h => ih.1 b h, fun σ h => ih.2 σ h⟩
  | rawPtr _ _ _ | sharedBorrow _ _ | sumLeft _ | sumRight _ | pair _ _ _ =>
    exact ⟨fun _ h => by simp [Val.stripLoans] at h, fun _ h => by simp [Val.stripLoans] at h⟩

private theorem valMatchesLLBCShr_stripLoans_sym_drv {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {u : Val} {u_pl : LLBC.Val} {hu : DataVal} {σ : SymId} {τ : Ty}
    (hm : ValMatchesLLBCShr L S ρ u u_pl hu S_sym) (hs : u.stripLoans = .sym σ τ) :
    ρ.lookup? (.sym σ) = some hu := by
  induction u generalizing u_pl with
  | sym σ' τ' => simp only [Val.stripLoans, Val.sym.injEq] at hs; rcases hs with ⟨rfl, rfl⟩; exact hm.1
  | loanShr _ _ ih => exact ih hm.2 hs
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _
  | ignored _ | pair _ _ | left _ _ | right _ _ | borrowMut _ _ => simp [Val.stripLoans] at hs

private theorem valMatchesLLBCOwn_stripLoans_sym_drv {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {u : Val} {u_pl : LLBC.Val} {hu : DataVal} {σ : SymId} {τ : Ty}
    (hm : ValMatchesLLBCOwn L S ρ u u_pl hu S_sym) (hs : u.stripLoans = .sym σ τ) :
    ρ.lookup? (.sym σ) = some hu := by
  induction u generalizing u_pl with
  | sym σ' τ' => simp only [Val.stripLoans, Val.sym.injEq] at hs; rcases hs with ⟨rfl, rfl⟩; exact hm.1
  | loanShr _ _ => exact valMatchesLLBCShr_stripLoans_sym_drv hm.2 hs
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _
  | ignored _ | pair _ _ | left _ _ | right _ _ | borrowMut _ _ => simp [Val.stripLoans] at hs

private theorem ltwp_owned_load_bool_drv {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {loc : LLBC.Iris.RtLoc} {dq : Iris.DFrac} {v_loc : LLBC.Val} {vh : LLBC.ValHole}
    {a : PL.Addr} {b : Bool} {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_loc.lookup vh = some (.lit (.bool b))) (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} LLBC.Iris.HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt]{dq} v_loc) -∗
      (∀ vs, ⌜vs = PL.PLVal.int (if b then 1 else 0)⌝ -∗ (loc ↦llbc[γt]{dq} v_loc) -∗ Φ (.val vs)) -∗
      LLBC.Iris.LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) Ty.bool.sizeof) s E Φ := by
  unfold LLBC.Iris.LTWP LLBC.Iris.LLBCThread LLBC.Iris.pointsToLoc
  iintro #Hha Hloc_pt HΦ ⟨%Ω_rt, %hwf, Hloc, Hcells, Hna⟩
  icases Iris.ghost_map_lookup $$ Hloc Hloc_pt with %hget
  icases LLBC.Iris.ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  icases LLBC.Iris.ownValCellsOpt_lookup_self_acc vh hlook hnotShr $$ Hha Hv with ⟨Hu, Hclose_v⟩
  icases LLBC.Iris.ownValCells_copy_acc (.scalar (.bool b)) rfl $$ Hu with ⟨⟨%vs, %hlen, #Hvc, Hsl, Hclose_u⟩, _⟩
  have hlen_sz : vs.length = Ty.bool.sizeof := hlen
  have hne : vs ≠ [] := fun hn => by rw [hn, List.length_nil] at hlen_sz; cases hlen_sz
  iapply (PL.Iris.twp_load hlen_sz hne) $$ Hsl
  iintro Hsl
  isplitr [Hloc_pt HΦ]
  · iexists Ω_rt; iframe Hloc Hna; isplit; · ipureintro; exact hwf
    · iapply Hclose_s $$ Hsz; iapply Hclose_v $$ (Hclose_u $$ Hsl)
  · ihave %hvs := hasValConcretizes_lit_bool_inv $$ Hvc
    iapply HΦ $$ %vs %hvs Hloc_pt

private theorem twp_shr_load_bool_drv {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {q_s : Qp} {ℓ_s : LLBC.Loan} {a_root a : PL.Addr} {u_pl : LLBC.Val} {vh : LLBC.ValHole} {b : Bool}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : u_pl.lookup vh = some (.lit (.bool b))) (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} (ℓ_s ↦addr a_root) -∗ LLBC.Iris.HasShrHoleAddr a_root u_pl vh a -∗ (ℓ_s ↦shr[γt]{q_s} u_pl) -∗
      (∀ vs, ⌜vs = PL.PLVal.int (if b then 1 else 0)⌝ -∗ (ℓ_s ↦shr[γt]{q_s} u_pl) -∗ Φ (.val vs)) -∗
      WP (PL.Iris.Expr.load (.val (.val [.ptr a])) Ty.bool.sizeof) @ s; E [{ Φ }] := by
  iintro #Htok #Hha Hshr HΦ
  icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩; · iframe Htok Hshr
  icases LLBC.Iris.shrValCells_lookup_self_acc_at vh hlook hnotShr $$ Hha Hcells with ⟨Hu, Hclose_v⟩
  icases LLBC.Iris.shrValCells_copy_acc (.scalar (.bool b)) rfl $$ Hu with ⟨%vs, %hlen, #Hvc, Hsl, Hclose_u⟩
  have hlen_sz : vs.length = Ty.bool.sizeof := hlen
  have hne : vs ≠ [] := fun hn => by rw [hn, List.length_nil] at hlen_sz; cases hlen_sz
  iapply (PL.Iris.twp_load hlen_sz hne) $$ Hsl
  iintro Hsl
  ihave Hcells' := Hclose_v $$ (Hclose_u $$ Hsl)
  icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a_root)).mpr $$ [Hcells'] with ⟨_, Hshr⟩; · iframe Htok Hcells'
  ihave %hvs := hasValConcretizes_lit_bool_inv $$ Hvc
  iapply HΦ $$ %vs %hvs Hshr

private theorem stateHasSymTy_of_evalOp_sym_drv {m : SymMode} {Ω Ω' : State} {op : Operand}
    {v : Val} {σ : SymId} {τ : Ty}
    (hpwf : PartialStateWF Ω) (hop : EvalOp m Ω op v Ω') (hsym : v.stripLoans = .sym σ τ) :
    StateHasSymTy Ω' σ τ := by
  induction hop with
  | const _ => simp [Val.stripLoans] at hsym
  | @copy Ω_c _ v_in _ hrd hc =>
    have hfr : Ω_c.FreshSym σ := by
      clear hpwf hrd
      induction hc with
      | scalar _ | rawPtr _ _ _ | sharedBorrow _ _ | sumLeft _ | sumRight _ | pair _ _ _ => simp [Val.stripLoans] at hsym
      | sharedLoan _ ih => exact ih hsym
      | @sym _ σ' _ _ hfr _ =>
        simp only [Val.stripLoans, Val.sym.injEq] at hsym; rcases hsym with ⟨rfl, rfl⟩; exact hfr
    refine ⟨fun id u hg τ' hm => False.elim (hfr (.inl ⟨id, u, hg,
      val_containsSym_of_valContainsSymWithTy_drv (pw_mem_valAllSymTys_iff_valContainsSymWithTy.mp hm)⟩)),
      fun A hA u hu τ' hm => False.elim (hfr (.inr ⟨A, hA, by
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨u, hu, val_containsSym_of_valContainsSymWithTy_drv (pw_mem_valAllSymTys_iff_valContainsSymWithTy.mp hm)⟩⟩))⟩
  | @move _ _ _ h u hr hl hm hu _ =>
    have hmem_v : (σ, τ) ∈ valAllSymTys u := pw_mem_valAllSymTys_of_stripLoans hsym
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    obtain ⟨id_v, vh, v_r, v_r', _, hid, _, hv_upd, rfl⟩ := stateUpdate_hole_env hnotAbs hl hu
    have hbase := stateHasSymTy_of_lookup_mem hpwf hl hmem_v
    refine ⟨fun id' w' hg τ' hm' => ?_, fun A hA w' hw' τ' hm' => hbase.2 A (by simpa [State.set] using hA) w' hw' τ' hm'⟩
    rw [State.set_apply] at hg; split at hg
    · rename_i heq; rw [beq_iff_eq] at heq; subst id'; cases hg
      exact hbase.1 id_v v_r hid τ' (by
        have hsub := valContainsSymWithTy_of_update hv_upd (pw_mem_valAllSymTys_iff_valContainsSymWithTy.mp hm')
        rcases hsub with h0 | hbot
        · exact pw_mem_valAllSymTys_iff_valContainsSymWithTy.mpr h0
        · simp [valContainsSymWithTy] at hbot)
    · exact hbase.1 id' w' hg τ' hm'
  | sumLeft _ _ | sumRight _ _ | pair _ _ _ => simp [Val.stripLoans] at hsym

private theorem valMatchesLLBCShr_stripLoans_lit_drv {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {u : Val} {u_pl : LLBC.Val} {hu : DataVal} {l : Lit}
    (hm : ValMatchesLLBCShr L S ρ u u_pl hu S_sym) (hs : u.stripLoans = .lit l) :
    u_pl = .lit (toLLBCLit l) ∧ hu = .lit (toLLBCLit l) := by
  induction u generalizing u_pl with
  | lit l' => simp only [Val.stripLoans, Val.lit.injEq] at hs; subst hs; exact hm
  | loanShr _ _ ih => exact ih hm.2 hs
  | sym _ _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _
  | ignored _ | pair _ _ | left _ _ | right _ _ | borrowMut _ _ => simp [Val.stripLoans] at hs

private theorem valMatchesLLBCOwn_stripLoans_lit_drv {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {u : Val} {u_pl : LLBC.Val} {hu : DataVal} {l : Lit}
    (hm : ValMatchesLLBCOwn L S ρ u u_pl hu S_sym) (hs : u.stripLoans = .lit l) :
    u_pl = .lit (toLLBCLit l) ∧ hu = .lit (toLLBCLit l) := by
  induction u generalizing u_pl with
  | lit l' => simp only [Val.stripLoans, Val.lit.injEq] at hs; subst hs; exact hm
  | loanShr _ _ => exact valMatchesLLBCShr_stripLoans_lit_drv hm.2 hs
  | sym _ _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _
  | ignored _ | pair _ _ | left _ _ | right _ _ | borrowMut _ _ => simp [Val.stripLoans] at hs

private theorem OwnStateNestedBaseFrameAt.elim_drv {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId}
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {ctx : NestedResCtx GF} {Ω : State} {ρ : SemEnv Eff} {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      ∃ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (uMap : Unnamed → Option LLBC.Unnamed)
        (fracsEnv loanFracsEnv : Ident → FracMap) (fracsAbsReq fracsAbsOut : AbsId → FracMap)
        (f_pool : FracMap) (ls_pool : List Loan),
        ⌜ExtSymCtxPin S_sym_ext S_sym Ω⌝ ∗
        OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ := .rfl

private theorem OwnStateNestedBaseFrameAt.mk_drv {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId}
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {ctx : NestedResCtx GF} {Ω : State} {ρ : SemEnv Eff} {S_sym_ext : SymCtx}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool : FracMap} {ls_pool : List Loan}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext := by
  unfold OwnStateNestedBaseFrameAt
  iintro Hown
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact hpin
  · iexact Hown

private theorem findSharedLoanVal?_set_var_eq_drv {Ω : State} {x : Var} {v_r v_r' : Val}
    (huniq : State.UniqueLoanShr Ω) (hid : Ω.get? (.var x) = some v_r)
    (hfsh : ∀ ℓ, v_r'.findSharedLoan? ℓ = v_r.findSharedLoan? ℓ) (ℓ : Loan) :
    (Ω.set (.var x) v_r').findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  simp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, State.set_abs]
  congr 1
  have h1_iff : ∀ w,
      (Iris.Std.FiniteMap.toList (M := StateF) (Ω.set (.var x) v_r').env).findSome? (fun (_, z) => z.findSharedLoan? ℓ) = some w →
      ∃ id' z', Ω.get? id' = some z' ∧ z'.findSharedLoan? ℓ = some w := by
    intro w h1
    obtain ⟨⟨id', z'⟩, hmem, hfz⟩ := List.exists_of_findSome?_eq_some h1
    have hget' : (Ω.set (.var x) v_r').get? id' = some z' := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hmem
    by_cases heq : id' = .var x
    · subst heq; rw [State.set_self] at hget'; cases hget'
      exact ⟨.var x, v_r, hid, (hfsh ℓ).symm.trans hfz⟩
    · rw [State.set_ne _ _ heq] at hget'; exact ⟨id', z', hget', hfz⟩
  have h2_iff : ∀ w,
      (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, z) => z.findSharedLoan? ℓ) = some w →
      ∃ id' z', (Ω.set (.var x) v_r').get? id' = some z' ∧ z'.findSharedLoan? ℓ = some w := by
    intro w h2
    obtain ⟨⟨id', z'⟩, hmem, hfz⟩ := List.exists_of_findSome?_eq_some h2
    have hget : Ω.get? id' = some z' := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hmem
    by_cases heq : id' = .var x
    · subst heq; rw [hid] at hget; cases hget
      exact ⟨.var x, v_r', State.set_self .., (hfsh ℓ).trans hfz⟩
    · exact ⟨id', z', by rw [State.set_ne _ _ heq]; exact hget, hfz⟩
  cases h1 : (Iris.Std.FiniteMap.toList (M := StateF) (Ω.set (.var x) v_r').env).findSome? (fun (_, z) => z.findSharedLoan? ℓ) with
  | some w1 =>
    obtain ⟨id1, z1, hg1, hfz1⟩ := h1_iff w1 h1
    cases h2 : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, z) => z.findSharedLoan? ℓ) with
    | some w2 =>
      obtain ⟨⟨id2, z2⟩, hmem2, hfz2⟩ := List.exists_of_findSome?_eq_some h2
      have hg2 : Ω.get? id2 = some z2 := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hmem2
      rcases huniq ℓ with ⟨_, hc2, _⟩
      by_cases heq : id2 = id1
      · subst heq; rw [hg1] at hg2; cases hg2; exact hfz1.symm.trans hfz2 ▸ rfl
      · exfalso
        have hpos1 := Val.countLoanShr_pos_of_findSharedLoan? hfz1
        have hpos2 := Val.countLoanShr_pos_of_findSharedLoan? hfz2
        have := hc2 id1 id2 z1 z2 (Ne.symm heq) hg1 hg2 hpos1
        omega
    | none =>
      exfalso
      have := List.findSome?_eq_none_iff.mp h2 (id1, z1) ((Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mpr hg1)
      dsimp only at this; rw [hfz1] at this; cases this
  | none =>
    cases h2 : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, z) => z.findSharedLoan? ℓ) with
    | none => rfl
    | some w2 =>
      obtain ⟨id2, z2, hg2, hfz2⟩ := h2_iff w2 h2
      exfalso
      have := List.findSome?_eq_none_iff.mp h1 (id2, z2) ((Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mpr hg2)
      dsimp only at this; rw [hfz2] at this; cases this

private theorem evalOp_ite_nested_sound {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId}
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} {Ω Ω' : State} {ρ : SemEnv Eff} {op : Operand} {v : Val}
    {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → IProp GF}
    (hop : EvalOp .llbcSharp Ω op v Ω')
    (hbool : (∃ b : Bool, v.stripLoans = .lit (.bool b)) ∨ (∃ σ, v.stripLoans = .sym σ .bool))
    (hwf : NestedReorgBaseWF Ω ρ) (henv : EnvMatchesBMap bMap env) :
    OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      (∀ b : Bool,
        ⌜translateOperandITree Ω op ρ = .ret (.lit (.bool b)) ∧
          (∀ b₀, v.stripLoans = .lit (.bool b₀) → b = b₀) ∧
          (∀ σ, v.stripLoans = .sym σ .bool →
            Ω'.substSym σ (.lit (.bool b)) = Ω' ∨ ρ.getVar (.sym σ) = some (.lit (.bool b)))⌝ -∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext -∗
        LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (if b then s₀ else s₁)) st E Φ) -∗
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (.ite (ofSymbolicOperand op) s₀ s₁)) st E Φ := by
  have hfin : ∀ (b : Bool) (s_br : LLBC.Stmt), (if b then s₀ else s₁) = s_br →
      translateOperandITree Ω op ρ = .ret (.lit (.bool b)) →
      (∀ b₀, v.stripLoans = .lit (.bool b₀) → b = b₀) →
      (∀ σ, v.stripLoans = .sym σ .bool →
        Ω'.substSym σ (.lit (.bool b)) = Ω' ∨ ρ.getVar (.sym σ) = some (.lit (.bool b))) →
      OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext -∗
      (∀ b : Bool,
        ⌜translateOperandITree Ω op ρ = .ret (.lit (.bool b)) ∧
          (∀ b₀, v.stripLoans = .lit (.bool b₀) → b = b₀) ∧
          (∀ σ, v.stripLoans = .sym σ .bool →
            Ω'.substSym σ (.lit (.bool b)) = Ω' ∨ ρ.getVar (.sym σ) = some (.lit (.bool b)))⌝ -∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext -∗
        LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (if b then s₀ else s₁)) st E Φ) -∗
      ▷ LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env s_br) st E Φ := by
    intro b s_br hs_br hwp hlit hsym; subst hs_br; iintro Hfr' Hcont; imodintro
    iapply Hcont $$ %b [] Hfr'; ipureintro; exact ⟨hwp, hlit, hsym⟩
  iintro Hfr Hcont
  cases hop with
  | const l =>
    rcases hbool with ⟨b, h⟩ | ⟨_, h⟩
    · simp only [Val.stripLoans, Val.lit.injEq] at h; subst h
      iapply LLBC.Iris.lwp_ite; iapply LLBC.Iris.ltwp_to_lwp
      rw [show ofSymbolicOperand (.lit (.bool b)) = LLBC.Operand.lit (.bool b) from rfl]
      iapply LLBC.Iris.ltwp_operand_lit; iintro Hconc
      ihave %hvs := hasValConcretizes_lit_bool_inv $$ Hconc
      iexists (if b then 1 else 0); isplitl []; · ipureintro; exact congrArg PL.Iris.RtVal.val hvs
      cases b with
      | false =>
        rw [ite_eq_right (by decide)]
        iapply (hfin false s₁ rfl rfl (fun _ he => by cases he; rfl) (fun _ h => by cases h)) $$ Hfr Hcont
      | true =>
        rw [ite_eq_left (by decide)]
        iapply (hfin true s₀ rfl rfl (fun _ he => by cases he; rfl) (fun _ h => by cases h)) $$ Hfr Hcont
    · cases h
  | @copy _ p u _ hrd hcopy =>
    cases hrd with | @mk h hr hl hsz =>
    have hcopy_st := copyVal_ite_stripLoans_drv hcopy
    have hu_bool : (∃ b : Bool, u.stripLoans = .lit (.bool b)) ∨ (∃ σ₀, u.stripLoans = .sym σ₀ .bool) := by
      rcases hbool with ⟨b, hb⟩ | ⟨σ, hs⟩
      · exact .inl ⟨b, hcopy_st.1 b hb⟩
      · obtain ⟨σ₀, hu₀, _⟩ := hcopy_st.2 σ hs; exact .inr ⟨σ₀, hu₀⟩
    have hnb : u.stripLoans.isBot = Bool.false := by
      rcases hu_bool with ⟨b, hb⟩ | ⟨σ₀, hs⟩ <;> (try rw [hb]) <;> (try rw [hs]) <;> rfl
    have hnm : ∀ ℓ τ', u.stripLoans ≠ .loanMut ℓ τ' := by
      rcases hu_bool with ⟨b, hb⟩ | ⟨σ₀, hs⟩ <;> (try rw [hb]) <;> (try rw [hs]) <;> intro _ _ hx <;> cases hx
    have hrd' : ReadPlace Ω .imm p u := ⟨hr, hl, hsz⟩
    have hp_ty : (ofSymbolicPlace p).ty.sizeof = Ty.bool.sizeof := by
      rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy, ← hsz]
      have hs : ∀ x : Val, x.sizeof = x.stripLoans.sizeof := fun x => by
        induction x with | loanShr _ _ ih => exact ih | _ => rfl
      rw [hs u]; rcases hu_bool with ⟨b, hb⟩ | ⟨σ₀, hs0⟩ <;> (try rw [hb]) <;> (try rw [hs0]) <;> rfl
    iapply LLBC.Iris.lwp_ite; iapply LLBC.Iris.ltwp_to_lwp
    rw [show ofSymbolicOperand (.copy p) = LLBC.Operand.copy (ofSymbolicPlace p) from rfl,
      LLBC.Iris.toRuntimeOperand_copy, hp_ty,
      ← show (PL.Iris.EctxItem.load Ty.bool.sizeof).fillItem
          (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) =
        (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load Ty.bool.sizeof from rfl]
    iapply (LLBC.Iris.ltwp_bind_fillItem (.load Ty.bool.sizeof))
    icases OwnStateNestedBaseFrameAt.elim_drv $$ Hfr with
      ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
    iapply (ltwp_readPlace_focus_nested_cps hrd' hwf.wf.allUniqueAbs hwf.uniqueLoanShr henv) $$ Hown
    iintro %a %hrf Hfoc; dsimp only [PL.Iris.EctxItem.fillItem]
    obtain ⟨v_root, u_root, hv_root, hroot, hρ_root, hm_root, hval⟩ := hrf
    obtain ⟨u_tr, hu_tr, hm_tr, hwp_pl⟩ := translatePlace_of_valMatches
      (EnvStepRel.refl Ω) (fun _ => rfl) hwf.wf.allUniqueAbs hwf.uniqueLoanShr
      hwf.wf.allUniqueAbs hwf.uniqueLoanShr (fun _ _ => rfl) hval hr hl hnb hnm
      hroot (hρ_root (ResolvePlace.root_isBot_false hr hl hnb hroot)) hm_root
    have hwp_op : translateOperandITree Ω (.copy p) ρ = .ret hu_tr := (translateOperandITree_copy Ω p ρ).trans hwp_pl
    have hrun : ∀ {u_llbc : LLBC.Val} {hu : DataVal},
        (OwnExactMatchesLLBCDrv L S_ctx ρ.vars u.stripLoans u_llbc hu S_sym ∨
          ValMatchesLLBCShr L S_ctx ρ.vars u.stripLoans u_llbc hu S_sym) →
        ∃ b : Bool, u_llbc = .lit (.bool b) ∧
          translateOperandITree Ω (.copy p) ρ = .ret (.lit (.bool b)) ∧
          (∀ b₀, v.stripLoans = .lit (.bool b₀) → b = b₀) ∧
          (∀ σ, v.stripLoans = .sym σ .bool →
            Ω.substSym σ (.lit (.bool b)) = Ω ∨ ρ.getVar (.sym σ) = some (.lit (.bool b))) := by
      intro u_llbc hu hor
      have hagree : hu = hu_tr := by
        by_cases hsh : (holeToValHole h).insideSharedValue = Bool.true
        · simp only [hsh, ↓reduceIte] at hm_tr
          rcases hu_bool with ⟨b, hb⟩ | ⟨σ₀, hs⟩
          · have h2 := (valMatchesLLBCShr_stripLoans_lit_drv hm_tr hb).2
            rcases hor with h0 | h0 <;> rw [hb] at h0 <;> exact h0.2.trans h2.symm
          · have h2 := valMatchesLLBCShr_stripLoans_sym_drv hm_tr hs
            rcases hor with h0 | h0 <;> rw [hs] at h0 <;> exact Option.some.inj (h0.1.symm.trans h2)
        · simp only [hsh] at hm_tr
          rcases hu_bool with ⟨b, hb⟩ | ⟨σ₀, hs⟩
          · have h2 := (valMatchesLLBCOwn_stripLoans_lit_drv hm_tr hb).2
            rcases hor with h0 | h0 <;> rw [hb] at h0 <;> exact h0.2.trans h2.symm
          · have h2 := valMatchesLLBCOwn_stripLoans_sym_drv hm_tr hs
            rcases hor with h0 | h0 <;> rw [hs] at h0 <;> exact Option.some.inj (h0.1.symm.trans h2)
      have hsym_sub : ∀ b σ, v.stripLoans = .sym σ .bool →
          Ω.substSym σ (.lit (.bool b)) = Ω ∨ ρ.getVar (.sym σ) = some (.lit (.bool b)) := fun _ σ hs =>
        let ⟨_, _, hfrσ⟩ := hcopy_st.2 σ hs; .inl (state_substSym_eq_self_of_freshSym_drv hfrσ)
      rcases hu_bool with ⟨b, hb⟩ | ⟨σ₀, hs⟩
      · have hlit_b : ∀ b₀, v.stripLoans = .lit (.bool b₀) → b = b₀ := fun b₀ hb₀ => by
          have he := (hcopy_st.1 b₀ hb₀).symm.trans hb; cases he; rfl
        rcases hor with hown | hshr
        · rw [hb] at hown; rcases hown with ⟨rfl, rfl⟩
          exact ⟨b, rfl, (by rw [← hagree] at hwp_op; exact hwp_op), hlit_b, hsym_sub b⟩
        · rw [hb] at hshr; rcases hshr with ⟨rfl, rfl⟩
          exact ⟨b, rfl, (by rw [← hagree] at hwp_op; exact hwp_op), hlit_b, hsym_sub b⟩
      · have hlit_b : ∀ b₀, v.stripLoans = .lit (.bool b₀) → ∀ b : Bool, b = b₀ := fun b₀ hb₀ _ => by
          have he := (hcopy_st.1 b₀ hb₀).symm.trans hs; cases he
        rcases hor with hown | hshr
        · rw [hs] at hown; rcases hown with ⟨_, hpt, _⟩
          rcases OwnPlainValTy.inv_bool hpt with ⟨b, rfl, rfl⟩
          exact ⟨b, rfl, (by rw [← hagree] at hwp_op; exact hwp_op), fun b₀ hb₀ => hlit_b b₀ hb₀ b, hsym_sub b⟩
        · rw [hs] at hshr; rcases hshr with ⟨_, hpt, _⟩
          rcases ShrPlainValTy.inv_bool hpt with ⟨b, rfl, rfl⟩
          exact ⟨b, rfl, (by rw [← hagree] at hwp_op; exact hwp_op), fun b₀ hb₀ => hlit_b b₀ hb₀ b, hsym_sub b⟩
    icases Hfoc with (⟨%loc, %dq, %v_loc, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Hha, Hpt, Hclose⟩ |
      ⟨%ℓ_s, %q_s, %a_r, %u_pl, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Haddr_s, #Hsha, Hshr_s, Hclose⟩)
    · obtain ⟨b, rfl, hwp_f, hlit_f, hsym_f⟩ := hrun (.inl hm)
      iapply (ltwp_owned_load_bool_drv hlu hns) $$ Hha Hpt
      iintro %vs %hvs Hpt
      ihave Hfr' := (OwnStateNestedBaseFrameAt.mk_drv hpin) $$ (Hclose $$ Hpt)
      iexists (if b then 1 else 0); isplitl []; · ipureintro; rw [hvs]
      cases b with
      | false =>
        rw [ite_eq_right (by decide)]
        iapply (hfin false s₁ rfl hwp_f hlit_f hsym_f) $$ Hfr' Hcont
      | true =>
        rw [ite_eq_left (by decide)]
        iapply (hfin true s₀ rfl hwp_f hlit_f hsym_f) $$ Hfr' Hcont
    · obtain ⟨b, rfl, hwp_f, hlit_f, hsym_f⟩ := hrun (.inr hm)
      iapply LLBC.Iris.ltwp_of_twp
      iapply (twp_shr_load_bool_drv hlu hns) $$ Haddr_s Hsha Hshr_s
      iintro %vs %hvs Hshr_s
      ihave Hfr' := (OwnStateNestedBaseFrameAt.mk_drv hpin) $$ (Hclose $$ Hshr_s)
      iexists (if b then 1 else 0); isplitl []; · ipureintro; rw [hvs]
      cases b with
      | false =>
        rw [ite_eq_right (by decide)]
        iapply (hfin false s₁ rfl hwp_f hlit_f hsym_f) $$ Hfr' Hcont
      | true =>
        rw [ite_eq_left (by decide)]
        iapply (hfin true s₀ rfl hwp_f hlit_f hsym_f) $$ Hfr' Hcont
  | @move _ _ p h u hr hl hm hu hsz =>
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    have hnotShr_h := ResolvePlace.insideSharedValue_false_of_ne_imm hr (by decide)
    have hnotShr_vh : (holeToValHole h).insideSharedValue = Bool.false := by
      rw [holeToValHole_insideSharedValue]; exact hnotShr_h
    have hnotShr_llbc : (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
      rw [toLLBCValHole_insideSharedValue]; exact hnotShr_vh
    have hm_props := canTakeMutBor_props hm
    have hu_strip : v = v.stripLoans := by
      cases v with | loanShr _ _ => simp [valHasNoLoanShr] at hm_props | _ => rfl
    obtain ⟨id, vh, v_root, v_root', h_eq, hid, hv_lk, hv_upd, hΩ'⟩ := stateUpdate_hole_env hnotAbs hl hu
    have hr_root : h.root = .id (.var p.rootVar) := ResolvePlace.root_of_ne_imm hr (by decide)
    have hid_eq : id = .var p.rootVar := by
      have h1 := congrArg Hole.root h_eq
      rw [Hole.root_append, hr_root] at h1
      cases h1; rfl
    subst hid_eq
    have hvh_eq : vh = holeToValHole h := by subst h_eq; exact (holeToValHole_append_id _ _).symm
    subst hvh_eq
    have ⟨hns_u, hnb_u, hnm_u, hnl_u, hv_nb, hz_bor, hsb_u⟩ :
        (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧ (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧
        (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧ (∀ ℓ, v.containsLoan ℓ = Bool.false) ∧
        v.isBot = Bool.false ∧ (∀ ℓ, v.treeSum (fBorShrRes ℓ) = 0) ∧ valAllSymBs v = [] := by
      rcases hbool with ⟨b, hb⟩ | ⟨σ, hs⟩
      · rw [hu_strip, hb]; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, rfl⟩
      · rw [hu_strip, hs]; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, rfl⟩
    have hv_root_nb := val_isBot_false_of_lookup hv_lk hv_nb
    have hcb_eq : ∀ (v_r v_r' : Val) (vh' : ValHole),
        v_r.lookup vh' = some v → v_r.update vh' (.bot p.ty) = some v_r' →
        ∀ ℓ, v_r'.containsBorrowShrRes ℓ = v_r.containsBorrowShrRes ℓ := by
      intro v_r v_r' vh' hlk hup ℓ
      have hts := Val.treeSum_update_add (fBorShrRes ℓ) hlk hup
      have hz1 := hz_bor ℓ; have hz2 : (Val.bot p.ty).treeSum (fBorShrRes ℓ) = 0 := rfl
      have heq_ts : v_r'.treeSum (fBorShrRes ℓ) = v_r.treeSum (fBorShrRes ℓ) := by omega
      have hiff : ∀ w : Val, w.containsBorrowShrRes ℓ = Bool.true ↔ 0 < w.treeSum (fBorShrRes ℓ) := fun w => by
        induction w with
        | pair a b iha ihb => simp only [Val.containsBorrowShrRes, Val.treeSum, Bool.or_eq_true, iha, ihb]; omega
        | borrowMut _ a ih | loanShr _ a ih =>
          simp only [Val.containsBorrowShrRes, Val.treeSum, fBorShrRes, ih]; omega
        | left a _ ih | right a _ ih => simp only [Val.containsBorrowShrRes, Val.treeSum, ih]
        | borrowShr ℓ' _ | borrowRes ℓ' _ =>
          simp only [Val.containsBorrowShrRes, Val.treeSum, fBorShrRes]; by_cases h : ℓ == ℓ' <;> simp [h]
        | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ =>
          simp [Val.containsBorrowShrRes, Val.treeSum, fBorShrRes]
      exact Bool.eq_iff_iff.mpr (by rw [hiff, hiff, heq_ts])
    iapply LLBC.Iris.lwp_ite; iapply LLBC.Iris.ltwp_to_lwp
    icases OwnStateNestedBaseFrameAt.elim_drv $$ Hfr with
      ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
    have hkeep : OwnStateNested (GF := GF) γt E L S_ctx S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested (GF := GF) γt E L S_ctx S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ∗
      ⌜ls_pool.Nodup ∧ (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
        (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
        (∀ ℓ, (∃ id' v', Ω id' = some v' ∧ v'.containsLoanShr ℓ = Bool.true) →
          FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
        (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
          optQpLe (fracsAbsReq A.absId ℓ) (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ)) ∧
        (∀ ℓ q, qTargets ℓ = some q → Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧
          FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q) ∧
        (∀ ℓ, (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true → (S_ctx ℓ).isSome = Bool.true) ∧
        (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
          ∃ u_pl hv_s, S_ctx ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧ ValMatchesLLBCShr L S_ctx ρ.vars v_shr u_pl hv_s S_sym) ∧
        ShrCtxLocalEvalAgree qTargets Ω ρ.vars S_ctx ∧
        (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl)⌝ := by
      refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
      dsimp only [OwnStateNested]
      iintro ⟨%edges, ⟨%hp, _⟩, _⟩; ipureintro
      rcases hp with ⟨_, _, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _⟩
      exact ⟨h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    icases hkeep $$ Hown with ⟨Hown, ⟨%hls, %hcov, %hres, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext⟩⟩
    icases OwnStateNested.focus_id_update_acc hid $$ Hown with ⟨Hx, Hclose_upd⟩
    unfold OwnIdEntry OwnVarEntry LLBC.Iris.pointsToVar
    icases Hx with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
    have he_bi := henv.lookup hb
    have hρ_r := hρ_root hv_root_nb
    ihave %hm_root := OwnValLoanFrac.valMatchesLLBC $$ Hv
    obtain ⟨hu_val, hlu_hv, hev_place⟩ := ValMatchesLLBC.translatePlace_of_envStepRel hm_root
      (EnvStepRel.refl Ω) hr (by decide) hid hl hm_props.2.2.2.1 hm_props.2.2.2.2 hρ_r hρ_r (fun _ _ => rfl)
    rw [show ofSymbolicOperand (.move p) = LLBC.Operand.move (ofSymbolicPlace p) from rfl,
      LLBC.Iris.toRuntimeOperand_move,
      ← show (PL.Iris.EctxItem.load (ofSymbolicPlace p).ty.sizeof).fillItem
          (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) =
        (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load (ofSymbolicPlace p).ty.sizeof from rfl]
    iapply (LLBC.Iris.ltwp_bind_fillItem (.load (ofSymbolicPlace p).ty.sizeof))
    iapply (ltwp_resolvePlace_owned_loanFrac hr (by decide) hid he_bi) $$ Hpt Hv
    iintro %a #Hha Hpt Hv; dsimp only [PL.Iris.EctxItem.fillItem]
    icases OwnValLoanFrac.lookup_update_acc hv_lk hnotShr_vh $$ Hv with
      ⟨%u_llbc, %hu', %f_u, %f_ctx, %fl_u, %fl_ctx, ⟨%hlu_llbc, %hlu_hv', %hfrac, %hlfrac, _⟩, Hu, Hrestore⟩
    rw [hlu_hv] at hlu_hv'; cases hlu_hv'
    ihave %hu_out := OwnValLoanFrac.hasOuterLoan_false hm_props.1 $$ Hu
    ihave %hu_sz := OwnValLoanFrac.sizeof_eq $$ Hu
    ihave %hlit_or_sym : ⌜∃ b : Bool, u_llbc = .lit (.bool b) ∧ hu_val = .lit (.bool b) ∧
        f_u = FracMap.empty ∧ fl_u = FracMap.empty ∧
        (∀ b₀, v.stripLoans = .lit (.bool b₀) → b = b₀) ∧
        (∀ σ, v.stripLoans = .sym σ .bool →
          Ω'.substSym σ (.lit (.bool b)) = Ω' ∨ ρ.getVar (.sym σ) = some (.lit (.bool b)))⌝ $$ [Hu]
    · rcases hbool with ⟨b, hb⟩ | ⟨σ, hs⟩
      · have hu_eq : v = .lit (.bool b) := hu_strip.trans hb
        have hlem : OwnValLoanFrac (GF := GF) γt L S_ctx ρ.vars f_u fl_u v u_llbc hu_val S_sym ⊢
            ⌜u_llbc = .lit (.bool b) ∧ hu_val = .lit (.bool b) ∧ f_u = FracMap.empty ∧ fl_u = FracMap.empty⌝ := by
          rw [hu_eq]; unfold OwnValLoanFrac
          iintro ⟨%rfl, %rfl, %rfl, %rfl⟩; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        icases hlem $$ Hu with ⟨%rfl, %rfl, %rfl, %rfl⟩
        ipureintro
        exact ⟨b, rfl, rfl, rfl, rfl, (fun b₀ hb₀ => by rw [hb] at hb₀; cases hb₀; rfl),
          (fun σ' h => by rw [hb] at h; cases h)⟩
      · have hu_eq : v = .sym σ .bool := hu_strip.trans hs
        have hlem : OwnValLoanFrac (GF := GF) γt L S_ctx ρ.vars f_u fl_u v u_llbc hu_val S_sym ⊢
            ⌜ρ.vars.lookup? (.sym σ) = some hu_val ∧ OwnPlainValTy .bool u_llbc hu_val ∧
              f_u = FracMap.empty ∧ fl_u = FracMap.empty⌝ := by
          rw [hu_eq]; unfold OwnValLoanFrac
          iintro ⟨%hlu, %hpt, _, %rfl, %rfl⟩; ipureintro; exact ⟨hlu, hpt, rfl, rfl⟩
        icases hlem $$ Hu with ⟨%hlu, %hpt, %rfl, %rfl⟩
        rcases OwnPlainValTy.inv_bool hpt with ⟨b, rfl, rfl⟩
        ipureintro
        exact ⟨b, rfl, rfl, rfl, rfl, (fun b₀ hb₀ => by rw [hs] at hb₀; cases hb₀),
          (fun σ' h => by rw [hs] at h; cases h; exact .inr hlu)⟩
    obtain ⟨b, rfl, rfl, rfl, rfl, hlit_f, hsym_f⟩ := hlit_or_sym
    rw [FracMap.empty_add] at hfrac hlfrac; subst hfrac hlfrac
    have hu_sz_place : (LLBC.Val.lit (.bool b)).sizeof = (ofSymbolicPlace p).ty.sizeof := by
      rw [hu_sz, hsz, ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]
    obtain ⟨v_llbc', hupd_llbc⟩ := llbc_val_update_exists_of_lookup hlu_llbc (w := .bot (ofSymbolicPlace p).ty)
    iapply LLBC.Iris.ltwp_LUpd
    iapply (LLBC.Iris.ltwp_operand_move_load (loc := .block bi)
      (Φ := fun (r : PL.Iris.RtVal) =>
        LLBC.Iris.LUpd γt E iprop(∃ b_n : Int, ⌜r = PL.Iris.RtVal.val (PL.PLVal.int b_n)⌝ ∗
          if b_n ≠ 0 then ▷ LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env s₀) st E Φ
          else ▷ LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env s₁) st E Φ))
      hlu_llbc hu_out hupd_llbc hu_sz_place hnotShr_llbc) $$ Hha Hpt
    iintro %vs %u_anon %hlen Hpt' _ #Hconc
    ihave Hbot : OwnValLoanFrac γt L S_ctx ρ.vars FracMap.empty FracMap.empty (.bot p.ty)
        (.bot (ofSymbolicPlace p).ty) (.lit (.bool b)) S_sym $$ []
    · dsimp only [OwnValLoanFrac]; iexists (ofSymbolicPlace p).ty
      ipureintro; exact ⟨rfl, by rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy], rfl, rfl⟩
    icases Hrestore $$ %L %S_ctx %ρ.vars %(.bot p.ty) %(.bot (ofSymbolicPlace p).ty) %(.lit (.bool b))
        %FracMap.empty %FracMap.empty %v_root' [] Hbot with ⟨%v_llbc2, %hv_root2, ⟨%hupd_llbc2, %hupd_hv2⟩, Hv'⟩
    · ipureintro; exact ⟨hv_upd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [hupd_llbc] at hupd_llbc2; cases hupd_llbc2
    rw [dataValUpdate?_self hv_root _ hlu_hv] at hupd_hv2; cases hupd_hv2
    rw [FracMap.empty_add, FracMap.empty_add]
    have hperm_sb : (valAllSymBs v_root').Perm (valAllSymBs v_root) := by
      have h1 := valAllSymBs_lookup_update hv_lk hv_upd
      have h3 : valAllSymBs (.bot p.ty) = [] := rfl
      rw [hsb_u, h3, List.append_nil, List.append_nil] at h1; exact h1.symm
    have hif_upd : ∀ f : Ident → FracMap,
        (fun id' => if id' == Ident.var p.rootVar then f (.var p.rootVar) else f id') = f := fun f => by
      funext id'; by_cases heq : id' = .var p.rootVar <;> simp [heq]
    have hdel : Iris.Std.PartialMap.delete (M := StateF) (Ω.set (.var p.rootVar) v_root').env (.var p.rootVar) =
        Iris.Std.PartialMap.delete (M := StateF) Ω.env (.var p.rootVar) := by
      apply (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := StateF)).mp; intro k
      simp only [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)]
      split; rfl; rename_i hne; exact State.set_ne _ _ (Ne.symm hne)
    have hfold_upd : ∀ f : Ident → FracMap,
        foldEnvFrac (Ω.set (.var p.rootVar) v_root').env
          (fun id' => if id' == Ident.var p.rootVar then f (.var p.rootVar) else f id') =
        foldEnvFrac Ω.env f := fun f => by
      rw [hif_upd f, foldEnvFrac_delete f hid, foldEnvFrac_delete f (State.set_self ..), hdel]
    have hls_eq : ∀ ℓ, v_root'.containsLoanShr ℓ = v_root.containsLoanShr ℓ :=
      val_containsLoanShr_update_of_valHasNoLoanShr hm_props.2.1 rfl hv_lk hv_upd
    have hfsh_eq : ∀ ℓ, v_root'.findSharedLoan? ℓ = v_root.findSharedLoan? ℓ :=
      val_findSharedLoan?_update_of_valHasNoLoanShr hm_props.2.1 rfl hnotShr_vh hv_lk hv_upd
    have hfind_eq : ∀ ℓ, (Ω.set (.var p.rootVar) v_root').findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
      findSharedLoanVal?_set_var_eq_drv hwf.uniqueLoanShr hid hfsh_eq
    have hcl_eq : ∀ ℓ, (Ω.set (.var p.rootVar) v_root').containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
      intro ℓ; constructor <;> rintro (⟨id', z', hg, hcz⟩ | ⟨B, hB, hcz⟩)
      · by_cases heq : id' = .var p.rootVar
        · subst heq; rw [State.set_self] at hg; cases hg; exact .inl ⟨_, v_root, hid, hls_eq ℓ ▸ hcz⟩
        · exact .inl ⟨id', z', by rwa [State.set_ne _ _ heq] at hg, hcz⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hcz⟩
      · by_cases heq : id' = .var p.rootVar
        · subst heq; rw [hid] at hg; cases hg; exact .inl ⟨_, v_root', State.set_self .., (hls_eq ℓ).symm ▸ hcz⟩
        · exact .inl ⟨id', z', by rw [State.set_ne _ _ heq]; exact hg, hcz⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hcz⟩
    have heval_set : ∀ {v_w dv?}, EvalValData Ω ρ.vars v_w dv? →
        EvalValData (Ω.set (.var p.rootVar) v_root') ρ.vars v_w dv? := by
      intro v_w dv? hev
      induction hev with
      | lit => exact .lit _
      | rawPtr => exact .rawPtr _ _ _
      | sym => exact .sym _ _
      | symB => exact .symB _ _
      | pair _ _ ih0 ih1 => exact .pair ih0 ih1
      | left _ _ ih => exact .left _ ih
      | right _ _ ih => exact .right _ ih
      | borrowMut _ _ ih => exact .borrowMut _ ih
      | loanShr _ _ ih => exact .loanShr _ ih
      | borrowShr _ hfind _ ih => exact .borrowShr _ ((hfind_eq _).trans hfind) ih
      | borrowRes _ hfind _ ih => exact .borrowRes _ ((hfind_eq _).trans hfind) ih
      | bot => exact .bot _
      | loanMut => exact .loanMut _ _
      | ignored => exact .ignored _
    ihave Hown_upd := Hclose_upd $$ %v_root' %(fracsEnv (.var p.rootVar)) %(loanFracsEnv (.var p.rootVar))
        %uMap %bMap %f_pool %ls_pool [] [] [Hpt' Hv']
    · ipureintro
      refine ⟨hperm_sb, fun _ _ _ => rfl, fun _ _ _ => rfl, hls, hcov,
        fun ℓ hc => hres ℓ ((hcl_eq ℓ).mp hc),
        fun ℓ ⟨id', u', hg, hcu⟩ => by
          rw [hfold_upd fracsEnv, hfold_upd loanFracsEnv]
          apply hshr_e; by_cases heq : id' = .var p.rootVar
          · subst heq; rw [State.set_self] at hg; cases hg; exact ⟨_, v_root, hid, hls_eq ℓ ▸ hcu⟩
          · exact ⟨id', u', by rwa [State.set_ne _ _ heq] at hg, hcu⟩,
        fun ℓ A hA hc => by rw [hfold_upd fracsEnv]; exact hshr_a ℓ A hA hc,
        fun ℓ q hq => by
          rw [hfold_upd fracsEnv]
          obtain ⟨hbor, hnl, hfq⟩ := hqt ℓ q hq
          refine ⟨?_, fun hc => hnl ((hcl_eq ℓ).mp hc), hfq⟩
          rcases hbor with ⟨id', z', hg, hcb⟩ | ⟨B, hB, hcb⟩
          · by_cases heq : id' = .var p.rootVar
            · subst heq; rw [hid] at hg; cases hg
              exact .inl ⟨_, v_root', State.set_self .., (hcb_eq v_root v_root' (holeToValHole h) hv_lk hv_upd ℓ).symm ▸ hcb⟩
            · exact .inl ⟨id', z', by rw [State.set_ne _ _ heq]; exact hg, hcb⟩
          · exact .inr ⟨B, by simpa [State.set] using hB, hcb⟩,
        fun ℓ hs => by rw [hfold_upd fracsEnv] at hs; exact hS ℓ hs,
        fun ℓ v_shr hf => hval ℓ v_shr (by rw [hfind_eq] at hf; exact hf),
        fun ℓ u_pl hv_s hq0 hS_eq => by
          obtain ⟨w0, hfw, hev0⟩ := hagree ℓ u_pl hv_s hq0 hS_eq
          exact ⟨w0, (hfind_eq ℓ).trans hfw, heval_set hev0⟩,
        fun ℓ ℓ_pl hLe => by
          obtain ⟨h0, hns_ℓ, hnm_ℓ, _⟩ := hL_ext ℓ ℓ_pl hLe
          refine ⟨?_, ?_, ?_⟩
          · rcases h0 with ⟨id', z', hg, hcz⟩ | ⟨B, hB, hcz⟩
            · by_cases heq : id' = .var p.rootVar
              · subst heq; rw [hid] at hg; cases hg
                exact .inl ⟨_, v_root', State.set_self ..,
                  containsLoan_of_val_lookup_update_false hv_lk hv_upd (by rw [hnl_u ℓ]) hcz⟩
              · exact .inl ⟨id', z', by rw [State.set_ne _ _ heq]; exact hg, hcz⟩
            · exact .inr ⟨B, by simpa [State.set] using hB, hcz⟩
          · rw [hls_eq ℓ]; exact Bool.eq_false_iff.mpr fun hs => hns_ℓ (.inl ⟨_, v_root, hid, hs⟩)
          · exact Bool.eq_false_iff.mpr fun hm_c =>
              match containsLoanMut_of_val_update hv_upd hm_c with
              | .inl hm' => hnm_ℓ (.inl ⟨_, v_root, hid, hm'⟩)
              | .inr hb => by cases hb⟩
    · iintro Hp; iexact Hp
    · simp only [beq_self_eq_true, ↓reduceIte]
      iexists bi, v_llbc', hv_root; isplitl []; · ipureintro; exact ⟨hb, fun _ => hρ_r⟩
      · iframe Hpt' Hv'
    iapply LLBC.Iris.fupd_LUpd
    imod Hown_upd with Hown_upd
    imodintro
    have hpin' := evalOp_preserves_extSymCtxPin_drv (EvalOp.move (m := .llbcSharp) hr hl hm hu hsz) hpin
    ihave Hfr' : OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext $$ [Hown_upd]
    · rw [← hΩ', hif_upd fracsEnv, hif_upd loanFracsEnv]
      iapply (OwnStateNestedBaseFrameAt.mk_drv hpin'.1) $$ Hown_upd
    ihave %hvs := hasValConcretizes_lit_bool_inv $$ Hconc
    iexists (if b then 1 else 0); isplitl []; · ipureintro; rw [hvs]
    cases b with
    | false =>
      rw [ite_eq_right (by decide)]
      iapply (hfin false s₁ rfl hev_place hlit_f hsym_f) $$ Hfr' Hcont
    | true =>
      rw [ite_eq_left (by decide)]
      iapply (hfin true s₀ rfl hev_place hlit_f hsym_f) $$ Hfr' Hcont
  | sumLeft _ | sumRight _ | pair _ _ _ =>
    rcases hbool with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [Val.stripLoans] at h

private theorem handoffEdgesWF_of_substSym_drv {Ω : State} {edges : List (HandoffEdge GF)}
    {σ : SymId} {w : Val} (hwf : HandoffEdgesWF Ω edges) :
    HandoffEdgesWF (Ω.substSym σ w) edges := fun e he => by
  obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hwf e he
  exact ⟨⟨P.substSym σ w, List.mem_map_of_mem hP, hPid⟩,
    ⟨C.substSym σ w, List.mem_map_of_mem hC, hCid, hCw⟩⟩

theorem OwnStateNested.set_fresh_symVar {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId} {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {σ₀ : SymId} (dv₀ : DataVal) (hfr : Ω.FreshSym σ₀) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω (ρ.setVar (.sym σ₀) dv₀) :=
  OwnStateNested.congr_env
    (fun σ' hnf => by
      have hne : VarKey.sym σ' ≠ VarKey.sym σ₀ := fun he => hnf (by cases he; exact hfr)
      rw [SemEnv.getVar_setVar, ite_eq_right (fun h => absurd h hne)])
    (fun id _ _ _ => by cases id <;> simp [identKey, SemEnv.getVar_setVar])
    (fun _ _ => by split <;> rfl)

private theorem valHasSymTy_pair_drv {σ : SymId} {τ_σ : Ty} {v₀ v₁ : Val}
    (h : ValHasSymTy σ τ_σ (.pair v₀ v₁)) :
    ValHasSymTy σ τ_σ v₀ ∧ ValHasSymTy σ τ_σ v₁ :=
  ⟨fun τ' hm => h τ' (by simp [valAllSymTys]; exact .inl hm),
   fun τ' hm => h τ' (by simp [valAllSymTys]; exact .inr hm)⟩

private theorem val_substSym_props_drv {σ : SymId} {w : Val}
    (hw_bot : w.isBot = Bool.false) (hw_nob : valHasNoBorrowMutAndLoans w = Bool.true)
    (hw_bshr : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.false)
    (hw_lshr : ∀ ℓ, w.containsLoanShr ℓ = Bool.false)
    (hw_lmut : ∀ ℓ, w.containsLoanMut ℓ = Bool.false)
    (hw_loan : ∀ ℓ, w.containsLoan ℓ = Bool.false)
    (hw_sh : ∀ ℓ, w.findSharedLoan? ℓ = none) :
    ∀ v : Val,
      (Val.substSym σ w v).isBot = v.isBot ∧
      (valHasNoBorrowMutAndLoans v = Bool.true → valHasNoBorrowMutAndLoans (Val.substSym σ w v) = Bool.true) ∧
      (∀ ℓ, (Val.substSym σ w v).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ) ∧
      (∀ ℓ, (Val.substSym σ w v).containsLoanShr ℓ = v.containsLoanShr ℓ) ∧
      (∀ ℓ, (Val.substSym σ w v).containsLoanMut ℓ = v.containsLoanMut ℓ) ∧
      (∀ ℓ, (Val.substSym σ w v).containsLoan ℓ = v.containsLoan ℓ) ∧
      (∀ ℓ, (Val.substSym σ w v).findSharedLoan? ℓ = (v.findSharedLoan? ℓ).map (Val.substSym σ w))
  | .sym s τ | .symB s τ => by
    dsimp only [Val.substSym]; split
    · refine ⟨hw_bot, fun _ => hw_nob, hw_bshr, hw_lshr, hw_lmut, hw_loan,
        fun ℓ => by simp [hw_sh ℓ, Val.findSharedLoan?]⟩
    · exact ⟨rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ =>
    ⟨rfl, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | .left v _ | .right v _ =>
    let ih := val_substSym_props_drv (σ := σ) hw_bot hw_nob hw_bshr hw_lshr hw_lmut hw_loan hw_sh v
    ⟨rfl, fun h => ih.2.1 h, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1,
      fun ℓ => by simp only [Val.substSym, Val.findSharedLoan?]; exact ih.2.2.2.2.2.2 ℓ⟩
  | .borrowMut ℓ₀ v =>
    let ih := val_substSym_props_drv (σ := σ) hw_bot hw_nob hw_bshr hw_lshr hw_lmut hw_loan hw_sh v
    ⟨rfl, fun h => by simp [valHasNoBorrowMutAndLoans] at h,
      fun ℓ => by simp only [Val.substSym, Val.containsBorrowShrRes]; exact ih.2.2.1 ℓ,
      fun ℓ => by simp only [Val.substSym, Val.containsLoanShr]; exact ih.2.2.2.1 ℓ,
      fun ℓ => by simp only [Val.substSym, Val.containsLoanMut]; exact ih.2.2.2.2.1 ℓ,
      fun ℓ => by simp only [Val.substSym, Val.containsLoan]; rw [ih.2.2.2.2.2.1 ℓ],
      fun ℓ => by simp only [Val.substSym, Val.findSharedLoan?]; exact ih.2.2.2.2.2.2 ℓ⟩
  | .loanShr ℓ₀ v =>
    let ih := val_substSym_props_drv (σ := σ) hw_bot hw_nob hw_bshr hw_lshr hw_lmut hw_loan hw_sh v
    ⟨rfl, fun h => by simp [valHasNoBorrowMutAndLoans] at h, ih.2.2.1,
      fun ℓ => by simp only [Val.substSym, Val.containsLoanShr]; rw [ih.2.2.2.1 ℓ],
      ih.2.2.2.2.1, fun ℓ => by simp only [Val.substSym, Val.containsLoan]; rw [ih.2.2.2.2.2.1 ℓ],
      fun ℓ => by
        dsimp only [Val.substSym, Val.findSharedLoan?]; split
        · rfl
        · exact ih.2.2.2.2.2.2 ℓ⟩
  | .pair v₀ v₁ =>
    let i₀ := val_substSym_props_drv (σ := σ) hw_bot hw_nob hw_bshr hw_lshr hw_lmut hw_loan hw_sh v₀
    let i₁ := val_substSym_props_drv (σ := σ) hw_bot hw_nob hw_bshr hw_lshr hw_lmut hw_loan hw_sh v₁
    ⟨rfl, fun h => by
        dsimp only [Val.substSym, valHasNoBorrowMutAndLoans] at h ⊢
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨i₀.2.1 h.1, i₁.2.1 h.2⟩,
      fun ℓ => by simp only [Val.substSym, Val.containsBorrowShrRes]; rw [i₀.2.2.1 ℓ, i₁.2.2.1 ℓ],
      fun ℓ => by simp only [Val.substSym, Val.containsLoanShr]; rw [i₀.2.2.2.1 ℓ, i₁.2.2.2.1 ℓ],
      fun ℓ => by simp only [Val.substSym, Val.containsLoanMut]; rw [i₀.2.2.2.2.1 ℓ, i₁.2.2.2.2.1 ℓ],
      fun ℓ => by simp only [Val.substSym, Val.containsLoan]; rw [i₀.2.2.2.2.2.1 ℓ, i₁.2.2.2.2.2.1 ℓ],
      fun ℓ => by
        dsimp only [Val.substSym, Val.findSharedLoan?]
        rw [i₀.2.2.2.2.2.2 ℓ, i₁.2.2.2.2.2.2 ℓ]
        cases v₀.findSharedLoan? ℓ <;> rfl⟩

private theorem val_substSym_activeLoanMutTys_drv {σ : SymId} {w : Val} (hw : activeLoanMutTys w = []) :
    ∀ v : Val, activeLoanMutTys (Val.substSym σ w v) = activeLoanMutTys v
  | .sym s _ | .symB s _ => by dsimp only [Val.substSym]; split; exact hw; rfl
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => rfl
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => val_substSym_activeLoanMutTys_drv hw v
  | .pair v₀ v₁ => by simp [Val.substSym, activeLoanMutTys, val_substSym_activeLoanMutTys_drv hw v₀,
      val_substSym_activeLoanMutTys_drv hw v₁]

private theorem val_ty_substSym_drv {σ : SymId} {w : Val} {τ_σ : Ty}
    (hw_ty : w.ty = τ_σ) (hw_sz : w.sizeof = τ_σ.sizeof) :
    ∀ v : Val, ValHasSymTy σ τ_σ v → σ ∉ valAllSymBs v → (Val.substSym σ w v).ty = v.ty
  | .sym s τ, h, _ => by
    by_cases hs : s = σ
    · subst hs; have hτ := h τ (by simp [valAllSymTys]); subst hτ
      simp [Val.substSym, hw_sz, hw_ty, Val.ty]
    · simp [Val.substSym, beq_false_of_ne hs]
  | .symB s _, _, hns => by
    have hne : s ≠ σ := fun he => hns (by subst he; simp [valAllSymBs])
    simp [Val.substSym, beq_false_of_ne hne]
  | .borrowMut ℓ v, h, hns => by simpa [Val.substSym, Val.ty] using val_ty_substSym_drv hw_ty hw_sz v h hns
  | .loanShr _ v, h, hns => by simpa [Val.substSym, Val.ty] using val_ty_substSym_drv hw_ty hw_sz v h hns
  | .left v _, h, hns | .right v _, h, hns => by
    simpa [Val.substSym, Val.ty] using val_ty_substSym_drv hw_ty hw_sz v h hns
  | .pair v₀ v₁, h, hns => by
    simp only [valAllSymBs, List.mem_append, not_or] at hns
    have hp := valHasSymTy_pair_drv h
    simp only [Val.substSym, Val.ty]
    rw [val_ty_substSym_drv hw_ty hw_sz v₀ hp.1 hns.1, val_ty_substSym_drv hw_ty hw_sz v₁ hp.2 hns.2]
  | .lit _, _, _ | .rawPtr _ _ _, _, _ | .bot _, _, _
  | .loanMut _ _, _, _ | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ | .ignored _, _, _ => rfl

private theorem val_substSym_activeBorrowMutTys_drv {σ : SymId} {w : Val} {τ_σ : Ty}
    (hw : activeBorrowMutTys w = []) (hw_ty : w.ty = τ_σ) (hw_sz : w.sizeof = τ_σ.sizeof) :
    ∀ v : Val, ValHasSymTy σ τ_σ v → σ ∉ valAllSymBs v → activeBorrowMutTys (Val.substSym σ w v) = activeBorrowMutTys v
  | .sym s τ, _, _ => by
    dsimp only [Val.substSym]; split
    · exact hw
    · rfl
  | .symB s _, _, hns => by
    have hne : s ≠ σ := fun he => hns (by subst he; simp [valAllSymBs])
    simp [Val.substSym, beq_false_of_ne hne]
  | .lit _, _, _ | .rawPtr _ _ _, _, _ | .bot _, _, _ | .loanMut _ _, _, _
  | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ | .ignored _, _, _ => rfl
  | .left v _, h, hns | .right v _, h, hns | .loanShr _ v, h, hns =>
    val_substSym_activeBorrowMutTys_drv hw hw_ty hw_sz v h hns
  | .borrowMut ℓ v, h, hns => by
    simp only [Val.substSym, activeBorrowMutTys, val_ty_substSym_drv hw_ty hw_sz v h hns]
  | .pair v₀ v₁, h, hns => by
    simp only [valAllSymBs, List.mem_append, not_or] at hns
    have hp := valHasSymTy_pair_drv h
    simp only [Val.substSym, activeBorrowMutTys,
      val_substSym_activeBorrowMutTys_drv hw hw_ty hw_sz v₀ hp.1 hns.1,
      val_substSym_activeBorrowMutTys_drv hw hw_ty hw_sz v₁ hp.2 hns.2]

private theorem val_substSym_valAllSymBs_drv {σ : SymId} {w : Val} (hw : valAllSymBs w = []) :
    ∀ v : Val, σ ∉ valAllSymBs v → valAllSymBs (Val.substSym σ w v) = valAllSymBs v
  | .sym _ _, _ => by dsimp only [Val.substSym]; split; exact hw; rfl
  | .symB s _, hns => by
    have hne : s ≠ σ := fun he => hns (by subst he; simp [valAllSymBs])
    simp [Val.substSym, beq_false_of_ne hne]
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _
  | .borrowShr _ _, _ | .borrowRes _ _, _ | .ignored _, _ => rfl
  | .left v _, h | .right v _, h | .borrowMut _ v, h | .loanShr _ v, h =>
    val_substSym_valAllSymBs_drv hw v h
  | .pair v₀ v₁, h => by
    simp only [valAllSymBs, List.mem_append, not_or] at h
    simp [Val.substSym, valAllSymBs, val_substSym_valAllSymBs_drv hw v₀ h.1, val_substSym_valAllSymBs_drv hw v₁ h.2]

private theorem list_eq_of_pairwise_drv {α : Type} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise r → l₂.Pairwise r → (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], a :: _, _, _, h => absurd ((h a).mpr (.head _)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).mp (.head _)) (by simp)
  | a :: l₁, b :: l₂, hp₁, hp₂, h => by
    have ha : a = b := by
      rcases List.mem_cons.mp ((h a).mp (.head _)) with rfl | hb; rfl
      exfalso; have hab := (List.pairwise_cons.mp hp₂).1 a hb
      rcases List.mem_cons.mp ((h b).mpr (.head _)) with rfl | ha'; exact hirr _ hab
      exact hirr _ (htrans _ _ _ ((List.pairwise_cons.mp hp₁).1 b ha') hab)
    subst ha; congr 1
    refine list_eq_of_pairwise_drv hirr htrans (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2 fun c => ?_
    constructor <;> intro hc
    · rcases List.mem_cons.mp ((h c).mp (.tail _ hc)) with rfl | h'
      · exact absurd hc (fun hm => hirr _ ((List.pairwise_cons.mp hp₁).1 _ hm))
      · exact h'
    · rcases List.mem_cons.mp ((h c).mpr (.tail _ hc)) with rfl | h'
      · exact absurd hc (fun hm => hirr _ ((List.pairwise_cons.mp hp₂).1 _ hm))
      · exact h'

private theorem state_env_toList_substSym_drv (Ω : State) (σ : SymId) (w : Val) :
    Iris.Std.FiniteMap.toList (M := StateF) (Ω.substSym σ w).env =
      (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).map (fun p => (p.1, Val.substSym σ w p.2)) := by
  refine list_eq_of_pairwise_drv (r := fun a b : Ident × Val => compare a.1 b.1 = .lt)
    (fun a h => by rw [Std.ReflCmp.compare_self (cmp := compare)] at h; cases h)
    (fun _ _ _ => Std.TransCmp.lt_trans)
    Std.ExtTreeMap.ordered_keys_toList
    (Std.ExtTreeMap.ordered_keys_toList.map (fun p : Ident × Val => (p.1, Val.substSym σ w p.2)) fun _ _ h => h) ?_
  intro ⟨id, u'⟩
  change (id, u') ∈ (Ω.substSym σ w).env.toList ↔ (id, u') ∈ Ω.env.toList.map _
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_map]
  change (Ω.substSym σ w).get? id = some u' ↔ ∃ p ∈ Ω.env.toList, (p.1, Val.substSym σ w p.2) = (id, u')
  rw [State.substSym_apply]; constructor
  · intro hm; cases hget : Ω id with
    | none => change Option.map _ (Ω id) = some u' at hm; rw [hget] at hm; cases hm
    | some u =>
      change Option.map _ (Ω id) = some u' at hm; rw [hget] at hm; cases hm
      exact ⟨(id, u), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hget, rfl⟩
  · rintro ⟨⟨id', u⟩, hm, ⟨rfl, rfl⟩⟩
    have hget : Ω id' = some u := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm
    change Option.map _ (Ω id') = some _; rw [hget]; rfl

private theorem foldEnvFrac_substSym_drv (Ω : State) (σ : SymId) (w : Val) (fracs : Ident → FracMap) :
    foldEnvFrac (Ω.substSym σ w).env fracs = foldEnvFrac Ω.env fracs := by
  simp only [foldEnvFrac, state_env_toList_substSym_drv]
  induction Iris.Std.FiniteMap.toList (M := StateF) Ω.env with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih]

private theorem foldAbsFrac_substSym_drv (abs : List RegionAbs) (σ : SymId) (w : Val) (fracs : AbsId → FracMap) :
    foldAbsFrac (abs.map (RegionAbs.substSym σ w)) fracs = foldAbsFrac abs fracs := by
  induction abs with
  | nil => rfl
  | cons _ _ ih => simp only [foldAbsFrac, List.map_cons, List.foldr_cons, RegionAbs.substSym] at ih ⊢; rw [ih]

private theorem stateValSymBs_substSym_drv (Ω : State) {σ : SymId} {w : Val}
    (hw : valAllSymBs w = []) (hns : σ ∉ stateValSymBs Ω) :
    stateValSymBs (Ω.substSym σ w) = stateValSymBs Ω := by
  have hc : ∀ {α : Type} {f g : α → List SymId} {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
    intro α f g l h; induction l with | nil => rfl | cons x xs ih =>
      simp only [List.flatMap_cons, h x (.head _), ih (fun y hy => h y (.tail _ hy))]
  simp only [stateValSymBs, stateEnvSymBs]
  rw [state_env_toList_substSym_drv, List.flatMap_map]
  simp only [State.substSym, List.flatMap_map]
  congr 1
  · exact hc fun p hm => val_substSym_valAllSymBs_drv hw p.2 fun h =>
      hns (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hm, h⟩))
  · exact hc fun A hA => by
      simp only [RegionAbs.substSym, List.flatMap_map]
      exact hc fun v hv => val_substSym_valAllSymBs_drv hw v fun h =>
        hns (List.mem_append_right _ (List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr ⟨v, hv, h⟩⟩))

private theorem val_findSharedLoan?_substSym_drv {σ : SymId} {w : Val}
    (hw : ∀ ℓ, w.findSharedLoan? ℓ = none) :
    ∀ (v : Val) (ℓ : Loan), (Val.substSym σ w v).findSharedLoan? ℓ = (v.findSharedLoan? ℓ).map (Val.substSym σ w)
  | .sym _ _, ℓ | .symB _ _, ℓ => by dsimp only [Val.substSym]; split; simp [hw ℓ, Val.findSharedLoan?]; rfl
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _
  | .borrowRes _ _, _ | .ignored _, _ => rfl
  | .left v _, ℓ | .right v _, ℓ | .borrowMut _ v, ℓ => by
    simp only [Val.substSym, Val.findSharedLoan?]; exact val_findSharedLoan?_substSym_drv hw v ℓ
  | .loanShr ℓ₀ v, ℓ => by
    dsimp only [Val.substSym, Val.findSharedLoan?]; split; rfl; exact val_findSharedLoan?_substSym_drv hw v ℓ
  | .pair v₀ v₁, ℓ => by
    dsimp only [Val.substSym, Val.findSharedLoan?]
    rw [val_findSharedLoan?_substSym_drv hw v₀ ℓ, val_findSharedLoan?_substSym_drv hw v₁ ℓ]
    cases v₀.findSharedLoan? ℓ <;> rfl

private theorem findSome?_valSubst_drv {α : Type} {f : α → Val} {l : List α} {σ : SymId} {w : Val}
    (hw : ∀ ℓ, w.findSharedLoan? ℓ = none) (ℓ : Loan) :
    (l.findSome? (fun x => (Val.substSym σ w (f x)).findSharedLoan? ℓ)) =
      Option.map (Val.substSym σ w) (l.findSome? (fun x => (f x).findSharedLoan? ℓ)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.findSome?_cons]
    rw [val_findSharedLoan?_substSym_drv hw]
    cases hfx : (f x).findSharedLoan? ℓ with
    | none => exact ih
    | some _ => rfl

private theorem state_findSharedLoanVal?_substSym_drv (Ω : State) {σ : SymId} {w : Val}
    (hw : ∀ ℓ, w.findSharedLoan? ℓ = none) (ℓ : Loan) :
    (Ω.substSym σ w).findSharedLoanVal? ℓ = Option.map (Val.substSym σ w) (Ω.findSharedLoanVal? ℓ) := by
  simp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse, State.substSym]
  change ((Iris.Std.FiniteMap.toList (M := StateF) (Ω.substSym σ w).env).findSome?
      (fun x => x.2.findSharedLoan? ℓ)).orElse
    (fun _ => (Ω.abs.map (RegionAbs.substSym σ w)).findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ))) = _
  rw [state_env_toList_substSym_drv, List.findSome?_map, List.findSome?_map]
  rw [show ((fun x : Ident × Val => Val.findSharedLoan? ℓ x.2) ∘ fun p : Ident × Val => (p.1, Val.substSym σ w p.2)) =
      (fun x : Ident × Val => (Val.substSym σ w x.2).findSharedLoan? ℓ) from rfl,
    findSome?_valSubst_drv (f := fun p : Ident × Val => p.2) hw ℓ]
  have habs : (List.findSome? ((fun A : RegionAbs => A.vals.findSome? (Val.findSharedLoan? ℓ)) ∘ RegionAbs.substSym σ w) Ω.abs) =
      Option.map (Val.substSym σ w) (List.findSome? (fun A : RegionAbs => A.vals.findSome? (Val.findSharedLoan? ℓ)) Ω.abs) := by
    induction Ω.abs with
    | nil => rfl
    | cons A As ih =>
      have hA : ((fun A : RegionAbs => A.vals.findSome? (Val.findSharedLoan? ℓ)) ∘ RegionAbs.substSym σ w) A =
          Option.map (Val.substSym σ w) (A.vals.findSome? (Val.findSharedLoan? ℓ)) := by
        dsimp only [Function.comp_def, RegionAbs.substSym]; rw [List.findSome?_map]
        exact findSome?_valSubst_drv (f := fun x : Val => x) hw ℓ
      rw [List.findSome?_cons, List.findSome?_cons, hA]
      cases A.vals.findSome? (Val.findSharedLoan? ℓ) with
      | none => exact ih
      | some _ => rfl
  rw [habs]
  cases List.findSome? (fun x : Ident × Val => x.2.findSharedLoan? ℓ) (Iris.Std.FiniteMap.toList (M := StateF) Ω.env) <;> rfl

private theorem state_contains_substSym_drv (Ω : State) {σ : SymId} {w : Val}
    (hw_bot : w.isBot = Bool.false) (hw_nob : valHasNoBorrowMutAndLoans w = Bool.true)
    (hw_bshr : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.false)
    (hw_lshr : ∀ ℓ, w.containsLoanShr ℓ = Bool.false)
    (hw_lmut : ∀ ℓ, w.containsLoanMut ℓ = Bool.false)
    (hw_loan : ∀ ℓ, w.containsLoan ℓ = Bool.false)
    (hw_sh : ∀ ℓ, w.findSharedLoan? ℓ = none) (ℓ : Loan) :
    ((Ω.substSym σ w).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ) ∧
    ((Ω.substSym σ w).containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ) ∧
    ((Ω.substSym σ w).containsLoan ℓ ↔ Ω.containsLoan ℓ) ∧
    ((Ω.substSym σ w).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ) := by
  have hp := val_substSym_props_drv (σ := σ) hw_bot hw_nob hw_bshr hw_lshr hw_lmut hw_loan hw_sh
  have helper : ∀ (P : Val → Bool), (∀ v, P (Val.substSym σ w v) = P v) →
      Iff ((∃ id v, (Ω.substSym σ w).get? id = some v ∧ P v = Bool.true) ∨
           (∃ A ∈ (Ω.substSym σ w).abs, ∃ v ∈ A.vals, P v = Bool.true))
          ((∃ id v, Ω.get? id = some v ∧ P v = Bool.true) ∨
           (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, P v = Bool.true)) := by
    intro P hP; constructor
    · rintro (⟨id, u, hg, hc⟩ | ⟨A', hA', u, hu, hc⟩)
      · rw [State.substSym_apply] at hg; cases hget : Ω id with
        | none => change Option.map _ (Ω id) = some u at hg; rw [hget] at hg; cases hg
        | some v =>
          change Option.map _ (Ω id) = some u at hg; rw [hget] at hg; cases hg
          exact .inl ⟨id, v, hget, (hP v).symm.trans hc⟩
      · obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
        simp only [RegionAbs.substSym, List.mem_map] at hu; obtain ⟨v, hv, rfl⟩ := hu
        exact .inr ⟨A, hA, v, hv, (hP v).symm.trans hc⟩
    · rintro (⟨id, v, hget, hc⟩ | ⟨A, hA, v, hv, hc⟩)
      · exact .inl ⟨id, Val.substSym σ w v, by rw [State.substSym_apply, hget]; rfl, (hP v).trans hc⟩
      · exact .inr ⟨A.substSym σ w, List.mem_map_of_mem hA, Val.substSym σ w v, List.mem_map_of_mem hv, (hP v).trans hc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [State.containsLoanShr, RegionAbs.containsLoanShr, List.any_eq_true] using
      helper (Val.containsLoanShr ℓ) (fun v => (hp v).2.2.2.1 ℓ)
  · simpa [State.containsLoanMut, RegionAbs.containsLoanMut, List.any_eq_true] using
      helper (Val.containsLoanMut ℓ) (fun v => (hp v).2.2.2.2.1 ℓ)
  · have hv := helper (Val.containsLoan ℓ) (fun v => (hp v).2.2.2.2.2.1 ℓ)
    have hkp : (∃ A ∈ (Ω.substSym σ w).abs, A.containsProjsLoan ℓ = Bool.true) ↔
        (∃ A ∈ Ω.abs, A.containsProjsLoan ℓ = Bool.true) := by
      simp only [State.substSym, List.mem_map]; constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, hk⟩; exact ⟨A, hA, hk⟩
      · rintro ⟨A, hA, hk⟩; exact ⟨A.substSym σ w, ⟨A, hA, rfl⟩, hk⟩
    simp only [State.containsLoan, RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc | hk⟩)
      · exact (hv.mp (.inl ⟨id, v, hg, hc⟩)).elim (fun ⟨id', v', h⟩ => .inl ⟨id', v', h⟩)
          (fun ⟨A, hA, v', hv', hc'⟩ => .inr ⟨A, hA, .inl ⟨v', hv', hc'⟩⟩)
      · exact (hv.mp (.inr ⟨A, hA, hc⟩)).elim (fun ⟨id', v', h⟩ => .inl ⟨id', v', h⟩)
          (fun ⟨A', hA', v', hv', hc'⟩ => .inr ⟨A', hA', .inl ⟨v', hv', hc'⟩⟩)
      · obtain ⟨A', hA', hk'⟩ := hkp.mp ⟨A, hA, hk⟩; exact .inr ⟨A', hA', .inr hk'⟩
    · rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc | hk⟩)
      · exact (hv.mpr (.inl ⟨id, v, hg, hc⟩)).elim (fun ⟨id', v', h⟩ => .inl ⟨id', v', h⟩)
          (fun ⟨A, hA, v', hv', hc'⟩ => .inr ⟨A, hA, .inl ⟨v', hv', hc'⟩⟩)
      · exact (hv.mpr (.inr ⟨A, hA, hc⟩)).elim (fun ⟨id', v', h⟩ => .inl ⟨id', v', h⟩)
          (fun ⟨A', hA', v', hv', hc'⟩ => .inr ⟨A', hA', .inl ⟨v', hv', hc'⟩⟩)
      · obtain ⟨A', hA', hk'⟩ := hkp.mpr ⟨A, hA, hk⟩; exact .inr ⟨A', hA', .inr hk'⟩
  · simpa [State.containsBorrowShrRes, RegionAbs.containsBorrowShrRes, List.any_eq_true] using
      helper (Val.containsBorrowShrRes ℓ) (fun v => (hp v).2.2.1 ℓ)

private theorem findSharedLoan?_props_drv {σ : SymId} {τ_σ : Ty} {w v : Val} {ℓ : Loan}
    (hf : v.findSharedLoan? ℓ = some w) :
    (ValHasSymTy σ τ_σ v → ValHasSymTy σ τ_σ w) ∧ (σ ∉ valAllSymBs v → σ ∉ valAllSymBs w) := by
  induction v with
  | loanShr ℓ₀ u ih =>
    dsimp only [Val.findSharedLoan?] at hf; split at hf
    · cases hf; exact ⟨fun h => h, fun h => h⟩
    · exact ih hf
  | left u _ ih | right u _ ih | borrowMut _ u ih =>
    simp only [Val.findSharedLoan?] at hf; exact ih hf
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at hf
    cases h0 : v₀.findSharedLoan? ℓ with
    | some z =>
      rw [h0] at hf; cases hf
      exact ⟨fun h => (ih₀ h0).1 (valHasSymTy_pair_drv h).1,
        fun h hm => h (by simp [valAllSymBs]; exact .inl (Classical.byContradiction fun hn => (ih₀ h0).2 hn hm))⟩
    | none =>
      rw [h0] at hf
      exact ⟨fun h => (ih₁ hf).1 (valHasSymTy_pair_drv h).2,
        fun h hm => h (by simp [valAllSymBs]; exact .inr (Classical.byContradiction fun hn => (ih₁ hf).2 hn hm))⟩
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    cases hf

private theorem findSharedLoanVal?_props_drv {Ω : State} {σ : SymId} {τ_σ : Ty} {v : Val} {ℓ : Loan}
    (hsym : StateHasSymTy Ω σ τ_σ) (hns : σ ∉ stateValSymBs Ω) (hf : Ω.findSharedLoanVal? ℓ = some v) :
    ValHasSymTy σ τ_σ v ∧ σ ∉ valAllSymBs v := by
  simp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases he : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun p => p.2.findSharedLoan? ℓ) with
  | some w =>
    rw [he] at hf; cases hf
    obtain ⟨⟨id, z⟩, hm, hfz⟩ := List.exists_of_findSome?_eq_some he
    have hg := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm
    exact ⟨(findSharedLoan?_props_drv hfz (τ_σ := τ_σ)).1 (hsym.1 id z hg),
      (findSharedLoan?_props_drv hfz (τ_σ := τ_σ)).2 fun h => hns (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(id, z), hm, h⟩))⟩
  | none =>
    rw [he] at hf
    obtain ⟨A, hA, hfA⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨z, hz, hfz⟩ := List.exists_of_findSome?_eq_some hfA
    exact ⟨(findSharedLoan?_props_drv hfz (τ_σ := τ_σ)).1 (hsym.2 A hA z hz),
      (findSharedLoan?_props_drv hfz (τ_σ := τ_σ)).2 fun h => hns (List.mem_append_right _ (List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr ⟨z, hz, h⟩⟩))⟩

private theorem evalVal_substSym_drv {Ω : State} {ρ : DataEnv} {σ : SymId} {w : Val} {τ_σ : Ty} {dv_σ : DataVal}
    (hsym : StateHasSymTy Ω σ τ_σ) (hns : σ ∉ stateValSymBs Ω)
    (hw_sh : ∀ ℓ, w.findSharedLoan? ℓ = none) (hw_sz : w.sizeof = τ_σ.sizeof)
    (hρ : ρ.lookup? (.sym σ) = some dv_σ) (hw_eval : EvalValData (Ω.substSym σ w) ρ w (some dv_σ)) :
    ∀ {u : Val} {dv? : Option DataVal}, ValHasSymTy σ τ_σ u → σ ∉ valAllSymBs u → EvalValData Ω ρ u dv? →
      EvalValData (Ω.substSym σ w) ρ (Val.substSym σ w u) dv? := by
  intro u dv? hty hns_u hev
  induction hev with
  | lit => dsimp only [Val.substSym]; exact .lit _
  | rawPtr => dsimp only [Val.substSym]; exact .rawPtr _ _ _
  | sym s τ =>
    by_cases hs : s = σ
    · subst hs; have hτ := hty τ (by simp [valAllSymTys]); subst hτ
      simp only [Val.substSym, beq_self_eq_true, hw_sz, Bool.and_self, ↓reduceIte, hρ]; exact hw_eval
    · simp only [Val.substSym, beq_false_of_ne hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact .sym s τ
  | symB s τ =>
    have hne : s ≠ σ := fun he => hns_u (by subst he; simp [valAllSymBs])
    simp only [Val.substSym, beq_false_of_ne hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact .symB s τ
  | pair _ _ ih0 ih1 =>
    simp only [valAllSymBs, List.mem_append, not_or] at hns_u
    have hp := valHasSymTy_pair_drv hty
    dsimp only [Val.substSym]; exact .pair (ih0 hp.1 hns_u.1) (ih1 hp.2 hns_u.2)
  | left _ _ ih => dsimp only [Val.substSym]; exact .left _ (ih hty hns_u)
  | right _ _ ih => dsimp only [Val.substSym]; exact .right _ (ih hty hns_u)
  | borrowMut _ _ ih => dsimp only [Val.substSym]; exact .borrowMut _ (ih hty hns_u)
  | loanShr _ _ ih => dsimp only [Val.substSym]; exact .loanShr _ (ih hty hns_u)
  | borrowShr _ hfind _ ih =>
    have hfp := findSharedLoanVal?_props_drv hsym hns hfind
    dsimp only [Val.substSym]
    exact .borrowShr _ (by rw [state_findSharedLoanVal?_substSym_drv Ω hw_sh, hfind]; rfl) (ih hfp.1 hfp.2)
  | borrowRes _ hfind _ ih =>
    have hfp := findSharedLoanVal?_props_drv hsym hns hfind
    dsimp only [Val.substSym]
    exact .borrowRes _ (by rw [state_findSharedLoanVal?_substSym_drv Ω hw_sh, hfind]; rfl) (ih hfp.1 hfp.2)
  | bot => dsimp only [Val.substSym]; exact .bot _
  | loanMut => dsimp only [Val.substSym]; exact .loanMut _ _
  | ignored => dsimp only [Val.substSym]; exact .ignored _

private theorem valMatchesLLBCShr_substSym_plain_drv {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {σ : SymId} {w : Val} {τ_σ : Ty} {dv_σ : DataVal}
    (hw_sz : w.sizeof = τ_σ.sizeof) (hρ : ρ.lookup? (.sym σ) = some dv_σ)
    (hw_vml : ∀ v_llbc, ShrPlainValTy τ_σ v_llbc dv_σ → ValMatchesLLBCShr L S ρ w v_llbc dv_σ S_sym) :
    ∀ {v : Val} {v_llbc : LLBC.Val} {hv : DataVal},
      ValHasSymTy σ τ_σ v → σ ∉ valAllSymBs v →
      ValMatchesLLBCShr L S ρ v v_llbc hv S_sym →
      ValMatchesLLBCShr L S ρ (Val.substSym σ w v) v_llbc hv S_sym
  | .lit _, _, _, _, _, hm => hm
  | .rawPtr _ _ _, _, _, _, _, hm => hm
  | .bot _, _, _, _, _, hm => hm
  | .loanMut _ _, _, _, _, _, hm => hm
  | .borrowShr _ _, _, _, _, _, hm => hm
  | .borrowRes _ _, _, _, _, _, hm => hm
  | .ignored _, _, _, _, _, hm => hm
  | .sym s τ, v_llbc, hv, hty, _, hm => by
    by_cases hs : s = σ
    · subst hs; have hτ := hty τ (by simp [valAllSymTys]); subst hτ
      simp only [Val.substSym, beq_self_eq_true, hw_sz, Bool.and_self, ↓reduceIte]
      rcases hm with ⟨h1, h2, _⟩; rw [hρ] at h1; cases h1; exact hw_vml v_llbc h2
    · simpa [Val.substSym, beq_false_of_ne hs] using hm
  | .symB s _, _, _, _, hns, hm => by
    have hne : s ≠ σ := fun he => hns (by subst he; simp [valAllSymBs])
    simpa [Val.substSym, beq_false_of_ne hne] using hm
  | .pair v₀ v₁, _, _, hty, hns, ⟨a, b, da, db, rfl, rfl, h0, h1⟩ => by
    simp only [valAllSymBs, List.mem_append, not_or] at hns
    have hp := valHasSymTy_pair_drv hty
    exact ⟨a, b, da, db, rfl, rfl,
      valMatchesLLBCShr_substSym_plain_drv hw_sz hρ hw_vml hp.1 hns.1 h0,
      valMatchesLLBCShr_substSym_plain_drv hw_sz hρ hw_vml hp.2 hns.2 h1⟩
  | .left v _, _, _, hty, hns, ⟨u, t, d, rfl, hs, rfl, hm⟩ =>
    ⟨u, t, d, rfl, hs, rfl, valMatchesLLBCShr_substSym_plain_drv hw_sz hρ hw_vml hty hns hm⟩
  | .right v _, _, _, hty, hns, ⟨u, t, d, rfl, hs, rfl, hm⟩ =>
    ⟨u, t, d, rfl, hs, rfl, valMatchesLLBCShr_substSym_plain_drv hw_sz hρ hw_vml hty hns hm⟩
  | .borrowMut _ v, _, _, hty, hns, ⟨u, rfl, hm⟩ =>
    ⟨u, rfl, valMatchesLLBCShr_substSym_plain_drv hw_sz hρ hw_vml hty hns hm⟩
  | .loanShr _ v, _, _, hty, hns, ⟨hs, hm⟩ =>
    ⟨hs, valMatchesLLBCShr_substSym_plain_drv hw_sz hρ hw_vml hty hns hm⟩

private theorem ownShrPayload_substSym_plain_drv {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {σ : SymId} {w : Val} {τ_σ : Ty} {dv_σ : DataVal}
    (hw_sz : w.sizeof = τ_σ.sizeof) (hρ : ρ.lookup? (.sym σ) = some dv_σ)
    (hw_shr : ∀ (q_amb : PosFrac) a v_llbc, ShrPlainValTy τ_σ v_llbc dv_σ →
      shrValCellsN γt q_amb.val a v_llbc ⊢
        OwnShrPayload (GF := GF) γt L S ρ q_amb a FracMap.empty FracMap.empty w v_llbc dv_σ S_sym) :
    ∀ (v : Val) (q_amb : PosFrac) (a : PL.Addr) (fb fl : FracMap) (v_llbc : LLBC.Val) (hv : DataVal),
      ValHasSymTy σ τ_σ v → σ ∉ valAllSymBs v →
      OwnShrPayload (GF := GF) γt L S ρ q_amb a fb fl v v_llbc hv S_sym ⊢
        OwnShrPayload γt L S ρ q_amb a fb fl (Val.substSym σ w v) v_llbc hv S_sym
  | .lit _, _, _, _, _, _, _, _, _ => .rfl
  | .rawPtr _ _ _, _, _, _, _, _, _, _, _ => .rfl
  | .bot _, _, _, _, _, _, _, _, _ => .rfl
  | .loanMut _ _, _, _, _, _, _, _, _, _ => .rfl
  | .borrowShr _ _, _, _, _, _, _, _, _, _ => .rfl
  | .borrowRes _ _, _, _, _, _, _, _, _, _ => .rfl
  | .ignored _, _, _, _, _, _, _, _, _ => .rfl
  | .sym s τ, q_amb, a, fb, fl, v_llbc, hv, hty, _ => by
    by_cases hs : s = σ
    · subst hs; have hτ := hty τ (by simp [valAllSymTys]); subst hτ
      simp only [Val.substSym, beq_self_eq_true, hw_sz, Bool.and_self, ↓reduceIte]
      dsimp only [OwnShrPayload]
      iintro ⟨⟨%h1, %hpt, _, %rfl, %rfl⟩, Hc⟩
      rw [hρ] at h1; cases h1; iapply (hw_shr q_amb a v_llbc hpt) $$ Hc
    · simp [Val.substSym, beq_false_of_ne hs]
  | .symB s _, _, _, _, _, _, _, _, hns => by
    have hne : s ≠ σ := fun he => hns (by subst he; simp [valAllSymBs])
    simp [Val.substSym, beq_false_of_ne hne]
  | .pair v₀ v₁, q_amb, a, fb, fl, v_llbc, hv, hty, hns => by
    simp only [valAllSymBs, List.mem_append, not_or] at hns
    have hp := valHasSymTy_pair_drv hty
    dsimp only [Val.substSym, OwnShrPayload]
    iintro ⟨%vl0, %vl1, %hv0, %hv1, %fb0, %fb1, %fl0, %fl1, %hp', H0, H1⟩
    iexists vl0, vl1, hv0, hv1, fb0, fb1, fl0, fl1
    isplitl []; · ipureintro; exact hp'
    isplitl [H0]; · iapply (ownShrPayload_substSym_plain_drv hw_sz hρ hw_shr v₀ _ _ _ _ _ _ hp.1 hns.1) $$ H0
    · iapply (ownShrPayload_substSym_plain_drv hw_sz hρ hw_shr v₁ _ _ _ _ _ _ hp.2 hns.2) $$ H1
  | .left v _, q_amb, a, fb, fl, v_llbc, hv, hty, hns => by
    dsimp only [Val.substSym, OwnShrPayload]
    iintro ⟨%vl0, %tl1, %hv0, %hp, Htag, Hv, Hpad⟩
    iexists vl0, tl1, hv0; isplitl []; · ipureintro; exact hp
    iframe Htag Hpad; iapply (ownShrPayload_substSym_plain_drv hw_sz hρ hw_shr v _ _ _ _ _ _ hty hns) $$ Hv
  | .right v _, q_amb, a, fb, fl, v_llbc, hv, hty, hns => by
    dsimp only [Val.substSym, OwnShrPayload]
    iintro ⟨%vl0, %tl0, %hv0, %hp, Htag, Hv, Hpad⟩
    iexists vl0, tl0, hv0; isplitl []; · ipureintro; exact hp
    iframe Htag Hpad; iapply (ownShrPayload_substSym_plain_drv hw_sz hρ hw_shr v _ _ _ _ _ _ hty hns) $$ Hv
  | .borrowMut _ v, q_amb, a, fb, fl, v_llbc, hv, hty, hns => by
    dsimp only [Val.substSym, OwnShrPayload]
    iintro ⟨%a', %vil, %hp, Haddr, Hcell, Hv⟩
    iexists a', vil; isplitl []; · ipureintro; exact hp
    iframe Haddr Hcell; iapply (ownShrPayload_substSym_plain_drv hw_sz hρ hw_shr v _ _ _ _ _ _ hty hns) $$ Hv
  | .loanShr _ v, q_amb, a, fb, fl, v_llbc, hv, hty, hns => by
    dsimp only [Val.substSym, OwnShrPayload]
    iintro ⟨%qk, %qo, %vil, %fl_i, %hp, Haddr, Hv⟩
    iexists qk, qo, vil, fl_i; isplitl []; · ipureintro; exact hp
    iframe Haddr; iapply (ownShrPayload_substSym_plain_drv hw_sz hρ hw_shr v _ _ _ _ _ _ hty hns) $$ Hv

private theorem ownValLoanFrac_substSym_plain_drv {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {σ : SymId} {w : Val} {τ_σ : Ty} {dv_σ : DataVal}
    (hw_sz : w.sizeof = τ_σ.sizeof) (hρ : ρ.lookup? (.sym σ) = some dv_σ)
    (hw_shr : ∀ (q_amb : PosFrac) a v_llbc, ShrPlainValTy τ_σ v_llbc dv_σ →
      shrValCellsN γt q_amb.val a v_llbc ⊢
        OwnShrPayload (GF := GF) γt L S ρ q_amb a FracMap.empty FracMap.empty w v_llbc dv_σ S_sym)
    (hw_own : ∀ v_llbc, OwnPlainValTy τ_σ v_llbc dv_σ →
      ⊢ OwnValLoanFrac (GF := GF) γt L S ρ FracMap.empty FracMap.empty w v_llbc dv_σ S_sym) :
    ∀ (v : Val) (fb fl : FracMap) (v_llbc : LLBC.Val) (hv : DataVal),
      ValHasSymTy σ τ_σ v → σ ∉ valAllSymBs v →
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
        OwnValLoanFrac γt L S ρ fb fl (Val.substSym σ w v) v_llbc hv S_sym
  | .lit _, _, _, _, _, _, _ => .rfl
  | .rawPtr _ _ _, _, _, _, _, _, _ => .rfl
  | .bot _, _, _, _, _, _, _ => .rfl
  | .loanMut _ _, _, _, _, _, _, _ => .rfl
  | .borrowShr _ _, _, _, _, _, _, _ => .rfl
  | .borrowRes _ _, _, _, _, _, _, _ => .rfl
  | .ignored _, _, _, _, _, _, _ => .rfl
  | .sym s τ, fb, fl, v_llbc, hv, hty, _ => by
    by_cases hs : s = σ
    · subst hs; have hτ := hty τ (by simp [valAllSymTys]); subst hτ
      simp only [Val.substSym, beq_self_eq_true, hw_sz, Bool.and_self, ↓reduceIte]
      dsimp only [OwnValLoanFrac]
      iintro ⟨%h1, %hpt, _, %rfl, %rfl⟩
      rw [hρ] at h1; cases h1; iapply (hw_own v_llbc hpt)
    · simp [Val.substSym, beq_false_of_ne hs]
  | .symB s _, _, _, _, _, _, hns => by
    have hne : s ≠ σ := fun he => hns (by subst he; simp [valAllSymBs])
    simp [Val.substSym, beq_false_of_ne hne]
  | .pair v₀ v₁, fb, fl, v_llbc, hv, hty, hns => by
    simp only [valAllSymBs, List.mem_append, not_or] at hns
    have hp := valHasSymTy_pair_drv hty
    dsimp only [Val.substSym, OwnValLoanFrac]
    iintro ⟨%vl0, %vl1, %hv0, %hv1, %fb0, %fb1, %fl0, %fl1, %hp', H0, H1⟩
    iexists vl0, vl1, hv0, hv1, fb0, fb1, fl0, fl1
    isplitl []; · ipureintro; exact hp'
    isplitl [H0]; · iapply (ownValLoanFrac_substSym_plain_drv hw_sz hρ hw_shr hw_own v₀ _ _ _ _ hp.1 hns.1) $$ H0
    · iapply (ownValLoanFrac_substSym_plain_drv hw_sz hρ hw_shr hw_own v₁ _ _ _ _ hp.2 hns.2) $$ H1
  | .left v _, fb, fl, v_llbc, hv, hty, hns => by
    dsimp only [Val.substSym, OwnValLoanFrac]
    iintro ⟨%vl0, %tl1, %hv0, %hp, Hv⟩; iexists vl0, tl1, hv0
    isplitl []; · ipureintro; exact hp
    · iapply (ownValLoanFrac_substSym_plain_drv hw_sz hρ hw_shr hw_own v _ _ _ _ hty hns) $$ Hv
  | .right v _, fb, fl, v_llbc, hv, hty, hns => by
    dsimp only [Val.substSym, OwnValLoanFrac]
    iintro ⟨%vl0, %tl0, %hv0, %hp, Hv⟩; iexists vl0, tl0, hv0
    isplitl []; · ipureintro; exact hp
    · iapply (ownValLoanFrac_substSym_plain_drv hw_sz hρ hw_shr hw_own v _ _ _ _ hty hns) $$ Hv
  | .borrowMut _ v, fb, fl, v_llbc, hv, hty, hns => by
    dsimp only [Val.substSym, OwnValLoanFrac]
    iintro ⟨%vl0, %hp, Hv⟩; iexists vl0
    isplitl []; · ipureintro; exact hp
    · iapply (ownValLoanFrac_substSym_plain_drv hw_sz hρ hw_shr hw_own v _ _ _ _ hty hns) $$ Hv
  | .loanShr _ v, fb, fl, v_llbc, hv, hty, hns => by
    dsimp only [Val.substSym, OwnValLoanFrac]
    iintro ⟨%q_amb, %q_out, %a, %vil, %fl_in, %hp, Haddr, Hpay⟩
    iexists q_amb, q_out, a, vil, fl_in
    isplitl []; · ipureintro; exact hp
    iframe Haddr; iapply (ownShrPayload_substSym_plain_drv hw_sz hρ hw_shr v _ _ _ _ _ _ hty hns) $$ Hpay

private theorem OwnStateNested.substSym_plain {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId} {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {σ : SymId} {w : Val} {τ_σ : Ty} {dv_σ : DataVal}
    (hw_plain : w.isPlainVal = Bool.true)
    (hw_bot : w.isBot = Bool.false) (hw_nob : valHasNoBorrowMutAndLoans w = Bool.true)
    (hw_mut : activeLoanMutTys w = []) (hw_bor : activeBorrowMutTys w = [])
    (hw_bshr : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.false)
    (hw_lshr : ∀ ℓ, w.containsLoanShr ℓ = Bool.false)
    (hw_lmut : ∀ ℓ, w.containsLoanMut ℓ = Bool.false)
    (hw_loan : ∀ ℓ, w.containsLoan ℓ = Bool.false)
    (hw_sh : ∀ ℓ, w.findSharedLoan? ℓ = none) (hw_ty : w.ty = τ_σ) (hw_sz : w.sizeof = τ_σ.sizeof)
    (hw_sb : valAllSymBs w = [])
    (hρ : ρ.getVar (.sym σ) = some dv_σ)
    (hw_eval : EvalValData (Ω.substSym σ w) ρ.vars w (some dv_σ))
    (hw_vml : ∀ v_llbc, ShrPlainValTy τ_σ v_llbc dv_σ → ValMatchesLLBCShr L S ρ.vars w v_llbc dv_σ S_sym)
    (hw_shr : ∀ (q_amb : PosFrac) a v_llbc, ShrPlainValTy τ_σ v_llbc dv_σ →
      shrValCellsN γt q_amb.val a v_llbc ⊢
        OwnShrPayload (GF := GF) γt L S ρ.vars q_amb a FracMap.empty FracMap.empty w v_llbc dv_σ S_sym)
    (hw_own : ∀ v_llbc, OwnPlainValTy τ_σ v_llbc dv_σ →
      ⊢ OwnValLoanFrac (GF := GF) γt L S ρ.vars FracMap.empty FracMap.empty w v_llbc dv_σ S_sym)
    (hsym_ty : StateHasSymTy Ω σ τ_σ) (hnsymB : σ ∉ stateValSymBs Ω) :
    OwnStateNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ w) ρ := by
  unfold OwnStateNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hpool, %hres, %henv_l, %habs_l,
    %hqt, %hS, %hval, %hagree, %hLext, %hSext, %hdag⟩, %hedge⟩, Henv, Habs, Hpool, Hsb⟩
  have habs_map : (Ω.substSym σ w).abs = Ω.abs.map (RegionAbs.substSym σ w) := rfl
  have hsb_eq : stateValSymBs (Ω.substSym σ w) = stateValSymBs Ω :=
    stateValSymBs_substSym_drv Ω hw_sb hnsymB
  have hvp := val_substSym_props_drv (σ := σ) hw_bot hw_nob hw_bshr hw_lshr hw_lmut hw_loan hw_sh
  have hsc := fun ℓ => state_contains_substSym_drv Ω (σ := σ) hw_bot hw_nob hw_bshr hw_lshr hw_lmut hw_loan hw_sh ℓ
  iexists edges
  isplitl []
  · ipureintro; refine ⟨⟨?_, hsb_eq ▸ hsb_nd, hsb_eq ▸ hsb_dom, ?_, hls, hpool, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSext, ?_⟩,
      handoffEdgesWF_of_substSym_drv hedge⟩
    · rw [habs_map, List.map_map]; simpa [Function.comp_def, RegionAbs.substSym] using hnd
    · intro A' hA' p hp; rw [habs_map, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; exact hproj_dom A hA p hp
    · intro ℓ hc; exact hres ℓ ((hsc ℓ).1.mp hc)
    · rintro ℓ ⟨id, v', hm, hc⟩
      rw [State.substSym_apply] at hm
      rw [foldEnvFrac_substSym_drv, foldEnvFrac_substSym_drv, habs_map, foldAbsFrac_substSym_drv]
      cases hget : Ω id with
      | none => change Option.map _ (Ω id) = some v' at hm; rw [hget] at hm; cases hm
      | some v =>
        change Option.map _ (Ω id) = some v' at hm; rw [hget] at hm; cases hm
        exact henv_l ℓ ⟨id, v, hget, ((hvp v).2.2.2.1 ℓ).symm.trans hc⟩
    · rintro ℓ A' hA' hc
      rw [foldEnvFrac_substSym_drv, habs_map, foldAbsFrac_substSym_drv]
      rw [habs_map, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [RegionAbs.containsLoanShr, RegionAbs.substSym, List.any_map] at hc
      exact habs_l ℓ A hA (List.any_eq_true.mpr (by simpa [Function.comp_def, (hvp _).2.2.2.1] using hc))
    · intro ℓ q hq
      obtain ⟨hbor, hnl, hfq⟩ := hqt ℓ q hq
      refine ⟨(hsc ℓ).2.2.2.mpr hbor, fun hc => hnl ((hsc ℓ).1.mp hc), ?_⟩
      rw [foldEnvFrac_substSym_drv, habs_map, foldAbsFrac_substSym_drv]; exact hfq
    · intro ℓ hs; rw [foldEnvFrac_substSym_drv, habs_map, foldAbsFrac_substSym_drv] at hs; exact hS ℓ hs
    · intro ℓ v_shr' hf'
      rw [state_findSharedLoanVal?_substSym_drv Ω hw_sh ℓ, Option.map_eq_some_iff] at hf'
      rcases hf' with ⟨v_shr, hf, rfl⟩
      obtain ⟨u_pl, hv_s, hSℓ, hnoShr_u, hm⟩ := hval ℓ v_shr hf
      have hfp := findSharedLoanVal?_props_drv hsym_ty hnsymB hf
      exact ⟨u_pl, hv_s, hSℓ, hnoShr_u, valMatchesLLBCShr_substSym_plain_drv hw_sz hρ hw_vml hfp.1 hfp.2 hm⟩
    · intro ℓ u_pl hv_s hq0 hS_eq
      rcases hagree ℓ u_pl hv_s hq0 hS_eq with ⟨u, hfind, hev⟩
      have hfp := findSharedLoanVal?_props_drv hsym_ty hnsymB hfind
      refine ⟨Val.substSym σ w u, ?_, ?_⟩
      · rw [state_findSharedLoanVal?_substSym_drv Ω hw_sh ℓ, hfind]; rfl
      · exact evalVal_substSym_drv hsym_ty hnsymB hw_sh hw_sz hρ hw_eval hfp.1 hfp.2 hev
    · intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hns, hnm, hLeq⟩ := hLext ℓ ℓ_pl hLe
      exact ⟨(hsc ℓ).2.2.1.mpr hcl, fun hc => hns ((hsc ℓ).1.mp hc), fun hc => hnm ((hsc ℓ).2.1.mp hc), hLeq⟩
    · rintro P' hP'
      rw [habs_map, List.mem_map] at hP'
      obtain ⟨P, hP, rfl⟩ := hP'
      obtain ⟨hp1, hp2, hp3, hp4⟩ := hdag P hP
      refine ⟨hp1, fun cid => (hp2 cid).trans ⟨fun ⟨C, hC, hcid, hw⟩ => ?_, fun ⟨C', hC', hcid, hw⟩ => ?_⟩, hp3, hp4⟩
      · exact ⟨C.substSym σ w, habs_map ▸ List.mem_map_of_mem hC, hcid, hw⟩
      · rw [habs_map, List.mem_map] at hC'
        obtain ⟨C, hC, rfl⟩ := hC'
        exact ⟨C, hC, hcid, hw⟩
  isplitl [Henv]
  · rw [show (Ω.substSym σ w).env = Std.PartialMap.map (Val.substSym σ w) Ω.env from rfl, BI.BigSepM.bigSepM_map]
    iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} hget => ?_) $$ Henv
    have hv_ty := hsym_ty.1 id v hget
    have hns_v : σ ∉ valAllSymBs v := fun hm => hnsymB (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨(id, v), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hget, hm⟩))
    cases id with
    | var x =>
      dsimp only [OwnIdEntry, OwnVarEntry]
      iintro ⟨%bi, %v_llbc, %hv, ⟨%hb, %hbot⟩, Hpt, Hov⟩
      iexists bi, v_llbc, hv
      isplitl []; · ipureintro; exact ⟨hb, fun hnb => hbot (by simpa [(hvp v).1] using hnb)⟩
      isplitl [Hpt]; · iexact Hpt
      · iapply (ownValLoanFrac_substSym_plain_drv hw_sz hρ hw_shr hw_own v _ _ v_llbc hv hv_ty hns_v) $$ Hov
    | unnamed u =>
      dsimp only [OwnIdEntry, OwnAnonEntry]
      cases hu_pl : uMap u with
      | some u_pl =>
        dsimp only []
        iintro ⟨%v_llbc, %hv, %hbot, Hpt, Hov⟩; iexists v_llbc, hv
        isplitl []; · ipureintro; exact fun hnb => hbot (by simpa [(hvp v).1] using hnb)
        isplitl [Hpt]; · iexact Hpt
        · iapply (ownValLoanFrac_substSym_plain_drv hw_sz hρ hw_shr hw_own v _ _ v_llbc hv hv_ty hns_v) $$ Hov
      | none =>
        dsimp only []
        iintro ⟨%v_llbc, %hv, ⟨%hnob, %hbot⟩, Hov⟩; iexists v_llbc, hv
        isplitl []; · ipureintro; exact ⟨(hvp v).2.1 hnob, fun hnb => hbot (by simpa [(hvp v).1] using hnb)⟩
        · iapply (ownValLoanFrac_substSym_plain_drv hw_sz hρ hw_shr hw_own v _ _ v_llbc hv hv_ty hns_v) $$ Hov
  isplitl [Habs]
  · unfold OwnAbsListNested
    rw [habs_map, BI.BigSepL.bigSepL_map]
    iapply (BI.BigSepL.bigSepL_mono fun {k A} hlook => ?_) $$ Habs
    have hA := List.mem_of_getElem? hlook
    iintro HA
    icases OwnAbsEntryNested.extract_dom $$ HA with ⟨HA, ⟨%hreq, _⟩⟩
    rw [show (A.substSym σ w).absId = A.absId from rfl]
    iapply (OwnAbsEntryNested.congr_abs (A := A) (A' := A.substSym σ w)
      rfl ?_ ?_ ?_ ?_ rfl rfl ?_ rfl rfl ?_) $$ HA
    · simp only [regionAbsLoanMutTys, RegionAbs.substSym, List.flatMap_map]
      congr 1; funext v; exact val_substSym_activeLoanMutTys_drv hw_mut v
    · simp only [regionAbsBorrowMutTys, RegionAbs.substSym]
      have hfm : ∀ vs, (∀ v ∈ vs, ValHasSymTy σ τ_σ v) → (∀ v ∈ vs, σ ∉ valAllSymBs v) →
          List.flatMap activeBorrowMutTys (vs.map (Val.substSym σ w)) = List.flatMap activeBorrowMutTys vs := by
        intro vs hvs hns_vs; induction vs with
        | nil => rfl
        | cons v vs ih =>
          simp only [List.map_cons, List.flatMap_cons]
          rw [val_substSym_activeBorrowMutTys_drv hw_bor hw_ty hw_sz v (hvs v List.mem_cons_self) (hns_vs v List.mem_cons_self),
            ih (fun v' hv' => hvs v' (List.mem_cons_of_mem v hv')) (fun v' hv' => hns_vs v' (List.mem_cons_of_mem v hv'))]
      exact hfm A.vals (hsym_ty.2 A hA) fun v hv hm =>
        hnsymB (List.mem_append_right _ (List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr ⟨v, hv, hm⟩⟩))
    · have htop_eq : ∀ (v : Val) (ℓ : Loan),
          (Val.substSym σ w v).containsTopBorrowShrRes ℓ = v.containsTopBorrowShrRes ℓ := by
        intro v ℓ
        induction v with
        | sym _ _ | symB _ _ =>
          dsimp only [Val.substSym]
          first
          | rfl
          | (split
             · exact Val.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false (hw_bshr ℓ)
             · rfl)
        | pair _ _ ih₀ ih₁ => simp [Val.substSym, Val.containsTopBorrowShrRes, ih₀, ih₁]
        | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
          simpa [Val.substSym, Val.containsTopBorrowShrRes] using ih
        | _ => rfl
      intro ℓ; simp only [RegionAbs.containsTopBorrowShrRes, RegionAbs.substSym, List.any_map]
      congr 1; funext v; exact htop_eq v ℓ
    · intro ℓ hq; simp only [RegionAbs.containsLoanShr, RegionAbs.substSym, List.any_map]
      have : ∃ x ∈ A.vals, x.containsLoanShr ℓ = Bool.true := List.any_eq_true.mp (hreq ℓ hq)
      simpa [Function.comp_def, (hvp _).2.2.2.1] using this
    · exact NestedShrTriple.map_of_le (ShrSkelLe.substSym (valHasNoLoanShr_of_valHasNoBorrowMutAndLoans hw_nob))
    · intro _ hst
      obtain ⟨hp, hw, he, hn, hv⟩ := (IrisWP.RegionAbs.staticWFExt_iff A).mp hst
      refine (IrisWP.RegionAbs.staticWFExt_iff (A.substSym σ w)).mpr ⟨hp, hw, he, hn, ?_⟩
      intro v' hv'
      obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hv'
      exact IrisWP.Val.isStaticAbsValExt_substSym σ hw_plain (hv v hv_mem)
  isplitl [Hpool]; · iexact Hpool
  · rw [hsb_eq]; iexact Hsb

theorem OwnStateNested.substSym_bool {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId} {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {σ : SymId} {b : Bool}
    (hρ : ρ.getVar (.sym σ) = some (.lit (.bool b)))
    (hsym_ty : StateHasSymTy Ω σ .bool) (hnsymB : σ ∉ stateValSymBs Ω) :
    OwnStateNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ (.lit (.bool b))) ρ := by
  refine OwnStateNested.substSym_plain (dv_σ := .lit (.bool b)) rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl rfl hρ (.lit (.bool b)) ?_ ?_ ?_ hsym_ty hnsymB
  · intro v_llbc hpt; rcases ShrPlainValTy.inv_bool hpt with ⟨b', rfl, heq⟩; cases heq; exact ⟨rfl, rfl⟩
  · intro q_amb a v_llbc hpt; rcases ShrPlainValTy.inv_bool hpt with ⟨b', rfl, heq⟩; cases heq
    dsimp only [OwnShrPayload]; iintro Hc; iframe Hc; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro v_llbc hpt; rcases OwnPlainValTy.inv_bool hpt with ⟨b', rfl, heq⟩; cases heq
    dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩

theorem OwnStateNested.substSym_sum_left {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId} {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {σ σ₀ : SymId} {τ₀ τ₁ : Ty} {dv₀ : DataVal}
    (hρ : ρ.getVar (.sym σ) = some dv₀.inl) (hfr : Ω.FreshSym σ₀) (hne : σ ≠ σ₀)
    (hsym_ty : StateHasSymTy Ω σ (τ₀.sum τ₁)) (hnsymB : σ ∉ stateValSymBs Ω) :
    OwnStateNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁))
        (ρ.setVar (.sym σ₀) dv₀) := by
  refine (OwnStateNested.set_fresh_symVar dv₀ hfr).trans ?_
  refine OwnStateNested.substSym_plain (dv_σ := dv₀.inl) rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl (by simp [Val.sizeof]) rfl ?_ ?_ ?_ ?_ ?_ hsym_ty hnsymB
  · have hne_key : VarKey.sym σ ≠ VarKey.sym σ₀ := fun he => hne (by cases he; rfl)
    rw [SemEnv.getVar_setVar, ite_eq_right (fun he => absurd he hne_key)]; exact hρ
  · exact .left τ₁ (by simpa [SemEnv.setVar] using
      (EvalValData.sym (Ω := Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) (ρ := (ρ.setVar (.sym σ₀) dv₀).vars) σ₀ τ₀))
  · intro v_llbc hpt; rcases ShrPlainValTy.inv_sum_left hpt with ⟨v₀, τ₁_l, rfl, hsz₁, hpt₀⟩
    exact ⟨v₀, τ₁_l, dv₀, rfl, hsz₁, rfl, by simp [SemEnv.setVar], hpt₀, ShrPlainValTy.sizeof_eq hpt₀⟩
  · intro q_amb a v_llbc hpt; rcases ShrPlainValTy.inv_sum_left hpt with ⟨v₀, τ₁_l, rfl, hsz₁, hpt₀⟩
    dsimp only [shrValCellsN, OwnShrPayload]
    rw [show q_amb.val.here = Qnn.ofQp q_amb.here from rfl, pointsToCellQnn_ofQp, pointsToSizedSliceQnn_ofQp,
      ← PosFrac.step_val]
    iintro ⟨Htag, Hc, Hpad⟩; iexists v₀, τ₁_l, dv₀
    isplitl []; · ipureintro; exact ⟨rfl, hsz₁, rfl⟩
    iframe Htag Hpad; isplitl []; · ipureintro; exact ⟨by simp [SemEnv.setVar], hpt₀, ShrPlainValTy.sizeof_eq hpt₀, rfl, rfl⟩
    · iexact Hc
  · intro v_llbc hpt; rcases OwnPlainValTy.inv_sum_left hpt with ⟨v₀, τ₁_l, rfl, hsz₁, hpt₀⟩
    dsimp only [OwnValLoanFrac]; iexists v₀, τ₁_l, dv₀
    isplitl []; · ipureintro; exact ⟨rfl, hsz₁, rfl⟩
    · ipureintro; exact ⟨by simp [SemEnv.setVar], hpt₀, OwnPlainValTy.sizeof_eq hpt₀, rfl, rfl⟩

theorem OwnStateNested.substSym_sum_right {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId} {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {σ σ₁ : SymId} {τ₀ τ₁ : Ty} {dv₁ : DataVal}
    (hρ : ρ.getVar (.sym σ) = some dv₁.inr) (hfr : Ω.FreshSym σ₁) (hne : σ ≠ σ₁)
    (hsym_ty : StateHasSymTy Ω σ (τ₀.sum τ₁)) (hnsymB : σ ∉ stateValSymBs Ω) :
    OwnStateNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀))
        (ρ.setVar (.sym σ₁) dv₁) := by
  refine (OwnStateNested.set_fresh_symVar dv₁ hfr).trans ?_
  refine OwnStateNested.substSym_plain (dv_σ := dv₁.inr) rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl (by simp [Val.sizeof]) rfl ?_ ?_ ?_ ?_ ?_ hsym_ty hnsymB
  · have hne_key : VarKey.sym σ ≠ VarKey.sym σ₁ := fun he => hne (by cases he; rfl)
    rw [SemEnv.getVar_setVar, ite_eq_right (fun he => absurd he hne_key)]; exact hρ
  · exact .right τ₀ (by simpa [SemEnv.setVar] using
      (EvalValData.sym (Ω := Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)) (ρ := (ρ.setVar (.sym σ₁) dv₁).vars) σ₁ τ₁))
  · intro v_llbc hpt; rcases ShrPlainValTy.inv_sum_right hpt with ⟨v₁, τ₀_l, rfl, hsz₀, hpt₁⟩
    exact ⟨v₁, τ₀_l, dv₁, rfl, hsz₀, rfl, by simp [SemEnv.setVar], hpt₁, ShrPlainValTy.sizeof_eq hpt₁⟩
  · intro q_amb a v_llbc hpt; rcases ShrPlainValTy.inv_sum_right hpt with ⟨v₁, τ₀_l, rfl, hsz₀, hpt₁⟩
    dsimp only [shrValCellsN, OwnShrPayload]
    rw [show q_amb.val.here = Qnn.ofQp q_amb.here from rfl, pointsToCellQnn_ofQp, pointsToSizedSliceQnn_ofQp,
      ← PosFrac.step_val]
    iintro ⟨Htag, Hc, Hpad⟩; iexists v₁, τ₀_l, dv₁
    isplitl []; · ipureintro; exact ⟨rfl, hsz₀, rfl⟩
    iframe Htag Hpad; isplitl []; · ipureintro; exact ⟨by simp [SemEnv.setVar], hpt₁, ShrPlainValTy.sizeof_eq hpt₁, rfl, rfl⟩
    · iexact Hc
  · intro v_llbc hpt; rcases OwnPlainValTy.inv_sum_right hpt with ⟨v₁, τ₀_l, rfl, hsz₀, hpt₁⟩
    dsimp only [OwnValLoanFrac]; iexists v₁, τ₀_l, dv₁
    isplitl []; · ipureintro; exact ⟨rfl, hsz₀, rfl⟩
    · ipureintro; exact ⟨by simp [SemEnv.setVar], hpt₁, OwnPlainValTy.sizeof_eq hpt₁, rfl, rfl⟩

theorem OwnStateNestedBaseFrameAt.extract_envSymWT {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω : State} {ρ : SemEnv Eff} {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      ⌜(∀ id v, Ω id = some v → EnvSymWTAt ρ.vars v) ∧
        (∀ ℓ q, qTargets ℓ = some q → ¬ Ω.containsLoanShr ℓ) ∧
        ((∀ id v ℓ, Ω id = some v → v.containsBorrowShrRes ℓ = Bool.true → qTargets ℓ = none) →
          Ω.EnvBorrowsHaveLoan)⌝ ∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext := by
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin,
    %edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hpool_sub, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedge⟩, Henv, Habs, Hpool, Hsym⟩
  have hmono : ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ⊢
      ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ∗
      ⌜∀ id v, Ω id = some v →
        EnvSymWTAt ρ.vars v ∧ (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ := by
    refine (BI.BigSepM.bigSepM_mono fun _ => OwnIdEntry.extract_envSymWTAt.trans BI.sep_comm.mp).trans ?_
    rw [BI.BigSepM.bigSepM_sep_eq]
    exact BI.sep_mono_right (BI.BigSepM.bigSepM_pure_intro.trans (BI.pure_mono fun h => h))
  icases hmono $$ Henv with ⟨Henv', %hall⟩
  have hfl_shr : ∀ {Ω₀ : State} {ℓ : Loan} {w : Val}, Ω₀.findSharedLoanVal? ℓ = some w → Ω₀.containsLoanShr ℓ := by
    have hv : ∀ (u : Val) {ℓ : Loan} {w : Val}, u.findSharedLoan? ℓ = some w → u.containsLoanShr ℓ = Bool.true := by
      intro u; induction u with
      | loanShr ℓ₀ u ih =>
        intro ℓ w hf; dsimp only [Val.findSharedLoan?] at hf; split at hf
        · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp [Val.containsLoanShr]
        · simp only [Val.containsLoanShr, ih hf, Bool.or_true]
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih => intro ℓ w hf; exact ih hf
      | pair v₀ v₁ ih₀ ih₁ =>
        intro ℓ w hf; simp only [Val.findSharedLoan?] at hf
        cases h0 : v₀.findSharedLoan? ℓ with
        | some z => simp [Val.containsLoanShr, ih₀ h0]
        | none => rw [h0] at hf; simp [Val.containsLoanShr, ih₁ hf]
      | _ => intro ℓ w hf; cases hf
    intro Ω₀ ℓ w hf
    simp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases he : (Iris.Std.FiniteMap.toList (M := StateF) Ω₀.env).findSome? (fun p => p.2.findSharedLoan? ℓ) with
    | some z =>
      obtain ⟨⟨id, v⟩, hm, hfz⟩ := List.exists_of_findSome?_eq_some he
      exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm, hv v hfz⟩
    | none =>
      rw [he] at hf; obtain ⟨A, hA, hfA⟩ := List.exists_of_findSome?_eq_some hf
      obtain ⟨z, hz, hfz⟩ := List.exists_of_findSome?_eq_some hfA
      exact .inr ⟨A, hA, by simp only [RegionAbs.containsLoanShr, List.any_eq_true]; exact ⟨z, hz, hv z hfz⟩⟩
  isplitl []
  · ipureintro
    refine ⟨fun id v hid => (hall id v hid).1, fun ℓ q hq => (hqt ℓ q hq).2.1, fun hqt_env id v ℓ hid hb => ?_⟩
    obtain ⟨u_pl, hv_s, hSℓ⟩ := (hall id v hid).2 ℓ hb
    obtain ⟨w, hfind, _⟩ := hagree ℓ u_pl hv_s (hqt_env id v ℓ hid hb) hSℓ
    exact hfl_shr hfind
  · iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin
    · iexists edges; isplitl []
      · ipureintro; exact ⟨⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hpool_sub, hpool_res, hshr_e, hshr_a,
          hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩, hedge⟩
      · iframe Henv' Habs Hpool Hsym

theorem NestedReorgBaseWF.of_frame_and_abs {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω : State} {ρ : SemEnv Eff} {S_sym_ext : SymCtx}
    (hwf : PartialStateWF Ω) (hu : Ω.UniqueLoanShr) (hclean : Ω.LoanShrClean)
    (henv_bor : (∀ id v ℓ, Ω id = some v → v.containsBorrowShrRes ℓ = Bool.true → qTargets ℓ = none) ∨
      Ω.EnvBorrowsHaveLoan)
    (hshr_bor : Ω.SharedLoansBorrowsHaveLoan)
    (habs_sym : ∀ σ τ, (∃ A ∈ Ω.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ))
    (hproj : StateProjWF Ω) (hwaits : Ω.WaitsOnWF) (hpend : Ω.PendingProjWF)
    (hslot : Ω.PendingProjSlotWF)
    (habs_nr : ∀ A ∈ Ω.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hstatic : Ω.StaticRegionsWF) :
    OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF Ω ρ⌝ ∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext := by
  iintro Hfr
  icases OwnStateNestedBaseFrameAt.extract_envSymWT $$ Hfr with ⟨⟨%henvWT, _, %hbor_from_qt⟩, Hfr'⟩
  isplitl []
  · ipureintro
    refine ⟨hwf, hu, hclean, henv_bor.elim hbor_from_qt id, hshr_bor, ?_, hproj, hwaits, hpend, hslot, habs_nr, hstatic⟩
    intro σ τ hcon
    rcases hcon with ⟨id, v, hg, hc⟩ | hA
    · exact (henvWT id v hg) σ τ hc
    · exact habs_sym σ τ hA
  · iexact Hfr'

theorem OwnStateNestedBaseFrameAt.extract_semWF {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω : State} {ρ : SemEnv Eff} {S_sym_ext : SymCtx} (hwf : NestedReorgBaseWF Ω ρ) :
    OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      ⌜({ Ω := Ω, ρ := ρ } : EnvStateITree Eff).SemWF⌝ ∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext := by
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin,
    %edges, %hp, Henv, Habs, Hpool, Hsym⟩
  have hmono : OwnAbsListNested (GF := GF) γt E L S S_sym ρ ctx fracsReq fracsOut Ω.abs
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ⊢
      ⌜∀ B ∈ Ω.abs, ∃ f, ρ.getBack B.absId = some f⌝ ∗
      OwnAbsListNested γt E L S S_sym ρ ctx fracsReq fracsOut Ω.abs
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) := by
    have hent : ∀ {A : RegionAbs},
        OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
          (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
          (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) ⊢
          ⌜∃ f, ρ.getBack A.absId = some f⌝ ∗
          OwnAbsEntryNested γt E L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
            (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
            (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) := by
      intro A; dsimp only [OwnAbsEntryNested]
      cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · iintro ⟨Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
          ⟨%hback, %hq, %hdisj, %hext⟩, Hraw, Hpsh, Hpmut, Hres, Hboth⟩
        isplitl []; · ipureintro; exact ⟨v_back, hback⟩
        · iframe Hag
          iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
          isplitl []; · ipureintro; exact ⟨hback, hq, hdisj, hext⟩
          · iframe Hraw Hpsh Hpmut Hres Hboth
      · iintro ⟨Hag, %v_back, %hback, %hrest⟩
        isplitl []; · ipureintro; exact ⟨v_back, hback⟩
        · iframe Hag
          iexists v_back
          ipureintro; exact ⟨hback, hrest⟩
    dsimp only [OwnAbsListNested]
    refine (BI.BigSepL.bigSepL_mono fun {_ _} _ => hent).trans ?_
    refine BI.BigSepL.bigSepL_sep_eqv.1.trans (BI.sep_mono_left ?_)
    exact BI.BigSepL.bigSepL_pure_intro.trans (BI.pure_mono fun h B hB =>
      let ⟨k, hk⟩ := List.mem_iff_getElem?.mp hB; h k B hk)
  icases hmono $$ Habs with ⟨%habs_bound, Habs'⟩
  isplitl []
  · ipureintro; exact ⟨sym_bound_of_stateSymWT hwf.symWT, habs_bound⟩
  · iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin
    · iexists edges; isplitl []; · ipureintro; exact hp
      · iframe Henv Habs' Hpool Hsym

theorem OwnStateNestedBaseFrameAt.restrictToState {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω : State} {ρ : SemEnv Eff} {S_sym_ext : SymCtx} (hwf : NestedReorgBaseWF Ω ρ) :
    OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF Ω (ρ.restrictToState Ω)⌝ ∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω (ρ.restrictToState Ω) S_sym_ext := by
  iintro Hfr
  icases OwnStateNestedBaseFrameAt.elim_drv $$ Hfr with
    ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
  ihave Hown' : OwnStateNested γt E L S_ctx S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool
      qTargets ls_pool L_ext S_ext Ω (ρ.restrictToState Ω) $$ [Hown]
  · iapply (OwnStateNested.congr_env
      (fun _ hnf => SemEnv.getVar_restrictToState_sym Ω ρ (Classical.not_not.mp hnf))
      (fun _ _ hid hnb => SemEnv.getVar_restrictToState_ident Ω ρ hid hnb)
      (fun A hA => by
        cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact SemEnv.getBack_restrictToState_of_unique Ω ρ hA (hwf.wf.allUniqueAbs.uniqueAbsAt A.absId) hs
        · exact SemEnv.getBack_restrictToState_isSome Ω ρ hA))
    iexact Hown
  ihave Hfr' := (OwnStateNestedBaseFrameAt.mk_drv hpin) $$ Hown'
  iapply (NestedReorgBaseWF.of_frame_and_abs hwf.wf hwf.uniqueLoanShr hwf.loanShrClean
    (Or.inr hwf.envBorrowsHaveLoan) hwf.sharedLoansBorrowsHaveLoan
    (fun σ τ ⟨A, hA, w, hw, hct⟩ => by
      have hnf : ¬ Ω.FreshSym σ := fun hfr =>
        hfr (Or.inr ⟨A, hA, by
          simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inl ⟨w, hw, val_containsSym_of_valContainsSymWithTy_drv hct⟩⟩)
      rw [SemEnv.getVar_restrictToState_sym Ω ρ (Classical.not_not.mp hnf)]
      exact hwf.symWT σ τ (Or.inr ⟨A, hA, w, hw, hct⟩))
    hwf.projWF hwf.waitsOnWF hwf.pendingProjWF hwf.pendingProjSlotWF hwf.absNoNestedRef hwf.staticRegionsWF) $$ Hfr'

private theorem stmt_val_containsSym_of_stripLoans_sym_drv {σ : SymId} {τ : LLBCSharp.Ty} :
    ∀ (v : Val), v.stripLoans = .sym σ τ → v.containsSym σ = Bool.true
  | .loanShr _ w, h => by simp only [Val.stripLoans] at h; simpa [Val.containsSym] using stmt_val_containsSym_of_stripLoans_sym_drv w h
  | .sym σ' τ', h => by simp only [Val.stripLoans, Val.sym.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp [Val.containsSym]
  | .lit _, h | .rawPtr _ _ _, h | .pair _ _, h | .left _ _, h | .right _ _, h | .bot _, h | .loanMut _ _, h
  | .borrowMut _ _, h | .borrowShr _ _, h | .borrowRes _ _, h | .symB _ _, h | .ignored _, h => by
    simp [Val.stripLoans] at h

private theorem valMatchesLLBCShr_stripLoans_sym_drv' {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {u : Val} {u_pl : LLBC.Val} {hu : DataVal}
    {σ : SymId} {τ : LLBCSharp.Ty}
    (hm : ValMatchesLLBCShr L S ρ u u_pl hu S_sym) (hstrip : u.stripLoans = .sym σ τ) :
    ρ.lookup? (.sym σ) = some hu := by
  induction u generalizing u_pl with
  | sym σ' τ' => simp only [Val.stripLoans, Val.sym.injEq] at hstrip; rcases hstrip with ⟨rfl, rfl⟩; exact hm.1
  | loanShr _ w ih => simp only [Val.stripLoans] at hstrip; exact ih hm.2 hstrip
  | _ => simp [Val.stripLoans] at hstrip

private theorem valMatchesLLBCOwn_stripLoans_sym_drv' {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {u : Val} {u_pl : LLBC.Val} {hu : DataVal}
    {σ : SymId} {τ : LLBCSharp.Ty}
    (hm : ValMatchesLLBCOwn L S ρ u u_pl hu S_sym) (hstrip : u.stripLoans = .sym σ τ) :
    ρ.lookup? (.sym σ) = some hu := by
  induction u generalizing u_pl with
  | sym σ' τ' => simp only [Val.stripLoans, Val.sym.injEq] at hstrip; rcases hstrip with ⟨rfl, rfl⟩; exact hm.1
  | loanShr _ _ _ => simp only [Val.stripLoans] at hstrip; exact valMatchesLLBCShr_stripLoans_sym_drv' hm.2 hstrip
  | _ => simp [Val.stripLoans] at hstrip

private theorem stmt_matchSum_sym_translate_drv {Eff : LeanDev.ITree.Effect}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {Ω : State} {ρ : SemEnv Eff}
    {p : Place} {v : Val} {σ : SymId} {τ : LLBCSharp.Ty} {hu : DataVal}
    (hrd : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ τ)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (hrf : ReadRootFacts L S S_sym ρ.vars Ω p.rootVar)
    (hρσ : ρ.getVar (.sym σ) = some hu) :
    translatePlaceITree Ω p ρ = LeanDev.ITree.ITree.ret hu := by
  cases hrd with | @mk h hr hl hsz =>
  obtain ⟨v_root, u_root, hv_root, hroot, hρ_root, hm_root, hval⟩ := hrf
  have hnb : v.stripLoans.isBot = Bool.false := by rw [hsym]; rfl
  have hnm : ∀ ℓ τ', v.stripLoans ≠ .loanMut ℓ τ' := by rw [hsym]; intro _ _ hx; cases hx
  obtain ⟨u_tr, hu_tr, hm_tr, hwp⟩ := translatePlace_of_valMatches
    (EnvStepRel.refl Ω) (fun _ => rfl) hall huniq hall huniq (fun _ _ => rfl) hval hr hl hnb hnm
    hroot (hρ_root (ResolvePlace.root_isBot_false hr hl hnb hroot)) hm_root
  have hlu : ρ.getVar (.sym σ) = some hu_tr := by
    by_cases hsh : (holeToValHole h).insideSharedValue = Bool.true
    · simp only [hsh, ↓reduceIte] at hm_tr; exact valMatchesLLBCShr_stripLoans_sym_drv' hm_tr hsym
    · simp only [hsh] at hm_tr; exact valMatchesLLBCOwn_stripLoans_sym_drv' hm_tr hsym
  cases hlu.symm.trans hρσ; exact hwp

private theorem absSymWT_substSym_left_drv {Eff : LeanDev.ITree.Effect} {Ω : State} {ρ : SemEnv Eff}
    {σ σ₀ : SymId} {τ₀ τ₁ : Ty} {dv₀ : DataVal}
    (hsym_wt : StateSymWT Ω ρ) (hρ : ρ.getVar (.sym σ) = some (.inl dv₀))
    (hfr : Ω.FreshSym σ₀) (hty : StateHasSymTy Ω σ (τ₀.sum τ₁)) :
    ∀ σ' τ', (∃ A ∈ (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)).abs, ∃ u ∈ A.vals,
        valContainsSymWithTy u σ' τ' = Bool.true) →
      ∃ hv, (ρ.setVar (.sym σ₀) dv₀).getVar (.sym σ') = some hv ∧
        DataValHasTy hv (eraseTyData τ') := by
  rintro σ' τ' ⟨A', hA', u', hu', hct⟩
  obtain ⟨A, hA, u, hu, _, rfl⟩ := State.mem_substSym_abs_vals hA' hu'
  rcases pw_valContainsSymWithTy_substSym hct with hct' | ⟨⟨τ'', hσ⟩, hw⟩
  · have hne : VarKey.sym σ' ≠ VarKey.sym σ₀ := pw_ne_of_abs_contains_fresh hA hu hct' hfr
    rw [SemEnv.getVar_setVar, ite_eq_right hne]
    exact hsym_wt σ' τ' (Or.inr ⟨A, hA, u, hu, hct'⟩)
  · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hτ : τ'' = τ₀.sum τ₁ :=
      hty.2 A hA u hu τ'' (pw_mem_valAllSymTys_iff_valContainsSymWithTy.mpr hσ)
    subst hτ
    obtain ⟨hv, hlk, htyv⟩ := hsym_wt σ _ (Or.inr ⟨A, hA, u, hu, hσ⟩)
    rw [hρ] at hlk; cases hlk
    simp only [eraseTyData] at htyv
    cases htyv with | inl h => exact ⟨dv₀, by simp [SemEnv.getVar, SemEnv.setVar], h⟩

private theorem absSymWT_substSym_right_drv {Eff : LeanDev.ITree.Effect} {Ω : State} {ρ : SemEnv Eff}
    {σ σ₁ : SymId} {τ₀ τ₁ : Ty} {dv₁ : DataVal}
    (hsym_wt : StateSymWT Ω ρ) (hρ : ρ.getVar (.sym σ) = some (.inr dv₁))
    (hfr : Ω.FreshSym σ₁) (hty : StateHasSymTy Ω σ (τ₀.sum τ₁)) :
    ∀ σ' τ', (∃ A ∈ (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)).abs, ∃ u ∈ A.vals,
        valContainsSymWithTy u σ' τ' = Bool.true) →
      ∃ hv, (ρ.setVar (.sym σ₁) dv₁).getVar (.sym σ') = some hv ∧
        DataValHasTy hv (eraseTyData τ') := by
  rintro σ' τ' ⟨A', hA', u', hu', hct⟩
  obtain ⟨A, hA, u, hu, _, rfl⟩ := State.mem_substSym_abs_vals hA' hu'
  rcases pw_valContainsSymWithTy_substSym hct with hct' | ⟨⟨τ'', hσ⟩, hw⟩
  · have hne : VarKey.sym σ' ≠ VarKey.sym σ₁ := pw_ne_of_abs_contains_fresh hA hu hct' hfr
    rw [SemEnv.getVar_setVar, ite_eq_right hne]
    exact hsym_wt σ' τ' (Or.inr ⟨A, hA, u, hu, hct'⟩)
  · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hτ : τ'' = τ₀.sum τ₁ :=
      hty.2 A hA u hu τ'' (pw_mem_valAllSymTys_iff_valContainsSymWithTy.mpr hσ)
    subst hτ
    obtain ⟨hv, hlk, htyv⟩ := hsym_wt σ _ (Or.inr ⟨A, hA, u, hu, hσ⟩)
    rw [hρ] at hlk; cases hlk
    simp only [eraseTyData] at htyv
    cases htyv with | inr h => exact ⟨dv₁, by simp [SemEnv.getVar, SemEnv.setVar], h⟩

private def countSymNonBDrv (σ : SymId) : Val → Nat
  | .sym σ' _ => if σ == σ' then 1 else 0
  | .pair v₀ v₁ => countSymNonBDrv σ v₀ + countSymNonBDrv σ v₁
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => countSymNonBDrv σ v
  | _ => 0

private def countSymBDrv (σ : SymId) : Val → Nat
  | .symB σ' _ => if σ == σ' then 1 else 0
  | .pair v₀ v₁ => countSymBDrv σ v₀ + countSymBDrv σ v₁
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => countSymBDrv σ v
  | _ => 0

private theorem countSym_eq_sum_drv (σ : SymId) : ∀ v : Val, v.countSym σ = countSymNonBDrv σ v + countSymBDrv σ v
  | .sym _ _ => by simp [Val.countSym, countSymNonBDrv, countSymBDrv]
  | .symB _ _ => by simp [Val.countSym, countSymNonBDrv, countSymBDrv]
  | .pair v₀ v₁ => by simp only [Val.countSym, countSymNonBDrv, countSymBDrv, countSym_eq_sum_drv σ v₀, countSym_eq_sum_drv σ v₁]; omega
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => countSym_eq_sum_drv σ v
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => rfl

private theorem valContainsSymB_iff_countSymBDrv_pos (σ : SymId) : ∀ v : Val,
    valContainsSymB σ v = Bool.true ↔ 0 < countSymBDrv σ v
  | .symB σ' _ => by by_cases h : σ = σ' <;> simp [valContainsSymB, countSymBDrv, h]
  | .pair v₀ v₁ => by
    simp only [valContainsSymB, Bool.or_eq_true, countSymBDrv, valContainsSymB_iff_countSymBDrv_pos σ v₀,
      valContainsSymB_iff_countSymBDrv_pos σ v₁]
    omega
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valContainsSymB_iff_countSymBDrv_pos σ v
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => by
    simp [valContainsSymB, countSymBDrv]

private theorem not_mem_stateValSymBs_of_readPlace_sym_drv {Ω : State} {p : Place} {v : Val}
    {σ : SymId} {τ : Ty} (hΩ : PartialStateWF Ω) (hrd : ReadPlace Ω .imm p v)
    (hsym : v.stripLoans = .sym σ τ) : σ ∉ stateValSymBs Ω := by
  cases hrd with | @mk h _ hl _ =>
  have hv_nonB : ∀ u : Val, u.stripLoans = .sym σ τ → 1 ≤ countSymNonBDrv σ u := by
    intro u hu; induction u with
    | sym σ' τ' => simp only [Val.stripLoans, Val.sym.injEq] at hu; rcases hu with ⟨rfl, rfl⟩; simp [countSymNonBDrv]
    | loanShr _ u ih => exact ih hu
    | _ => simp [Val.stripLoans] at hu
  have hnb_pos : 1 ≤ countSymNonBDrv σ v := hv_nonB v hsym
  have hlookup_root : ∀ (h₁ : Hole) (u₁ : Val), Ω.lookup h₁ = some u₁ →
      ∃ w_r, ((∃ id, Ω id = some w_r) ∨ (∃ A ∈ Ω.abs, w_r ∈ A.vals)) ∧
        countSymNonBDrv σ u₁ ≤ countSymNonBDrv σ w_r := by
    intro h₁ u₁ hl₁
    induction h₁ generalizing u₁ with
    | id i => exact ⟨u₁, .inl ⟨i, hl₁⟩, Nat.le_refl _⟩
    | abs a idx =>
      dsimp only [State.lookup] at hl₁; cases hf : Ω.findAbs? a with
      | none => rw [hf] at hl₁; cases hl₁
      | some A => rw [hf] at hl₁; exact ⟨u₁, .inr ⟨A, List.mem_of_find?_eq_some hf, List.mem_of_getElem? hl₁⟩, Nat.le_refl _⟩
    | step h₁' δ ih =>
      cases δ <;> dsimp only [State.lookup] at hl₁ <;> cases hp : Ω.lookup h₁' with
      | none => rw [hp] at hl₁; cases hl₁
      | some par =>
        rw [hp] at hl₁; obtain ⟨w_r, hw_root, hle_p⟩ := ih _ hp
        have hstep : countSymNonBDrv σ u₁ ≤ countSymNonBDrv σ par := by
          cases par <;> simp only [Option.some.injEq, reduceCtorEq] at hl₁ <;> try contradiction
          all_goals subst hl₁; simp only [countSymNonBDrv]; omega
        exact ⟨w_r, hw_root, Nat.le_trans hstep hle_p⟩
  obtain ⟨w_r₀, hw_r₀, hle₀⟩ := hlookup_root h v hl
  have hcb_w0 : countSymBDrv σ w_r₀ = 0 := by
    have hle1 : w_r₀.countSym σ ≤ 1 := by
      have ha := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
      rcases hw_r₀ with ⟨id₀, hg₀⟩ | ⟨A₀, hA₀, hw₀⟩
      · exact ha.1 id₀ w_r₀ hg₀
      · exact Nat.le_trans (pw_le_listSumCnt_of_mem hw₀) (Nat.le_trans (pw_le_absSumCnt_of_mem hA₀) ha.2.2.1)
    rw [countSym_eq_sum_drv] at hle1; omega
  have hw0_pos : 1 ≤ w_r₀.countSym σ := by rw [countSym_eq_sum_drv]; omega
  intro hm
  obtain ⟨ha1, ha2, ha3, ha4⟩ := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
  rcases mem_stateValSymBs_iff.mp hm with ⟨id₁, w₁, hg₁, hcb₁⟩ | ⟨A₁, hA₁, w₁, hw₁, hcb₁⟩
  · have hw1_pos : 1 ≤ w₁.countSym σ := by
      rw [countSym_eq_sum_drv]; have := (valContainsSymB_iff_countSymBDrv_pos σ w₁).mp hcb₁; omega
    rcases hw_r₀ with ⟨id₀, hg₀⟩ | ⟨A₀, hA₀, hw₀⟩
    · by_cases heq : id₀ = id₁
      · subst heq; rw [hg₀] at hg₁; cases hg₁
        have := (valContainsSymB_iff_countSymBDrv_pos σ w_r₀).mp hcb₁; omega
      · exact absurd (ha2 id₀ id₁ w_r₀ w₁ heq hg₀ hg₁ hw0_pos) (by omega)
    · exact ha4 ⟨⟨id₁, w₁, hg₁, hw1_pos⟩,
        Nat.le_trans hw0_pos (Nat.le_trans (pw_le_listSumCnt_of_mem hw₀) (Nat.le_trans (pw_le_absSumCnt_of_mem hA₀) (Nat.le_refl _)))⟩
  · have hw1_pos : 1 ≤ w₁.countSym σ := by
      rw [countSym_eq_sum_drv]; have := (valContainsSymB_iff_countSymBDrv_pos σ w₁).mp hcb₁; omega
    rcases hw_r₀ with ⟨id₀, hg₀⟩ | ⟨A₀, hA₀, hw₀⟩
    · exact ha4 ⟨⟨id₀, w_r₀, hg₀, hw0_pos⟩,
        Nat.le_trans hw1_pos (Nat.le_trans (pw_le_listSumCnt_of_mem hw₁) (Nat.le_trans (pw_le_absSumCnt_of_mem hA₁) (Nat.le_refl _)))⟩
    · have heqw := pw_absSumCnt_eq_of_pos ha3 hA₀ hw₀ hA₁ hw₁ hw0_pos hw1_pos
      rw [heqw] at hcb_w0; have := (valContainsSymB_iff_countSymBDrv_pos σ w₁).mp hcb₁; omega

private theorem lwp_matchSum_tag_nested_sound {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset} {env : PL.Iris.VarEnv}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId} {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {p : Place} {v : Val} (isLeft : Bool) {v' : Val}
    {τ : LLBCSharp.Ty} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hrd : ReadPlace Ω .imm p v) (htag : v.stripLoans = if isLeft then .left v' τ else .right v' τ)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr) (henv : EnvMatchesBMap bMap env) :
    OwnStateNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (OwnStateNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
        LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (if isLeft then s₀ else s₁)) s E Φ) -∗
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (.matchSum (ofSymbolicPlace p) s₀ s₁)) s E Φ := by
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at htag ⊢
  all_goals
    iintro Hst Hcont
    rw [LLBC.Iris.toRuntimeStmt_matchSum,
      show (((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1).ite
          (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)) =
        (PL.Iris.EctxItem.ite (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)).fillItem
          ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1) from rfl]
    iapply LLBC.Iris.lwp_bind_fillItem; iapply LLBC.Iris.ltwp_to_lwp
    rw [show (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1 =
        (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) from rfl]
    iapply LLBC.Iris.ltwp_bind_fillItem
    iapply (ltwp_readPlace_focus_nested_cps hrd hall huniq henv) $$ Hst
    iintro %a _ Hfoc; dsimp only [PL.Iris.EctxItem.fillItem]
    icases Hfoc with (⟨%loc, %dq, %v_loc, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Hha, Hpt, Hclose⟩ |
      ⟨%ℓ, %q, %a_r, %u_pl, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Haddr, #Hsha, Hshr, Hclose⟩)
    all_goals rw [htag] at hm; rcases hm with ⟨w_llbc, τ', hv₀, rfl, _, rfl, _⟩
  · iapply (LLBC.Iris.ltwp_sum_tag_right hlu hns) $$ Hha Hpt
    iintro Hpt; iapply (lwp_ite_true_drv (n := 1) (by decide)); imodintro
    iapply Hcont; iapply Hclose $$ Hpt
  · iapply (LLBC.Iris.ltwp_shr_sum_tag_right hlu hns) $$ Haddr Hsha Hshr
    iintro Hshr; iapply (lwp_ite_true_drv (n := 1) (by decide)); imodintro
    iapply Hcont; iapply Hclose $$ Hshr
  · iapply (LLBC.Iris.ltwp_sum_tag_left hlu hns) $$ Hha Hpt
    iintro Hpt; iapply lwp_ite_false_drv; imodintro
    iapply Hcont; iapply Hclose $$ Hpt
  · iapply (LLBC.Iris.ltwp_shr_sum_tag_left hlu hns) $$ Haddr Hsha Hshr
    iintro Hshr; iapply lwp_ite_false_drv; imodintro
    iapply Hcont; iapply Hclose $$ Hshr

private theorem lwp_matchSum_sym_nested_sound {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset} {env : PL.Iris.VarEnv}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId} {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {p : Place} {v : Val}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : LLBCSharp.Ty} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hrd : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (τ₀.sum τ₁))
    (hfr₀ : Ω.FreshSym σ₀) (hfr₁ : Ω.FreshSym σ₁) (hsym_ty : StateHasSymTy Ω σ (τ₀.sum τ₁))
    (hnsymB : σ ∉ stateValSymBs Ω) (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr) (henv : EnvMatchesBMap bMap env) :
    OwnStateNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      ((∀ (dv₀ : DataVal),
        ⌜ρ.getVar (.sym σ) = some (.inl dv₀) ∧
          translatePlaceITree Ω p ρ = LeanDev.ITree.ITree.ret (.inl dv₀)⌝ -∗
        OwnStateNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) (ρ.setVar (.sym σ₀) dv₀) -∗
        LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env s₀) s E Φ) ∧
      (∀ (dv₁ : DataVal),
        ⌜ρ.getVar (.sym σ) = some (.inr dv₁) ∧
          translatePlaceITree Ω p ρ = LeanDev.ITree.ITree.ret (.inr dv₁)⌝ -∗
        OwnStateNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)) (ρ.setVar (.sym σ₁) dv₁) -∗
        LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env s₁) s E Φ)) -∗
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (.matchSum (ofSymbolicPlace p) s₀ s₁)) s E Φ := by
  have hnotfr : ¬ Ω.FreshSym σ := by
    cases hrd with | @mk h _ hl _ =>
    exact fun hfr => hfr (EnvStateITree.containsSym_of_lookup hl (stmt_val_containsSym_of_stripLoans_sym_drv v hsym))
  have hne₀ : σ ≠ σ₀ := fun heq => hnotfr (heq ▸ hfr₀)
  have hne₁ : σ ≠ σ₁ := fun heq => hnotfr (heq ▸ hfr₁)
  iintro Hst Hcont
  rw [LLBC.Iris.toRuntimeStmt_matchSum,
    show (((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1).ite
        (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)) =
      (PL.Iris.EctxItem.ite (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)).fillItem
        ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1) from rfl]
  iapply LLBC.Iris.lwp_bind_fillItem; iapply LLBC.Iris.ltwp_to_lwp
  rw [show (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1 =
      (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) from rfl]
  iapply LLBC.Iris.ltwp_bind_fillItem
  iapply (ltwp_readPlace_focus_nested_cps hrd hall huniq henv) $$ Hst
  iintro %a %hrf Hfoc; dsimp only [PL.Iris.EctxItem.fillItem]
  ihave Hk : (∀ dv₀, ⌜ρ.getVar (.sym σ) = some (.inl dv₀)⌝ -∗
      OwnStateNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗ LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env s₀) s E Φ) ∧
    (∀ dv₁, ⌜ρ.getVar (.sym σ) = some (.inr dv₁)⌝ -∗
      OwnStateNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗ LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env s₁) s E Φ) $$ [Hcont]
  · isplit
    · iintro %dv₀ %hρσ Hst'; icases Hcont with ⟨Hcont₀, -⟩
      ihave Hst_l := (OwnStateNested.substSym_sum_left hρσ hfr₀ hne₀ hsym_ty hnsymB) $$ Hst'
      iapply Hcont₀ $$ %dv₀ [] Hst_l
      ipureintro; exact ⟨hρσ, stmt_matchSum_sym_translate_drv hrd hsym hall huniq hrf hρσ⟩
    · iintro %dv₁ %hρσ Hst'; icases Hcont with ⟨-, Hcont₁⟩
      ihave Hst_r := (OwnStateNested.substSym_sum_right hρσ hfr₁ hne₁ hsym_ty hnsymB) $$ Hst'
      iapply Hcont₁ $$ %dv₁ [] Hst_r
      ipureintro; exact ⟨hρσ, stmt_matchSum_sym_translate_drv hrd hsym hall huniq hrf hρσ⟩
  icases Hfoc with (⟨%loc, %dq, %v_loc, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Hha, Hpt, Hclose⟩ |
    ⟨%ℓ, %q, %a_r, %u_pl, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Haddr, #Hsha, Hshr, Hclose⟩)
  · rw [hsym] at hm; rcases hm with ⟨hρσ, hpt, _⟩
    rcases OwnPlainValTy.inv_sum hpt with
      ⟨u_llbc₀, τ₁_llbc, dv₀, rfl, rfl, _, _, _⟩ | ⟨u_llbc₁, τ₀_llbc, dv₁, rfl, rfl, _, _, _⟩
    · iapply (LLBC.Iris.ltwp_sum_tag_left hlu hns) $$ Hha Hpt
      iintro Hpt; iapply lwp_ite_false_drv; imodintro; icases Hk with ⟨Hleft, -⟩
      iapply Hleft $$ %dv₀ %hρσ; iapply Hclose $$ Hpt
    · iapply (LLBC.Iris.ltwp_sum_tag_right hlu hns) $$ Hha Hpt
      iintro Hpt; iapply (lwp_ite_true_drv (n := 1) (by decide)); imodintro; icases Hk with ⟨-, Hright⟩
      iapply Hright $$ %dv₁ %hρσ; iapply Hclose $$ Hpt
  · rw [hsym] at hm; rcases hm with ⟨hρσ, hpt, _⟩
    rcases ShrPlainValTy.inv_sum hpt with
      ⟨u_llbc₀, τ₁_llbc, dv₀, rfl, rfl, _, _, _⟩ | ⟨u_llbc₁, τ₀_llbc, dv₁, rfl, rfl, _, _, _⟩
    · iapply (LLBC.Iris.ltwp_shr_sum_tag_left hlu hns) $$ Haddr Hsha Hshr
      iintro Hshr; iapply lwp_ite_false_drv; imodintro; icases Hk with ⟨Hleft, -⟩
      iapply Hleft $$ %dv₀ %hρσ; iapply Hclose $$ Hshr
    · iapply (LLBC.Iris.ltwp_shr_sum_tag_right hlu hns) $$ Haddr Hsha Hshr
      iintro Hshr; iapply (lwp_ite_true_drv (n := 1) (by decide)); imodintro; icases Hk with ⟨-, Hright⟩
      iapply Hright $$ %dv₁ %hρσ; iapply Hclose $$ Hshr

end NestedControlAndSubst

/-! ## Section 4: `BranchPostNested`, `StmtNestedHooks`, and `stmt_sound_nested_mutual` -/

section NestedDriver

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
variable {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

def BranchPostNested {R : Type} (CtxWF : NestedResCtx GF → Prop)
    (γt : LLBC.ThreadId) (E : CoPset) (bMap : Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : Loan → Option LLBC.Loan) (S_ext : ShrCtx) (S_sym_ext : SymCtx)
    (S : List (Outcome × State)) (K : List (ContITree Eff R))
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : R → IProp GF) (w : PL.Iris.RtVal) : IProp GF :=
  iprop((⌜w = .eff .abort⌝ ∗ Φ_fail.onAbort) ∨
    ∃ (i : Nat) (hi : i < S.length) (hk : i < K.length) (ρ' : SemEnv Eff) (ctx' : NestedResCtx GF),
      ⌜w = outcomeToRtVal (S[i]'hi).1 ∧
        NestedReorgBaseWF (S[i]'hi).2 ρ' ∧ CtxWF ctx'⌝ ∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' (S[i]'hi).2 ρ' S_sym_ext ∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail ((K[i]'hk) ρ') Ψ)

def StmtGoalNested {R : Type} (CtxWF : NestedResCtx GF → Prop)
    (γt : LLBC.ThreadId) (st : Iris.Stuckness) (E : CoPset)
    (prog : Prog) (fnEnv : FnEnv Eff) (env : PL.Iris.VarEnv)
    (bMap : Var → Option PL.BlockId) (qTargets : FracMap)
    (L_ext : Loan → Option LLBC.Loan) (S_ext : ShrCtx) (S_sym_ext : SymCtx)
    (Ω : State) (s : Stmt) (S : List (Outcome × State))
    (K : List (ContITree Eff R)) (e : ContITree Eff R) : IProp GF :=
  iprop(□ ProgFnSpecsNested (hlc := hlc) (GF := GF) (Eff := Eff) γt st E prog fnEnv -∗
    ∀ (ρ : SemEnv Eff) (ctx : NestedResCtx GF) (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : R → IProp GF),
      ⌜NestedReorgBaseWF Ω ρ ∧ CtxWF ctx⌝ -∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (e ρ) Ψ -∗
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (ofSymbolicStmt s)) st E
        (fun w => BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ w))

def ContGoalNested {R : Type} (CtxWF : NestedResCtx GF → Prop)
    (γt : LLBC.ThreadId) (st : Iris.Stuckness) (E : CoPset)
    (prog : Prog) (fnEnv : FnEnv Eff) (env : PL.Iris.VarEnv)
    (bMap : Var → Option PL.BlockId) (qTargets : FracMap)
    (L_ext : Loan → Option LLBC.Loan) (S_ext : ShrCtx) (S_sym_ext : SymCtx)
    (S₀ : List (Outcome × State)) (s₁ : Stmt)
    (S : List (Outcome × State)) (K K₀ : List (ContITree Eff R)) : IProp GF :=
  iprop(□ ProgFnSpecsNested (hlc := hlc) (GF := GF) (Eff := Eff) γt st E prog fnEnv -∗
    ∀ (i : Nat) (hi : i < S₀.length) (hk : i < K₀.length)
      (ρ : SemEnv Eff) (ctx : NestedResCtx GF) (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : R → IProp GF),
      ⌜NestedReorgBaseWF (S₀[i]'hi).2 ρ ∧ CtxWF ctx⌝ -∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx (S₀[i]'hi).2 ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail ((K₀[i]'hk) ρ) Ψ -∗
      match (S₀[i]'hi).1 with
      | .unit => LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (ofSymbolicStmt s₁)) st E
          (fun w => BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ w)
      | _ => BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ
          (outcomeToRtVal (S₀[i]'hi).1))

def LoopContGoalNested {R : Type} (CtxWF : NestedResCtx GF → Prop)
    (γt : LLBC.ThreadId) (st : Iris.Stuckness) (E : CoPset)
    (prog : Prog) (fnEnv : FnEnv Eff) (env : PL.Iris.VarEnv)
    (bMap : Var → Option PL.BlockId) (qTargets : FracMap)
    (L_ext : Loan → Option LLBC.Loan) (S_ext : ShrCtx) (S_sym_ext : SymCtx)
    (S_body : List (Outcome × State)) (s : Stmt)
    (S : List (Outcome × State)) (K K_exit : List (ContITree Eff R)) : IProp GF :=
  iprop(□ ProgFnSpecsNested (hlc := hlc) (GF := GF) (Eff := Eff) γt st E prog fnEnv -∗
    ∀ (i : Nat) (hi : i < S_body.length) (hk : i < K_exit.length)
      (ρ : SemEnv Eff) (ctx : NestedResCtx GF) (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : R → IProp GF),
      ⌜(S_body[i]'hi).1 ≠ .unit ∧
        NestedReorgBaseWF (S_body[i]'hi).2 ρ ∧ CtxWF ctx⌝ -∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx (S_body[i]'hi).2 ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail ((K_exit[i]'hk) ρ) Ψ -∗
      match (S_body[i]'hi).1 with
      | .brk 0 => BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ .unit
      | .brk (j + 1) => BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ (.eff (.brk j))
      | .cont 0 => LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (LLBC.Stmt.loop (ofSymbolicStmt s))) st E
          (fun w => BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ w)
      | .cont (j + 1) => BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ (.eff (.cont j))
      | .ret => BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ (.eff .ret)
      | .unit => iprop(False)
      | .panic => BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ (.eff .panic))

def ReorgNestedSoundProp (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (_hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Ω₀ Ω₁ : State} {k₁ k₀ : ContITree Eff R} {ctx : NestedResCtx GF} {ρ : SemEnv Eff}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF},
    ReorgITree Ω₀ Ω₁ k₁ k₀ → NestedReorgBaseWF Ω₀ ρ → CtxWF ctx →
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k₀ ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₁ ρ' ∧ CtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k₁ ρ') Φ)

def StateRelNestedSoundProp (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (_hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Ω_l Ω_r : State} {k_r k_l : ContITree Eff R} {ctx : NestedResCtx GF} {ρ : SemEnv Eff}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF},
    StateRelITree Ω_l Ω_r k_r k_l → NestedReorgBaseWF Ω_l ρ → CtxWF ctx →
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_l ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ CtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ)

def EvalAssignNestedSoundProp (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {prog : Prog} {fnEnv : FnEnv Eff} {env : PL.Iris.VarEnv}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {k : ContITree Eff R},
    ↑LLBC.Iris.syncN ⊆ E → EnvMatchesBMap bMap env →
    EvalRval .llbcSharp Ω rv v Ω' → ResolvePlace Ω' .mut p h → Ω'.lookup h = some v_p →
    v_p.canOverwriteInAssign = Bool.true → Ω'.update h v = some Ω'' → Ω'' (.unnamed u) = none →
    v_p.sizeof = p.ty.sizeof → v.sizeof = p.ty.sizeof → Ω.envTypesPreserved Ω' = Bool.true →
    EqUpToRegions (stateValTy Ω' v) p.ty →
    ((v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω' v_p) = eraseTyData p.ty) →
    (h.insideBorrowedValue = Bool.true → EqUpToRegions v.ty v_p.ty) →
    ⊢ StmtGoalNested (GF := GF) (Eff := Eff) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω (.assign p rv) [(.unit, Ω''.set (.unnamed u) v_p)] [k] (applyAssignITree Ω p rv v v_p u k)

def CallNestedSoundProp (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) (prog : Prog) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {fnEnv : FnEnv Eff} {env : PL.Iris.VarEnv}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName} {args : List Operand}
    {onUnwind : Stmt} {fd : FunDecl}
    {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed} {k : ContITree Eff R},
    ↑LLBC.Iris.syncN ⊆ E → (∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup) → EnvMatchesBMap bMap env →
    prog.findFun? fnName = some fd → EvalArgs .llbcSharp Ω₀ args argVals Ω_n →
    InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out →
    Ω_abs = Ω_n.pushAbsList As → ResolvePlace Ω_abs .mut dest h → Ω_abs.lookup h = some v_p →
    v_p.canOverwriteInAssign = Bool.true → Ω_abs.update h v_out = some Ω' → Ω' (.unnamed u) = none →
    v_p.sizeof = dest.ty.sizeof → v_out.sizeof = dest.ty.sizeof → Ω₀.envTypesPreserved Ω_n = Bool.true →
    (∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions) →
    EqUpToRegions (stateValTy Ω_abs v_out) dest.ty →
    ((v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω_abs v_p) = eraseTyData dest.ty) →
    (h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty) →
    (As.filter (!·.isStatic)).map RegionAbs.childOutTys = fd.callExpectedChildTys →
    (∀ A ∈ As, A.noPureShr =
      (if A.isStatic then Bool.false
       else if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
       else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))) →
    fd.outlives = [] →
    ⊢ StmtGoalNested (GF := GF) (Eff := Eff) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω₀ (.call dest fnName args onUnwind) [(.unit, Ω'.set (.unnamed u) v_p)] [k]
        (applyCallSymbolicITree fnEnv Ω₀ dest fnName args fd As v_out v_p u k)

def CallDagSoundProp (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) (prog : Prog) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {fnEnv : FnEnv Eff} {env : PL.Iris.VarEnv}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName} {args : List Operand}
    {onUnwind : Stmt} {fd : FunDecl}
    {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed} {k : ContITree Eff R},
    ↑LLBC.Iris.syncN ⊆ E → (∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup) → EnvMatchesBMap bMap env →
    prog.findFun? fnName = some fd → EvalArgs .llbcSharp Ω₀ args argVals Ω_n →
    InstSigDag Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As v_out →
    Ω_abs = Ω_n.pushAbsList As → ResolvePlace Ω_abs .mut dest h → Ω_abs.lookup h = some v_p →
    v_p.canOverwriteInAssign = Bool.true → Ω_abs.update h v_out = some Ω' → Ω' (.unnamed u) = none →
    v_p.sizeof = dest.ty.sizeof → v_out.sizeof = dest.ty.sizeof → Ω₀.envTypesPreserved Ω_n = Bool.true →
    (∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions) →
    EqUpToRegions (stateValTy Ω_abs v_out) dest.ty →
    ((v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω_abs v_p) = eraseTyData dest.ty) →
    (h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty) →
    (As.filter (!·.isStatic)).map RegionAbs.childOutTys = fd.callExpectedChildTysDag →
    (As.filter (!·.isStatic)).map (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDag →
    (∀ A ∈ As, A.noPureShr = (if A.isStatic then Bool.false else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))) →
    ⊢ StmtGoalNested (GF := GF) (Eff := Eff) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω₀ (.call dest fnName args onUnwind) [(.unit, Ω'.set (.unnamed u) v_p)] [k]
        (applyCallSymbolicDagITree fnEnv Ω₀ dest fnName args fd As v_out v_p u k)

def CallNestedWithPanicSoundProp (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) (prog : Prog) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {fnEnv : FnEnv Eff} {env : PL.Iris.VarEnv}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName} {args : List Operand}
    {onUnwind : Stmt} {fd : FunDecl}
    {argVals : List Val} {As_ok As_panic : List RegionAbs} {v_out v_p : Val}
    {h : Hole} {u : Unnamed} {S_unw : List (Outcome × State)}
    {K_unw : List (ContITree Eff R)} {k_ok k_unw : ContITree Eff R},
    ↑LLBC.Iris.syncN ⊆ E → (∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup) → EnvMatchesBMap bMap env →
    prog.findFun? fnName = some fd → EvalArgs .llbcSharp Ω₀ args argVals Ω_n →
    InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As_ok v_out →
    Ω_abs = Ω_n.pushAbsList As_ok → ResolvePlace Ω_abs .mut dest h → Ω_abs.lookup h = some v_p →
    v_p.canOverwriteInAssign = Bool.true → Ω_abs.update h v_out = some Ω' → Ω' (.unnamed u) = none →
    v_p.sizeof = dest.ty.sizeof → v_out.sizeof = dest.ty.sizeof → Ω₀.envTypesPreserved Ω_n = Bool.true →
    (∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions) →
    EqUpToRegions (stateValTy Ω_abs v_out) dest.ty →
    ((v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω_abs v_p) = eraseTyData dest.ty) →
    (h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty) →
    (As_ok.filter (!·.isStatic)).map RegionAbs.childOutTys = fd.callExpectedChildTys →
    (∀ A ∈ As_ok, A.noPureShr =
      (if A.isStatic then Bool.false
       else if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
       else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))) →
    fd.outlives = [] →
    InstSigPanic Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As_panic →
    As_panic.map RegionAbs.childOutTys = fd.callExpectedChildTysPanic →
    (∀ A ∈ As_panic, A.noPureShr =
      (if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
       else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))) →
    SymEvalStmtITree prog fnEnv (Ω_n.pushAbsList As_panic) onUnwind S_unw K_unw k_unw →
    (⊢ StmtGoalNested (GF := GF) (Eff := Eff) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω_n.pushAbsList As_panic) onUnwind S_unw K_unw k_unw) →
    ⊢ StmtGoalNested (GF := GF) (Eff := Eff) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω₀ (.call dest fnName args onUnwind) ((.unit, Ω'.set (.unnamed u) v_p) :: S_unw) (k_ok :: K_unw)
        (applyCallSymbolicWithPanicITree fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw)

def CallDagWithPanicSoundProp (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) (prog : Prog) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {fnEnv : FnEnv Eff} {env : PL.Iris.VarEnv}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName} {args : List Operand}
    {onUnwind : Stmt} {fd : FunDecl}
    {argVals : List Val} {As_ok As_panic : List RegionAbs} {v_out v_p : Val}
    {h : Hole} {u : Unnamed} {S_unw : List (Outcome × State)}
    {K_unw : List (ContITree Eff R)} {k_ok k_unw : ContITree Eff R},
    ↑LLBC.Iris.syncN ⊆ E → (∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup) → EnvMatchesBMap bMap env →
    prog.findFun? fnName = some fd → EvalArgs .llbcSharp Ω₀ args argVals Ω_n →
    InstSigDag Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As_ok v_out →
    Ω_abs = Ω_n.pushAbsList As_ok → ResolvePlace Ω_abs .mut dest h → Ω_abs.lookup h = some v_p →
    v_p.canOverwriteInAssign = Bool.true → Ω_abs.update h v_out = some Ω' → Ω' (.unnamed u) = none →
    v_p.sizeof = dest.ty.sizeof → v_out.sizeof = dest.ty.sizeof → Ω₀.envTypesPreserved Ω_n = Bool.true →
    (∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions) →
    EqUpToRegions (stateValTy Ω_abs v_out) dest.ty →
    ((v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω_abs v_p) = eraseTyData dest.ty) →
    (h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty) →
    (As_ok.filter (!·.isStatic)).map RegionAbs.childOutTys = fd.callExpectedChildTysDag →
    (As_ok.filter (!·.isStatic)).map (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDag →
    (∀ A ∈ As_ok, A.noPureShr = (if A.isStatic then Bool.false else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))) →
    InstSigDagPanic Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As_panic →
    As_panic.map RegionAbs.childOutTys = fd.callExpectedChildTysDagPanic →
    As_panic.map (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDagPanic →
    (∀ A ∈ As_panic, A.noPureShr = (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) →
    SymEvalStmtITree prog fnEnv (Ω_n.pushAbsList As_panic) onUnwind S_unw K_unw k_unw →
    (⊢ StmtGoalNested (GF := GF) (Eff := Eff) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω_n.pushAbsList As_panic) onUnwind S_unw K_unw k_unw) →
    ⊢ StmtGoalNested (GF := GF) (Eff := Eff) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω₀ (.call dest fnName args onUnwind) ((.unit, Ω'.set (.unnamed u) v_p) :: S_unw) (k_ok :: K_unw)
        (applyCallSymbolicDagWithPanicITree fnEnv Ω₀ dest fnName args fd As_ok As_panic v_out v_p u k_ok k_unw)

def ExpandSymSumNestedSoundProp (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {prog : Prog} {fnEnv : FnEnv Eff} {env : PL.Iris.VarEnv}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω_mid₀ Ω_mid₁ : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {s : Stmt} {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List (ContITree Eff R)} {k₀ k₁ : ContITree Eff R},
    ↑LLBC.Iris.syncN ⊆ E → EnvMatchesBMap bMap env →
    Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)) → Ω.FreshSym σ₀ → Ω.FreshSym σ₁ →
    Ω.update h (.left (Val.mkSym σ₀ τ₀) τ₁) = some Ω_mid₀ →
    Ω.update h (.right (Val.mkSym σ₁ τ₁) τ₀) = some Ω_mid₁ →
    h.UniqueAbsIn Ω → (h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) →
    SymEvalStmtITree prog fnEnv (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) s S₀ K₀ k₀ →
    SymEvalStmtITree prog fnEnv (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) s S₁ K₁ k₁ →
    (⊢ StmtGoalNested (GF := GF) (Eff := Eff) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) s S₀ K₀ k₀) →
    (⊢ StmtGoalNested (GF := GF) (Eff := Eff) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) s S₁ K₁ k₁) →
    ⊢ StmtGoalNested (GF := GF) (Eff := Eff) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω s (S₀ ++ S₁) (K₀ ++ K₁) (applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁)

structure StmtNestedHooks (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) (prog : Prog) : Prop where
  reorg : ReorgNestedSoundProp GF Eff CtxWF
  stateRel : StateRelNestedSoundProp GF Eff CtxWF
  assign : EvalAssignNestedSoundProp GF Eff CtxWF
  call : CallNestedSoundProp GF Eff CtxWF prog
  callDagSound : CallDagSoundProp GF Eff CtxWF prog
  callWithPanic : CallNestedWithPanicSoundProp GF Eff CtxWF prog
  callDagWithPanic : CallDagWithPanicSoundProp GF Eff CtxWF prog
  expandSum : ExpandSymSumNestedSoundProp GF Eff CtxWF

private theorem BranchPostNested.mono_append_left {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {S₁ S₂ : List (Outcome × State)} {K₁ K₂ : List (ContITree Eff R)}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF} {w : PL.Iris.RtVal} :
    BranchPostNested (GF := GF) CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S₁ K₁ Φ_fail Ψ w ⊢
      BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext (S₁ ++ S₂) (K₁ ++ K₂) Φ_fail Ψ w := by
  unfold BranchPostNested
  iintro (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk, %ρ', %ctx', ⟨%hw, %hwf, %hctx⟩, Hfr, Hwp⟩)
  · ileft; isplitl []; · ipureintro; exact hw
    · iexact HΨ
  · iright
    have hi' : i < (S₁ ++ S₂).length := by simp only [List.length_append]; omega
    have hk' : i < (K₁ ++ K₂).length := by simp only [List.length_append]; omega
    iexists i, hi', hk', ρ', ctx'
    simp only [List.getElem_append_left hi, List.getElem_append_left hk]
    isplitl []; · ipureintro; exact ⟨hw, hwf, hctx⟩
    · iframe Hfr Hwp

private theorem BranchPostNested.mono_append_right {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {S₁ S₂ : List (Outcome × State)} {K₁ K₂ : List (ContITree Eff R)}
    (hlen : S₁.length = K₁.length)
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF} {w : PL.Iris.RtVal} :
    BranchPostNested (GF := GF) CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S₂ K₂ Φ_fail Ψ w ⊢
      BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext (S₁ ++ S₂) (K₁ ++ K₂) Φ_fail Ψ w := by
  unfold BranchPostNested
  iintro (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk, %ρ', %ctx', ⟨%hw, %hwf, %hctx⟩, Hfr, Hwp⟩)
  · ileft; isplitl []; · ipureintro; exact hw
    · iexact HΨ
  · iright
    have hi' : S₁.length + i < (S₁ ++ S₂).length := by simp only [List.length_append]; omega
    have hk' : S₁.length + i < (K₁ ++ K₂).length := by simp only [List.length_append]; omega
    iexists (S₁.length + i), hi', hk', ρ', ctx'
    have h1 : (S₁ ++ S₂)[S₁.length + i]'hi' = S₂[i]'hi := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; congr 1; omega
    have h2 : (K₁ ++ K₂)[S₁.length + i]'hk' = K₂[i]'hk := by
      rw [List.getElem_append_right (by omega)]; congr 1; omega
    rw [h1, h2]
    isplitl []; · ipureintro; exact ⟨hw, hwf, hctx⟩
    · iframe Hfr Hwp

private theorem BranchPostNested.mono_cons {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {r : Outcome} {Ω : State} {S : List (Outcome × State)} {k : ContITree Eff R} {K : List (ContITree Eff R)}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF} {w : PL.Iris.RtVal} :
    BranchPostNested (GF := GF) CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ w ⊢
      BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext ((r, Ω) :: S) (k :: K) Φ_fail Ψ w :=
  BranchPostNested.mono_append_right (S₁ := [(r, Ω)]) (K₁ := [k]) rfl

private theorem BranchPostNested.to_or {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {S : List (Outcome × State)} {K : List (ContITree Eff R)}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF} {w : PL.Iris.RtVal} :
    BranchPostNested (GF := GF) CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ w ⊢
      (⌜w = .eff .abort⌝ ∗ Φ_fail.onAbort) ∨
        ∃ (i : Nat) (hi : i < S.length) (hk : i < K.length) (ρ' : SemEnv Eff) (ctx' : NestedResCtx GF),
          ⌜w = outcomeToRtVal (S[i]'hi).1 ∧
            NestedReorgBaseWF (S[i]'hi).2 ρ' ∧ CtxWF ctx'⌝ ∗
          OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' (S[i]'hi).2 ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWithFail E Φ_fail ((K[i]'hk) ρ') Ψ := by
  unfold BranchPostNested; exact .rfl

private theorem case_reorg_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) (hReorg : ReorgNestedSoundProp GF Eff CtxWF)
    {bMap : Var → Option PL.BlockId} {env : PL.Iris.VarEnv} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {K : List (ContITree Eff R)} {k₀ k₁ : ContITree Eff R}
    (hreorg : ReorgITree Ω₀ Ω₁ k₁ k₀)
    (ih : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω₁ s S K k₁) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω₀ s S K k₀ := by
  unfold StmtGoalNested at ih ⊢
  iintro #HAll %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  iapply LLBC.Iris.LUpd_lwp
  imod (hReorg hsub hreorg hwf hctx) $$ Hfr Hwp with ⟨%ρ', %ctx', ⟨%hwf', %hctx'⟩, Hfr', Hwp'⟩
  iapply LLBC.Iris.LUpd_intro
  iapply ih $$ HAll %ρ' %ctx' %Φ_fail %Ψ %(⟨hwf', hctx'⟩) Hfr' Hwp'

private theorem case_skip_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (Ω : State) (k : ContITree Eff R) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω .skip [(.unit, Ω)] [k] k := by
  unfold StmtGoalNested; iintro _ %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  dsimp only [ofSymbolicStmt]; iapply LLBC.Iris.ltwp_to_lwp; iapply stmt_skip_sound
  unfold BranchPostNested; iright; iexists 0, (by simp), (by simp), ρ, ctx
  dsimp only [List.getElem_cons_zero]; isplitl []; · ipureintro; exact ⟨rfl, hwf, hctx⟩
  · iframe Hfr Hwp

private theorem case_ret_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (Ω : State) (k : ContITree Eff R) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω .ret [(.ret, Ω)] [k] k := by
  unfold StmtGoalNested; iintro _ %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  dsimp only [ofSymbolicStmt]; iapply LLBC.Iris.lwp_ret
  unfold BranchPostNested; iright; iexists 0, (by simp), (by simp), ρ, ctx
  dsimp only [List.getElem_cons_zero]; isplitl []; · ipureintro; exact ⟨rfl, hwf, hctx⟩
  · iframe Hfr Hwp

private theorem case_panic_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (Ω : State) (k : ContITree Eff R) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω .panic [(.panic, Ω)] [k] k := by
  unfold StmtGoalNested; iintro _ %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  dsimp only [ofSymbolicStmt]; iapply LLBC.Iris.lwp_panic
  unfold BranchPostNested; iright; iexists 0, (by simp), (by simp), ρ, ctx
  dsimp only [List.getElem_cons_zero]; isplitl []; · ipureintro; exact ⟨rfl, hwf, hctx⟩
  · iframe Hfr Hwp

private theorem case_abort_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (Ω : State) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (R := R) Ω .abort [] [] (fun _ => LeanDev.ITree.ITree.abort) := by
  unfold StmtGoalNested; iintro _ %ρ %ctx %Φ_fail %Ψ _ _ Hwp
  dsimp only [ofSymbolicStmt, LeanDev.ITree.Iris.wpMWithFail]; rw [LeanDev.ITree.Iris.wpWithFail_abort]
  imod Hwp; iapply LLBC.Iris.lwp_abort
  unfold BranchPostNested; ileft; isplitl []; · ipureintro; rfl
  · iexact Hwp

private theorem case_brk_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (Ω : State) (i : Nat) (k : ContITree Eff R) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.brk i) [(.brk i, Ω)] [k] k := by
  unfold StmtGoalNested; iintro _ %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  dsimp only [ofSymbolicStmt]; iapply LLBC.Iris.lwp_brk
  unfold BranchPostNested; iright; iexists 0, (by simp), (by simp), ρ, ctx
  dsimp only [List.getElem_cons_zero]; isplitl []; · ipureintro; exact ⟨rfl, hwf, hctx⟩
  · iframe Hfr Hwp

private theorem case_cont_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (Ω : State) (i : Nat) (k : ContITree Eff R) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.cont i) [(.cont i, Ω)] [k] k := by
  unfold StmtGoalNested; iintro _ %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  dsimp only [ofSymbolicStmt]; iapply LLBC.Iris.lwp_cont
  unfold BranchPostNested; iright; iexists 0, (by simp), (by simp), ρ, ctx
  dsimp only [List.getElem_cons_zero]; isplitl []; · ipureintro; exact ⟨rfl, hwf, hctx⟩
  · iframe Hfr Hwp

private theorem case_congr_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List (ContITree Eff R)} {k k' : ContITree Eff R}
    (heq : ∀ ρ, k' ρ = k ρ)
    (ih : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K k) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K k' := by
  unfold StmtGoalNested at ih ⊢; iintro #HAll %ρ %ctx %Φ_fail %Ψ hwf Hfr Hwp
  rw [heq ρ]; iapply ih $$ HAll %ρ %ctx %Φ_fail %Ψ hwf Hfr Hwp

private theorem case_join_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) (hStateRel : StateRelNestedSoundProp GF Eff CtxWF)
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List (ContITree Eff R)} {e : ContITree Eff R}
    (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
    (hjoin : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
      (S₀[i]'hi).1 = (S[j]'hj).1 ∧ StateRelITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
    (ih : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S₀ K₀ e) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K e := by
  unfold StmtGoalNested at ih ⊢
  iintro #HAll %ρ %ctx %Φ_fail %Ψ hwf Hfr Hwp
  iapply LLBC.Iris.lwp_LUpd
  ihave Hw := ih $$ HAll %ρ %ctx %Φ_fail %Ψ hwf Hfr Hwp
  iapply LLBC.Iris.lwp_wand $$ Hw
  unfold BranchPostNested
  iintro %w (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk₀, %ρ', %ctx', ⟨%hw, %hwf', %hctx'⟩, Hfr', Hwp'⟩)
  · iapply LLBC.Iris.LUpd_intro; ileft; isplitl []; · ipureintro; exact hw
    · iexact HΨ
  · obtain ⟨j, hj, heq_r, hsr⟩ := hjoin i hi
    imod (hStateRel hsub hsr hwf' hctx') $$ Hfr' Hwp' with ⟨%ρ₁, %ctx₁, ⟨%hwf₁, %hctx₁⟩, Hfr₁, Hwp₁⟩
    iapply LLBC.Iris.LUpd_intro; iright
    iexists j, hj, (by omega), ρ₁, ctx₁
    isplitl []; · ipureintro; exact ⟨by rw [hw, heq_r], hwf₁, hctx₁⟩
    · iframe Hfr₁ Hwp₁

private theorem case_postReorg_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) (hReorg : ReorgNestedSoundProp GF Eff CtxWF)
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List (ContITree Eff R)} {e : ContITree Eff R}
    (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
    (hreorg : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
      (S₀[i]'hi).1 = (S[j]'hj).1 ∧ ReorgITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
    (ih : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S₀ K₀ e) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K e := by
  unfold StmtGoalNested at ih ⊢
  iintro #HAll %ρ %ctx %Φ_fail %Ψ hwf Hfr Hwp
  iapply LLBC.Iris.lwp_LUpd
  ihave Hw := ih $$ HAll %ρ %ctx %Φ_fail %Ψ hwf Hfr Hwp
  iapply LLBC.Iris.lwp_wand $$ Hw
  unfold BranchPostNested
  iintro %w (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk₀, %ρ', %ctx', ⟨%hw, %hwf', %hctx'⟩, Hfr', Hwp'⟩)
  · iapply LLBC.Iris.LUpd_intro; ileft; isplitl []; · ipureintro; exact hw
    · iexact HΨ
  · obtain ⟨j, hj, heq_r, hre⟩ := hreorg i hi
    imod (hReorg hsub hre hwf' hctx') $$ Hfr' Hwp' with ⟨%ρ₁, %ctx₁, ⟨%hwf₁, %hctx₁⟩, Hfr₁, Hwp₁⟩
    iapply LLBC.Iris.LUpd_intro; iright
    iexists j, hj, (by omega), ρ₁, ctx₁
    isplitl []; · ipureintro; exact ⟨by rw [hw, heq_r], hwf₁, hctx₁⟩
    · iframe Hfr₁ Hwp₁

private theorem case_seq_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : State} {s₀ s₁ : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List (ContITree Eff R)} {k₀ : ContITree Eff R}
    (ih₀ : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s₀ S₀ K₀ k₀)
    (ih_c : ⊢ ContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S₀ s₁ S K K₀) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.seq s₀ s₁) S K k₀ := by
  unfold StmtGoalNested at ih₀ ⊢; unfold ContGoalNested at ih_c
  iintro #HAll %ρ %ctx %Φ_fail %Ψ hwf Hfr Hwp
  dsimp only [ofSymbolicStmt]; iapply LLBC.Iris.lwp_seq; iapply LLBC.Iris.lwp_fupd
  ihave Hw := ih₀ $$ HAll %ρ %ctx %Φ_fail %Ψ hwf Hfr Hwp
  iapply LLBC.Iris.lwp_wand $$ Hw
  iintro %w Hbr
  icases BranchPostNested.to_or $$ Hbr with
    (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk₀, %ρ', %ctx', ⟨%hw, %hwf', %hctx'⟩, Hfr', Hwp'⟩)
  · subst hw; imodintro; iintro !>; unfold BranchPostNested; ileft; isplitl []; · ipureintro; rfl
    · iexact HΨ
  · ihave Hc := ih_c $$ HAll %i %hi %hk₀ %ρ' %ctx' %Φ_fail %Ψ %(⟨hwf', hctx'⟩) Hfr' Hwp'
    cases hr : (S₀[i]'hi).1 <;>
      (rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]; imodintro; iintro !>; iexact Hc)

private theorem case_cont_nil_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} (s₁ : Stmt) :
    ⊢ ContGoalNested (GF := GF) (Eff := Eff) (R := R) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext [] s₁ [] [] [] := by
  unfold ContGoalNested; iintro _ %i %hi; cases hi

private theorem case_cont_consUnit_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K₁ K_rest K₀_rest : List (ContITree Eff R)} {k_unit : ContITree Eff R}
    (heval₁ : SymEvalStmtITree prog fnEnv Ω s₁ S₁ K₁ k_unit)
    (ih₁ : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s₁ S₁ K₁ k_unit)
    (ih_r : ⊢ ContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext rest s₁ S_rest K_rest K₀_rest) :
    ⊢ ContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext ((.unit, Ω) :: rest) s₁
        (S₁ ++ S_rest) (K₁ ++ K_rest) (k_unit :: K₀_rest) := by
  unfold ContGoalNested at ih_r ⊢; unfold StmtGoalNested at ih₁
  iintro #HAll %i %hi %hk %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  cases i with
  | zero =>
    dsimp only [List.getElem_cons_zero] at hwf ⊢
    ihave H1 := ih₁ $$ HAll %ρ %ctx %Φ_fail %Ψ %(⟨hwf, hctx⟩) Hfr Hwp
    iapply LLBC.Iris.lwp_wand $$ H1
    iintro %w Hbr; iapply BranchPostNested.mono_append_left; iexact Hbr
  | succ i' =>
    have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
    have hk' : i' < K₀_rest.length := Nat.lt_of_succ_lt_succ hk
    dsimp only [List.getElem_cons_succ] at hwf ⊢
    ihave Hr := ih_r $$ HAll %i' %hi' %hk' %ρ %ctx %Φ_fail %Ψ %(⟨hwf, hctx⟩) Hfr Hwp
    cases hr : (rest[i']'hi').1 with
    | unit =>
      iapply LLBC.Iris.lwp_wand $$ Hr
      iintro %w Hbr; iapply (BranchPostNested.mono_append_right heval₁.length_eq); iexact Hbr
    | _ => iapply (BranchPostNested.mono_append_right heval₁.length_eq); iexact Hr

private theorem case_cont_consNonUnit_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt}
    {K_rest K₀_rest : List (ContITree Eff R)} {k : ContITree Eff R} (hr_ne : r ≠ .unit)
    (ih_r : ⊢ ContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext rest s₁ S_rest K_rest K₀_rest) :
    ⊢ ContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext ((r, Ω) :: rest) s₁
        ((r, Ω) :: S_rest) (k :: K_rest) (k :: K₀_rest) := by
  unfold ContGoalNested at ih_r ⊢
  iintro #HAll %i %hi %hk %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  cases i with
  | zero =>
    dsimp only [List.getElem_cons_zero] at hwf ⊢
    cases hr : r with
    | unit => exact absurd hr hr_ne
    | _ =>
      dsimp only; unfold BranchPostNested; iright; iexists 0, (by simp), (by simp), ρ, ctx
      dsimp only [List.getElem_cons_zero]; isplitl []; · ipureintro; exact ⟨rfl, hwf, hctx⟩
      · iframe Hfr Hwp
  | succ i' =>
    have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
    have hk' : i' < K₀_rest.length := Nat.lt_of_succ_lt_succ hk
    dsimp only [List.getElem_cons_succ] at hwf ⊢
    ihave Hr := ih_r $$ HAll %i' %hi' %hk' %ρ %ctx %Φ_fail %Ψ %(⟨hwf, hctx⟩) Hfr Hwp
    cases hr : (rest[i']'hi').1 with
    | unit => iapply LLBC.Iris.lwp_wand $$ Hr; iintro %w Hbr; iapply BranchPostNested.mono_cons; iexact Hbr
    | _ => iapply BranchPostNested.mono_cons; iexact Hr

private theorem loopCont_ne_unit_drv {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {S_body : List (Outcome × State)} {s : Stmt} {S : List (Outcome × State)} {K K_exit : List (ContITree Eff R)}
    (h : SymEvalLoopContITree prog fnEnv S_body s S K K_exit) :
    ∀ (i : Nat) (hi : i < S_body.length), (S_body[i]'hi).1 ≠ .unit :=
  match h with
  | .nil _ => fun _ hi => by cases hi
  | .consBreakInner hrest | .consBreakOuter hrest | .consContinueInner _ hrest
  | .consContinueOuter hrest | .consPanic hrest | .consReturn hrest => fun i hi =>
    match i with | 0 => fun he => by cases he | i' + 1 => loopCont_ne_unit_drv hrest i' (Nat.lt_of_succ_lt_succ hi)

private theorem case_loop_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : State} {s : Stmt} {S_body S : List (Outcome × State)} {K_body K : List (ContITree Eff R)} {k_body : ContITree Eff R}
    (hcont : SymEvalLoopContITree prog fnEnv S_body s S K K_body)
    (ih_b : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S_body K_body k_body)
    (ih_c : ⊢ LoopContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S_body s S K K_body) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.loop s) S K k_body := by
  unfold StmtGoalNested at ih_b ⊢; unfold LoopContGoalNested at ih_c
  iintro #HAll %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  dsimp only [ofSymbolicStmt]; iapply LLBC.Iris.lwp_loop; iapply LLBC.Iris.lwp_fupd
  ihave Hb := ih_b $$ HAll %ρ %ctx %Φ_fail %Ψ %(⟨hwf, hctx⟩) Hfr Hwp
  iapply LLBC.Iris.lwp_wand $$ Hb
  iintro %w Hbr
  icases BranchPostNested.to_or $$ Hbr with
    (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk_b, %ρ', %ctx', ⟨%hw, %hwf', %hctx'⟩, Hfr', Hwp'⟩)
  · subst hw; imodintro; iintro !>; unfold BranchPostNested; ileft; isplitl []; · ipureintro; rfl
    · iexact HΨ
  · have hne_u := loopCont_ne_unit_drv hcont i hi
    ihave Hc := ih_c $$ HAll %i %hi %hk_b %ρ' %ctx' %Φ_fail %Ψ %(⟨hne_u, hwf', hctx'⟩) Hfr' Hwp'
    cases hr : (S_body[i]'hi).1 with
    | unit => exact absurd hr hne_u
    | panic => rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]; imodintro; iintro !>; iexact Hc
    | ret => rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]; imodintro; iintro !>; iexact Hc
    | brk j => cases j <;> (rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]; imodintro; iintro !>; iexact Hc)
    | cont j => cases j <;> (rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]; imodintro; iintro !>; iexact Hc)

private theorem case_loopCont_nil_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} (s : Stmt) :
    ⊢ LoopContGoalNested (GF := GF) (Eff := Eff) (R := R) CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext [] s [] [] [] := by
  unfold LoopContGoalNested; iintro _ %i %hi; cases hi

private theorem case_loopCont_cons_single_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {r_in r_out : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
    {K_rest K_exit_rest : List (ContITree Eff R)} {k : ContITree Eff R}
    (ih_r : ⊢ LoopContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext rest s S_rest K_rest K_exit_rest)
    (hhead : r_in ≠ .unit →
      match r_in with
      | .brk 0 => outcomeToRtVal r_out = .unit
      | .brk (j + 1) => outcomeToRtVal r_out = .eff (.brk j)
      | .cont (j + 1) => outcomeToRtVal r_out = .eff (.cont j)
      | .ret => outcomeToRtVal r_out = .eff .ret
      | .panic => outcomeToRtVal r_out = .eff .panic
      | _ => False) :
    ⊢ LoopContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext ((r_in, Ω) :: rest) s
        ((r_out, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest) := by
  unfold LoopContGoalNested at ih_r ⊢
  iintro #HAll %i %hi %hk %ρ %ctx %Φ_fail %Ψ ⟨%hne_u, %hwf, %hctx⟩ Hfr Hwp
  cases i with
  | zero =>
    dsimp only [List.getElem_cons_zero] at hne_u hwf ⊢
    have hm := hhead hne_u
    cases r_in with
    | unit => exact False.elim hm
    | panic =>
      dsimp only at hm ⊢; rw [← hm]; unfold BranchPostNested; iright
      iexists 0, (by simp), (by simp), ρ, ctx; dsimp only [List.getElem_cons_zero]
      isplitl []; · ipureintro; exact ⟨rfl, hwf, hctx⟩
      · iframe Hfr Hwp
    | ret =>
      dsimp only at hm ⊢; rw [← hm]; unfold BranchPostNested; iright
      iexists 0, (by simp), (by simp), ρ, ctx; dsimp only [List.getElem_cons_zero]
      isplitl []; · ipureintro; exact ⟨rfl, hwf, hctx⟩
      · iframe Hfr Hwp
    | brk j =>
      cases j
      · dsimp only at hm ⊢; rw [← hm]; unfold BranchPostNested; iright
        iexists 0, (by simp), (by simp), ρ, ctx; dsimp only [List.getElem_cons_zero]
        isplitl []; · ipureintro; exact ⟨rfl, hwf, hctx⟩
        · iframe Hfr Hwp
      · dsimp only at hm ⊢; rw [← hm]; unfold BranchPostNested; iright
        iexists 0, (by simp), (by simp), ρ, ctx; dsimp only [List.getElem_cons_zero]
        isplitl []; · ipureintro; exact ⟨rfl, hwf, hctx⟩
        · iframe Hfr Hwp
    | cont j =>
      cases j
      · exact False.elim hm
      · dsimp only at hm ⊢; rw [← hm]; unfold BranchPostNested; iright
        iexists 0, (by simp), (by simp), ρ, ctx; dsimp only [List.getElem_cons_zero]
        isplitl []; · ipureintro; exact ⟨rfl, hwf, hctx⟩
        · iframe Hfr Hwp
  | succ i' =>
    have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
    have hk' : i' < K_exit_rest.length := Nat.lt_of_succ_lt_succ hk
    dsimp only [List.getElem_cons_succ] at hne_u hwf ⊢
    ihave Hr := ih_r $$ HAll %i' %hi' %hk' %ρ %ctx %Φ_fail %Ψ %(⟨hne_u, hwf, hctx⟩) Hfr Hwp
    cases hr : (rest[i']'hi').1 with
    | unit => exact absurd hr hne_u
    | panic => dsimp only; iapply BranchPostNested.mono_cons; iexact Hr
    | ret => dsimp only; iapply BranchPostNested.mono_cons; iexact Hr
    | brk j => cases j <;> (dsimp only; iapply BranchPostNested.mono_cons; iexact Hr)
    | cont j => cases j with
      | zero => iapply LLBC.Iris.lwp_wand $$ Hr; iintro %w Hbr; iapply BranchPostNested.mono_cons; iexact Hbr
      | succ _ => dsimp only; iapply BranchPostNested.mono_cons; iexact Hr

private theorem case_loopCont_consContinueInner_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : State} {rest S_loop S_rest : List (Outcome × State)} {s : Stmt}
    {K_loop K_rest K_exit_rest : List (ContITree Eff R)} {k_loop : ContITree Eff R}
    (hloop : SymEvalStmtITree prog fnEnv Ω (.loop s) S_loop K_loop k_loop)
    (ih_l : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.loop s) S_loop K_loop k_loop)
    (ih_r : ⊢ LoopContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext rest s S_rest K_rest K_exit_rest) :
    ⊢ LoopContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext ((.cont 0, Ω) :: rest) s
        (S_loop ++ S_rest) (K_loop ++ K_rest) (k_loop :: K_exit_rest) := by
  unfold LoopContGoalNested at ih_r ⊢; unfold StmtGoalNested at ih_l
  iintro #HAll %i %hi %hk %ρ %ctx %Φ_fail %Ψ ⟨%hne_u, %hwf, %hctx⟩ Hfr Hwp
  cases i with
  | zero =>
    dsimp only [List.getElem_cons_zero] at hne_u hwf ⊢
    ihave Hl := ih_l $$ HAll %ρ %ctx %Φ_fail %Ψ %(⟨hwf, hctx⟩) Hfr Hwp
    irevert Hl; dsimp only [ofSymbolicStmt]; iintro Hl
    iapply LLBC.Iris.lwp_wand $$ Hl; iintro %w Hbr; iapply BranchPostNested.mono_append_left; iexact Hbr
  | succ i' =>
    have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
    have hk' : i' < K_exit_rest.length := Nat.lt_of_succ_lt_succ hk
    dsimp only [List.getElem_cons_succ] at hne_u hwf ⊢
    ihave Hr := ih_r $$ HAll %i' %hi' %hk' %ρ %ctx %Φ_fail %Ψ %(⟨hne_u, hwf, hctx⟩) Hfr Hwp
    cases hr : (rest[i']'hi').1 with
    | unit => exact absurd hr hne_u
    | panic => dsimp only; iapply (BranchPostNested.mono_append_right hloop.length_eq); iexact Hr
    | ret => dsimp only; iapply (BranchPostNested.mono_append_right hloop.length_eq); iexact Hr
    | brk j => cases j <;> (dsimp only; iapply (BranchPostNested.mono_append_right hloop.length_eq); iexact Hr)
    | cont j => cases j with
      | zero => iapply LLBC.Iris.lwp_wand $$ Hr; iintro %w Hbr; iapply (BranchPostNested.mono_append_right hloop.length_eq); iexact Hbr
      | succ _ => dsimp only; iapply (BranchPostNested.mono_append_right hloop.length_eq); iexact Hr

private theorem lwp_loop_fupd_drv {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {body : LLBC.Stmt} {Φ : PL.Iris.RtVal → IProp GF} :
    LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env body) s E (fun w =>
      match w with
      | .val v => LLBC.Iris.LWP γt (PL.Iris.Expr.loop (.val (.val v)) (LLBC.Iris.toRuntimeStmt env body)) s E Φ
      | .eff (.brk 0) => iprop(▷ Φ .unit)
      | .eff (.brk (i + 1)) => iprop(▷ Φ (.eff (.brk i)))
      | .eff (.cont 0) => LLBC.Iris.LUpd γt E iprop(|={E}=> ▷ LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (.loop body)) s E Φ)
      | .eff (.cont (i + 1)) => iprop(▷ Φ (.eff (.cont i)))
      | .eff .panic => iprop(▷ Φ (.eff .panic))
      | .eff .abort => iprop(▷ Φ (.eff .abort))
      | .eff .ret => iprop(▷ Φ (.eff .ret))) ⊢
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (.loop body)) s E Φ := by
  have hwp : ∀ {Φ' : PL.Iris.RtVal → IProp GF},
      WP (LLBC.Iris.toRuntimeStmt env body) @ s; E {{ w,
        match w with
        | .val v => WP (PL.Iris.Expr.loop (.val (.val v)) (LLBC.Iris.toRuntimeStmt env body)) @ s; E {{ Φ' }}
        | .eff (.brk 0) => ▷ Φ' .unit
        | .eff (.brk (i + 1)) => ▷ Φ' (.eff (.brk i))
        | .eff (.cont 0) => |={E}=> ▷ WP (LLBC.Iris.toRuntimeStmt env (.loop body)) @ s; E {{ Φ' }}
        | .eff (.cont (i + 1)) => ▷ Φ' (.eff (.cont i))
        | .eff .panic => ▷ Φ' (.eff .panic)
        | .eff .abort => ▷ Φ' (.eff .abort)
        | .eff .ret => ▷ Φ' (.eff .ret) }} ⊢
        WP (LLBC.Iris.toRuntimeStmt env (.loop body)) @ s; E {{ Φ' }} := by
    intro Φ'; simp only [LLBC.Iris.toRuntimeStmt_loop]
    rw [← show (PL.Iris.EctxItem.loop (LLBC.Iris.toRuntimeStmt env body)).fillItem
        (LLBC.Iris.toRuntimeStmt env body) =
        .loop (LLBC.Iris.toRuntimeStmt env body) (LLBC.Iris.toRuntimeStmt env body) from rfl]
    iintro Hbody; iapply (PL.Iris.wp_bind_fillItem (.loop (LLBC.Iris.toRuntimeStmt env body)))
    iapply wp_wand $$ Hbody; iintro %w Hw; dsimp only [PL.Iris.EctxItem.fillItem]
    cases w with
    | val v => iexact Hw
    | eff eff => cases eff with
      | brk i => cases i with | zero => iapply PL.Iris.wp_loop_brk_zero $$ Hw | succ _ => iapply PL.Iris.wp_loop_brk_succ $$ Hw
      | cont i => cases i with
        | zero =>
          iapply (ProgramLogic.wp_pure_step_fupd (s := s) (E := E) E (n := 1)
            (e₁ := PL.Iris.Expr.loop (.val (.eff (.cont 0))) (LLBC.Iris.toRuntimeStmt env body))
            (e₂ := PL.Iris.Expr.loop (LLBC.Iris.toRuntimeStmt env body) (LLBC.Iris.toRuntimeStmt env body)) trivial)
          simp only [step_fupdN]; imod Hw; imodintro; iintro !>; imodintro; iintro _; iexact Hw
        | succ _ => iapply PL.Iris.wp_loop_cont_succ $$ Hw
      | panic => iapply PL.Iris.wp_loop_panic $$ Hw
      | abort => iapply PL.Iris.wp_loop_abort $$ Hw
      | ret => iapply PL.Iris.wp_loop_ret $$ Hw
  unfold LLBC.Iris.LWP LLBC.Iris.LUpd; iintro Hbody Hth
  iapply hwp; iapply wp_wand $$ (Hbody $$ Hth); iintro %w ⟨Hth, Hw⟩
  cases w with
  | val _ => iapply Hw $$ Hth
  | eff eff => cases eff with
    | brk i => cases i <;> (iintro !>; iframe Hth Hw)
    | cont i => cases i with
      | zero =>
        ihave Hupd := Hw $$ Hth
        imod Hupd with ⟨Hth, Hloop⟩
        imod Hloop with Hloop
        imodintro; iintro !>; iapply Hloop $$ Hth
      | succ _ => iintro !>; iframe Hth Hw
    | panic | abort | ret => iintro !>; iframe Hth Hw

private theorem case_loopFixpoint_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    (hStateRel : StateRelNestedSoundProp GF Eff CtxWF) (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω₀ Ω_inv : State} {s : Stmt} {S_body S_exit S : List (Outcome × State)}
    {K_body : List (ContITree Eff (SemEnv Eff ⊕ (Nat × SemEnv Eff)))}
    {K_exit K : List (ContITree Eff R)}
    {k_body : ContITree Eff (SemEnv Eff ⊕ (Nat × SemEnv Eff))} {k_loop : ContITree Eff R}
    (hinit : StateRelITree Ω₀ Ω_inv (fun ρ => buildLoopITree k_body K_exit (ρ.restrictToState Ω_inv)) k_loop)
    (_hlen_body : S_body.length = K_body.length)
    (hinv : ∀ (i : Nat) (hi : i < S_body.length),
      ((S_body[i]'hi).1 = .cont 0 ∧
        StateRelITree (S_body[i]'hi).2 Ω_inv (fun ρ => .ret (.inl (ρ.restrictToState Ω_inv))) (K_body[i]'(by omega))) ∨
      (∃ (j : Nat) (hj : j < S_exit.length), S_body[i]'hi = S_exit[j]'hj ∧
        K_body[i]'(by omega) = fun ρ => .ret (.inr (j, ρ.restrictToState (S_exit[j]'hj).2))))
    (hcont : SymEvalLoopContITree prog fnEnv S_exit s S K K_exit)
    (ih_b : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω_inv s S_body K_body k_body)
    (ih_c : ⊢ LoopContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S_exit s S K K_exit) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω₀ (.loop s) S K k_loop := by
  unfold StmtGoalNested at ih_b ⊢; unfold LoopContGoalNested at ih_c
  iintro #HAll %ρ₀ %ctx₀ %Φ_fail %Ψ ⟨%hwf₀, %hctx₀⟩ Hfr₀ Hwp₀
  have hlen_exit := (SymEvalLoopContITree.length_eq hcont).1
  iapply LLBC.Iris.LUpd_lwp
  imod (hStateRel hsub hinit hwf₀ hctx₀) $$ Hfr₀ Hwp₀ with ⟨%ρ_inv, %ctx_inv, ⟨%hwf_inv, %hctx_inv⟩, Hfr_inv, Hwp_inv⟩
  iapply LLBC.Iris.LUpd_intro
  let Φ_step : (SemEnv Eff ⊕ (Nat × SemEnv Eff)) → IProp GF := fun
    | .inl ρ' => iprop(▷ LeanDev.ITree.Iris.wpMWithFail E Φ_fail (buildLoopITree k_body K_exit ρ') Ψ)
    | .inr (j, ρ_exit) => match K_exit[j]? with
      | some k_j => LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_j ρ_exit) Ψ
      | none => iprop(|={E}=> False)
  ihave Hloop : ∀ (ρ_cur : SemEnv Eff) (ctx_cur : NestedResCtx GF),
      ⌜NestedReorgBaseWF Ω_inv ρ_cur ∧ CtxWF ctx_cur⌝ -∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx_cur Ω_inv ρ_cur S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (buildLoopITree k_body K_exit ρ_cur) Ψ -∗
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (LLBC.Stmt.loop (ofSymbolicStmt s))) st E
        (fun w => BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ w) $$ []
  · iloeb as IH
    iintro %ρ_cur %ctx_cur ⟨%hwf_cur, %hctx_cur⟩ Hfr_cur Hwp_cur
    iapply LLBC.Iris.lwp_fupd; iapply lwp_loop_fupd_drv
    irevert Hwp_cur
    rw [show LeanDev.ITree.Iris.wpMWithFail E Φ_fail (buildLoopITree k_body K_exit ρ_cur) Ψ =
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_body ρ_cur) Φ_step from
      wpWithFail_buildLoopITree_unfold _ E Φ_fail k_body K_exit ρ_cur Ψ]
    iintro Hwp_cur
    ihave Hb := ih_b $$ HAll %ρ_cur %ctx_cur %Φ_fail %Φ_step %(⟨hwf_cur, hctx_cur⟩) Hfr_cur Hwp_cur
    iapply LLBC.Iris.lwp_wand $$ Hb
    iintro %w Hbr
    icases BranchPostNested.to_or $$ Hbr with
      (⟨%hw, HΦ⟩ | ⟨%i, %hi, %hk_b, %ρ', %ctx', ⟨%hw, %hwf', %hctx'⟩, Hfr', Hwp'⟩)
    · subst hw; iintro !> !>; unfold BranchPostNested; ileft; isplitl []; · ipureintro; rfl
      · iexact HΦ
    · rcases hinv i hi with ⟨hs_c, hrel⟩ | ⟨j, hj, hs_eq, hk_eq⟩
      · rw [hs_c] at hw; subst hw; dsimp only [outcomeToRtVal]
        imod (hStateRel hsub hrel hwf' hctx') $$ Hfr' Hwp' with ⟨%ρ'', %ctx'', ⟨%hwf'', %hctx''⟩, Hfr'', Hwp''⟩
        iapply LLBC.Iris.LUpd_intro; irevert Hwp''
        dsimp only [LeanDev.ITree.Iris.wpMWithFail]; rw [LeanDev.ITree.Iris.wpWithFail_ret]; iintro Hwp''
        imod Hwp''
        icases OwnStateNestedBaseFrameAt.restrictToState hwf'' $$ Hfr'' with ⟨%hwf_r, Hfr_r⟩
        imodintro; iintro !>
        ihave Hn := IH $$ %(ρ''.restrictToState Ω_inv) %ctx'' %(⟨hwf_r, hctx''⟩) Hfr_r Hwp''
        iapply LLBC.Iris.lwp_wand $$ Hn; iintro %w' H; imodintro; iexact H
      · have hne_u := loopCont_ne_unit_drv hcont j hj
        have hout_eq := congrArg Prod.fst hs_eq; have hres_eq := congrArg Prod.snd hs_eq
        rw [hout_eq] at hw; rw [hres_eq] at hwf'
        irevert Hfr' Hwp'; rw [hres_eq, hk_eq]; iintro Hfr' Hwp'
        have hjK : j < K_exit.length := by omega
        irevert Hwp'; dsimp only [LeanDev.ITree.Iris.wpMWithFail]; rw [LeanDev.ITree.Iris.wpWithFail_ret]
        dsimp only [Φ_step]; rw [List.getElem?_eq_getElem hjK]; iintro Hwp'
        icases OwnStateNestedBaseFrameAt.restrictToState hwf' $$ Hfr' with ⟨%hwf_e, Hfr_e⟩
        let ρ_e := ρ'.restrictToState (S_exit[j]'hj).2
        cases hr_j : (S_exit[j]'hj).1 with
        | unit => exact absurd hr_j hne_u
        | panic =>
          rw [hr_j] at hw; subst hw; dsimp only [outcomeToRtVal]; iintro !>; imod Hwp'; imodintro
          ihave Hc := ih_c $$ HAll %j %hj %hjK %ρ_e %ctx' %Φ_fail %Ψ
            %(⟨by simp [hr_j], hwf_e, hctx'⟩) Hfr_e Hwp'
          irevert Hc; rw [hr_j]; dsimp only; iintro Hc; iexact Hc
        | cont k_idx => cases k_idx with
          | zero =>
            rw [hr_j] at hw; subst hw; dsimp only [outcomeToRtVal]
            iapply LLBC.Iris.LUpd_intro; imod Hwp'; imodintro; iintro !>
            ihave Hc := ih_c $$ HAll %j %hj %hjK %ρ_e %ctx' %Φ_fail %Ψ
              %(⟨by simp [hr_j], hwf_e, hctx'⟩) Hfr_e Hwp'
            irevert Hc; rw [hr_j]; dsimp only; iintro Hc
            iapply LLBC.Iris.lwp_wand $$ Hc; iintro %w' H; imodintro; iexact H
          | succ _ =>
            rw [hr_j] at hw; subst hw; dsimp only [outcomeToRtVal]; iintro !>; imod Hwp'; imodintro
            ihave Hc := ih_c $$ HAll %j %hj %hjK %ρ_e %ctx' %Φ_fail %Ψ
              %(⟨by simp [hr_j], hwf_e, hctx'⟩) Hfr_e Hwp'
            irevert Hc; rw [hr_j]; dsimp only; iintro Hc; iexact Hc
        | ret =>
          rw [hr_j] at hw; subst hw; dsimp only [outcomeToRtVal]; iintro !>; imod Hwp'; imodintro
          ihave Hc := ih_c $$ HAll %j %hj %hjK %ρ_e %ctx' %Φ_fail %Ψ
            %(⟨by simp [hr_j], hwf_e, hctx'⟩) Hfr_e Hwp'
          irevert Hc; rw [hr_j]; dsimp only; iintro Hc; iexact Hc
        | brk k_idx => cases k_idx <;> (
          rw [hr_j] at hw; subst hw; dsimp only [outcomeToRtVal]; iintro !>; imod Hwp'; imodintro
          ihave Hc := ih_c $$ HAll %j %hj %hjK %ρ_e %ctx' %Φ_fail %Ψ
            %(⟨by simp [hr_j], hwf_e, hctx'⟩) Hfr_e Hwp'
          irevert Hc; rw [hr_j]; dsimp only; iintro Hc; iexact Hc)
  · dsimp only [ofSymbolicStmt]
    icases OwnStateNestedBaseFrameAt.restrictToState hwf_inv $$ Hfr_inv with ⟨%hwf_r, Hfr_r⟩
    iapply Hloop $$ %(ρ_inv.restrictToState Ω_inv) %ctx_inv %(⟨hwf_r, hctx_inv⟩) Hfr_r Hwp_inv

private theorem case_ite_concrete_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env) {b : Bool} {Ω Ω' : State} {op : Operand} {s₀ s₁ s_br : Stmt}
    {S : List (Outcome × State)} {K : List (ContITree Eff R)} {k : ContITree Eff R}
    (hbr : s_br = (if b then s₀ else s₁)) (hcond : EvalOp .llbcSharp Ω op (.lit (.bool b)) Ω')
    (ih : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω' s_br S K k) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.ite op s₀ s₁) S K k := by
  subst hbr; unfold StmtGoalNested at ih ⊢
  iintro #HAll %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  dsimp only [ofSymbolicStmt]
  iapply (evalOp_ite_nested_sound hcond (.inl ⟨b, rfl⟩) hwf henv) $$ Hfr
  iintro %b' ⟨_, %hlit, _⟩ Hfr'
  have hb_eq : b' = b := hlit b rfl
  subst b'
  have habs_eq : Ω'.abs = Ω.abs := EvalOp.abs_eq hcond
  have hpwf' := (EvalOp.preserves_partialWF hwf.wf hcond).1
  obtain ⟨hu', hclean', _⟩ := EvalOp.preserves_loanShr hcond hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨henv_bor', hshr_bor', _, _⟩ :=
    EvalOp.preserves_borrowsHaveLoan hcond hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  have hproj' := stateProjWF_of_evalOp_noSymB_drv hwf.projWF hcond (fun _ _ => rfl)
  have hwaits' : Ω'.WaitsOnWF :=
    State.WaitsOnWF.of_abs_eq_map hwf.waitsOnWF (by rw [habs_eq]; exact (List.map_id _).symm) (fun _ => rfl) (fun _ => rfl)
  have hpend' := State.PendingProjWF.of_evalOp hwf.pendingProjWF hcond
  have hslot' := hwf.pendingProjSlotWF.of_abs_projs_eq (by rw [habs_eq])
  have habs_nr' : ∀ A ∈ Ω'.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true :=
    fun A hA w hw => hwf.absNoNestedRef A (habs_eq ▸ hA) w hw
  icases (NestedReorgBaseWF.of_frame_and_abs hpwf' hu' hclean' (Or.inr henv_bor') hshr_bor'
    (fun σ τ ⟨A, hA, w, hw, hct⟩ => hwf.symWT σ τ (Or.inr ⟨A, habs_eq ▸ hA, w, hw, hct⟩))
    hproj' hwaits' hpend' hslot' habs_nr'
    (hcond.preserves_staticRegionsWFExt hwf.staticRegionsWF)) $$ Hfr' with ⟨%hwf', Hfr'⟩
  rw [show (if b = true then ofSymbolicStmt s₀ else ofSymbolicStmt s₁) =
    ofSymbolicStmt (if b = true then s₀ else s₁) from (apply_ite ofSymbolicStmt _ _ _).symm]
  iapply ih $$ HAll %ρ %ctx %Φ_fail %Ψ %(⟨hwf', hctx⟩) Hfr' Hwp

private theorem case_ifSymbolic_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env) {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId}
    {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List (ContITree Eff R)} {k₀ k₁ k : ContITree Eff R}
    (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
    (heval₀ : SymEvalStmtITree prog fnEnv (Ω'.substSym σ .true) s₀ S₀ K₀ k₀)
    (hk : ∀ ρ, k ρ = LeanDev.ITree.ITree.bind (translateOperandITree Ω op ρ) fun
      | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => LeanDev.ITree.ITree.ub)
    (ih₀ : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext (Ω'.substSym σ .true) s₀ S₀ K₀ k₀)
    (ih₁ : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext (Ω'.substSym σ .false) s₁ S₁ K₁ k₁) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.ite op s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁) k := by
  unfold StmtGoalNested at ih₀ ih₁ ⊢
  iintro #HAll %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  rw [hk ρ]
  obtain ⟨hv_eq, hzero_σ⟩ := EvalOp.isZeroOf_countSym_of_stripLoans_sym hwf.wf hcond hsym
  subst hv_eq
  have hnv_σ : ¬ Ω'.containsValsSym σ := not_containsValsSym_of_isZeroOf_countSym hzero_σ
  have hnsymB : σ ∉ stateValSymBs Ω' := fun hm => hnv_σ (by
    rcases mem_stateValSymBs_iff.mp hm with ⟨id', v', hg, hc⟩ | ⟨A, hA, v', hv, hc⟩
    · exact Or.inl ⟨id', v', hg, valContainsSym_of_valContainsSymB hc⟩
    · exact Or.inr ⟨A, hA, by simp only [RegionAbs.containsValsSym, List.any_eq_true]; exact ⟨v', hv, valContainsSym_of_valContainsSymB hc⟩⟩)
  have habs_sym : ∀ (A : RegionAbs), A ∈ Ω'.abs → ∀ (w : Val), w ∈ A.vals → ValHasSymTy σ .bool w := by
    intro A hA w hw τ' hm; exfalso; apply hnv_σ
    have hmem : A.containsValsSym σ = Bool.true := by
      simp only [RegionAbs.containsValsSym, List.any_eq_true]
      exact ⟨w, hw, val_containsSym_of_valContainsSymWithTy_drv (pw_mem_valAllSymTys_iff_valContainsSymWithTy.mp hm)⟩
    exact Or.inr ⟨A, hA, hmem⟩
  have hpwf' := (EvalOp.preserves_partialWF hwf.wf hcond).1
  obtain ⟨hu', hclean', _⟩ := EvalOp.preserves_loanShr hcond hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨henv_bor', hshr_bor', _, _⟩ :=
    EvalOp.preserves_borrowsHaveLoan hcond hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  have hsym_ty := stateHasSymTy_of_evalOp_sym_drv hwf.wf hcond hsym
  have hproj_op := stateProjWF_of_evalOp_noSymB_drv hwf.projWF hcond (fun _ _ => rfl)
  have hwaits_op : Ω'.WaitsOnWF := State.WaitsOnWF.of_abs_eq_map hwf.waitsOnWF (by rw [EvalOp.abs_eq hcond]; exact (List.map_id _).symm) (fun _ => rfl) (fun _ => rfl)
  have hpend_op := State.PendingProjWF.of_evalOp hwf.pendingProjWF hcond
  dsimp only [ofSymbolicStmt]
  iapply (evalOp_ite_nested_sound hcond (.inr ⟨σ, hsym⟩) hwf henv) $$ Hfr
  iintro %b ⟨%hwp_ite, _, %hsym_or⟩ Hfr'
  ihave Hfr_s : OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx (Ω'.substSym σ (.lit (.bool b))) ρ S_sym_ext $$ [Hfr']
  · rcases hsym_or σ hsym with heq | hρσ
    · rw [heq]; iexact Hfr'
    · icases OwnStateNestedBaseFrameAt.elim_drv $$ Hfr' with
        ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
      ihave Hown_s := (OwnStateNested.substSym_bool hρσ hsym_ty hnsymB) $$ Hown
      iapply (OwnStateNestedBaseFrameAt.mk_drv (extSymCtxPin_of_substSym_drv hpin (fun _ _ _ => rfl))) $$ Hown_s
  have hspec : SubstPlainSpec Ω' σ (.lit (.bool b)) :=
    SubstPlainSpec.of_isZeroOf_countSym hzero_σ rfl rfl (by simp [Val.countSym]) (fun _ => ⟨by simp [Val.countSym], fun h => by simp [Val.countSym] at h⟩)
  obtain ⟨hpwf_s, hu_s, hclean_s, habs_s, _⟩ := State.substSym_wf hpwf' hu' hclean' hspec
  obtain ⟨henv_bor_s, hshr_bor_s⟩ := State.substSym_preserves_borrowsHaveLoan (σ := σ) (w := .lit (.bool b)) hu' henv_bor' hshr_bor' rfl
  have hproj_s := stateProjWF_of_substSym_plain_drv (w := Val.lit (.bool b)) hproj_op hnsymB (fun _ => rfl) (fun _ _ => rfl) rfl rfl habs_sym (fun _ _ ht => by cases ht)
  have hwaits_s := State.WaitsOnWF.of_substSym hwaits_op σ (.lit (.bool b))
  have hpend_s := State.PendingProjWF.of_substSym (σ := σ) (w := Val.lit (.bool b)) hpend_op (fun _ => rfl)
  have hslot_s := hwf.pendingProjSlotWF.of_abs_projs_eq (by rw [habs_s, EvalOp.abs_eq hcond])
  have habs_nr_s : ∀ A ∈ (Ω'.substSym σ (.lit (.bool b))).abs, ∀ w ∈ A.vals,
      absValNoNestedRef w = Bool.true := fun A hA w hw => by
    rw [habs_s, EvalOp.abs_eq hcond] at hA; exact hwf.absNoNestedRef A hA w hw
  icases (NestedReorgBaseWF.of_frame_and_abs hpwf_s hu_s hclean_s (Or.inr henv_bor_s) hshr_bor_s
    (fun σ' τ' ⟨A, hA, w, hw, hct⟩ => by rw [habs_s, EvalOp.abs_eq hcond] at hA; exact hwf.symWT σ' τ' (Or.inr ⟨A, hA, w, hw, hct⟩))
    hproj_s hwaits_s hpend_s hslot_s habs_nr_s
    ((hcond.preserves_staticRegionsWFExt hwf.staticRegionsWF).substSym σ rfl)) $$ Hfr_s with ⟨%hwf_s, Hfr_s⟩
  rw [show (if b = true then ofSymbolicStmt s₀ else ofSymbolicStmt s₁) =
    ofSymbolicStmt (if b = true then s₀ else s₁) from (apply_ite ofSymbolicStmt _ _ _).symm]
  irevert Hwp; rw [hwp_ite, LeanDev.ITree.bind_ret]; iintro Hwp
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hvf : Val.lit (Lit.bool false) = Val.false := rfl
    irevert Hfr_s; rw [hvf]; iintro Hfr_s
    have hwf_f : NestedReorgBaseWF (Ω'.substSym σ Val.false) ρ := by rw [← hvf]; exact hwf_s
    ihave Hw := ih₁ $$ HAll %ρ %ctx %Φ_fail %Ψ %(⟨hwf_f, hctx⟩) Hfr_s Hwp
    iapply LLBC.Iris.lwp_wand $$ Hw; iintro %w Hbr; iapply (BranchPostNested.mono_append_right heval₀.length_eq); iexact Hbr
  · simp only [↓reduceIte]
    have hvt : Val.lit (Lit.bool true) = Val.true := rfl
    irevert Hfr_s; rw [hvt]; iintro Hfr_s
    have hwf_t : NestedReorgBaseWF (Ω'.substSym σ Val.true) ρ := by rw [← hvt]; exact hwf_s
    ihave Hw := ih₀ $$ HAll %ρ %ctx %Φ_fail %Ψ %(⟨hwf_t, hctx⟩) Hfr_s Hwp
    iapply LLBC.Iris.lwp_wand $$ Hw; iintro %w Hbr; iapply BranchPostNested.mono_append_left; iexact Hbr

private theorem case_matchSum_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env) {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val}
    {S : List (Outcome × State)} {K : List (ContITree Eff R)} {k : ContITree Eff R}
    (hread : ReadPlace Ω .imm p v) (hbranch : MatchBranch v s₀ s₁ s)
    (ih : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K k) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.matchSum p s₀ s₁) S K k := by
  obtain ⟨isLeft, v', τ, htag, hs⟩ : ∃ (isLeft : Bool) (v' : Val) (τ : Ty),
      v.stripLoans = (if isLeft then .left v' τ else .right v' τ) ∧ s = if isLeft then s₀ else s₁ := by
    rcases hbranch with ⟨v', τ₁, h1, h2⟩ | ⟨v', τ₀, h1, h2⟩
    · exact ⟨true, v', τ₁, h1, h2⟩
    · exact ⟨false, v', τ₀, h1, h2⟩
  subst hs; unfold StmtGoalNested at ih ⊢
  iintro #HAll %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  icases OwnStateNestedBaseFrameAt.elim_drv $$ Hfr with
    ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
  dsimp only [ofSymbolicStmt]
  iapply (lwp_matchSum_tag_nested_sound isLeft hread htag hwf.wf.allUniqueAbs hwf.uniqueLoanShr henv) $$ Hown
  iintro Hown'
  rw [show (if isLeft = true then ofSymbolicStmt s₀ else ofSymbolicStmt s₁) =
    ofSymbolicStmt (if isLeft = true then s₀ else s₁) from (apply_ite ofSymbolicStmt _ _ _).symm]
  ihave Hfr' := (OwnStateNestedBaseFrameAt.mk_drv hpin) $$ Hown'
  iapply ih $$ HAll %ρ %ctx %Φ_fail %Ψ %(⟨hwf, hctx⟩) Hfr' Hwp

private theorem case_matchSymbolic_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env) {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List (ContITree Eff R)} {k₀ k₁ k : ContITree Eff R}
    (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (heval₀ : SymEvalStmtITree prog fnEnv (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) s₀ S₀ K₀ k₀)
    (hk : ∀ ρ, k ρ = LeanDev.ITree.ITree.bind (translatePlaceITree Ω p ρ) fun
      | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv) | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv) | _ => LeanDev.ITree.ITree.ub)
    (ih₀ : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) s₀ S₀ K₀ k₀)
    (ih₁ : ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)) s₁ S₁ K₁ k₁) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁) k := by
  have hnf : ¬ Ω.FreshSym σ := by
    cases hread with | @mk h _ hl _ => exact fun hfr => hfr (EnvStateITree.containsSym_of_lookup hl (stmt_val_containsSym_of_stripLoans_sym_drv v hsym))
  have hne₀ : σ₀ ≠ σ := fun e => hnf (e ▸ hfresh₀)
  have hne₁ : σ₁ ≠ σ := fun e => hnf (e ▸ hfresh₁)
  have hle_w : ∀ (σ₂ : SymId) (τ₂ τ₃ : Ty) (w : Val), Ω.FreshSym σ₂ →
      (w = (Val.sym σ₂ τ₂).left τ₃ ∨ w = (Val.sym σ₂ τ₂).right τ₃) →
      ∀ σ', w.countSym σ' ≤ 1 ∧ (1 ≤ w.countSym σ' → Ω.FreshSym σ') := fun σ₂ τ₂ τ₃ w hfr hw σ' => by
    by_cases heq : σ' = σ₂
    · subst heq; rcases hw with rfl | rfl <;> exact ⟨by simp [Val.countSym], fun _ => hfr⟩
    · rcases hw with rfl | rfl <;> exact ⟨by simp [Val.countSym, beq_false_of_ne heq], fun hc => by simp [Val.countSym, beq_false_of_ne heq] at hc⟩
  unfold StmtGoalNested at ih₀ ih₁ ⊢
  iintro #HAll %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  rw [hk ρ]
  have hsym_ty := stateHasSymTy_of_readPlace_sym hwf.wf hread hsym
  have hnsymB : σ ∉ stateValSymBs Ω := not_mem_stateValSymBs_of_readPlace_sym_drv hwf.wf hread hsym
  icases OwnStateNestedBaseFrameAt.elim_drv $$ Hfr with
    ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
  dsimp only [ofSymbolicStmt]
  iapply (lwp_matchSum_sym_nested_sound hread hsym hfresh₀ hfresh₁ hsym_ty hnsymB hwf.wf.allUniqueAbs
    hwf.uniqueLoanShr henv) $$ Hown
  isplit
  · iintro %dv₀ ⟨%hρσ, %hwp_eq⟩ Hown'
    let ρ₀ := ρ.setVar (.sym σ₀) dv₀
    have hpin₀ := extSymCtxPin_of_substSym_drv (σ := σ) (w := (Val.sym σ₀ τ₀).left τ₁) hpin fun σ' sr hs => by
      obtain ⟨⟨A, hA, τ_b, R_b, hp⟩, _, _, _⟩ := hpin σ' sr hs
      have hne : σ' ≠ σ₀ := fun e => hfresh₀ (e ▸ .inr ⟨A, hA, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨.projBorrows σ' τ_b R_b, hp, by simp [AbsProj.containsSym]⟩⟩)
      simp [Val.containsSym, beq_false_of_ne hne]
    ihave Hfr' := (OwnStateNestedBaseFrameAt.mk_drv hpin₀) $$ Hown'
    obtain ⟨hpwf, hu, hclean, habs_nr_imp, _⟩ := State.substSym_wf_gen (w := (Val.sym σ₀ τ₀).left τ₁)
      hwf.wf hwf.uniqueLoanShr hwf.loanShrClean hsym_ty rfl (by simp [Val.sizeof, Val.ty, Ty.sizeof])
      (by simp [Val.countSym, beq_false_of_ne hne₀.symm]) (hle_w σ₀ τ₀ τ₁ _ hfresh₀ (.inl rfl))
    obtain ⟨henv_bor, hshr_bor⟩ := State.substSym_preserves_borrowsHaveLoan
      (σ := σ) (w := (Val.sym σ₀ τ₀).left τ₁) hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan rfl
    have hproj₀ := stateProjWF_of_substSym_plain_drv (w := (Val.sym σ₀ τ₀).left τ₁) hwf.projWF hnsymB
      (fun _ => rfl) (fun _ _ => rfl) rfl rfl hsym_ty.2 (fun σ' τ' ht => by
        simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at ht; rcases ht with ⟨rfl, rfl⟩; exact hfresh₀)
    have hwaits₀ := State.WaitsOnWF.of_substSym hwf.waitsOnWF σ ((Val.sym σ₀ τ₀).left τ₁)
    have hpend₀ := State.PendingProjWF.of_substSym (σ := σ) (w := (Val.sym σ₀ τ₀).left τ₁) hwf.pendingProjWF (fun _ => rfl)
    have hslot₀ : (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)).PendingProjSlotWF :=
      hwf.pendingProjSlotWF.of_abs_projs_eq
        (by simp only [State.substSym, RegionAbs.substSym, List.map_map, Function.comp_def])
    icases (NestedReorgBaseWF.of_frame_and_abs hpwf hu hclean (Or.inr henv_bor) hshr_bor
      (absSymWT_substSym_left_drv hwf.symWT hρσ hfresh₀ hsym_ty) hproj₀ hwaits₀ hpend₀
      hslot₀ (habs_nr_imp hwf.absNoNestedRef)
      (hwf.staticRegionsWF.substSym σ rfl)) $$ Hfr' with ⟨%hwf₀, Hfr'⟩
    irevert Hwp; rw [hwp_eq, LeanDev.ITree.bind_ret]; dsimp only; iintro Hwp
    ihave Hw := ih₀ $$ HAll %ρ₀ %ctx %Φ_fail %Ψ %(⟨hwf₀, hctx⟩) Hfr' Hwp
    iapply LLBC.Iris.lwp_wand $$ Hw; iintro %w Hbr; iapply BranchPostNested.mono_append_left; iexact Hbr
  · iintro %dv₁ ⟨%hρσ, %hwp_eq⟩ Hown'
    let ρ₁ := ρ.setVar (.sym σ₁) dv₁
    have hpin₁ := extSymCtxPin_of_substSym_drv (σ := σ) (w := (Val.sym σ₁ τ₁).right τ₀) hpin fun σ' sr hs => by
      obtain ⟨⟨A, hA, τ_b, R_b, hp⟩, _, _, _⟩ := hpin σ' sr hs
      have hne : σ' ≠ σ₁ := fun e => hfresh₁ (e ▸ .inr ⟨A, hA, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨.projBorrows σ' τ_b R_b, hp, by simp [AbsProj.containsSym]⟩⟩)
      simp [Val.containsSym, beq_false_of_ne hne]
    ihave Hfr' := (OwnStateNestedBaseFrameAt.mk_drv hpin₁) $$ Hown'
    obtain ⟨hpwf, hu, hclean, habs_nr_imp, _⟩ := State.substSym_wf_gen (w := (Val.sym σ₁ τ₁).right τ₀)
      hwf.wf hwf.uniqueLoanShr hwf.loanShrClean hsym_ty rfl (by simp [Val.sizeof, Val.ty, Ty.sizeof])
      (by simp [Val.countSym, beq_false_of_ne hne₁.symm]) (hle_w σ₁ τ₁ τ₀ _ hfresh₁ (.inr rfl))
    obtain ⟨henv_bor, hshr_bor⟩ := State.substSym_preserves_borrowsHaveLoan
      (σ := σ) (w := (Val.sym σ₁ τ₁).right τ₀) hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan rfl
    have hproj₁ := stateProjWF_of_substSym_plain_drv (w := (Val.sym σ₁ τ₁).right τ₀) hwf.projWF hnsymB
      (fun _ => rfl) (fun _ _ => rfl) rfl rfl hsym_ty.2 (fun σ' τ' ht => by
        simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at ht; rcases ht with ⟨rfl, rfl⟩; exact hfresh₁)
    have hwaits₁ := State.WaitsOnWF.of_substSym hwf.waitsOnWF σ ((Val.sym σ₁ τ₁).right τ₀)
    have hpend₁ := State.PendingProjWF.of_substSym (σ := σ) (w := (Val.sym σ₁ τ₁).right τ₀) hwf.pendingProjWF (fun _ => rfl)
    have hslot₁ : (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)).PendingProjSlotWF :=
      hwf.pendingProjSlotWF.of_abs_projs_eq
        (by simp only [State.substSym, RegionAbs.substSym, List.map_map, Function.comp_def])
    icases (NestedReorgBaseWF.of_frame_and_abs hpwf hu hclean (Or.inr henv_bor) hshr_bor
      (absSymWT_substSym_right_drv hwf.symWT hρσ hfresh₁ hsym_ty) hproj₁ hwaits₁ hpend₁
      hslot₁ (habs_nr_imp hwf.absNoNestedRef)
      (hwf.staticRegionsWF.substSym σ rfl)) $$ Hfr' with ⟨%hwf₁, Hfr'⟩
    irevert Hwp; rw [hwp_eq, LeanDev.ITree.bind_ret]; dsimp only; iintro Hwp
    ihave Hw := ih₁ $$ HAll %ρ₁ %ctx %Φ_fail %Ψ %(⟨hwf₁, hctx⟩) Hfr' Hwp
    iapply LLBC.Iris.lwp_wand $$ Hw; iintro %w Hbr; iapply (BranchPostNested.mono_append_right heval₀.length_eq); iexact Hbr

private theorem case_output_nested {R : Type} {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {env : PL.Iris.VarEnv} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env) {Ω : State} {p : Place} {v v' : Val} {k : ContITree Eff R}
    (hread : ReadPlace Ω .imm p v) (hcopy : CopyVal .llbcSharp Ω v v') :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.output p) [(.unit, Ω)] [k] k := by
  unfold StmtGoalNested; iintro _ %ρ %ctx %Φ_fail %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  icases OwnStateNestedBaseFrameAt.elim_drv $$ Hfr with
    ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
  dsimp only [ofSymbolicStmt]; iapply LLBC.Iris.ltwp_to_lwp
  iapply (stmt_output_nested_sound hread hcopy hwf.wf.allUniqueAbs hwf.uniqueLoanShr henv) $$ Hown
  iintro Hown'; unfold BranchPostNested; iright; iexists 0, (by simp), (by simp), ρ, ctx
  dsimp only [List.getElem_cons_zero]; isplitl []; · ipureintro; exact ⟨rfl, hwf, hctx⟩
  · isplitl [Hown']; · iapply (OwnStateNestedBaseFrameAt.mk_drv hpin) $$ Hown'
    · iexact Hwp

local macro "solve_nested_rec_cases" hsub:term "," hregions:term "," henv:term "," hooks:term : tactic => `(tactic| (
  · exact fun hreorg _ ih => case_reorg_nested $hsub ($hooks).reorg hreorg ih
  · exact fun Ω {R} k => case_skip_nested Ω k
  · exact fun _ _ ih₀ ihc => case_seq_nested ih₀ ihc
  · exact fun hcond _ _ ih => case_ite_concrete_nested $henv rfl hcond ih
  · exact fun hcond _ _ ih => case_ite_concrete_nested $henv rfl hcond ih
  · exact fun hcond hsym he0 _ _ ih0 ih1 => case_ifSymbolic_nested $henv hcond hsym he0 (fun _ => rfl) ih0 ih1
  · exact fun hread hbranch _ ih => case_matchSum_nested $henv hread hbranch ih
  · exact fun hread hsym hfr0 hfr1 he0 _ ih0 ih1 => case_matchSymbolic_nested $henv hread hsym hfr0 hfr1 he0 (fun _ => rfl) ih0 ih1
  · exact fun hread hcopy => case_output_nested $henv hread hcopy
  · exact fun hrv hres hlook hov hupd hfr hszp hszv htys htyv htyp htyb =>
      ($hooks).assign $hsub $henv hrv hres hlook hov hupd hfr hszp hszv htys htyv htyp htyb
  · exact fun Ω {R} k => case_ret_nested Ω k
  · exact fun Ω {R} k => case_panic_nested Ω k
  · exact fun Ω {R} => case_abort_nested Ω
  · exact fun Ω i {R} k => case_brk_nested Ω i k
  · exact fun Ω i {R} k => case_cont_nested Ω i k
  · exact fun _ hcont ihb ihc => case_loop_nested hcont ihb ihc
  · exact fun hfd hargs hinst habs hres hlook hov hupd hfr hszp hszv htys hret htyo htyp htyb hchild hnoPureShr houtlives =>
      ($hooks).call $hsub $hregions $henv hfd hargs hinst habs hres hlook hov hupd hfr hszp hszv htys hret htyo htyp htyb hchild hnoPureShr houtlives
  · exact fun hfd hargs hinst habs hres hlook hov hupd hfr hszp hszv htys hret htyo htyp htyb hchild hedge hnoPureShr =>
      ($hooks).callDagSound $hsub $hregions $henv hfd hargs hinst habs hres hlook hov hupd hfr hszp hszv htys hret htyo htyp htyb hchild hedge hnoPureShr
  · exact fun hfd hargs hinst habs hres hlook hov hupd hfr hszp hszv htys hret htyo htyp htyb hchild hnoPureShr houtlives hinst_p hchild_p hnoPureShr_p hunw ih_unw =>
      ($hooks).callWithPanic $hsub $hregions $henv hfd hargs hinst habs hres hlook hov hupd hfr hszp hszv htys hret htyo htyp htyb hchild hnoPureShr houtlives hinst_p hchild_p hnoPureShr_p hunw ih_unw
  · exact fun hfd hargs hinst habs hres hlook hov hupd hfr hszp hszv htys hret htyo htyp htyb hchild hedge hnoPureShr hinst_p hchild_p hedge_p hnoPureShr_p hunw ih_unw =>
      ($hooks).callDagWithPanic $hsub $hregions $henv hfd hargs hinst habs hres hlook hov hupd hfr hszp hszv htys hret htyo htyp htyb hchild hedge hnoPureShr hinst_p hchild_p hedge_p hnoPureShr_p hunw ih_unw
  · exact fun hlook hfr0 hfr1 hupd0 hupd1 huniq he0 he1 habsShr ih0 ih1 =>
      ($hooks).expandSum $hsub $henv hlook hfr0 hfr1 hupd0 hupd1 huniq habsShr he0 he1 ih0 ih1
  · exact fun _ hlen0 hlen hjoin _ ih => case_join_nested $hsub ($hooks).stateRel hlen0 hlen hjoin ih
  · exact fun hinit _ hlen_b hinv _ hcont ihb ihc => case_loopFixpoint_nested ($hooks).stateRel $hsub hinit hlen_b hinv hcont ihb ihc
  · exact fun _ hlen0 hlen hreorg _ ih => case_postReorg_nested $hsub ($hooks).reorg hlen0 hlen hreorg ih
  · exact fun _ heq ih => case_congr_nested heq ih
  · exact fun s₁ {R} => case_cont_nil_nested s₁
  · exact fun he1 _ ih1 ihr => case_cont_consUnit_nested he1 ih1 ihr
  · exact fun hne _ ihr => case_cont_consNonUnit_nested hne ihr
  · exact fun s {R} => case_loopCont_nil_nested s
  · exact fun _ ihr => case_loopCont_cons_single_nested ihr (fun _ => rfl)
  · exact fun _ ihr => case_loopCont_cons_single_nested ihr (fun _ => rfl)
  · exact fun hloop _ ihl ihr => case_loopCont_consContinueInner_nested hloop ihl ihr
  · exact fun _ ihr => case_loopCont_cons_single_nested ihr (fun _ => rfl)
  · exact fun _ ihr => case_loopCont_cons_single_nested ihr (fun _ => rfl)
  · exact fun _ ihr => case_loopCont_cons_single_nested ihr (fun _ => rfl)
))

private theorem stmt_sound_nested_stmt {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) (hregions : ∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup)
    {bMap : Var → Option PL.BlockId} {env : PL.Iris.VarEnv} (henv : EnvMatchesBMap bMap env)
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hooks : StmtNestedHooks GF Eff CtxWF prog)
    {R : Type} {Ω s S K} {e : ContITree Eff R} (h : SymEvalStmtITree prog fnEnv Ω s S K e) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K e := by
  refine @SymEvalStmtITree.rec Eff prog fnEnv
    (fun {R} Ω s S K e _ =>
      ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext (R := R) Ω s S K e)
    (fun {R} S₀ s₁ S K K₀ _ =>
      ⊢ ContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext (R := R) S₀ s₁ S K K₀)
    (fun {R} S_body s S K K_exit _ =>
      ⊢ LoopContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext (R := R) S_body s S K K_exit)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ h
  solve_nested_rec_cases hsub, hregions, henv, hooks

private theorem stmt_sound_nested_cont {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) (hregions : ∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup)
    {bMap : Var → Option PL.BlockId} {env : PL.Iris.VarEnv} (henv : EnvMatchesBMap bMap env)
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hooks : StmtNestedHooks GF Eff CtxWF prog)
    {R : Type} {S₀ s₁ S} {K K₀ : List (ContITree Eff R)} (h : SymEvalContITree prog fnEnv S₀ s₁ S K K₀) :
    ⊢ ContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S₀ s₁ S K K₀ := by
  refine @SymEvalContITree.rec Eff prog fnEnv
    (fun {R} Ω s S K e _ =>
      ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext (R := R) Ω s S K e)
    (fun {R} S₀ s₁ S K K₀ _ =>
      ⊢ ContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext (R := R) S₀ s₁ S K K₀)
    (fun {R} S_body s S K K_exit _ =>
      ⊢ LoopContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext (R := R) S_body s S K K_exit)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ h
  solve_nested_rec_cases hsub, hregions, henv, hooks

private theorem stmt_sound_nested_loop {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) (hregions : ∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup)
    {bMap : Var → Option PL.BlockId} {env : PL.Iris.VarEnv} (henv : EnvMatchesBMap bMap env)
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hooks : StmtNestedHooks GF Eff CtxWF prog)
    {R : Type} {S_body s S} {K K_exit : List (ContITree Eff R)} (h : SymEvalLoopContITree prog fnEnv S_body s S K K_exit) :
    ⊢ LoopContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S_body s S K K_exit := by
  refine @SymEvalLoopContITree.rec Eff prog fnEnv
    (fun {R} Ω s S K e _ =>
      ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext (R := R) Ω s S K e)
    (fun {R} S₀ s₁ S K K₀ _ =>
      ⊢ ContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext (R := R) S₀ s₁ S K K₀)
    (fun {R} S_body s S K K_exit _ =>
      ⊢ LoopContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext (R := R) S_body s S K K_exit)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ h
  solve_nested_rec_cases hsub, hregions, henv, hooks

theorem stmt_sound_nested_mutual {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) (hregions : ∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup)
    {bMap : Var → Option PL.BlockId} {env : PL.Iris.VarEnv} (henv : EnvMatchesBMap bMap env)
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hooks : StmtNestedHooks GF Eff CtxWF prog) :
    (∀ {R : Type} {Ω s S K} {e : ContITree Eff R} (_ : SymEvalStmtITree prog fnEnv Ω s S K e),
      ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K e) ∧
    (∀ {R : Type} {S₀ s₁ S} {K K₀ : List (ContITree Eff R)} (_ : SymEvalContITree prog fnEnv S₀ s₁ S K K₀),
      ⊢ ContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S₀ s₁ S K K₀) ∧
    (∀ {R : Type} {S_body s S} {K K_exit : List (ContITree Eff R)} (_ : SymEvalLoopContITree prog fnEnv S_body s S K K_exit),
      ⊢ LoopContGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S_body s S K K_exit) :=
  ⟨fun h => stmt_sound_nested_stmt hsub hregions henv hooks h,
   fun h => stmt_sound_nested_cont hsub hregions henv hooks h,
   fun h => stmt_sound_nested_loop hsub hregions henv hooks h⟩

theorem stmt_sound_nested {CtxWF : NestedResCtx GF → Prop}
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) (hregions : ∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup)
    {bMap : Var → Option PL.BlockId} {env : PL.Iris.VarEnv} (henv : EnvMatchesBMap bMap env)
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hooks : StmtNestedHooks GF Eff CtxWF prog)
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List (ContITree Eff R)} {e : ContITree Eff R}
    (heval : SymEvalStmtITree prog fnEnv Ω s S K e) :
    ⊢ StmtGoalNested CtxWF γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K e :=
  (stmt_sound_nested_mutual hsub hregions henv hooks).1 heval

end NestedDriver

end LeanDev.LLBCSharp.IrisWP
