import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedExpandLift

/-!
# Stage 1b Nested Lifting of `endSharedReservedBorrow` & `activateReserved` (`ReorgSoundNestedActResLift`)

Lifts the remaining two Stage 1a non-nested `ReorgITreeM` constructors (`endSharedReservedBorrow`
and `activateReserved`) directly to `OwnStateNested` / `OwnStateNestedBaseFrameAt` and
`NestedReorgBaseWF` for arbitrary `ctx : NestedResCtx GF`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

section ActResNestedLift

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ## Section 1: Pure Helpers & `NestedReorgBaseWF` Preservation -/

private theorem stateAbs_map_projs_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem ExtSymCtxPin.of_update_ar {S_sym_ext S_sym S_sym' : SymCtx} {Ω Ω' : State}
    {h : Hole} {w : Val} (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) (hupd : Ω.update h w = some Ω')
    (hw : ∀ σ, (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → w.containsSym σ = Bool.false)
    (hS : ∀ σ sr, S_sym_ext σ = some sr →
      (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → S_sym' σ = S_sym σ) :
    ExtSymCtxPin S_sym_ext S_sym' Ω' := by
  intro σ sr hs
  obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ sr hs
  have hprojs := stateAbs_map_projs_update hupd
  refine ⟨?_, ?_, ?_, (hS σ sr hs ⟨A, hA, τ, R, hp⟩ hnv).trans hss⟩
  · obtain ⟨A', hA', hp'⟩ := List.mem_map.mp (hprojs ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA)
    exact ⟨A', hA', τ, R, hp' ▸ hp⟩
  · intro A' hA' p hp' hpl hpid
    obtain ⟨B, hB, hpB⟩ := List.mem_map.mp (hprojs.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA')
    exact hnl B hB p (hpB ▸ hp') hpl hpid
  · intro hc
    rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
    · rw [hw σ ⟨A, hA, τ, R, hp⟩ hnv] at hwc; cases hwc
    · exact hnv hΩc

private theorem ExtSymCtxPin.of_update₂_ar {S_sym_ext S_sym S_sym' : SymCtx} {Ω Ω₁ Ω₂ : State}
    {h₁ h₂ : Hole} {w₁ w₂ : Val} (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hupd₁ : Ω.update h₁ w₁ = some Ω₁) (hupd₂ : Ω₁.update h₂ w₂ = some Ω₂)
    (hw₁ : ∀ σ, (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → w₁.containsSym σ = Bool.false)
    (hw₂ : ∀ σ, (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → w₂.containsSym σ = Bool.false)
    (hS : ∀ σ sr, S_sym_ext σ = some sr →
      (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → S_sym' σ = S_sym σ) :
    ExtSymCtxPin S_sym_ext S_sym' Ω₂ := by
  intro σ sr hs
  obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ sr hs
  have hprojs₁ := stateAbs_map_projs_update hupd₁
  have hprojs₂ := stateAbs_map_projs_update hupd₂
  refine ⟨?_, ?_, ?_, (hS σ sr hs ⟨A, hA, τ, R, hp⟩ hnv).trans hss⟩
  · obtain ⟨A', hA', hp'⟩ := List.mem_map.mp (hprojs₂ ▸ hprojs₁ ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA)
    exact ⟨A', hA', τ, R, hp' ▸ hp⟩
  · intro A' hA' p hp' hpl hpid
    obtain ⟨B, hB, hpB⟩ := List.mem_map.mp (hprojs₁.symm ▸ hprojs₂.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA')
    exact hnl B hB p (hpB ▸ hp') hpl hpid
  · intro hc
    rcases EnvStateITree.containsValsSym_of_update hupd₂ hc with hw₂c | hΩ₁c
    · rw [hw₂ σ ⟨A, hA, τ, R, hp⟩ hnv] at hw₂c; cases hw₂c
    · rcases EnvStateITree.containsValsSym_of_update hupd₁ hΩ₁c with hw₁c | hΩc
      · rw [hw₁ σ ⟨A, hA, τ, R, hp⟩ hnv] at hw₁c; cases hw₁c
      · exact hnv hΩc

private theorem valContainsSymWithTy_of_update_bot_imp {z z' : Val} {vh : ValHole} {τ_b : Ty}
    {σ : SymId} {τ : Ty} (hvu : z.update vh (.bot τ_b) = some z') :
    valContainsSymWithTy z' σ τ = Bool.true → valContainsSymWithTy z σ τ = Bool.true := by
  intro hc
  induction z generalizing vh z' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; cases hc
    · rw [Val.update_prepend] at hvu; cases δ <;> cases hvu
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; cases hc
    · rw [Val.update_prepend] at hvu; cases δ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      · obtain ⟨a', ha', rfl⟩ := hvu; simp only [valContainsSymWithTy, Bool.or_eq_true] at hc ⊢
        exact hc.imp (iha ha') id
      · obtain ⟨b', hb', rfl⟩ := hvu; simp only [valContainsSymWithTy, Bool.or_eq_true] at hc ⊢
        exact hc.imp id (ihb hb')
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; cases hc
    · rw [Val.update_prepend] at hvu; cases δ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu; simpa [valContainsSymWithTy] using ih ha' (by simpa [valContainsSymWithTy] using hc)

private theorem valContainsSymWithTy_of_update_general {z z' w : Val} {vh : ValHole}
    {σ : SymId} {τ : Ty} (hvu : z.update vh w = some z')
    (hc : valContainsSymWithTy z' σ τ = Bool.true) :
    valContainsSymWithTy w σ τ = Bool.true ∨ valContainsSymWithTy z σ τ = Bool.true := by
  induction z generalizing vh z' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inl hc
    · rw [Val.update_prepend] at hvu; cases δ <;> cases hvu
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inl hc
    · rw [Val.update_prepend] at hvu; cases δ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      · obtain ⟨a', ha', rfl⟩ := hvu; simp only [valContainsSymWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with ha | hb
        · exact (iha ha' ha).imp id Or.inl
        · exact .inr (.inr hb)
      · obtain ⟨b', hb', rfl⟩ := hvu; simp only [valContainsSymWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with ha | hb
        · exact .inr (.inl ha)
        · exact (ihb hb' hb).imp id Or.inr
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact .inl hc
    · rw [Val.update_prepend] at hvu; cases δ <;> simp only [Option.map_eq_some_iff] at hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [valContainsSymWithTy] using ih ha' (by simpa [valContainsSymWithTy] using hc)

private theorem valContainsSymWithTy_of_lookup_ar {z u : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hlk : z.lookup vh = some u) (hc : valContainsSymWithTy u σ τ = Bool.true) :
    valContainsSymWithTy z σ τ = Bool.true := by
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact hc
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlk <;> split at hlk <;> try contradiction
    · cases hlk; exact ih ‹_› (by simp [valContainsSymWithTy, hc])
    · cases hlk; exact ih ‹_› (by simp [valContainsSymWithTy, hc])
    · cases hlk; exact ih ‹_› (by simpa [valContainsSymWithTy] using hc)
    · cases hlk; exact ih ‹_› (by simpa [valContainsSymWithTy] using hc)
    · cases hlk; exact ih ‹_› (by simpa [valContainsSymWithTy] using hc)
    · cases hlk; exact ih ‹_› (by simpa [valContainsSymWithTy] using hc)

private theorem containsLoanMut_of_val_lookup_update_false_ar {z z' v_old w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : z.lookup vh = some v_old) (hvu : z.update vh w = some z')
    (hno : v_old.containsLoanMut ℓ = Bool.false)
    (hc : z.containsLoanMut ℓ = Bool.true) :
    z'.containsLoanMut ℓ = Bool.true := by
  induction z generalizing vh z' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hc] at hno; cases hno
    · rw [Val.lookup_prepend] at hvl; cases δ <;> cases hvl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hc] at hno; cases hno
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · obtain ⟨a', ha', rfl⟩ := hvu
        simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        exact hc.imp (iha hvl ha') id
      · obtain ⟨b', hb', rfl⟩ := hvu
        simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        exact hc.imp id (ihb hvl hb')
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; rw [hc] at hno; cases hno
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [Val.containsLoanMut] using ih hvl ha' (by simpa [Val.containsLoanMut] using hc)

private theorem NestedReorgBaseWF.preserves_endSharedReservedBorrow {Ω Ω' : State} {ρ : SemEnv Eff}
    {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
    (hwf : NestedReorgBaseWF Ω ρ) (hlook : Ω.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v')) (hupd : Ω.update h (.bot v.ty) = some Ω') :
    NestedReorgBaseWF Ω' ρ := by
  have hreorg : ReorgITreeM (E := Eff) (R := PUnit) .llbcSharp Ω Ω' (fun _ => .panic) (fun _ => .panic) :=
    .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  have hnn : hreorg.IsNonNested := .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  have hp := ReorgITreeM.preserves_partialWF hwf.wf hnn
  obtain ⟨_, hu', hclean'⟩ := hreorg.preserves_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨hebl', hshr'⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hsym' : StateSymWT (Ω.set id₀ v_r') ρ := fun σ τ hc => by
    apply hwf.symWT σ τ
    rcases hc with ⟨id', w', hg', hwc⟩ | ⟨B, hB, w, hw, hwc⟩
    · by_cases hid' : id' = id₀
      · subst hid'; rw [State.set_self] at hg'; cases hg'
        exact .inl ⟨id', v_r, hget, valContainsSymWithTy_of_update_bot_imp hvu hwc⟩
      · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', w', hg', hwc⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, w, hw, hwc⟩
  have hproj' := hwf.projWF.preserves_endSharedReservedBorrow hwf.wf.allUniqueAbs hlook hv hnotInAbs
    (by simpa [State.set] using hupd)
  have hwaits' := ReorgITreeM.preserves_waitsOnWF hreorg hwf.waitsOnWF
  have hpend' : (Ω.set id₀ v_r').PendingProjWF := {
    loan_ty := fun A hA ℓ₀ τ₀ R₀ hp₀ => hwf.pendingProjWF.loan_ty A (by simpa [State.set] using hA) ℓ₀ τ₀ R₀ hp₀
    loan_borrow := fun A hA ℓ₀ τ₀ R₀ hp₀ => by
      obtain ⟨B, hB, hmem, hw⟩ := hwf.pendingProjWF.loan_borrow A (by simpa [State.set] using hA) ℓ₀ τ₀ R₀ hp₀
      exact ⟨B, by simpa [State.set] using hB, hmem, hw⟩
    borrow_ty := fun A hA ℓ₀ τ₀ R₀ hp₀ => hwf.pendingProjWF.borrow_ty A (by simpa [State.set] using hA) ℓ₀ τ₀ R₀ hp₀
    borrow_loan := fun A hA ℓ₀ τ₀ R₀ hp₀ => by
      have hlm := hwf.pendingProjWF.borrow_loan A (by simpa [State.set] using hA) ℓ₀ τ₀ R₀ hp₀
      rcases hlm with ⟨id', w', hg', hcm⟩ | ⟨B, hB, hcm⟩
      · by_cases hid' : id' = id₀
        · subst hid'; rw [hget] at hg'; cases hg'
          refine .inl ⟨id', v_r', by rw [State.set_self],
            containsLoanMut_of_val_lookup_update_false_ar hvl hvu ?_ hcm⟩
          rcases hv with ⟨τ_b, rfl | rfl⟩ <;> rfl
        · exact .inl ⟨id', w', by rwa [State.set_ne _ _ hid'], hcm⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hcm⟩
  }
  exact ⟨hp, hu', hclean', hebl', hshr', hsym', hproj', hwaits', hpend',
    hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF,
    by simpa [State.set] using hwf.absNoNestedRef,
    hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩

private theorem list_perm_append_right_cancel {α : Type} {xs ys zs : List α}
    (hp : (xs ++ zs).Perm (ys ++ zs)) : xs.Perm ys := by
  classical
  rw [List.perm_iff_count] at hp ⊢
  intro a
  have h := hp a
  simp only [List.count_append] at h
  omega

private theorem valAllSymBs_lookup_nodup {v_r u : Val} {vh : ValHole}
    (hnd : (valAllSymBs v_r).Nodup) (hlk : v_r.lookup vh = some u) : (valAllSymBs u).Nodup := by
  induction v_r generalizing vh u with
  | symB _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact hnd
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair _ _ iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact hnd
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlk <;> try contradiction
      · exact iha (List.nodup_append.mp hnd).1 hlk
      · exact ihb (List.nodup_append.mp hnd).2.1 hlk
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact hnd
    · rw [Val.lookup_prepend] at hlk
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlk <;> try contradiction
      exact ih hnd hlk
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact hnd
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk

private theorem valSymBLinear_of_stateValSymBs_nodup {Ω : State} {id : Ident} {v_r u : Val} {vh : ValHole}
    (hnd : (stateValSymBs Ω).Nodup) (hget : Ω id = some v_r) (hlk : v_r.lookup vh = some u) :
    valSymBLinear u = Bool.true := by
  classical
  have hvr_nd : (valAllSymBs v_r).Nodup := by
    dsimp only [stateValSymBs] at hnd
    have hdel := (List.Perm.append_right _ (stateEnvSymBs_delete hget)).nodup_iff.mp hnd
    exact (List.nodup_append.mp (List.nodup_append.mp hdel).1).1
  simpa [valSymBLinear] using valAllSymBs_lookup_nodup hvr_nd hlk

private theorem nodup_stateValSymBs_disjoint_env {Ω : State} {id₁ id₂ : Ident} {v₁ v₂ : Val}
    (hnd : (stateValSymBs Ω).Nodup) (hg₁ : Ω id₁ = some v₁) (hg₂ : Ω id₂ = some v₂)
    (hne : id₁ ≠ id₂) (σ : SymId) (h₁ : σ ∈ valAllSymBs v₁) (h₂ : σ ∈ valAllSymBs v₂) : False := by
  classical
  dsimp only [stateValSymBs] at hnd
  have hdel₁ := (List.Perm.append_right _ (stateEnvSymBs_delete hg₁)).nodup_iff.mp hnd
  have hg₂' : Iris.Std.get? (Iris.Std.delete Ω.env id₁) id₂ = some v₂ := by
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
    split
    · next he => subst he; exact absurd rfl hne
    · exact hg₂
  have hdel₂ := (List.Perm.append_right _ ((stateEnvSymBs_delete hg₂').append_left _)).nodup_iff.mp hdel₁
  have hdisj := (List.nodup_append.mp (List.nodup_append.mp hdel₂).1).2.2
  exact hdisj σ h₁ σ (List.mem_append.mpr (.inl h₂)) rfl

private theorem nodup_stateValSymBs_disjoint_env_abs {Ω : State} {id : Ident} {v : Val}
    {B : RegionAbs} {w : Val} (hnd : (stateValSymBs Ω).Nodup)
    (hg : Ω id = some v) (hB : B ∈ Ω.abs) (hw : w ∈ B.vals)
    (σ : SymId) (h₁ : σ ∈ valAllSymBs v) (h₂ : σ ∈ valAllSymBs w) : False := by
  classical
  dsimp only [stateValSymBs] at hnd
  have hdel := (List.Perm.append_right _ (stateEnvSymBs_delete hg)).nodup_iff.mp hnd
  have hdisj := (List.nodup_append.mp hdel).2.2
  exact hdisj σ (List.mem_append.mpr (.inl h₁)) σ (List.mem_flatMap.mpr ⟨B, hB, List.mem_flatMap.mpr ⟨w, hw, h₂⟩⟩) rfl

private theorem valContainsSymB_of_val_findSharedLoan? {v w : Val} {ℓ : Loan} {σ : SymId}
    (hf : v.findSharedLoan? ℓ = some w) (hc : valContainsSymB σ w = Bool.true) :
    valContainsSymB σ v = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [Val.findSharedLoan?] using hf)
  | loanShr ℓ' a ih =>
    simp only [Val.findSharedLoan?] at hf
    split at hf
    · cases hf; simpa [valContainsSymB] using hc
    · exact ih hf
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hfa : a.findSharedLoan? ℓ with
    | some _ => rw [hfa] at hf; cases hf; simp [valContainsSymB, iha hfa]
    | none => rw [hfa] at hf; simp [valContainsSymB, ihb hf]

private theorem mem_valAllSymBs_of_val_findSharedLoan? {v w : Val} {ℓ : Loan} {σ : SymId}
    (hf : v.findSharedLoan? ℓ = some w) (hm : σ ∈ valAllSymBs w) : σ ∈ valAllSymBs v :=
  mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_findSharedLoan? hf (mem_valAllSymBs_iff.mp hm))

private theorem valContainsOwnedSymB_false_of_findSharedLoan? {v w : Val} {ℓ : Loan} {σ : SymId}
    (hlin : valSymBLinear v = Bool.true) (hf : v.findSharedLoan? ℓ = some w)
    (hm : σ ∈ valAllSymBs w) : valContainsOwnedSymB σ v = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | loanShr _ _ => rfl
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    exact ih hlin (by simpa [Val.findSharedLoan?] using hf)
  | pair a b iha ihb =>
    have hlin_a : valSymBLinear a = Bool.true := decide_eq_true (List.nodup_append.mp (of_decide_eq_true hlin)).1
    have hlin_b : valSymBLinear b = Bool.true := decide_eq_true (List.nodup_append.mp (of_decide_eq_true hlin)).2.1
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hfa : a.findSharedLoan? ℓ with
    | some _ =>
      rw [hfa] at hf; cases hf
      have hnb : valContainsOwnedSymB σ b = Bool.false := Bool.eq_false_iff.mpr fun ho =>
        valSymBLinear_pair_disjoint_sym hlin σ (mem_valAllSymBs_of_val_findSharedLoan? hfa hm)
          (mem_valAllSymBs_iff.mpr (valContainsOwnedSymB_imp ho))
      simp [valContainsOwnedSymB, iha hlin_a hfa, hnb]
    | none =>
      rw [hfa] at hf
      have hna : valContainsOwnedSymB σ a = Bool.false := Bool.eq_false_iff.mpr fun ho =>
        valSymBLinear_pair_disjoint hlin σ (mem_valAllSymBs_of_val_findSharedLoan? hf hm)
          (mem_valAllSymBs_iff.mpr (valContainsOwnedSymB_imp ho))
      simp [valContainsOwnedSymB, hna, ihb hlin_b hf]

private theorem insideSharedValue_prepend' (δ : ValStep) (vh : ValHole) :
    (Hole.ValHole.prepend δ vh).insideSharedValue = (if δ = .loanShr then Bool.true else vh.insideSharedValue) := by
  induction vh with
  | here => cases δ <;> rfl
  | step vh δ' ih =>
    cases δ' <;> simp only [Hole.ValHole.prepend, ValHole.insideSharedValue, ih]
    all_goals split <;> rfl

private theorem valContainsOwnedSymB_false_of_findSharedLoan?_lookup
    {v_r v w : Val} {vh : ValHole} {ℓ ℓ' : Loan} {σ : SymId}
    (hlin : valSymBLinear v_r = Bool.true)
    (hlook : v_r.lookup vh = some (.loanShr ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hne : ℓ' ≠ ℓ)
    (hf : v_r.findSharedLoan? ℓ' = some w)
    (hc : valContainsSymB σ w = Bool.true) :
    valContainsOwnedSymB σ v = Bool.false := by
  have hm : σ ∈ valAllSymBs w := mem_valAllSymBs_iff.mpr hc
  suffices H : ∀ (vh : ValHole) {v_r : Val}, valSymBLinear v_r = Bool.true →
      v_r.lookup vh = some (.loanShr ℓ v) → vh.insideSharedValue = Bool.false →
      v_r.findSharedLoan? ℓ' = some w → valContainsOwnedSymB σ v = Bool.false from
    H vh hlin hlook hnotShr hf
  intro vh
  refine agHole_prepend_induction
    (motive := fun vh => ∀ {v_r : Val}, valSymBLinear v_r = Bool.true →
      v_r.lookup vh = some (.loanShr ℓ v) → vh.insideSharedValue = Bool.false →
      v_r.findSharedLoan? ℓ' = some w → valContainsOwnedSymB σ v = Bool.false)
    (fun {v_r} hlin hlook _ hf => by
      simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      have hfv : v.findSharedLoan? ℓ' = some w := by
        simpa [Val.findSharedLoan?, beq_false_of_ne hne.symm] using hf
      exact valContainsOwnedSymB_false_of_findSharedLoan?
        (by simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin) hfv hm)
    (fun δ₀ vh' ih {v_r} hlin hlook hnotShr hf => by
      rw [Val.lookup_prepend] at hlook
      rw [insideSharedValue_prepend'] at hnotShr
      have hnotShr' : vh'.insideSharedValue = Bool.false := by split at hnotShr <;> simp_all
      cases δ₀ with
      | fst =>
        cases v_r with
        | pair a b =>
          simp only [Val.lookup, Option.bind_some] at hlook
          have hlin_a : valSymBLinear a = Bool.true := decide_eq_true (List.nodup_append.mp (of_decide_eq_true hlin)).1
          simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
          cases hfa : a.findSharedLoan? ℓ' with
          | some _ => rw [hfa] at hf; cases hf; exact ih hlin_a hlook hnotShr' hfa
          | none =>
            rw [hfa] at hf
            exact Bool.eq_false_iff.mpr fun ho =>
              valSymBLinear_pair_disjoint hlin σ (mem_valAllSymBs_of_val_findSharedLoan? hf hm)
                (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook
                  (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho)))
        | _ => simp [Val.lookup] at hlook
      | snd =>
        cases v_r with
        | pair a b =>
          simp only [Val.lookup, Option.bind_some] at hlook
          have hlin_b : valSymBLinear b = Bool.true := decide_eq_true (List.nodup_append.mp (of_decide_eq_true hlin)).2.1
          simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
          cases hfa : a.findSharedLoan? ℓ' with
          | some _ =>
            rw [hfa] at hf; cases hf
            exact Bool.eq_false_iff.mpr fun ho =>
              valSymBLinear_pair_disjoint_sym hlin σ (mem_valAllSymBs_of_val_findSharedLoan? hfa hm)
                (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook
                  (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho)))
          | none => rw [hfa] at hf; exact ih hlin_b hlook hnotShr' hf
        | _ => simp [Val.lookup] at hlook
      | left =>
        cases v_r with
        | left a _ =>
          simp only [Val.lookup, Option.bind_some] at hlook
          have hlin_a : valSymBLinear a = Bool.true := by
            simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
          exact ih hlin_a hlook hnotShr' (by simpa [Val.findSharedLoan?] using hf)
        | _ => simp [Val.lookup] at hlook
      | right =>
        cases v_r with
        | right a _ =>
          simp only [Val.lookup, Option.bind_some] at hlook
          have hlin_a : valSymBLinear a = Bool.true := by
            simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
          exact ih hlin_a hlook hnotShr' (by simpa [Val.findSharedLoan?] using hf)
        | _ => simp [Val.lookup] at hlook
      | borrowMut =>
        cases v_r with
        | borrowMut _ a =>
          simp only [Val.lookup, Option.bind_some] at hlook
          have hlin_a : valSymBLinear a = Bool.true := by
            simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin
          exact ih hlin_a hlook hnotShr' (by simpa [Val.findSharedLoan?] using hf)
        | _ => simp [Val.lookup] at hlook
      | loanShr => simp at hnotShr)
    vh

private theorem stateValSymBs_update_env_diff {Ω Ω' : State} {h : Hole} {u w : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') :
    (stateValSymBs Ω' ++ valAllSymBs u).Perm (stateValSymBs Ω ++ valAllSymBs w) := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  have hv_perm : (valAllSymBs v_r' ++ valAllSymBs u).Perm (valAllSymBs v_r ++ valAllSymBs w) :=
    valAllSymBs_update_perm hvl hvu
  dsimp only [stateValSymBs, State.set]
  have hcount : ∀ σ,
      (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u).count σ =
      (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w).count σ := by
    intro σ
    have hc := List.perm_iff_count.mp hv_perm σ
    simp only [List.count_append] at hc ⊢
    omega
  have h1 : (stateEnvSymBs (Iris.Std.insert Ω.env id v_r') ++
      Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u).Perm
      (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u) :=
    (stateEnvSymBs_insert_delete.append_right _).append_right _
  have h2 : (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
      Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u).Perm
      (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w) :=
    List.perm_iff_count.mpr hcount
  have h3 : (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
      Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w).Perm
      (stateEnvSymBs Ω.env ++ Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w) :=
    ((stateEnvSymBs_delete hget).symm.append_right _).append_right _
  exact (h1.trans h2).trans h3

private theorem stateValSymBs_update_env_perm {Ω Ω' : State} {h : Hole} {u w : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') (hp : (valAllSymBs w).Perm (valAllSymBs u)) :
    (stateValSymBs Ω').Perm (stateValSymBs Ω) := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  have hv_perm : (valAllSymBs v_r' ++ valAllSymBs u).Perm (valAllSymBs v_r ++ valAllSymBs u) :=
    (valAllSymBs_update_perm hvl hvu).trans (List.Perm.append_left _ hp)
  have hv_r_perm : (valAllSymBs v_r').Perm (valAllSymBs v_r) :=
    list_perm_append_right_cancel hv_perm
  dsimp only [stateValSymBs, State.set]
  exact ((stateEnvSymBs_insert_delete.trans (hv_r_perm.append_right _)).trans
    (stateEnvSymBs_delete hget).symm).append_right _

private theorem NestedReorgBaseWF.preserves_activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' : State}
    {ρ : SemEnv Eff} {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hwf : NestedReorgBaseWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
    (hclear₂ : Ω₁.update h_loan v = some Ω₂) (hnoLoan : Ω₂.FreshLoan ℓ)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hty : EqUpToRegions (stateValTy Ω v) τ) :
    NestedReorgBaseWF Ω' ρ := by
  have hreorg : ReorgITreeM (E := Eff) (R := PUnit) .llbcSharp Ω Ω' (fun _ => .panic) (fun _ => .panic) :=
    .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
  have hnn : hreorg.IsNonNested :=
    .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
  have hp := ReorgITreeM.preserves_partialWF hwf.wf hnn
  obtain ⟨_, hu', hclean'⟩ := hreorg.preserves_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨hebl', hshr'⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  obtain ⟨hdisj, hlook₃, _, _, _, _, _, _⟩ :=
    reorg_activateReserved_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hupd₂
  have hsym' : StateSymWT Ω' ρ := by
    intro σ τ₀ hc
    apply hwf.symWT σ τ₀
    obtain ⟨id_b, v_rb, v_rb₃, _, hget_b, hvl_b, hvu_b, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
    obtain ⟨id_l, v_rl₃, v_rl', _, hget₃_l, hvl_l₃, hvu_l', rfl⟩ :=
      id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
    have hlook_l' : Ω.lookup h_loan = some (.loanShr ℓ v) := hloan
    have hstep₁ : ∀ {σ τ₀}, stateContainsSymWithTy (Ω.set id_b v_rb₃) σ τ₀ →
        stateContainsSymWithTy Ω σ τ₀ := by
      intro σ τ₀ hs
      rcases hs with ⟨id', w', hg', hwc⟩ | ⟨B, hB, w, hw, hwc⟩
      · by_cases hid' : id' = id_b
        · subst hid'; rw [State.set_self] at hg'; cases hg'
          rcases valContainsSymWithTy_of_update_general hvu_b hwc with hvw | hvr
          · have hv_st := stateContainsSymWithTy_of_lookup hloan
              (by simpa [valContainsSymWithTy] using hvw)
            exact hv_st
          · exact .inl ⟨id', v_rb, hget_b, hvr⟩
        · rw [State.set_ne _ _ hid'] at hg'; exact .inl ⟨id', w', hg', hwc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, w, hw, hwc⟩
    rcases hc with ⟨id', w', hg', hwc⟩ | ⟨B, hB, w, hw, hwc⟩
    · by_cases hid' : id' = id_l
      · subst hid'; rw [State.set_self] at hg'; cases hg'
        rcases valContainsSymWithTy_of_update_general hvu_l' hwc with hlm | hvr
        · simp [valContainsSymWithTy] at hlm
        · exact hstep₁ (.inl ⟨id', v_rl₃, hget₃_l, hvr⟩)
      · rw [State.set_ne _ _ hid'] at hg'; exact hstep₁ (.inl ⟨id', w', hg', hwc⟩)
    · exact hstep₁ (.inr ⟨B, by simpa [State.set] using hB, w, hw, hwc⟩)
  have hproj' := hwf.projWF.preserves_activateReserved hwf.wf.allUniqueAbs hloan hbor hloanNotAbs hborNotAbs
    hvalid hupd₁ hupd₂
  have hwaits' := ReorgITreeM.preserves_waitsOnWF hreorg hwf.waitsOnWF
  have hpend' : Ω'.PendingProjWF := {
    loan_ty := fun A hA ℓ₀ τ₀ R₀ hp₀ => by
      have hA₀ : A ∈ Ω.abs := by
        obtain ⟨id_b, _, _, _, _, _, _, rfl⟩ := id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
        obtain ⟨id_l, _, _, _, _, _, _, rfl⟩ := id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
        simpa [State.set] using hA
      exact hwf.pendingProjWF.loan_ty A hA₀ ℓ₀ τ₀ R₀ hp₀
    loan_borrow := fun A hA ℓ₀ τ₀ R₀ hp₀ => by
      have habs : Ω'.abs = Ω.abs :=
        (State.update_abs_eq_of_not_insideAbs hloanNotAbs hupd₂).trans
          (State.update_abs_eq_of_not_insideAbs hborNotAbs hupd₁)
      rw [habs] at hA ⊢
      exact hwf.pendingProjWF.loan_borrow A hA ℓ₀ τ₀ R₀ hp₀
    borrow_ty := fun A hA ℓ₀ τ₀ R₀ hp₀ => by
      have habs : Ω'.abs = Ω.abs :=
        (State.update_abs_eq_of_not_insideAbs hloanNotAbs hupd₂).trans
          (State.update_abs_eq_of_not_insideAbs hborNotAbs hupd₁)
      rw [habs] at hA
      exact hwf.pendingProjWF.borrow_ty A hA ℓ₀ τ₀ R₀ hp₀
    borrow_loan := fun A hA ℓ₀ τ₀ R₀ hp₀ => by
      have habs : Ω'.abs = Ω.abs :=
        (State.update_abs_eq_of_not_insideAbs hloanNotAbs hupd₂).trans
          (State.update_abs_eq_of_not_insideAbs hborNotAbs hupd₁)
      rw [habs] at hA
      have hlm := hwf.pendingProjWF.borrow_loan A hA ℓ₀ τ₀ R₀ hp₀
      obtain ⟨id_b, v_rb, v_rb₃, _, hget_b, hvl_b, hvu_b, rfl⟩ :=
        id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
      obtain ⟨id_l, v_rl₃, v_rl', _, hget₃_l, hvl_l₃, hvu_l', rfl⟩ :=
        id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
      have hstep₁ : ∀ {ℓ₀}, Ω.containsLoanMut ℓ₀ → (Ω.set id_b v_rb₃).containsLoanMut ℓ₀ := by
        intro ℓ₀ h
        rcases h with ⟨id', u', hg, hcm⟩ | ⟨B, hB, hcm⟩
        · by_cases hid' : id' = id_b
          · subst hid'; rw [hget_b] at hg; cases hg
            exact .inl ⟨id', v_rb₃, State.set_self ..,
              containsLoanMut_of_val_lookup_update_false_ar hvl_b hvu_b rfl hcm⟩
          · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hcm⟩
        · exact .inr ⟨B, by simpa [State.set] using hB, hcm⟩
      rcases hstep₁ hlm with ⟨id', u', hg, hcm⟩ | ⟨B, hB, hcm⟩
      · by_cases hid' : id' = id_l
        · subst hid'; rw [hget₃_l] at hg; cases hg
          have hv_nm : ∀ w : Val, w.canEndMutBor = Bool.true → w.containsLoanMut ℓ₀ = Bool.false := fun w hw => by
            induction w <;> simp_all [Val.canEndMutBor, Val.containsLoanMut]
          exact .inl ⟨id', v_rl', State.set_self ..,
            containsLoanMut_of_val_lookup_update_false_ar hvl_l₃ hvu_l'
              (by simp [Val.containsLoanMut, hv_nm v hvalid]) hcm⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hcm⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hcm⟩
  }
  have habs_eq : Ω'.abs = Ω.abs :=
    (State.update_abs_eq_of_not_insideAbs hloanNotAbs hupd₂).trans
      (State.update_abs_eq_of_not_insideAbs hborNotAbs hupd₁)
  exact ⟨hp, hu', hclean', hebl', hshr', hsym', hproj', hwaits', hpend',
    hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF,
    fun B hB w hw => hwf.absNoNestedRef B (habs_eq ▸ hB) w hw,
    hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩

/-! ## Section 2: `reorg_endSharedReservedBorrow_nested_sound` -/

theorem reorg_endSharedReservedBorrow_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    {Ω Ω' : State} {ρ : SemEnv Eff}
    {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
    (hwf : NestedReorgBaseWF Ω ρ) (hlook : Ω.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v')) (hupd : Ω.update h (.bot v.ty) = some Ω') :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M
        iprop(⌜NestedReorgBaseWF Ω' ρ⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext) := by
  have hwf' := hwf.preserves_endSharedReservedBorrow
    hlook hv hnotInBor hnotInAbs hloan hupd
  obtain ⟨id, v_root, v_root', hr, hget, hvl, hvu, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hns : h.insideSharedValue = Bool.false := insideSharedValue_of_insideBorrowedValue_false hnotInBor
  have hns_vh_s : (holeToValHole h).insideSharedValue = Bool.false := by
    rw [holeToValHole_insideSharedValue]; exact hns
  have hns_vh : (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole]; exact hns_vh_s
  have hno_u : ∀ ℓ', v.containsLoanShr ℓ' = Bool.false := fun ℓ' => by
    rcases hv with ⟨τ_b, rfl | rfl⟩ <;> rfl
  have hfind : ∀ ℓ', (Ω.set id v_root').findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' :=
    findSharedLoanVal?_eq_of_update_no_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hns hlook
      (by simpa [State.set] using hupd) hno_u (fun _ => rfl)
  iintro Hframe
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨%hpure, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hpure with ⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases OwnIdEntry.lookup_acc hvl hns_vh_s $$ Hid with
    ⟨%v_llbc, %hv_root, %u_llbc, %hu, %f_u, %f_ctx, %fl_u, %fl_ctx, %loc?,
     ⟨%_, %_, %hρ_root, %hvl_llbc, %hhl_hv, %hf_id, %hfl_id, %hno_loc⟩, Hpt, Hu, Hclose_id⟩
  have htok_ex : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_u fl_u v u_llbc hu S_sym ⊢
      ∃ q : PosFrac,
        ⌜f_u = FracMap.single ℓ q.toShrFrac ∧ fl_u = FracMap.empty ∧
         ((∃ τ_b, v = .borrowShr ℓ τ_b ∧ u_llbc = .borrowShr (L ℓ)) ∨
          (∃ τ_b, v = .borrowRes ℓ τ_b ∧ u_llbc = .borrowRes (L ℓ)))⌝ ∗
        optShrTok (GF := GF) γt L S ℓ (some q.toShrFrac) := by
    rcases hv with ⟨τ_b, rfl | rfl⟩
    · dsimp only [OwnValLoanFrac]
      iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩
      rcases hp with ⟨rfl, hSℓ, _, rfl, rfl⟩
      iexists q; isplitl []; · ipureintro; exact ⟨rfl, rfl, Or.inl ⟨τ_b, rfl, rfl⟩⟩
      dsimp only [optShrTok]; iexists a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hSℓ
    · dsimp only [OwnValLoanFrac]
      iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩
      rcases hp with ⟨rfl, hSℓ, _, rfl, rfl⟩
      iexists q; isplitl []; · ipureintro; exact ⟨rfl, rfl, Or.inr ⟨τ_b, rfl, rfl⟩⟩
      dsimp only [optShrTok]; iexists a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hSℓ
  icases htok_ex $$ Hu with ⟨%q, ⟨%hf_u, %hfl_u, %hu_shape⟩, Htok⟩
  have hsz_bot : (toLLBCTy v.ty).sizeof = 1 := by
    rw [sizeof_toLLBCTy]; rcases hv with ⟨τ_b, rfl | rfl⟩ <;> rfl
  have hupd_pair : v_root.update (holeToValHole h) (.bot v.ty) = some v_root' ∧
      (loc? = none → valHasNoBorrowMutAndLoans v_root' = Bool.true) :=
    ⟨hvu, fun hnone => valHasNoBorrowMutAndLoans_of_update (hno_loc hnone) rfl hvu⟩
  ihave Hbot_f := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (ρ := ρ.vars) v.ty hu (S_sym := S_sym)
  icases Hclose_id $$ %(.bot v.ty) %(.bot (toLLBCTy v.ty)) %hu %FracMap.empty %FracMap.empty %v_root' %hupd_pair Hbot_f with
    ⟨%v_llbc', %hv', ⟨%hvl_upd, %hhl_upd⟩, Hre_id⟩
  have hv'_eq : hv' = hv_root :=
    (Option.some.inj ((dataValUpdate?_self hv_root (holeToValHole h) hhl_hv).symm.trans hhl_upd)).symm
  ihave Hpt' : LLBC.Iris.LUpd γt M (optPointsToLoc (GF := GF) γt loc? v_llbc') $$ [Hpt]
  · cases loc? with
    | none => dsimp only [optPointsToLoc]; iapply LLBC.Iris.LUpd_intro; ipureintro; trivial
    | some loc =>
      dsimp only [optPointsToLoc]
      rcases hu_shape with ⟨τ_b, rfl, hll⟩ | ⟨τ_b, rfl, hll⟩
      · subst hll
        iapply (LLBC.Iris.reorg_endSharedReservedBorrow hvl_llbc (Or.inl rfl) hvl_upd hsz_bot hns_vh) $$ Hpt
      · subst hll
        iapply (LLBC.Iris.reorg_endSharedReservedBorrow hvl_llbc (Or.inr rfl) hvl_upd hsz_bot hns_vh) $$ Hpt
  imod Hpt' with Hpt''
  have hρ_root' : v_root'.isBot = Bool.false → ρ.vars.lookup? (identKey id) = some hv' := fun hb => by
    have hvr_nb : v_root.isBot = Bool.false := by
      rcases Hole.ValHole.cases_head (holeToValHole h) with hh | ⟨δ₀, vh', hh⟩
      · rw [hh] at hvu; cases hvu; cases hb
      · rw [hh, Val.update_prepend] at hvu
        cases v_root with
        | bot _ => cases δ₀ <;> simp at hvu
        | _ => rfl
    rw [hv'_eq]; exact hρ_root hvr_nb
  ihave Hid' := Hre_id $$ Hpt'' %hρ_root'
  have hfl_ctx_eq : FracMap.add FracMap.empty fl_ctx = loanFracsEnv id := by
    rw [FracMap.empty_add, hfl_id, hfl_u, FracMap.empty_add]
  ihave Hid'' : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap
      (fun id' => if id' == id then f_ctx else fracsEnv id') loanFracsEnv id v_root' $$ [Hid']
  · iapply (OwnIdEntry.congr_frac (by simp [FracMap.empty_add]) (by simp [hfl_ctx_eq])) $$ Hid'
  ihave hpool' := shrTokBag_deposit_single γt L S ℓ q.toShrFrac hls hcov $$ [Htok Hpool]
  · iframe Htok Hpool
  have hf_id' : fracsEnv id = FracMap.add f_u f_ctx := hf_id
  let f_pool' := FracMap.add (FracMap.single ℓ q.toShrFrac) f_pool
  let ls_pool' := if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool
  have hnd_ls' : ls_pool'.Nodup := by
    by_cases hmem : ℓ ∈ ls_pool <;> simp [ls_pool', hmem, hls]
  have hcov' : ∀ ℓ', (f_pool' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool' := by
    intro ℓ' hs
    simp only [f_pool', FracMap.isSome_add, FracMap.isSome_single, Bool.or_eq_true, beq_iff_eq] at hs
    by_cases hmem : ℓ ∈ ls_pool <;> simp only [ls_pool', hmem, ↓reduceIte]
    · rcases hs with rfl | h'; exact hmem; exact hcov ℓ' h'
    · rcases hs with rfl | h'; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hcov ℓ' h')
  have htotal :
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id v_root').env
        (fun id' => if id' == id then f_ctx else fracsEnv id'))
        (foldAbsFrac (Ω.set id v_root').abs fracsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv)
        (foldAbsFrac Ω.abs fracsOut)) := by
    dsimp only [f_pool', State.set_abs]
    rw [FracMap.add_comm (FracMap.single ℓ q.toShrFrac) f_pool, ← hf_u]
    exact fracTotal_move_id_to_pool hget hf_id'
  have hfold_l : foldEnvFrac (Ω.set id v_root').env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
    have hfeq : (fun id' => if id' == id then loanFracsEnv id else loanFracsEnv id') = loanFracsEnv :=
      funext fun id' => by by_cases he : id' = id <;> simp [he]
    have h1 := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv id) hget (w := v_root')
    rw [hfeq] at h1
    exact h1.trans (foldEnvFrac_delete loanFracsEnv hget).symm
  have hcls_back : ∀ ℓ', (Ω.set id v_root').containsLoanShr ℓ' → Ω.containsLoanShr ℓ' := by
    rintro ℓ' (⟨id', u', hg, hcs⟩ | ⟨B, hB, hcs⟩)
    · by_cases hid' : id' = id
      · subst hid'; rw [State.set_self] at hg; cases hg
        rcases containsLoanShr_of_val_update hvu hcs with h0 | hbot
        · exact .inl ⟨id', v_root, hget, h0⟩
        · cases hbot
      · rw [State.set_ne _ _ hid'] at hg; exact .inl ⟨id', u', hg, hcs⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hcs⟩
  have hℓ_has_shr : Ω.containsLoanShr ℓ :=
    (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
      (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
  have hsb_v_perm : (valAllSymBs v_root').Perm (valAllSymBs v_root) := by
    have hsb_u : valAllSymBs v = [] := by rcases hv with ⟨τ_b, rfl | rfl⟩ <;> rfl
    have h := valAllSymBs_update_perm hvl hvu
    simpa [hsb_u, valAllSymBs] using h
  have hsb_perm : (stateValSymBs (Ω.set id v_root')).Perm (stateValSymBs Ω) := by
    dsimp only [stateValSymBs, State.set]
    have h1 := stateEnvSymBs_insert_delete (env := Ω.env) (id := id) (w := v_root')
    have h2 := stateEnvSymBs_delete hget
    exact ((h1.trans (hsb_v_perm.append_right _)).trans h2.symm).append_right _
  have hsb_nd' : (stateValSymBs (Ω.set id v_root')).Nodup := hsb_perm.nodup_iff.mpr hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs (Ω.set id v_root'), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_dom σ (hsb_perm.subset hm)
  have hproj_dom' : ∀ A ∈ (Ω.set id v_root').abs, ∀ p ∈ A.projs,
      p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    simpa [State.set] using hproj_dom
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs (Ω.set id v_root')) $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  iapply LLBC.Iris.LUpd_intro
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L, S, S_sym, uMap, (fun id' => if id' == id then f_ctx else fracsEnv id'), loanFracsEnv,
    fracsReq, fracsOut, f_pool', ls_pool'
  isplitl []
  · ipureintro
    exact ExtSymCtxPin.of_update_ar hExt hupd
      (fun _ _ _ => by rcases hv with ⟨τ_b, rfl | rfl⟩ <;> rfl)
      (fun _ _ _ _ _ => rfl)
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨by simpa [State.set] using hnd, hsb_nd', hsb_dom', hproj_dom', hnd_ls', hcov',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext,
      by simpa [State.set] using hdag⟩, by simpa [HandoffEdgesWF, State.set] using hedges⟩
    · intro ℓ' hc'
      exact optFracIsPos_add_right (hpool_res ℓ' (hcls_back ℓ' hc'))
    · intro ℓ' ⟨id', u', hg, hcs⟩
      rw [htotal, hfold_l]
      by_cases hid' : id' = id
      · subst hid'; rw [State.set_self] at hg; cases hg
        rcases containsLoanShr_of_val_update hvu hcs with h0 | hbot
        · exact hshr_e ℓ' ⟨id', v_root, hget, h0⟩
        · cases hbot
      · rw [State.set_ne _ _ hid'] at hg; exact hshr_e ℓ' ⟨id', u', hg, hcs⟩
    · intro ℓ' A hA hcs
      rw [htotal]; exact hshr_a ℓ' A (by simpa [State.set] using hA) hcs
    · intro ℓ' q' hq
      obtain ⟨hbor_ℓ', hno_ℓ', hft_ℓ'⟩ := hqt ℓ' q' hq
      have hne_ℓ : ℓ' ≠ ℓ := fun heq => hno_ℓ' (heq ▸ hℓ_has_shr)
      refine ⟨?_, fun hc' => hno_ℓ' (hcls_back ℓ' hc'), by rw [htotal]; exact hft_ℓ'⟩
      rcases hbor_ℓ' with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
      · by_cases hid' : id' = id
        · subst hid'; rw [hget] at hg; cases hg
          refine .inl ⟨id', v_root', by rw [State.set_self],
            containsBorrowShrRes_of_val_lookup_update_false hvl hvu ?_ hc⟩
          rcases hv with ⟨τ_b, rfl | rfl⟩ <;> simp [Val.containsBorrowShrRes, hne_ℓ]
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    · intro ℓ' hs; rw [htotal] at hs; exact hS ℓ' hs
    · intro ℓ' v_shr hf'; rw [hfind] at hf'; exact hval ℓ' v_shr hf'
    · exact hagree.congr_state (fun ℓ' _ _ => hfind ℓ') (fun ℓ' _ => hfind ℓ')
    · intro ℓ' ℓ_pl hLe
      obtain ⟨hcl, hncs, hncm, hL_eq⟩ := hL_ext ℓ' ℓ_pl hLe
      have hne_ℓ : ℓ' ≠ ℓ := fun heq => hncs (heq ▸ hℓ_has_shr)
      refine ⟨?_, fun hc' => hncs (hcls_back ℓ' hc'), ?_, hL_eq⟩
      · rcases hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
        · by_cases hid' : id' = id
          · subst hid'; rw [hget] at hg; cases hg
            refine .inl ⟨id', v_root', State.set_self .., containsLoan_of_val_lookup_update_false hvl hvu ?_ hc⟩
            rcases hv with ⟨τ_b, rfl | rfl⟩ <;> simp [Val.containsLoan, hne_ℓ]
          · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid'], hc⟩
        · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
      · rintro (⟨id', u', hg, hcm⟩ | ⟨B, hB, hcm⟩)
        · by_cases hid' : id' = id
          · subst hid'; rw [State.set_self] at hg; cases hg
            rcases containsLoanMut_of_val_update hvu hcm with h0 | hbot
            · exact hncm (.inl ⟨id', v_root, hget, h0⟩)
            · cases hbot
          · rw [State.set_ne _ _ hid'] at hg; exact hncm (.inl ⟨id', u', hg, hcm⟩)
        · exact hncm (.inr ⟨B, by simpa [State.set] using hB, hcm⟩)
  isplitl [Hid'' Hrest]
  · dsimp only [State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    isplitl [Hid'']; · iexact Hid''
    · iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hdel => by
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne
          exact OwnIdEntry.congr_frac (by simp [Ne.symm hne])) $$ Hrest
  · dsimp only [State.set]; iframe Habs hpool' Hsb'

/-! ## Section 3: `reorg_activateReserved_nested_sound` -/

private theorem activateReserved_facts
    {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {ρ : SemEnv Eff}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
    (hclear₂ : Ω₁.update h_loan v = some Ω₂) (hnoLoan : Ω₂.FreshLoan ℓ)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω') :
    h_borrow.Disjoint h_loan ∧ h_borrow.insideSharedValue = Bool.false ∧
      (∀ A ∈ Ω.abs, A.containsLoan ℓ = Bool.false) ∧
      (∀ ℓ', ℓ' ≠ ℓ → Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ') ∧
      Ω'.findSharedLoanVal? ℓ = none ∧
      (∀ id' w', Ω' id' = some w' → w'.containsLoanShr ℓ = Bool.false) ∧
      (∀ id' w', Ω' id' = some w' → valContainsBorrowShrRes ℓ w' = Bool.false) ∧
      (∀ id' w', HoleRoot.id id' ≠ h_loan.root → HoleRoot.id id' ≠ h_borrow.root →
        Ω id' = some w' → valContainsBorrowShrRes ℓ w' = Bool.false) ∧
      (∀ {qTargets ρ S}, ShrCtxLocalEvalAgree qTargets Ω ρ S →
        ShrCtxLocalEvalAgree qTargets Ω' ρ (S.put ℓ none)) := by
  obtain ⟨hdisj, hlook₃, _, _, _, _, hfind₃, hfind'⟩ :=
    reorg_activateReserved_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hupd₂
  have hborNotInShr : h_borrow.insideSharedValue = Bool.false :=
    insideSharedValue_false_of_lookup_badInShared_pos hwf.loanShrClean hbor
      (hwf.wf.allUniqueAbs.uniqueAbsIn h_borrow) (by simp [Val.badInShared])
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ v) := by
    rw [State.lookup_of_update_disjoint hdisj hclear₁, hloan]
  obtain ⟨id_b, v_rb, v_rb₁, hr_b, hget_b, hvl_b, hvu_b₁, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hborNotAbs hbor hclear₁
  obtain ⟨id_l, v_rl₁, v_rl₂, hr_l, hget₁_l, hvl₁_l, hvu_l₂, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hloanNotAbs hlook₁ hclear₂
  have hlook₂_v : ((Ω.set id_b v_rb₁).set id_l v_rl₂).lookup h_loan = some v := by
    obtain ⟨v', hu', hlk'⟩ := Val.update_lookup_self v_rl₁ (holeToValHole h_loan) hvl₁_l v
    rw [hvu_l₂] at hu'; cases hu'
    rw [State.lookup_eq_root_valLookup]
    simp only [Hole.ofRoot, hr_l, State.lookup]
    rw [State.set_self]; simp [hlk']
  have hv_no_loan : v.containsLoan ℓ = Bool.false :=
    Bool.eq_false_iff.mpr fun hc => hnoLoan (State.containsLoan_of_lookup hlook₂_v hc)
  have habs_no_loan : ∀ A ∈ Ω.abs, A.containsLoan ℓ = Bool.false := fun A hA =>
    Bool.eq_false_iff.mpr fun hc => hnoLoan (Or.inr ⟨A, by simpa [State.set] using hA, hc⟩)
  have hid_ne_no_loan : ∀ id' w', HoleRoot.id id' ≠ h_loan.root → HoleRoot.id id' ≠ h_borrow.root →
      Ω id' = some w' → w'.containsLoan ℓ = Bool.false := fun id' w' hl hb hget =>
    Bool.eq_false_iff.mpr fun hc => by
      have hnl : id' ≠ id_l := fun h => hl (by subst h; exact hr_l.symm)
      have hnb : id' ≠ id_b := fun h => hb (by subst h; exact hr_b.symm)
      exact hnoLoan (Or.inl ⟨id', w', by rw [State.set_ne _ _ hnl, State.set_ne _ _ hnb]; exact hget, hc⟩)
  obtain ⟨id_b', v_rb', v_rb₃, hr_b', hget_b', hvl_b', hvu_b₃, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
  obtain ⟨id_l', v_rl₃, v_rl', hr_l', hget₃_l, hvl₃_l, hvu_l', rfl⟩ :=
    id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
  have h_id_b : id_b' = id_b := by rw [hr_b'] at hr_b; cases hr_b; rfl
  have h_id_l : id_l' = id_l := by rw [hr_l'] at hr_l; cases hr_l; rfl
  subst id_b'; subst id_l'
  rw [hget_b] at hget_b'; cases hget_b'
  have hv_ts := Val.treeSum_zero_of_containsLoan_false ℓ hv_no_loan
  have htree_Ω' : ∀ (f : Val → Nat),
      (∀ w₀ : Val, w₀.containsLoan ℓ = Bool.false → w₀.treeSum f = 0) →
      (Val.bot (.refMut 0 τ_b)).treeSum f = 0 → (Val.loanMut ℓ τ).treeSum f = 0 →
      v.treeSum f = 0 → (Val.borrowMut ℓ v).treeSum f = 0 →
      ∀ id' w', ((Ω.set id_b v_rb₃).set id_l v_rl') id' = some w' → w'.treeSum f = 0 := by
    intro f hclean hfb hfl hfv hfbm id' w' hget'
    have h₂_zero : ∀ id₀ w₀, ((Ω.set id_b v_rb₁).set id_l v_rl₂) id₀ = some w₀ →
        w₀.treeSum f = 0 := fun id₀ w₀ hg₀ =>
      hclean w₀ (Bool.eq_false_iff.mpr fun hc => hnoLoan (Or.inl ⟨id₀, w₀, hg₀, hc⟩))
    by_cases heq_lb : id_l = id_b
    · subst heq_lb
      by_cases hid' : id' = id_l
      · subst hid'; rw [State.set_self] at hget'; cases hget'
        rw [State.set_self] at hget₁_l hget₃_l; cases hget₁_l; cases hget₃_l
        have t1 := Val.treeSum_update_add f hvl_b hvu_b₁
        have t2 := Val.treeSum_update_add f hvl₁_l hvu_l₂
        have t3 := Val.treeSum_update_add f hvl_b' hvu_b₃
        have t4 := Val.treeSum_update_add f hvl₃_l hvu_l'
        have hz2 := h₂_zero _ v_rl₂ (by rw [State.set_self])
        omega
      · rw [State.set_ne _ _ hid', State.set_ne _ _ hid'] at hget'
        exact h₂_zero id' w' (by rw [State.set_ne _ _ hid', State.set_ne _ _ hid']; exact hget')
    · by_cases hid_l : id' = id_l
      · subst hid_l; rw [State.set_self] at hget'; cases hget'
        rw [State.set_ne _ _ heq_lb] at hget₁_l hget₃_l
        rw [hget₁_l] at hget₃_l; cases hget₃_l
        have t2 := Val.treeSum_update_add f hvl₁_l hvu_l₂
        have t4 := Val.treeSum_update_add f hvl₃_l hvu_l'
        have hz2 := h₂_zero _ v_rl₂ (by rw [State.set_self])
        omega
      · rw [State.set_ne _ _ hid_l] at hget'
        by_cases hid_b : id' = id_b
        · subst hid_b; rw [State.set_self] at hget'; cases hget'
          have t1 := Val.treeSum_update_add f hvl_b hvu_b₁
          have t3 := Val.treeSum_update_add f hvl_b' hvu_b₃
          have hz1 := h₂_zero _ v_rb₁ (by rw [State.set_ne _ _ (Ne.symm heq_lb), State.set_self])
          omega
        · rw [State.set_ne _ _ hid_b] at hget'
          exact h₂_zero id' w' (by rw [State.set_ne _ _ hid_l, State.set_ne _ _ hid_b]; exact hget')
  have henv_no_loanShr : ∀ id' w', ((Ω.set id_b v_rb₃).set id_l v_rl') id' = some w' →
      w'.containsLoanShr ℓ = Bool.false := fun id' w' hg =>
    (Val.treeSum_fLoanShr_zero_iff ℓ w').mp (htree_Ω' (fLoanShr ℓ)
      (fun _ hw => (Val.treeSum_zero_of_containsLoan_false ℓ hw).2) rfl
      (by simp [Val.treeSum, fLoanShr]) hv_ts.2 (by simpa [Val.treeSum, fLoanShr] using hv_ts.2) id' w' hg)
  have henv_no_br : ∀ id' w', ((Ω.set id_b v_rb₃).set id_l v_rl') id' = some w' →
      valContainsBorrowShrRes ℓ w' = Bool.false := fun id' w' hg =>
    (Val.treeSum_fBorShrRes_zero_iff ℓ w').mp (htree_Ω' (fBorShrRes ℓ)
      (fun _ hw => (Val.treeSum_zero_of_containsLoan_false ℓ hw).1) rfl
      (by simp [Val.treeSum, fBorShrRes]) hv_ts.1 (by simpa [Val.treeSum, fBorShrRes] using hv_ts.1) id' w' hg)
  refine ⟨hdisj, hborNotInShr, habs_no_loan, fun ℓ' hn => (hfind' ℓ' hn).trans (hfind₃ ℓ'),
    State.findSharedLoanVal?_eq_none_of_no_loanShr henv_no_loanShr (fun A hA => by
      have ha := habs_no_loan A (by simpa [State.set] using hA)
      exact Bool.eq_false_iff.mpr fun hc => by
        have hc' : A.containsLoan ℓ = Bool.true := by
          simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
          simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
          obtain ⟨u, hu, hcs⟩ := hc
          refine Or.inl ⟨u, hu, ?_⟩
          clear hu; induction u with
          | loanShr ℓ₀ u₀ ih =>
            simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hcs
            simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq]
            exact hcs.elim Or.inl (fun h => Or.inr (ih h))
          | borrowMut ℓ₀ u₀ ih =>
            simp only [Val.containsLoanShr] at hcs
            simp only [Val.containsLoan, Bool.or_eq_true]
            exact Or.inr (ih hcs)
          | pair u₀ u₁ ih₀ ih₁ =>
            simp only [Val.containsLoanShr, Bool.or_eq_true] at hcs
            simp only [Val.containsLoan, Bool.or_eq_true]
            exact hcs.elim (fun h => Or.inl (ih₀ h)) (fun h => Or.inr (ih₁ h))
          | left u₀ _ ih | right u₀ _ ih =>
            simpa [Val.containsLoanShr, Val.containsLoan] using ih hcs
          | _ => simp [Val.containsLoanShr] at hcs
        rw [ha] at hc'; cases hc'),
    henv_no_loanShr, henv_no_br, fun id' w' hl hb hg =>
      (Val.treeSum_fBorShrRes_zero_iff ℓ w').mp
        (Val.treeSum_zero_of_containsLoan_false ℓ (hid_ne_no_loan id' w' hl hb hg)).1,
    fun {qTargets ρ' S} hagree ℓ' u_pl hv_s hq hS => ?_⟩
  have hne : ℓ' ≠ ℓ := fun heq => by subst heq; simp [ShrCtx.put] at hS
  have hS_orig : S ℓ' = some (u_pl, hv_s) := by simpa [ShrCtx.put, hne] using hS
  obtain ⟨w, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hS_orig
  have hstep : ∀ ℓ'' w'', ℓ'' ≠ ℓ → Ω.findSharedLoanVal? ℓ'' = some w'' →
      w''.containsLoan ℓ = Bool.false ∧ ((Ω.set id_b v_rb₃).set id_l v_rl').findSharedLoanVal? ℓ'' = some w'' := by
    intro ℓ'' w'' hne'' hfind''
    have hf₁ : (Ω.set id_b v_rb₁).findSharedLoanVal? ℓ'' = Ω.findSharedLoanVal? ℓ'' :=
      update_preserves_findSharedLoanVal?_of_find_eq hwf.wf.allUniqueAbs hwf.uniqueLoanShr
        hborNotInShr hbor hclear₁ (by simp [Val.countLoanShr]) rfl
    have hall₁ : (Ω.set id_b v_rb₁).AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hclear₁]; exact hwf.wf.allUniqueAbs
    have hu₁ : (Ω.set id_b v_rb₁).UniqueLoanShr := fun ℓ₀ =>
      (hwf.uniqueLoanShr ℓ₀).of_hole_update_le (valHoleAdditive_countLoanShr ℓ₀) hbor hclear₁
        (hwf.wf.allUniqueAbs.uniqueAbsIn h_borrow) (by simp [Val.countLoanShr])
    have hvc : v.containsLoanShr ℓ'' = Bool.false := Val.containsLoanShr_false_of_canEndMutBor ℓ'' hvalid
    have hvf : v.findSharedLoan? ℓ'' = none :=
      Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false hvc)
    have hf₂ : ((Ω.set id_b v_rb₁).set id_l v_rl₂).findSharedLoanVal? ℓ'' =
        (Ω.set id_b v_rb₁).findSharedLoanVal? ℓ'' :=
      update_preserves_findSharedLoanVal?_of_find_eq hall₁ hu₁ hnotInShr hlook₁ hclear₂
        (by rw [Val.countLoanShr_eq_zero_of_containsLoanShr_false hvc]; exact Nat.zero_le _)
        (by simp [Val.findSharedLoan?, hne''.symm, hvf])
    have hnw : w''.containsLoan ℓ = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hnoLoan (State.containsLoan_of_findSharedLoanVal?
        (by rw [hf₂, hf₁]; exact hfind'') hc)
    exact ⟨hnw, by rw [(hfind' ℓ'' hne'').trans (hfind₃ ℓ''), hfind'']⟩
  obtain ⟨hw_nl, hfw'⟩ := hstep ℓ' w hne hfw
  exact ⟨w, hfw', evalVal_congr_ne_loan hew hw_nl hstep⟩

private theorem canEndMutBor_noLoan {v : Val} (hv : v.canEndMutBor = Bool.true) :
    valHasNoLoanShr v = Bool.true ∧ (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
      (∀ ℓ, v.containsLoanMut ℓ = Bool.false) := by
  refine ⟨?_, fun ℓ => Val.containsLoanShr_false_of_canEndMutBor ℓ hv, fun ℓ => ?_⟩
  · induction v <;> simp_all [Val.canEndMutBor, valHasNoLoanShr]
  · induction v <;> simp_all [Val.canEndMutBor, Val.containsLoanMut]

private theorem activateReserved_no_loanShr' {Ω Ω' : State} {ℓ : Loan}
    (habsNoLoan : ∀ A ∈ Ω.abs, A.containsLoan ℓ = Bool.false)
    (henvNoLoanShr : ∀ id' w', Ω' id' = some w' → w'.containsLoanShr ℓ = Bool.false)
    (habs_eq : Ω'.abs = Ω.abs) : ¬ Ω'.containsLoanShr ℓ := by
  rintro (⟨id', w', hg', hcs⟩ | ⟨A, hA', hcs⟩)
  · rw [henvNoLoanShr id' w' hg'] at hcs; cases hcs
  · rw [RegionAbs.containsLoanShr_false_of_containsLoan_false (habsNoLoan A (habs_eq ▸ hA'))] at hcs; cases hcs

private theorem activateReserved_containsLoan_fwd {Ω Ω₃ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ ℓ' : Loan} {τ τ_b : Ty} {v : Val}
    (hdisj : h_borrow.Disjoint h_loan)
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hborNotAbs : h_borrow.insideAbs = Bool.false) (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hne : ℓ' ≠ ℓ) (hcl : Ω.containsLoan ℓ') :
    Ω'.containsLoan ℓ' := by
  by_cases hv_cl : v.containsLoan ℓ' = Bool.true
  · obtain ⟨_, hlook₃_b⟩ := State.update_lookup_self hbor (.borrowMut ℓ v)
    rw [hupd₁] at hlook₃_b
    have hlook'_b : Ω'.lookup h_borrow = some (.borrowMut ℓ v) := by
      rw [State.lookup_of_update_disjoint ⟨hdisj.2, hdisj.1⟩ hupd₂]
      exact Option.some.inj hlook₃_b.1 ▸ hlook₃_b.2
    exact State.containsLoan_of_lookup hlook'_b (by simp [Val.containsLoan, hv_cl])
  · have hv_cl_f : v.containsLoan ℓ' = Bool.false := Bool.eq_false_iff.mpr hv_cl
    obtain ⟨id_b, v_rb, v_rb₃, _, hget_b, hvl_b, hvu_b₃, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
    obtain ⟨id_l, v_rl₃, v_rl', _, hget₃_l, hvl_l₃, hvu_l', rfl⟩ :=
      id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
    have hstep₁ : Ω.containsLoan ℓ' → (Ω.set id_b v_rb₃).containsLoan ℓ' := by
      rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases hid : id' = id_b
        · subst hid; rw [hget_b] at hg; cases hg
          exact .inl ⟨id', v_rb₃, State.set_self ..,
            containsLoan_of_val_lookup_update_false hvl_b hvu_b₃ (by simp [Val.containsLoan, hne]) hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    rcases hstep₁ hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
    · by_cases hid : id' = id_l
      · subst hid; rw [hget₃_l] at hg; cases hg
        exact .inl ⟨id', v_rl', State.set_self ..,
          containsLoan_of_val_lookup_update_false hvl_l₃ hvu_l' (by simp [Val.containsLoan, hne, hv_cl_f]) hc⟩
      · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩

private theorem activateReserved_containsLoanMut_back {Ω Ω₃ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ ℓ' : Loan} {τ τ_b : Ty} {v : Val}
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hborNotAbs : h_borrow.insideAbs = Bool.false) (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hne : ℓ' ≠ ℓ) (hcm : Ω'.containsLoanMut ℓ') :
    Ω.containsLoanMut ℓ' := by
  have hv_nm := (canEndMutBor_noLoan hvalid).2.2 ℓ'
  obtain ⟨id_b, v_rb, v_rb₃, _, hget_b, _, hvu_b₃, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
  obtain ⟨id_l, v_rl₃, v_rl', _, hget₃_l, _, hvu_l', rfl⟩ :=
    id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
  have hstep₂ : ((Ω.set id_b v_rb₃).set id_l v_rl').containsLoanMut ℓ' → (Ω.set id_b v_rb₃).containsLoanMut ℓ' := by
    rintro (⟨id', w', hg', hc⟩ | ⟨B, hB, hc⟩)
    · by_cases hid : id' = id_l
      · subst hid; rw [State.set_self] at hg'; cases hg'
        rcases containsLoanMut_of_val_update hvu_l' hc with h0 | hlm
        · exact .inl ⟨id', v_rl₃, hget₃_l, h0⟩
        · simp [Val.containsLoanMut, hne] at hlm
      · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', w', hg', hc⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
  rcases hstep₂ hcm with ⟨id', w', hg', hc⟩ | ⟨B, hB, hc⟩
  · by_cases hid : id' = id_b
    · subst hid; rw [State.set_self] at hg'; cases hg'
      rcases containsLoanMut_of_val_update hvu_b₃ hc with h0 | hbm
      · exact .inl ⟨id', v_rb, hget_b, h0⟩
      · simp [Val.containsLoanMut, hv_nm] at hbm
    · rw [State.set_ne _ _ hid] at hg'; exact .inl ⟨id', w', hg', hc⟩
  · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩

private theorem activateReserved_containsBorrowShrRes_fwd {Ω Ω₃ Ω' : State} {h_loan h_borrow : Hole}
    {ℓ ℓ' : Loan} {τ τ_b : Ty} {v : Val}
    (hdisj : h_borrow.Disjoint h_loan)
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hborNotAbs : h_borrow.insideAbs = Bool.false) (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hne : ℓ' ≠ ℓ) (hbr : Ω.containsBorrowShrRes ℓ') :
    Ω'.containsBorrowShrRes ℓ' := by
  by_cases hv_br : v.containsBorrowShrRes ℓ' = Bool.true
  · obtain ⟨_, hlook₃_b⟩ := State.update_lookup_self hbor (.borrowMut ℓ v)
    rw [hupd₁] at hlook₃_b
    have hlook'_b : Ω'.lookup h_borrow = some (.borrowMut ℓ v) := by
      rw [State.lookup_of_update_disjoint ⟨hdisj.2, hdisj.1⟩ hupd₂]
      exact Option.some.inj hlook₃_b.1 ▸ hlook₃_b.2
    rw [State.containsBorrowShrRes_iff_anyValTree]
    exact State.AnyValTree.of_lookup hlook'_b (by
      have hp : 0 < v.treeSum (fBorShrRes ℓ') :=
        Nat.pos_of_ne_zero fun hz => by
          rw [← valContainsBorrowShrRes_eq, (Val.treeSum_fBorShrRes_zero_iff ℓ' v).mp hz] at hv_br
          cases hv_br
      simp only [Val.treeSum, fBorShrRes]; omega)
  · have hv_br_f : v.containsBorrowShrRes ℓ' = Bool.false := Bool.eq_false_iff.mpr hv_br
    obtain ⟨id_b, v_rb, v_rb₃, _, hget_b, hvl_b, hvu_b₃, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
    obtain ⟨id_l, v_rl₃, v_rl', _, hget₃_l, hvl_l₃, hvu_l', rfl⟩ :=
      id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
    have hstep₁ : Ω.containsBorrowShrRes ℓ' → (Ω.set id_b v_rb₃).containsBorrowShrRes ℓ' := by
      rintro (⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases hid : id' = id_b
        · subst hid; rw [hget_b] at hg; cases hg
          exact .inl ⟨id', v_rb₃, by rw [State.set_self],
            containsBorrowShrRes_of_val_lookup_update_false hvl_b hvu_b₃
              (by simp [Val.containsBorrowShrRes, hne]) hc⟩
        · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
      · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
    rcases hstep₁ hbr with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
    · by_cases hid : id' = id_l
      · subst hid; rw [hget₃_l] at hg; cases hg
        exact .inl ⟨id', v_rl', by rw [State.set_self],
          containsBorrowShrRes_of_val_lookup_update_false hvl_l₃ hvu_l'
            (by simpa [Val.containsBorrowShrRes] using hv_br_f) hc⟩
      · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩

private theorem FracMap.add_empty_left (f : FracMap) : FracMap.add FracMap.empty f = f := by
  funext ℓ; rfl

private theorem Val.containsLoanShr_of_lookup {v : Val} {vh : ValHole} {ℓ : Loan} {w : Val}
    (hlook : v.lookup vh = some (.loanShr ℓ w)) : v.containsLoanShr ℓ = Bool.true := by
  induction v generalizing vh with
  | loanShr ℓ₀ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook
      simp [Val.containsLoanShr, hlook.1]
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      simp [Val.containsLoanShr, ih hlook]
  | pair _ _ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      · simp [Val.containsLoanShr, ih₀ hlook]
      · simp [Val.containsLoanShr, ih₁ hlook]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlook <;> try contradiction
      exact ih hlook
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook

private theorem Val.isBot_false_of_lookup_ne_bot {v u : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u) (hu : u.isBot = Bool.false) : v.isBot = Bool.false := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
  · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hu
  · rw [Val.lookup_prepend] at hlook
    cases v with
    | bot _ => cases δ₀ <;> simp [Val.lookup] at hlook
    | _ => rfl

private theorem llbcVal_update_idem {v v' : LLBC.Val} {vh : LLBC.ValHole} {w₁ : LLBC.Val}
    (hupd : v.update vh w₁ = some v') (w₂ : LLBC.Val) :
    v'.update vh w₂ = v.update vh w₂ := by
  induction vh generalizing w₁ w₂ v' with
  | here => simp [LLBC.Val.update] at hupd ⊢
  | step vh δ ih =>
    cases δ <;> simp only [LLBC.Val.update] at hupd ⊢
    all_goals
      split at hupd <;> try contradiction
      simp [LLBC.Val.lookup_of_update hupd, ih hupd]

private theorem env_other_containsLoanShr_false {Ω : State} {ℓ : Loan} {id₀ id : Ident} {v_r w : Val}
    (hu : Ω.UniqueLoanShr) (hid₀ : Ω id₀ = some v_r) (hc₀ : v_r.containsLoanShr ℓ = Bool.true)
    (hne : id ≠ id₀) (hw : Ω id = some w) : w.containsLoanShr ℓ = Bool.false :=
  Bool.eq_false_iff.mpr fun hc => by
    have hpos₀ : 1 ≤ v_r.countLoanShr ℓ := Val.containsLoanShr_iff_countLoanShr_pos.mp hc₀
    have hpos : 0 < w.countLoanShr ℓ := Val.containsLoanShr_iff_countLoanShr_pos.mp hc
    have hz : w.countLoanShr ℓ = 0 := (hu ℓ).2.1 id₀ id v_r w (Ne.symm hne) hid₀ hw hpos₀
    omega

private theorem RegionAbs.containsBorrowShrRes_false_of_containsLoan_false
    {A : RegionAbs} {ℓ : Loan} (ha : A.containsLoan ℓ = Bool.false) :
    A.containsBorrowShrRes ℓ = Bool.false :=
  Bool.eq_false_iff.mpr fun hbr => by
    have h1 : A.containsLoan ℓ = Bool.true := by
      simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hbr
      simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
      obtain ⟨u, hu, hb⟩ := hbr; refine Or.inl ⟨u, hu, ?_⟩; clear hu
      induction u with
      | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
        simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb; simp [Val.containsLoan]
      | borrowMut _ _ ih | loanShr _ _ ih =>
        simp only [Val.containsBorrowShrRes] at hb; simp [Val.containsLoan, ih hb]
      | left _ _ ih | right _ _ ih => simpa [Val.containsBorrowShrRes, Val.containsLoan] using ih hb
      | pair _ _ ih₀ ih₁ =>
        simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb
        simp only [Val.containsLoan, Bool.or_eq_true]
        exact hb.elim (fun h => Or.inl (ih₀ h)) (fun h => Or.inr (ih₁ h))
      | _ => simp [Val.containsBorrowShrRes] at hb
    rw [ha] at h1; cases h1

private theorem Val.lookup_of_update_self {v v' w : Val} {vh : ValHole}
    (hupd : v.update vh w = some v') : v'.lookup vh = some w := by
  induction vh generalizing w v' with
  | here => simp [Val.update, Val.lookup] at hupd ⊢; exact hupd.symm
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd <;> split at hupd <;> try contradiction
    all_goals simp [Val.lookup, ih hupd]

private theorem Val.update_idem {v v' : Val} {vh : ValHole} {w₁ : Val}
    (hupd : v.update vh w₁ = some v') (w₂ : Val) :
    v'.update vh w₂ = v.update vh w₂ := by
  induction vh generalizing w₁ w₂ v' with
  | here => simp [Val.update] at hupd ⊢
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd ⊢
    all_goals
      split at hupd <;> try contradiction
      simp [Val.lookup_of_update_self hupd, ih hupd]

private theorem OwnValLoanFrac.loanShr_shrCtx_some {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {fb fl : FracMap} {ℓ : Loan} {v : Val} {u_llbc : LLBC.Val} {hu : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.loanShr ℓ v) u_llbc hu S_sym ⊢
      ⌜∃ u_pl, S ℓ = some (u_pl, hu)⌝ ∗
      OwnValLoanFrac γt L S ρ fb fl (.loanShr ℓ v) u_llbc hu S_sym := by
  have hp : OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.loanShr ℓ v) u_llbc hu S_sym ⊢
      ⌜∃ u_pl, S ℓ = some (u_pl, hu)⌝ := by
    dsimp only [OwnValLoanFrac]
    iintro ⟨%_, %_, %_, %v_in, %_, ⟨_, _, %hS, _⟩, _⟩
    ipureintro; exact ⟨v_in.stripShrLoans, hS⟩
  iintro H; icases (BI.and_intro hp .rfl) $$ H with ⟨#Hs, H⟩; iframe Hs H

private theorem valContainsBorrowShrRes_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : valContainsBorrowShrRes ℓ u = Bool.true) :
    valContainsBorrowShrRes ℓ v = Bool.true := by
  rw [valContainsBorrowShrRes_eq_containsBorrowShrRes] at hc ⊢
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hc])
    · rename_i hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hc])
    · rename_i hl; cases hlook; exact ih hl (by simpa [Val.containsBorrowShrRes] using hc)
    · rename_i hr; cases hlook; exact ih hr (by simpa [Val.containsBorrowShrRes] using hc)
    · rename_i hb; cases hlook; exact ih hb (by simpa [Val.containsBorrowShrRes] using hc)
    · rename_i hs; cases hlook; exact ih hs (by simpa [Val.containsBorrowShrRes] using hc)

private theorem valContainsBorrowShrRes_le_of_update {z z₁ z₂ u₁ u₂ : Val} {vh : ValHole} {ℓ : Loan}
    (hu₁ : z.update vh u₁ = some z₁) (hu₂ : z.update vh u₂ = some z₂)
    (hle : valContainsBorrowShrRes ℓ u₁ = Bool.true → valContainsBorrowShrRes ℓ u₂ = Bool.true)
    (hc₁ : valContainsBorrowShrRes ℓ z₁ = Bool.true) :
    valContainsBorrowShrRes ℓ z₂ = Bool.true := by
  induction z generalizing vh z₁ z₂ with
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hu₁ hu₂; subst hu₁ hu₂; exact hle hc₁
    · rw [Val.update_prepend] at hu₁ hu₂
      cases δ <;> simp only [Option.map_eq_some_iff] at hu₁ hu₂ <;> try contradiction
      · obtain ⟨a₁, ha₁, rfl⟩ := hu₁; obtain ⟨a₂, ha₂, rfl⟩ := hu₂
        simp only [valContainsBorrowShrRes, Bool.or_eq_true] at hc₁ ⊢
        exact hc₁.imp (iha ha₁ ha₂) id
      · obtain ⟨b₁, hb₁, rfl⟩ := hu₁; obtain ⟨b₂, hb₂, rfl⟩ := hu₂
        simp only [valContainsBorrowShrRes, Bool.or_eq_true] at hc₁ ⊢
        exact hc₁.imp id (ihb hb₁ hb₂)
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hu₁ hu₂; subst hu₁ hu₂; exact hle hc₁
    · rw [Val.update_prepend] at hu₁ hu₂
      cases δ <;> simp only [Option.map_eq_some_iff] at hu₁ hu₂ <;> try contradiction
      obtain ⟨a₁, ha₁, rfl⟩ := hu₁; obtain ⟨a₂, ha₂, rfl⟩ := hu₂
      simpa [valContainsBorrowShrRes] using ih ha₁ ha₂ (by simpa [valContainsBorrowShrRes] using hc₁)
  | _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hu₁ hu₂; subst hu₁ hu₂; exact hle hc₁
    · rw [Val.update_prepend] at hu₁; cases δ <;> cases hu₁

private theorem containsLoanShr_false_of_valHasNoLoanShr {v : Val}
    (h : valHasNoLoanShr v = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | loanShr _ _ _ => simp [valHasNoLoanShr] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [valHasNoLoanShr, Bool.and_eq_true] at h
    simp [Val.containsLoanShr, ih₀ h.1, ih₁ h.2]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simp only [valHasNoLoanShr] at h
    simpa [Val.containsLoanShr] using ih h
  | _ => simp [Val.containsLoanShr]

private theorem env_delete_insert_ne {env : Env} {k₁ k₂ : Ident} {w : Val} (hne : k₁ ≠ k₂) :
    Iris.Std.delete (Iris.Std.insert env k₁ w) k₂ = Iris.Std.insert (Iris.Std.delete env k₂) k₁ w :=
  congrArg State.env (State.ext (Ω₁ := ⟨Iris.Std.delete (Iris.Std.insert env k₁ w) k₂, []⟩)
    (Ω₂ := ⟨Iris.Std.insert (Iris.Std.delete env k₂) k₁ w, []⟩) (fun k => by
      dsimp only [State.get?]
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
      by_cases h1 : k₁ = k <;> by_cases h2 : k₂ = k <;> simp [h1, h2]
      subst h1; subst h2; exact False.elim (hne rfl)) rfl)

private theorem env_delete_insert_self {env : Env} {k : Ident} {w : Val} :
    Iris.Std.delete (Iris.Std.insert env k w) k = Iris.Std.delete env k :=
  congrArg State.env (State.ext (Ω₁ := ⟨Iris.Std.delete (Iris.Std.insert env k w) k, []⟩)
    (Ω₂ := ⟨Iris.Std.delete env k, []⟩) (fun k' => by
      dsimp only [State.get?]
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
      by_cases h : k = k' <;> simp [h]) rfl)

private theorem env_delete_comm {env : Env} {k₁ k₂ : Ident} :
    Iris.Std.delete (Iris.Std.delete env k₁) k₂ = Iris.Std.delete (Iris.Std.delete env k₂) k₁ :=
  congrArg State.env (State.ext (Ω₁ := ⟨Iris.Std.delete (Iris.Std.delete env k₁) k₂, []⟩)
    (Ω₂ := ⟨Iris.Std.delete (Iris.Std.delete env k₂) k₁, []⟩) (fun k' => by
      dsimp only [State.get?]
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
          Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
      by_cases h1 : k₁ = k' <;> by_cases h2 : k₂ = k' <;> simp [h1, h2]) rfl)

private theorem foldEnvFrac_congr_env {env : Env} {f₁ f₂ : Ident → FracMap}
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
    simp only [List.foldr_cons, hps p List.mem_cons_self,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]

private theorem foldEnvFrac_set2_eq {env : Env} (fracs fracs' : Ident → FracMap)
    {id₁ id₂ : Ident} {v₁ v₂ w₁ w₂ : Val} {ℓ' : Loan}
    (hne : id₁ ≠ id₂) (hg₁ : env.get? id₁ = some v₁) (hg₂ : env.get? id₂ = some v₂)
    (hother : ∀ id', id' ≠ id₁ → id' ≠ id₂ → fracs' id' = fracs id')
    (hsum : FracMap.add (fracs' id₂) (fracs' id₁) ℓ' = FracMap.add (fracs id₂) (fracs id₁) ℓ') :
    foldEnvFrac (Iris.Std.insert (Iris.Std.insert env id₁ w₁) id₂ w₂) fracs' ℓ' =
      foldEnvFrac env fracs ℓ' := by
  have hg₂' : Iris.Std.get? (Iris.Std.insert (Iris.Std.insert env id₁ w₁) id₂ w₂) id₂ = some w₂ := by
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]; simp
  have hg₁' : Iris.Std.get? (Iris.Std.insert (Iris.Std.delete env id₂) id₁ w₁) id₁ = some w₁ := by
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]; simp
  have hg₁_del : Iris.Std.get? (Iris.Std.delete env id₂) id₁ = some v₁ := by
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
    simp only [hne.symm, ↓reduceIte]; exact hg₁
  rw [foldEnvFrac_delete fracs' hg₂', env_delete_insert_self, env_delete_insert_ne hne,
      foldEnvFrac_delete fracs' hg₁', env_delete_insert_self]
  rw [foldEnvFrac_delete fracs hg₂, foldEnvFrac_delete fracs hg₁_del]
  have hcongr : foldEnvFrac (Iris.Std.delete (Iris.Std.delete env id₂) id₁) fracs' =
      foldEnvFrac (Iris.Std.delete (Iris.Std.delete env id₂) id₁) fracs :=
    foldEnvFrac_congr_env fun id' _ hg => by
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
      split at hg; · cases hg
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
      split at hg; · cases hg
      exact hother id' (Ne.symm ‹_›) (Ne.symm ‹_›)
  rw [hcongr]
  change (FracMap.add (fracs' id₂) (FracMap.add (fracs' id₁) _)) ℓ' =
    (FracMap.add (fracs id₂) (FracMap.add (fracs id₁) _)) ℓ'
  rw [← FracMap.add_assoc, ← FracMap.add_assoc]
  exact congrArg (fun x : Option ShrFrac => optQpAdd x _) hsum

private theorem bigSepM_insert2_delete2 (P : Ident → Val → IProp GF)
    {env : Env} {id₁ id₂ : Ident} {w₁ w₂ : Val} (hne : id₂ ≠ id₁) :
    P id₂ w₂ ∗ P id₁ w₁ ∗ ([∗map] id' ↦ u' ∈ Iris.Std.delete (Iris.Std.delete env id₁) id₂, P id' u') ⊢
      [∗map] id' ↦ u' ∈ Iris.Std.insert (Iris.Std.insert env id₁ w₁) id₂ w₂, P id' u' := by
  iintro ⟨H₂, H₁, Hrest⟩
  iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
  isplitl [H₂]; · iexact H₂
  rw [env_delete_insert_ne hne.symm]
  iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
  isplitl [H₁]; · iexact H₁
  rw [env_delete_comm]; iexact Hrest

private theorem shrSpineOK_of_shareKeysMatch_ar {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {v_own u_shr : LLBC.Val} (hm : ShareKeysMatch (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v_own u_shr) :
    ∀ {τ : Ty}, τ.hasShrBorrows = Bool.false → ShrSpineOK τ u_shr = Bool.true → ShrSpineOK τ v_own = Bool.true
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .unsafeCell _, _, _ | .refMut _ _, _, _ | .adt _, _, _ => rfl
  | .ref _ _, hnb, _ => by simp [Ty.hasShrBorrows] at hnb
  | .pair τ₀ τ₁, hnb, hsp => by
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at hnb
    cases u_shr <;> simp [ShrSpineOK] at hsp
    cases hm with
    | pair hm₀ hm₁ =>
      simp [ShrSpineOK, shrSpineOK_of_shareKeysMatch_ar hm₀ hnb.1 hsp.1,
        shrSpineOK_of_shareKeysMatch_ar hm₁ hnb.2 hsp.2]
  | .sum τ₀ τ₁, hnb, hsp => by
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at hnb
    cases u_shr <;> simp [ShrSpineOK] at hsp
    · cases hm with
      | left hm₀ => exact shrSpineOK_of_shareKeysMatch_ar hm₀ hnb.1 hsp
    · cases hm with
      | right hm₁ => exact shrSpineOK_of_shareKeysMatch_ar hm₁ hnb.2 hsp

private theorem activateReserved_nested_finish
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym_old S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv fracsEnv' loanFracsEnv loanFracsEnv' : Ident → FracMap}
    {fracsReq fracsOut : AbsId → FracMap} {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} {edges : List (HandoffEdge GF)}
    {Ω Ω₃ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hExt' : ExtSymCtxPin S_sym_ext S_sym Ω')
    (hwf' : NestedReorgBaseWF Ω' ρ)
    (hdisj : h_borrow.Disjoint h_loan)
    (habsNoLoan : ∀ A ∈ Ω.abs, A.containsLoan ℓ = Bool.false)
    (hfindNe : ∀ ℓ', ℓ' ≠ ℓ → Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ')
    (hfindSelf : Ω'.findSharedLoanVal? ℓ = none)
    (henvNoLoanShr : ∀ id' w', Ω' id' = some w' → w'.containsLoanShr ℓ = Bool.false)
    (henvNoBr : ∀ id' w', Ω' id' = some w' → valContainsBorrowShrRes ℓ w' = Bool.false)
    (hagree' : ∀ {qTargets ρ S}, ShrCtxLocalEvalAgree qTargets Ω ρ S →
      ShrCtxLocalEvalAgree qTargets Ω' ρ (S.put ℓ none))
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hborNotAbs : h_borrow.insideAbs = Bool.false) (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    (hsb_nd : (stateValSymBs Ω).Nodup)
    (hsb_dom : ∀ σ ∈ stateValSymBs Ω, (S_sym_old σ).isSome = Bool.true)
    (hproj_dom : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym_old p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hrel_sym : UnshareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym_old S_sym)
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hpool_res : ∀ ℓ', Ω.containsLoanShr ℓ' → optFracIsPos (f_pool ℓ'))
    (hshr_e : ∀ ℓ', (∃ id' u', Ω id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) →
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ' =
        foldEnvFrac Ω.env loanFracsEnv ℓ')
    (hshr_a : ∀ ℓ' A, A ∈ Ω.abs → A.containsLoanShr ℓ' = Bool.true →
      optQpLe (fracsReq A.absId ℓ')
        (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ'))
    (hqt : ∀ ℓ' q', qTargets ℓ' = some q' → Ω.containsBorrowShrRes ℓ' ∧ ¬ Ω.containsLoanShr ℓ' ∧
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ' = some q')
    (hS : ∀ ℓ', ((FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv)
      (foldAbsFrac Ω.abs fracsOut))) ℓ').isSome = Bool.true →
      (S ℓ').isSome = Bool.true)
    (hval : ∀ ℓ' v_shr, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u_pl hv_s, S ℓ' = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧ ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym_old)
    (hval_sym : ∀ ℓ' w, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w →
      ∀ {u_pl hv_s}, ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym_old →
        ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ.vars S)
    (hL_ext : ∀ ℓ' ℓ_pl, L_ext ℓ' = some ℓ_pl →
      Ω.containsLoan ℓ' ∧ ¬ Ω.containsLoanShr ℓ' ∧ ¬ Ω.containsLoanMut ℓ' ∧ L ℓ' = ℓ_pl)
    (hS_ext : ∀ ℓ' us, S_ext ℓ' = some us → (qTargets ℓ').isSome = Bool.true ∧ S ℓ' = some us)
    (hdag : ∀ P ∈ Ω.abs,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers)
    (hedges : HandoffEdgesWF Ω edges)
    (habs_eq : Ω'.abs = Ω.abs)
    (hfold_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω'.env fracsEnv' ℓ' = foldEnvFrac Ω.env fracsEnv ℓ')
    (hfold_l_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω'.env loanFracsEnv' ℓ' = foldEnvFrac Ω.env loanFracsEnv ℓ') :
    ([∗map] id' ↦ w' ∈ Ω'.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv' loanFracsEnv' id' w') ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut Ω.abs
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
      shrTokBag γt L S (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ') ls_pool ∗
      symRawShrBagOf γt S_sym (stateValSymBs Ω) ⊢
        ⌜NestedReorgBaseWF Ω' ρ⌝ ∗
          OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext := by
  iintro ⟨Henv', Habs, Hpool', Hsb⟩
  have hsb_perm₁ : (stateValSymBs Ω₃).Perm (stateValSymBs Ω ++ valAllSymBs v) := by
    simpa [valAllSymBs] using stateValSymBs_update_env_diff hborNotAbs hbor hupd₁
  have hsb_perm₂ : (stateValSymBs Ω' ++ valAllSymBs v).Perm (stateValSymBs Ω₃) := by
    simpa [valAllSymBs] using stateValSymBs_update_env_diff hloanNotAbs hlook₃ hupd₂
  have hsb_perm : (stateValSymBs Ω').Perm (stateValSymBs Ω) :=
    list_perm_append_right_cancel (hsb_perm₂.trans hsb_perm₁)
  have hsb_nd' : (stateValSymBs Ω').Nodup := hsb_perm.nodup_iff.mpr hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs Ω', (S_sym σ).isSome = Bool.true := by
    intro σ hm
    cases ho : valContainsOwnedSymB σ v with
    | true => obtain ⟨_, _, _, _, h2, _⟩ := hrel_sym.1 σ ho; simp [h2]
    | false => rw [hrel_sym.2 σ ho]; exact hsb_dom σ (hsb_perm.subset hm)
  have hproj_dom' : ∀ A ∈ Ω'.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro A hA p hp hnp
    obtain ⟨sr, hsr, hsp⟩ := hproj_dom A (by simpa [habs_eq] using hA) p hp hnp
    cases ho : valContainsOwnedSymB p.symId v with
    | true =>
      obtain ⟨v_own, u_shr, shr, hS_o, hS_n, hm⟩ := hrel_sym.1 p.symId ho
      rw [hsr] at hS_o; cases hS_o
      exact ⟨.owned v_own shr, hS_n, fun hno => shrSpineOK_of_shareKeysMatch_ar hm hno (hsp hno)⟩
    | false =>
      refine ⟨sr, ?_, hsp⟩
      rw [hrel_sym.2 p.symId ho]; exact hsr
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym (stateValSymBs Ω') $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb
  icases (OwnIdEntry.bigSepM_frac_eq_none henvNoBr) $$ Henv' with ⟨%hfracsEnv'_ℓ, Henv'⟩
  have habs_no_br : ∀ A ∈ Ω.abs, A.containsBorrowShrRes ℓ = Bool.false := fun A hA =>
    Bool.eq_false_iff.mpr fun hc => by
      have hl := regionAbs_containsLoan_of_containsBorrowShrRes hc
      rw [habsNoLoan A hA] at hl; cases hl
  icases (OwnAbsListNested.bigSepL_frac_eq_none habs_no_br) $$ Habs with ⟨%hfracsOut_ℓ, Habs⟩
  have hΩ'_no_shr := activateReserved_no_loanShr' habsNoLoan henvNoLoanShr habs_eq
  have hℓ_has_shr : Ω.containsLoanShr ℓ :=
    (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
      (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))
  have hΩ'_no_br : ¬ Ω'.containsBorrowShrRes ℓ := by
    rintro (⟨id', w', hg', hc⟩ | ⟨A, hA', hc⟩)
    · rw [← valContainsBorrowShrRes_eq_containsBorrowShrRes, henvNoBr id' w' hg'] at hc; cases hc
    · rw [habs_no_br A (habs_eq ▸ hA')] at hc; cases hc
  let S' := S.put ℓ none
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  have hft_ℓ : FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω'.env fracsEnv')
      (foldAbsFrac Ω'.abs fracsOut)) ℓ = none := by
    have hfp : f_pool' ℓ = none := by simp [f_pool']
    have he := foldEnvFrac_eval_none hfracsEnv'_ℓ
    have ha := foldAbsFrac_eval_none (fun A hA => hfracsOut_ℓ A (habs_eq ▸ hA))
    dsimp only [FracMap.add]; rw [hfp, he, ha]; rfl
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω'.env fracsEnv')
        (foldAbsFrac Ω'.abs fracsOut)) ℓ' =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv)
        (foldAbsFrac Ω.abs fracsOut)) ℓ' := by
    intro ℓ' hne
    have hfp : f_pool' ℓ' = f_pool ℓ' := by simp [f_pool', hne]
    dsimp only [FracMap.add]; rw [hfp, hfold_ne ℓ' hne, habs_eq]
  have hcls_back : ∀ ℓ', Ω'.containsLoanShr ℓ' → ℓ' ≠ ℓ ∧ Ω.containsLoanShr ℓ' := by
    rintro ℓ' (⟨id', w', hg', hcs⟩ | ⟨A, hA', hcs⟩)
    · obtain ⟨hne, id₀, w₀, hg₀, hcs₀⟩ := activateReserved_containsLoanShr_back hbor hborNotAbs
        hloanNotAbs hvalid hupd₁ hlook₃ hupd₂ henvNoLoanShr hg' hcs
      exact ⟨hne, .inl ⟨id₀, w₀, hg₀, hcs₀⟩⟩
    · have hA₀ : A ∈ Ω.abs := habs_eq ▸ hA'
      refine ⟨fun heq => ?_, .inr ⟨A, hA₀, hcs⟩⟩
      subst heq; rw [RegionAbs.containsLoanShr_false_of_containsLoan_false (habsNoLoan A hA₀)] at hcs; cases hcs
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L, S', S_sym, uMap, fracsEnv', loanFracsEnv', fracsReq, fracsOut, f_pool', ls_pool
  isplitl []; · ipureintro; exact hExt'
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨by simpa [habs_eq] using hnd, hsb_nd', hsb_dom', hproj_dom', hls, fun ℓ' hs => ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, hagree' hagree, ?_, ?_,
      by simpa [habs_eq] using hdag⟩,
      by simpa [HandoffEdgesWF, habs_eq] using hedges⟩
    · by_cases h : ℓ' = ℓ
      · subst h; simp [f_pool'] at hs
      · exact hcov ℓ' (by simpa [f_pool', h] using hs)
    · intro ℓ' hc'
      obtain ⟨hne, hc₀⟩ := hcls_back ℓ' hc'
      simpa [f_pool', hne] using hpool_res ℓ' hc₀
    · rintro ℓ' ⟨id', w', hg', hcs⟩
      obtain ⟨hne, id₀, w₀, hg₀, hcs₀⟩ := activateReserved_containsLoanShr_back hbor hborNotAbs
        hloanNotAbs hvalid hupd₁ hlook₃ hupd₂ henvNoLoanShr hg' hcs
      rw [hft_ne ℓ' hne, hfold_l_ne ℓ' hne]; exact hshr_e ℓ' ⟨id₀, w₀, hg₀, hcs₀⟩
    · intro ℓ' A hA hcs
      have hA₀ : A ∈ Ω.abs := habs_eq ▸ hA
      have hne : ℓ' ≠ ℓ := (hcls_back ℓ' (.inr ⟨A, hA, hcs⟩)).1
      rw [hft_ne ℓ' hne]; exact hshr_a ℓ' A hA₀ hcs
    · intro ℓ' q' hq
      obtain ⟨hbr_ℓ', hno_ℓ', hft_ℓ'⟩ := hqt ℓ' q' hq
      have hne : ℓ' ≠ ℓ := fun heq => hno_ℓ' (heq ▸ hℓ_has_shr)
      exact ⟨activateReserved_containsBorrowShrRes_fwd hdisj hbor hborNotAbs hloanNotAbs
        hupd₁ hlook₃ hupd₂ hne hbr_ℓ',
        fun hc' => hno_ℓ' (hcls_back ℓ' hc').2, by rw [hft_ne ℓ' hne]; exact hft_ℓ'⟩
    · intro ℓ' hs
      change (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω'.env fracsEnv')
        (foldAbsFrac Ω'.abs fracsOut)) ℓ').isSome = Bool.true at hs
      have hne : ℓ' ≠ ℓ := fun h => by subst h; rw [hft_ℓ] at hs; simp at hs
      rw [hft_ne ℓ' hne] at hs
      simpa [S', ShrCtx.put, hne] using hS ℓ' hs
    · intro ℓ' v_shr hf'
      have hne : ℓ' ≠ ℓ := fun heq => by subst heq; rw [hfindSelf] at hf'; cases hf'
      obtain ⟨u_pl, hv_s, hSℓ', hno_ls, hvm⟩ := hval ℓ' v_shr hne ((hfindNe ℓ' hne).symm.trans hf')
      refine ⟨u_pl, hv_s, by simpa [S', ShrCtx.put, hne] using hSℓ', hno_ls,
        ValMatchesLLBCShr.congr_shrCtx_shrOnly (fun ℓ₀ hc => ?_) (fun ℓ₀ hc => ?_)
          (hval_sym ℓ' v_shr hne ((hfindNe ℓ' hne).symm.trans hf') hvm)⟩
      · have hne₀ : ℓ₀ ≠ ℓ := fun heq => hΩ'_no_shr (heq ▸ containsLoanShr_of_findSharedLoanVal? hf' hc)
        simp [S', hne₀]
      · have hne₀ : ℓ₀ ≠ ℓ := fun heq => hΩ'_no_br (heq ▸ containsBorrowShrRes_of_findSharedLoanVal? hf' hc)
        simp [S', hne₀]
    · intro ℓ' ℓ_pl hLe
      obtain ⟨hcl, hncs, hncm, hL_eq⟩ := hL_ext ℓ' ℓ_pl hLe
      have hne : ℓ' ≠ ℓ := fun heq => hncs (heq ▸ hℓ_has_shr)
      exact ⟨activateReserved_containsLoan_fwd hdisj hbor hborNotAbs hloanNotAbs
        hupd₁ hlook₃ hupd₂ hne hcl,
        fun hc' => hncs (hcls_back ℓ' hc').2,
        fun hcm' => hncm (activateReserved_containsLoanMut_back hbor hborNotAbs hloanNotAbs hvalid
          hupd₁ hlook₃ hupd₂ hne hcm'),
        hL_eq⟩
    · intro ℓ' us hSe
      obtain ⟨hq_some, hS_eq⟩ := hS_ext ℓ' us hSe
      cases hq' : qTargets ℓ' with
      | none => rw [hq'] at hq_some; cases hq_some
      | some q' =>
        have hne : ℓ' ≠ ℓ := fun heq => (hqt ℓ' q' hq').2.1 (heq ▸ hℓ_has_shr)
        exact ⟨rfl, by simpa [S', ShrCtx.put, hne] using hS_eq⟩
  isplitl [Henv']
  · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg =>
      OwnIdEntry.congr_shrCtx_shrOnly
        (fun ℓ' hcs => by
          have hne : ℓ' ≠ ℓ := fun h => by subst h; rw [henvNoLoanShr id' w' hg] at hcs; cases hcs
          simp [S', hne])
        (fun ℓ' hbr => by
          have hne : ℓ' ≠ ℓ := fun h => by subst h; rw [henvNoBr id' w' hg] at hbr; cases hbr
          simp [S', hne])) $$ Henv'
  isplitl [Habs]
  · rw [habs_eq]
    iapply (OwnAbsListNested.congr_shrCtx fun A hA ℓ' hcl => by
      have hne : ℓ' ≠ ℓ := fun h => by
        subst h; rw [habsNoLoan A hA] at hcl; cases hcl
      simp [S', hne]) $$ Habs
  isplitl [Hpool']
  · iapply (shrTokBag_congr_shrCtx fun ℓ' _ hs => by
      have hne : ℓ' ≠ ℓ := fun h => by subst h; simp only [beq_self_eq_true, ↓reduceIte] at hs; cases hs
      simp [S', hne]) $$ Hpool'
  · iexact Hsb'

private theorem activateReserved_same_id_nested_sound
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hsub : ↑LLBC.Iris.syncN ⊆ M)
    {Ω Ω₃ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hwf : NestedReorgBaseWF Ω ρ) (hu : Ω.UniqueLoanShr) (hwf' : NestedReorgBaseWF Ω' ρ)
    (hdisj : h_borrow.Disjoint h_loan) (hborNotInShr : h_borrow.insideSharedValue = Bool.false)
    (habsNoLoan : ∀ A ∈ Ω.abs, A.containsLoan ℓ = Bool.false)
    (hfindNe : ∀ ℓ', ℓ' ≠ ℓ → Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ')
    (hfindSelf : Ω'.findSharedLoanVal? ℓ = none)
    (henvNoLoanShr : ∀ id' w', Ω' id' = some w' → w'.containsLoanShr ℓ = Bool.false)
    (henvNoBr : ∀ id' w', Ω' id' = some w' → valContainsBorrowShrRes ℓ w' = Bool.false)
    (hidNeNoBr : ∀ id' w', HoleRoot.id id' ≠ h_loan.root → HoleRoot.id id' ≠ h_borrow.root →
      Ω id' = some w' → valContainsBorrowShrRes ℓ w' = Bool.false)
    (hagree' : ∀ {qTargets ρ S}, ShrCtxLocalEvalAgree qTargets Ω ρ S →
      ShrCtxLocalEvalAgree qTargets Ω' ρ (S.put ℓ none))
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hr_eq : h_loan.root = h_borrow.root) :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M
        iprop(⌜NestedReorgBaseWF Ω' ρ⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext) := by
  obtain ⟨id₀, v_rb, v_rb₃, hr_b, hget, hvl_b, hvu_b₃, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
  obtain ⟨id_l, v_rl₃, v_r', hr_l, hget₃, hvl_l₃, hvu_l', rfl⟩ :=
    id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
  have hid_eq : id_l = id₀ := by rw [← hr_eq, hr_l] at hr_b; cases hr_b; rfl
  subst id_l; rw [State.set_self] at hget₃; cases hget₃
  have hvl_l : v_rb.lookup (holeToValHole h_loan) = some (.loanShr ℓ v) := by
    have hl := hloan; rw [State.lookup_eq_root_valLookup] at hl
    simpa [Hole.ofRoot, hr_l, State.lookup, hget] using hl
  obtain ⟨v_rmid, hvu_mid⟩ : ∃ v_rmid, v_rb.update (holeToValHole h_loan) (.loanMut ℓ τ) = some v_rmid :=
    let ⟨w, hw, _⟩ := Val.update_lookup_self v_rb (holeToValHole h_loan) hvl_l (.loanMut ℓ τ); ⟨w, hw⟩
  have hupd_mid : Ω.update h_loan (.loanMut ℓ τ) = some (Ω.set id₀ v_rmid) :=
    (State.update_eq_root_valUpdate_of_lookup (v_r := v_rb)
      (by simp [Hole.ofRoot, hr_l, State.lookup, hget])).mpr
      ⟨v_rmid, hvu_mid, by simp [Hole.ofRoot, hr_l, State.update, State.set]⟩
  obtain ⟨Ω₁₂, hcomm₁, hcomm₂⟩ := State.update_comm_of_disjoint hdisj hupd₁ hupd_mid
  rw [hupd₂] at hcomm₁; cases hcomm₁
  have hlook_mid_b : (Ω.set id₀ v_rmid).lookup h_borrow = some (.borrowRes ℓ τ_b) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd_mid, hbor]
  obtain ⟨id_m, v_rm, v_rm', hr_m, hget_m, hvl_mid_b, hvu_rm', hΩ'_m⟩ :=
    id_lookup_update_of_insideAbs_false hborNotAbs hlook_mid_b hcomm₂
  have hid_m : id_m = id₀ := by rw [hr_m] at hr_b; cases hr_b; rfl
  subst id_m; rw [State.set_self] at hget_m; cases hget_m
  have hvr'_eq : v_rm' = v_r' := by
    have hg : ((Ω.set id₀ v_rb₃).set id₀ v_r') id₀ = ((Ω.set id₀ v_rmid).set id₀ v_rm') id₀ := by
      rw [hΩ'_m]
    simpa [State.set_self] using hg.symm
  subst v_rm'
  have hns_vl : (holeToValHole h_loan).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hnotInShr
  have hns_vb : (holeToValHole h_borrow).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hborNotInShr
  have hvr'_no_br : valContainsBorrowShrRes ℓ v_r' = Bool.false :=
    henvNoBr id₀ v_r' (by rw [State.set_self])
  have hv_no_br : valContainsBorrowShrRes ℓ (.loanShr ℓ v) = Bool.false :=
    Bool.eq_false_iff.mpr fun hc => by
      have hc' : valContainsBorrowShrRes ℓ v_r' = Bool.true :=
        valContainsBorrowShrRes_of_lookup (Val.lookup_of_update_self hvu_rm')
          (by simpa [valContainsBorrowShrRes] using hc)
      rw [hvr'_no_br] at hc'; cases hc'
  have hv_no_shr : v.containsLoanShr ℓ = Bool.false :=
    containsLoanShr_false_of_valHasNoLoanShr (canEndMutBor_noLoan hvalid).1 ℓ
  obtain ⟨v_rmid_bot, hvu_bot, _⟩ :=
    Val.update_lookup_self v_rmid (holeToValHole h_borrow) hvl_mid_b (.bot τ_b)
  have hbot_no_br : valContainsBorrowShrRes ℓ v_rmid_bot = Bool.false :=
    Bool.eq_false_iff.mpr fun hc => by
      have hc' := valContainsBorrowShrRes_le_of_update hvu_bot hvu_rm' (fun h => nomatch h) hc
      rw [hvr'_no_br] at hc'; cases hc'
  iintro Hfrm
  icases OwnStateNestedBaseFrameAt.destr $$ Hfrm with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      %edges, %hExt,
      ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt,
        %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  have habs_no_br : ∀ A ∈ Ω.abs, A.containsBorrowShrRes ℓ = Bool.false := fun A hA =>
    RegionAbs.containsBorrowShrRes_false_of_containsLoan_false (habsNoLoan A hA)
  icases (OwnAbsListNested.bigSepL_frac_eq_none habs_no_br) $$ Habs with ⟨%hfracsOut_ℓ, Habs⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  have hrest_no_br : ∀ id' w', (Iris.Std.delete Ω.env id₀).get? id' = some w' →
      valContainsBorrowShrRes ℓ w' = Bool.false := fun id' w' hg => by
    change Iris.Std.get? (Iris.Std.delete Ω.env id₀) id' = some w' at hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
    split at hg
    · cases hg
    · rename_i hne
      exact hidNeNoBr id' w' (fun h => hne (by rw [← h] at hr_l; cases hr_l; rfl))
        (fun h => hne (by rw [← h] at hr_b; cases hr_b; rfl)) hg
  have hrest_no_ls : ∀ id' w', (Iris.Std.delete Ω.env id₀).get? id' = some w' →
      w'.containsLoanShr ℓ = Bool.false := fun id' w' hg => by
    change Iris.Std.get? (Iris.Std.delete Ω.env id₀) id' = some w' at hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
    split at hg
    · cases hg
    · rename_i hne
      exact env_other_containsLoanShr_false hu hget (Val.containsLoanShr_of_lookup hvl_l) (Ne.symm hne) hg
  icases (OwnIdEntry.bigSepM_frac_eq_none hrest_no_br) $$ Hrest with ⟨%hrest_fracs, Hrest⟩
  icases (OwnIdEntry.bigSepM_loanFrac_eq_none hrest_no_ls) $$ Hrest with ⟨%hrest_lfracs, Hrest⟩
  icases OwnIdEntry.open_raw $$ Hid with
    ⟨%v_llbc, %hv_r, %loc?, ⟨%hvar, %hloc_eq, %hρ_r, %hno_loc⟩, Hpt, Hvf, Hclose⟩
  have hloc : ∃ loc, loc? = some loc := by
    cases h : loc? with
    | some loc => exact ⟨loc, rfl⟩
    | none =>
      exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_loc h) hvl_l
      simp [valHasNoBorrowMutAndLoans] at this
  obtain ⟨loc, rfl⟩ := hloc
  icases (OwnValLoanFrac.lookup_update_acc hvl_l hns_vl) $$ Hvf with
    ⟨%u_l_llbc, %hu_l, %f_ul, %f_ctx₁, %fl_ul, %fl_ctx₁,
      ⟨%hll_l, %hhl_l, %hf_eq₁, %hfl_eq₁, %hcnt_ctx₁⟩, Hu_l, Hclose_vf₁⟩
  icases OwnValLoanFrac.loanShr_shrCtx_some $$ Hu_l with ⟨⟨%u_pl_l, %hS_ℓ⟩, Hu_l⟩
  icases (BI.and_intro (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes hv_no_br) .rfl) $$ Hu_l with
    ⟨#%hful_ℓ, Hu_l⟩
  have hfl_ctx₁_ℓ : fl_ctx₁ ℓ = none := by
    have huniq_rb : v_rb.countLoanShr ℓ ≤ 1 := (hu ℓ).1 id₀ v_rb hget
    cases hc : fl_ctx₁ ℓ with
    | none => rfl
    | some _ =>
      have hlt := hcnt_ctx₁ ℓ (by simp [hc])
      simp [Val.countLoanShr] at hlt; omega
  ihave Hlm_vf := OwnValLoanFrac.of_loanMut (GF := GF) (γt := γt) L S ρ.vars ℓ τ hu_l (S_sym := S_sym)
  icases Hclose_vf₁ $$ %L %S %ρ.vars %(.loanMut ℓ τ) %(.loanMut (L ℓ) (toLLBCTy τ)) %hu_l
      %FracMap.empty %FracMap.empty %v_rmid
      %⟨hvu_mid, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hlm_vf with
    ⟨%v_llbc_mid, %hv_mid, ⟨%hvl_mid, %hhl_mid⟩, Hvf_mid⟩
  have hv_mid_eq : hv_mid = hv_r :=
    (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h_loan) hhl_l).symm.trans hhl_mid)).symm
  ihave Hvf_mid' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx₁ fl_ctx₁ v_rmid v_llbc_mid hv_r S_sym $$ [Hvf_mid]
  · rw [← hv_mid_eq, FracMap.add_empty_left, FracMap.add_empty_left]; iexact Hvf_mid
  icases (OwnValLoanFrac.lookup_update_acc_same hvl_mid_b hns_vb) $$ Hvf_mid' with
    ⟨%u_b_llbc, %hu_b, %f_ub, %f_ctx₂, %fl_ub, %fl_ctx₂, ⟨%hll_b_mid, %hhl_b, %hf_eq₂, %hfl_eq₂⟩, Hu_b, Hclose_vf₂⟩
  icases OwnValLoanFrac.inv_borrowRes $$ Hu_b with
    ⟨%q_bor, %u_pl_b, %hv_s_b, ⟨%hu_b_eq, %hS_b, %hhu_b, %hf_ub, %hfl_ub⟩, Htok_bor⟩
  subst hu_b_eq; rw [hS_ℓ] at hS_b; cases hS_b; subst hu_b
  ihave Hbot_vf := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (ρ := ρ.vars) τ_b hu_l (S_sym := S_sym)
  icases Hclose_vf₂ $$ %(.bot τ_b) %(.bot (toLLBCTy τ_b)) %hu_l %FracMap.empty %FracMap.empty
      %v_rmid_bot %hvu_bot Hbot_vf with ⟨%v_llbc_bot, %hv_bot, ⟨%hvl_bot, %hhl_bot⟩, Hvf_bot⟩
  have hv_bot_eq : hv_bot = hv_r :=
    (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h_borrow) hhl_b).symm.trans hhl_bot)).symm
  have hfl_ctx₂_eq : fl_ctx₂ = fl_ctx₁ := by rw [hfl_eq₂, hfl_ub, FracMap.add_empty_left]
  ihave Hvf_bot' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx₂ fl_ctx₁ v_rmid_bot v_llbc_bot hv_r S_sym $$ [Hvf_bot]
  · rw [← hv_bot_eq, FracMap.add_empty_left, FracMap.add_empty_left, hfl_ctx₂_eq]; iexact Hvf_bot
  icases (BI.and_intro (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes hbot_no_br) .rfl) $$ Hvf_bot' with
    ⟨#%hf_ctx₂_ℓ, Hvf_bot'⟩
  have hsum : optQpAdd (f_pool ℓ) (some q_bor.toShrFrac) = fl_ul ℓ := by
    have hft := hshr_e ℓ ⟨id₀, v_rb, hget, Val.containsLoanShr_of_lookup hvl_l⟩
    have ha := foldAbsFrac_eval_none hfracsOut_ℓ
    have he := foldEnvFrac_eval_single fracsEnv hget fun id' w' hne hg =>
      hrest_fracs id' w' (by
        change Iris.Std.get? (Iris.Std.delete Ω.env id₀) id' = some w'
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
        simp only [hne.symm, ↓reduceIte]; exact hg)
    have hle := foldEnvFrac_eval_single loanFracsEnv hget fun id' w' hne hg =>
      hrest_lfracs id' w' (by
        change Iris.Std.get? (Iris.Std.delete Ω.env id₀) id' = some w'
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
        simp only [hne.symm, ↓reduceIte]; exact hg)
    have hid_ℓ : fracsEnv id₀ ℓ = some q_bor.toShrFrac := by
      rw [hf_eq₁, hf_eq₂, hf_ub]; dsimp only [FracMap.add]
      rw [hful_ℓ, hf_ctx₂_ℓ]; simp [FracMap.single, optQpAdd]
    have hlid_ℓ : loanFracsEnv id₀ ℓ = fl_ul ℓ := by
      rw [hfl_eq₁, FracMap.add_apply, hfl_ctx₁_ℓ, optQpAdd_none_right]
    dsimp only [FracMap.add] at hft; rw [he, ha, hle, hid_ℓ, hlid_ℓ, optQpAdd_none_right] at hft
    exact hft
  ihave Hshr_pool := (combine_bor_and_pool_shrTok L S hls hcov hsum) $$ [Htok_bor Hpool]
  · iframe Htok_bor Hpool
  icases Hshr_pool with ⟨Htok_ul, Hpool'⟩
  have hv_lin : valSymBLinear v = Bool.true := by
    have h := valSymBLinear_of_stateValSymBs_nodup hsb_nd hget hvl_l
    simp only [valSymBLinear, decide_eq_true_eq] at h ⊢
    simpa [valAllSymBs] using h
  ihave Hunwrap : LLBC.Iris.LUpd γt M _ $$ [Htok_ul Hu_l]
  · iapply LLBC.Iris.fupd_LUpd
    iapply (OwnValLoanFrac.unwrap_loanShr_sym hsub hv_lin hv_no_shr) $$ Htok_ul Hu_l
  imod Hunwrap with ⟨%a_l, %u_in_shr, %v_in_llbc, %S_sym', ⟨%hu_l_eq, %hrel, %hrel_sym⟩, #Haddr_l, Hmut, Hv⟩
  have hrel' := hrel.to_shareRel
  subst hu_l_eq
  icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr (canEndMutBor_noLoan hvalid).1) $$ Hv with %hflv_eq
  icases OwnValLoanFrac.sizeof_eq $$ Hv with %hsz_v
  icases OwnValLoanFrac.isLLBC $$ Hv with %hisLLBC_v
  have hsz_llbc : u_in_shr.sizeof = (toLLBCTy τ).sizeof := by
    rw [hrel'.sizeof_eq, hsz_v, hsize, sizeof_toLLBCTy]
  have hdisj_bot : ∀ σ ∈ valAllSymBs v_rmid_bot, σ ∉ valAllSymBs v := by
    have hp1 : (valAllSymBs v_rmid ++ valAllSymBs v).Perm (valAllSymBs v_rb) := by
      simpa [valAllSymBs] using valAllSymBs_update_perm hvl_l hvu_mid
    have hp2 : (valAllSymBs v_rmid_bot).Perm (valAllSymBs v_rmid) := by
      simpa [valAllSymBs] using valAllSymBs_update_perm hvl_mid_b hvu_bot
    have hnd_bot := (List.nodup_append.mp (((hp2.append_right _).trans hp1).nodup_iff.mpr
      (of_decide_eq_true (valSymBLinear_of_stateValSymBs_nodup hsb_nd hget (vh := .here) rfl)))).2.2
    intro σ h1 h2; exact hnd_bot σ h1 σ h2 rfl
  ihave Hvf_bot'' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx₂ fl_ctx₁ v_rmid_bot v_llbc_bot hv_r S_sym' $$ [Hvf_bot']
  · iapply (OwnValLoanFrac.of_unshareSymRel hrel_sym hdisj_bot) $$ Hvf_bot'
  icases (OwnValLoanFrac.lookup_update_acc_same (Val.lookup_of_update_self hvu_bot) hns_vb) $$ Hvf_bot'' with
    ⟨%u_bot_llbc, %hu_bot, %fb_bot, %fb_ctx₃, %fl_bot, %fl_ctx₃,
      ⟨%hll_bot, %hhl_bot', %hfb_eq₃, %hfl_eq₃⟩, Hbot_sub, Hclose_vf₃⟩
  icases (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows rfl) $$ Hbot_sub with %hfb_bot_eq
  icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr rfl) $$ Hbot_sub with %hfl_bot_eq
  subst hfb_bot_eq; subst hfl_bot_eq
  have hhu_bot_eq : hu_bot = hu_l := by
    rw [hhl_b] at hhl_bot'; cases hhl_bot'; rfl
  subst hu_bot
  ihave Hv_empty : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ul FracMap.empty v v_in_llbc hu_l S_sym' $$ [Hv]
  · rw [← hflv_eq]; iexact Hv
  ihave Hbm_vf := OwnValLoanFrac.of_borrowMut (GF := GF) (ℓ := ℓ) $$ Hv_empty
  have hvu_bot_rm' : v_rmid_bot.update (holeToValHole h_borrow) (.borrowMut ℓ v) = some v_r' := by
    rw [Val.update_idem hvu_bot]; exact hvu_rm'
  icases Hclose_vf₃ $$ %(.borrowMut ℓ v) %(.borrowMut (L ℓ) v_in_llbc) %hu_l %f_ul %FracMap.empty
      %v_r' %hvu_bot_rm' Hbm_vf with ⟨%v_llbc', %hv', ⟨%hvl', %hhl'⟩, Hvf'⟩
  have hvl'_mid : v_llbc_mid.update (toLLBCValHole (holeToValHole h_borrow)) (.borrowMut (L ℓ) v_in_llbc) = some v_llbc' := by
    rw [← llbcVal_update_idem hvl_bot]; exact hvl'
  have hv'_eq : hv' = hv_r :=
    (Option.some.inj ((dataValUpdate?_self hv_r (holeToValHole h_borrow) hhl_b).symm.trans hhl')).symm
  have hfb_ctx₃_eq : fb_ctx₃ = f_ctx₂ := by rw [hfb_eq₃, FracMap.add_empty_left]
  have hfl_ctx₃_eq : fl_ctx₃ = fl_ctx₁ := by rw [hfl_eq₃, FracMap.add_empty_left]
  ihave Hvf'' : OwnValLoanFrac (GF := GF) γt L S ρ.vars (FracMap.add f_ul f_ctx₂) fl_ctx₁ v_r' v_llbc' hv_r S_sym' $$ [Hvf']
  · rw [← hv'_eq, ← hfb_ctx₃_eq, ← hfl_ctx₃_eq, FracMap.add_empty_left]; iexact Hvf'
  have hdisj_llbc := toLLBCValHole_disjoint_of_same_root hr_eq hdisj.symm
  have hll_b : v_llbc.lookup (toLLBCValHole (holeToValHole h_borrow)) = some (.borrowRes (L ℓ)) := by
    rw [← LLBC.Val.lookup_of_update_disjoint hdisj_llbc hvl_mid, hll_b_mid]
  obtain ⟨v_llbc₁, hvl₁, _⟩ := LLBC.Val.update_lookup_self v_llbc (toLLBCValHole (holeToValHole h_borrow))
    hll_b (.borrowMut (L ℓ) v_in_llbc)
  obtain ⟨v_llbc'', hvl₁', hvl_mid''⟩ := LLBC.Val.update_comm_of_disjoint hdisj_llbc.symm hvl₁ hvl_mid
  rw [hvl'_mid] at hvl_mid''; cases hvl_mid''
  have hns_l : (toLLBCValHole (holeToValHole h_loan)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hnotInShr
  have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hborNotInShr
  ihave Hpt₀ : ((loc ↦llbc[γt] v_llbc) : IProp GF) $$ [Hpt]
  · dsimp only [optPointsToLoc]; iexact Hpt
  ihave Hpt' : LLBC.Iris.LUpd γt M ((loc ↦llbc[γt] v_llbc') : IProp GF) $$ [Hpt₀ Hmut]
  · iapply (LLBC.Iris.reorg_activateReserved_same_mut hdisj_llbc hll_l hll_b hvl₁ hvl₁'
      hisLLBC_v hsz_llbc hns_l hns_b) $$ Hpt₀ Hmut
  imod Hpt' with Hpt'
  have hρ' : v_r'.isBot = Bool.false → ρ.vars.lookup? (identKey id₀) = some hv_r := fun _ =>
    hρ_r (Val.isBot_false_of_lookup_ne_bot hvl_l (by rfl))
  ihave Hid' : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap bMap
      (fun id' => if id' == id₀ then FracMap.add f_ul f_ctx₂ else fracsEnv id')
      (fun id' => if id' == id₀ then fl_ctx₁ else loanFracsEnv id') id₀ v_r' $$ [Hpt' Hvf'']
  · iapply (OwnIdEntry_equiv id₀ v_r').mpr
    iexists v_llbc', hv_r
    isplitl []
    · ipureintro; refine ⟨?_, ?_, hρ'⟩
      · rw [← hvar]; cases id₀ <;> simp
      · intro hn; rw [← hvar] at hn; cases hn
    isplitl [Hpt']; · rw [← hvar]; dsimp only [optPointsToLoc]; iexact Hpt'
    · simp only [beq_self_eq_true, ↓reduceIte]; iexact Hvf''
  have hΩ'_eq : (Ω.set id₀ v_rb₃).set id₀ v_r' = Ω.set id₀ v_r' :=
    State.ext (fun k => by by_cases h : k = id₀ <;> simp [h]) rfl
  have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ →
      foldEnvFrac ((Ω.set id₀ v_rb₃).set id₀ v_r').env (fun id' => if id' == id₀ then FracMap.add f_ul f_ctx₂ else fracsEnv id') ℓ' =
      foldEnvFrac Ω.env fracsEnv ℓ' := fun ℓ' hne => by
    rw [hΩ'_eq]; dsimp only [State.set]
    rw [foldEnvFrac_set_of_some fracsEnv (FracMap.add f_ul f_ctx₂) hget, foldEnvFrac_delete fracsEnv hget]
    have hid_ne : (FracMap.add f_ul f_ctx₂) ℓ' = fracsEnv id₀ ℓ' := by
      rw [hf_eq₁, hf_eq₂, hf_ub]; dsimp only [FracMap.add]
      have hs : FracMap.single ℓ q_bor.toShrFrac ℓ' = none := by simp [FracMap.single, hne]
      rw [hs]; cases h1 : f_ul ℓ' <;> cases h2 : f_ctx₂ ℓ' <;> rfl
    change optQpAdd ((FracMap.add f_ul f_ctx₂) ℓ') _ = optQpAdd (fracsEnv id₀ ℓ') _
    rw [hid_ne]
  have hfold_l_ne : ∀ ℓ', ℓ' ≠ ℓ →
      foldEnvFrac ((Ω.set id₀ v_rb₃).set id₀ v_r').env (fun id' => if id' == id₀ then fl_ctx₁ else loanFracsEnv id') ℓ' =
      foldEnvFrac Ω.env loanFracsEnv ℓ' := fun ℓ' hne => by
    rw [hΩ'_eq]; dsimp only [State.set]
    rw [foldEnvFrac_set_of_some loanFracsEnv fl_ctx₁ hget, foldEnvFrac_delete loanFracsEnv hget]
    have hl_ul_ne : fl_ul ℓ' = none := by
      have h0 := congrFun hflv_eq ℓ'
      simpa [FracMap.empty, hne] using h0
    have hid_ne : fl_ctx₁ ℓ' = loanFracsEnv id₀ ℓ' := by
      rw [hfl_eq₁, FracMap.add_apply, hl_ul_ne]; rfl
    change optQpAdd (fl_ctx₁ ℓ') _ = optQpAdd (loanFracsEnv id₀ ℓ') _
    rw [hid_ne]
  have hsym_dom_step : ∀ σ, (S_sym σ).isSome = Bool.true → (S_sym' σ).isSome = Bool.true := fun σ hs => by
    cases ho : valContainsOwnedSymB σ v with
    | true => obtain ⟨_, _, _, _, h2, _⟩ := hrel_sym.1 σ ho; simp [h2]
    | false => rw [hrel_sym.2 σ ho]; exact hs
  have hval_sym : ∀ ℓ' w, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w →
      ∀ {u_pl hv_s}, ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym →
        ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym' := by
    intro ℓ' w hne hf' u_pl hv_s hm
    refine ValMatchesLLBCShr.congr_symCtx (fun σ hc => (hrel_sym.2 σ ?_).symm) hm
    rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')).mp hf' with
      ⟨id', z', hg', hzf⟩ | ⟨B, hB, z', hzm, hzf⟩
    · by_cases hid' : id' = id₀
      · subst hid'; rw [hget] at hg'; cases hg'
        exact valContainsOwnedSymB_false_of_findSharedLoan?_lookup
          (valSymBLinear_of_stateValSymBs_nodup hsb_nd hget (vh := .here) rfl) hvl_l hns_vl hne hzf hc
      · refine Bool.eq_false_iff.mpr fun ho => ?_
        have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl_l
          (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho))
        have hmz := mem_valAllSymBs_of_val_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc)
        exact nodup_stateValSymBs_disjoint_env hsb_nd hget hg' (Ne.symm hid') σ hmv hmz
    · refine Bool.eq_false_iff.mpr fun ho => ?_
      have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl_l
        (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho))
      have hmz := mem_valAllSymBs_of_val_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc)
      exact nodup_stateValSymBs_disjoint_env_abs hsb_nd hget hB hzm σ hmv hmz
  ihave Habs' : OwnAbsListNested γt M L S S_sym' ρ ctx fracsReq fracsOut Ω.abs
      (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs]
  · iapply (OwnAbsListNested.of_unshareSymRel hrel_sym) $$ Habs
  ihave Hsb' : symRawShrBagOf γt S_sym' (stateValSymBs Ω) $$ [Hsb]
  · iapply (symRawShrBagOf_of_unshareSymRel hrel_sym (stateValSymBs Ω) hsb_dom) $$ Hsb
  iapply LLBC.Iris.LUpd_intro
  iapply (activateReserved_nested_finish
    (ExtSymCtxPin.of_update₂_ar hExt hupd₁ hupd₂
      (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc =>
        hnv (EnvStateITree.containsValsSym_of_lookup hloan (by simp [Val.containsSym] at hvc; exact hvc)))
      (fun _ _ _ => rfl)
      (fun σ _ _ _ hnv => hrel_sym.2 σ (Bool.eq_false_iff.mpr fun ho =>
        hnv (EnvStateITree.containsValsSym_of_lookup hloan
          (by simp [Val.containsSym, valContainsSym_of_valContainsSymB (valContainsOwnedSymB_imp ho)])))))
    hwf' hdisj habsNoLoan hfindNe hfindSelf henvNoLoanShr henvNoBr hagree'
      hloan hbor hborNotAbs hloanNotAbs hvalid hupd₁ hlook₃ hupd₂
    hnd hsb_nd hsb_dom hproj_dom hrel_sym hls hcov hpool_res hshr_e hshr_a hqt hS
    (fun ℓ' v_shr _ hf => hval ℓ' v_shr hf) hval_sym hagree hL_ext hS_ext hdag hedges
    (by rw [hΩ'_eq]; rfl) hfold_ne hfold_l_ne)
  isplitl [Hid' Hrest]
  · rw [hΩ'_eq]; dsimp only [State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    isplitl [Hid']; · iexact Hid'
    · iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hdel => by
        by_cases hne_id' : id' = id₀
        · subst hne_id'; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
          have hdel' : Ω id' = some u' := by
            by_cases he : id₀ = id'
            · simp [he] at hdel
            · exact show Iris.Std.get? Ω.env id' = some u' by simpa [he] using hdel
          have hc_f : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry γt L S S_sym ρ.vars uMap bMap
                (fun id' => if id' == id₀ then FracMap.add f_ul f_ctx₂ else fracsEnv id')
                (fun id' => if id' == id₀ then fl_ctx₁ else loanFracsEnv id') id' u' :=
            OwnIdEntry.congr_frac (by simp [hne_id']) (by simp [hne_id'])
          refine hc_f.trans (OwnIdEntry.of_unshareSymRel hrel_sym fun σ hmu hmv => ?_)
          have hmv_r := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup (σ := σ) hvl_l
            (by simp [valContainsSymB, mem_valAllSymBs_iff.mp hmv]))
          exact nodup_stateValSymBs_disjoint_env hsb_nd hdel' hget hne_id' σ hmu hmv_r) $$ Hrest
  · iframe Habs' Hpool' Hsb'

private theorem activateReserved_diff_id_nested_sound
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hsub : ↑LLBC.Iris.syncN ⊆ M)
    {Ω Ω₃ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hwf : NestedReorgBaseWF Ω ρ) (hu : Ω.UniqueLoanShr) (hwf' : NestedReorgBaseWF Ω' ρ)
    (hdisj : h_borrow.Disjoint h_loan) (hborNotInShr : h_borrow.insideSharedValue = Bool.false)
    (habsNoLoan : ∀ A ∈ Ω.abs, A.containsLoan ℓ = Bool.false)
    (hfindNe : ∀ ℓ', ℓ' ≠ ℓ → Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ')
    (hfindSelf : Ω'.findSharedLoanVal? ℓ = none)
    (henvNoLoanShr : ∀ id' w', Ω' id' = some w' → w'.containsLoanShr ℓ = Bool.false)
    (henvNoBr : ∀ id' w', Ω' id' = some w' → valContainsBorrowShrRes ℓ w' = Bool.false)
    (hidNeNoBr : ∀ id' w', HoleRoot.id id' ≠ h_loan.root → HoleRoot.id id' ≠ h_borrow.root →
      Ω id' = some w' → valContainsBorrowShrRes ℓ w' = Bool.false)
    (hagree' : ∀ {qTargets ρ S}, ShrCtxLocalEvalAgree qTargets Ω ρ S →
      ShrCtxLocalEvalAgree qTargets Ω' ρ (S.put ℓ none))
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v))
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hr_ne : h_loan.root ≠ h_borrow.root) :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M
        iprop(⌜NestedReorgBaseWF Ω' ρ⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext) := by
  obtain ⟨id_b, v_rb, v_rb', hr_b, hget_b, hvl_b, hvu_b, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hborNotAbs hbor hupd₁
  obtain ⟨id_l, v_rl, v_rl', hr_l, hget_l, hvl_l, hvu_l, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hloanNotAbs hlook₃ hupd₂
  have hne_id : id_l ≠ id_b := fun heq => hr_ne (by rw [hr_l, hr_b, heq])
  rw [State.set_ne _ _ hne_id] at hget_l
  have hns_vl : (holeToValHole h_loan).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hnotInShr
  have hns_vb : (holeToValHole h_borrow).insideSharedValue = Bool.false := by
    simpa [holeToValHole_insideSharedValue] using hborNotInShr
  have hvrb'_no_br : valContainsBorrowShrRes ℓ v_rb' = Bool.false :=
    henvNoBr id_b v_rb' (by rw [State.set_ne _ _ hne_id.symm, State.set_self])
  have hv_no_br : valContainsBorrowShrRes ℓ (.loanShr ℓ v) = Bool.false :=
    Bool.eq_false_iff.mpr fun hc => by
      have hc' : valContainsBorrowShrRes ℓ v_rb' = Bool.true :=
        valContainsBorrowShrRes_of_lookup (Val.lookup_of_update_self hvu_b)
          (by simpa [valContainsBorrowShrRes] using hc)
      rw [hvrb'_no_br] at hc'; cases hc'
  have hv_no_shr : v.containsLoanShr ℓ = Bool.false :=
    containsLoanShr_false_of_valHasNoLoanShr (canEndMutBor_noLoan hvalid).1 ℓ
  obtain ⟨v_rb_bot, hvu_bot, _⟩ :=
    Val.update_lookup_self v_rb (holeToValHole h_borrow) hvl_b (.bot τ_b)
  have hbot_no_br : valContainsBorrowShrRes ℓ v_rb_bot = Bool.false :=
    Bool.eq_false_iff.mpr fun hc => by
      have hc' := valContainsBorrowShrRes_le_of_update hvu_bot hvu_b (fun h => nomatch h) hc
      rw [hvrb'_no_br] at hc'; cases hc'
  iintro Hfrm
  icases OwnStateNestedBaseFrameAt.destr $$ Hfrm with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      %edges, %hExt,
      ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt,
        %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  icases (OwnAbsListNested.bigSepL_frac_eq_none fun A hA =>
      RegionAbs.containsBorrowShrRes_false_of_containsLoan_false (habsNoLoan A hA)) $$ Habs with
    ⟨%hfracsOut_ℓ, Habs⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget_b).1 $$ Henv with ⟨Hid_b, Hrest₁⟩
  have hget_del_l : Iris.Std.get? (Iris.Std.delete Ω.env id_b) id_l = some v_rl := by
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
    simp only [hne_id.symm, ↓reduceIte]; exact hget_l
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget_del_l).1 $$ Hrest₁ with ⟨Hid_l, Hrest₂⟩
  have hrest_no_br : ∀ id' w', (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l).get? id' = some w' →
      valContainsBorrowShrRes ℓ w' = Bool.false := fun id' w' hg => by
    change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l) id' = some w' at hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
    split at hg; · cases hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
    split at hg; · cases hg
    rename_i hnl hnb
    exact hidNeNoBr id' w' (fun h => hnl (by rw [← h] at hr_l; cases hr_l; rfl))
      (fun h => hnb (by rw [← h] at hr_b; cases hr_b; rfl)) hg
  have hrest_no_ls : ∀ id' w', (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l).get? id' = some w' →
      w'.containsLoanShr ℓ = Bool.false := fun id' w' hg => by
    change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l) id' = some w' at hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
    split at hg; · cases hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
    split at hg; · cases hg
    rename_i hnl _
    exact env_other_containsLoanShr_false hu hget_l (Val.containsLoanShr_of_lookup hvl_l) (Ne.symm hnl) hg
  icases (OwnIdEntry.bigSepM_frac_eq_none hrest_no_br) $$ Hrest₂ with ⟨%hrest_fracs, Hrest₂⟩
  icases (OwnIdEntry.bigSepM_loanFrac_eq_none hrest_no_ls) $$ Hrest₂ with ⟨%hrest_lfracs, Hrest₂⟩
  have hrb_no_ls : v_rb.containsLoanShr ℓ = Bool.false :=
    env_other_containsLoanShr_false hu hget_l (Val.containsLoanShr_of_lookup hvl_l) hne_id.symm hget_b
  icases OwnIdEntry.open_raw $$ Hid_l with
    ⟨%v_llbc_l, %hv_rl, %loc_l?, ⟨%hvar_l, %hloc_eq_l, %hρ_rl, %hno_l⟩, Hpt_l, Hvf_l, Hclose_l⟩
  have hloc_l : ∃ loc_l, loc_l? = some loc_l := by
    cases h : loc_l? with
    | some loc_l => exact ⟨loc_l, rfl⟩
    | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_l h) hvl_l; simp [valHasNoBorrowMutAndLoans] at this
  obtain ⟨loc_l, rfl⟩ := hloc_l
  icases (OwnValLoanFrac.lookup_update_acc hvl_l hns_vl) $$ Hvf_l with
    ⟨%u_l_llbc, %hu_l, %f_ul, %f_ctx_l, %fl_ul, %fl_ctx_l,
      ⟨%hll_l, %hhl_l, %hf_eq_l, %hfl_eq_l, %hcnt_ctx_l⟩, Hu_l, Hclose_vf_l⟩
  icases OwnValLoanFrac.loanShr_shrCtx_some $$ Hu_l with ⟨⟨%u_pl_l, %hS_ℓ⟩, Hu_l⟩
  icases (BI.and_intro (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes hv_no_br) .rfl) $$ Hu_l with
    ⟨#%hful_ℓ, Hu_l⟩
  have hfl_ctx_l_ℓ : fl_ctx_l ℓ = none := by
    have huniq_rl : v_rl.countLoanShr ℓ ≤ 1 := (hu ℓ).1 id_l v_rl hget_l
    cases hc : fl_ctx_l ℓ with
    | none => rfl
    | some _ =>
      have hlt := hcnt_ctx_l ℓ (by simp [hc])
      simp [Val.countLoanShr] at hlt; omega
  ihave Hlm_vf := OwnValLoanFrac.of_loanMut (GF := GF) (γt := γt) L S ρ.vars ℓ τ hu_l (S_sym := S_sym)
  icases Hclose_vf_l $$ %L %S %ρ.vars %(.loanMut ℓ τ) %(.loanMut (L ℓ) (toLLBCTy τ)) %hu_l
      %FracMap.empty %FracMap.empty %v_rl'
      %⟨hvu_l, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hlm_vf with
    ⟨%v_llbc_l', %hv_l', ⟨%hvl_l', %hhl_l'⟩, Hvf_l'⟩
  have hv_l'_eq : hv_l' = hv_rl :=
    (Option.some.inj ((dataValUpdate?_self hv_rl (holeToValHole h_loan) hhl_l).symm.trans hhl_l')).symm
  ihave Hvf_l'' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx_l fl_ctx_l v_rl' v_llbc_l' hv_rl S_sym $$ [Hvf_l']
  · rw [← hv_l'_eq, FracMap.add_empty_left, FracMap.add_empty_left]; iexact Hvf_l'
  icases (BI.and_intro (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes
    (henvNoBr id_l v_rl' (by rw [State.set_self]))) .rfl) $$ Hvf_l'' with ⟨#%hf_ctx_l_ℓ, Hvf_l''⟩
  icases OwnIdEntry.open_raw $$ Hid_b with
    ⟨%v_llbc_b, %hv_rb, %loc_b?, ⟨%hvar_b, %hloc_eq_b, %hρ_rb, %hno_b⟩, Hpt_b, Hvf_b, Hclose_b⟩
  have hloc_b : ∃ loc_b, loc_b? = some loc_b := by
    cases h : loc_b? with
    | some loc_b => exact ⟨loc_b, rfl⟩
    | none => exfalso; have := valHasNoBorrowMutAndLoans_of_lookup (hno_b h) hvl_b; simp [valHasNoBorrowMutAndLoans] at this
  obtain ⟨loc_b, rfl⟩ := hloc_b
  icases (BI.and_intro (OwnValLoanFrac.frac_loan_eq_none_of_not_containsLoanShr hrb_no_ls) .rfl) $$ Hvf_b with
    ⟨#%hlfb_ℓ, Hvf_b⟩
  icases (OwnValLoanFrac.lookup_update_acc_same hvl_b hns_vb) $$ Hvf_b with
    ⟨%u_b_llbc, %hu_b, %f_ub, %f_ctx_b, %fl_ub, %fl_ctx_b,
      ⟨%hll_b, %hhl_b, %hf_eq_b, %hfl_eq_b⟩, Hu_b, Hclose_vf_b⟩
  icases OwnValLoanFrac.inv_borrowRes $$ Hu_b with
    ⟨%q_bor, %u_pl_b, %hv_s_b, ⟨%hu_b_eq, %hS_b, %hhu_b, %hf_ub, %hfl_ub⟩, Htok_bor⟩
  subst hu_b_eq; rw [hS_ℓ] at hS_b; cases hS_b; subst hu_b
  have hfl_ctx_b_eq : fl_ctx_b = loanFracsEnv id_b := by
    rw [hfl_eq_b, hfl_ub, FracMap.add_empty_left]
  ihave Hbot_vf := OwnValLoanFrac.of_bot (GF := GF) (γt := γt) (L := L) (S := S) (ρ := ρ.vars) τ_b hu_l (S_sym := S_sym)
  icases Hclose_vf_b $$ %(.bot τ_b) %(.bot (toLLBCTy τ_b)) %hu_l %FracMap.empty %FracMap.empty
      %v_rb_bot %hvu_bot Hbot_vf with ⟨%v_llbc_b_bot, %hv_b_bot, ⟨%hvl_b_bot, %hhl_b_bot⟩, Hvf_b_bot⟩
  have hv_b_bot_eq : hv_b_bot = hv_rb :=
    (Option.some.inj ((dataValUpdate?_self hv_rb (holeToValHole h_borrow) hhl_b).symm.trans hhl_b_bot)).symm
  ihave Hvf_b_bot' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx_b (loanFracsEnv id_b) v_rb_bot v_llbc_b_bot hv_rb S_sym $$ [Hvf_b_bot]
  · rw [← hv_b_bot_eq, FracMap.add_empty_left, FracMap.add_empty_left, hfl_ctx_b_eq]; iexact Hvf_b_bot
  icases (BI.and_intro (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes hbot_no_br) .rfl) $$ Hvf_b_bot' with
    ⟨#%hf_ctx_b_ℓ, Hvf_b_bot'⟩
  have hsum : optQpAdd (f_pool ℓ) (some q_bor.toShrFrac) = fl_ul ℓ := by
    have hft := hshr_e ℓ ⟨id_l, v_rl, hget_l, Val.containsLoanShr_of_lookup hvl_l⟩
    have ha := foldAbsFrac_eval_none hfracsOut_ℓ
    have he := foldEnvFrac_eval_single fracsEnv hget_b fun id' w' hne hg => by
      by_cases hid_l : id' = id_l
      · subst hid_l; change Ω.get? id' = some w' at hg; rw [hget_l] at hg; cases hg
        rw [hf_eq_l, FracMap.add_apply, hful_ℓ, hf_ctx_l_ℓ]; rfl
      · exact hrest_fracs id' w' (by
          change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l) id' = some w'
          rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
              Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
          simp only [Ne.symm hid_l, ↓reduceIte, Ne.symm hne]; exact hg)
    have hle := foldEnvFrac_eval_single loanFracsEnv hget_l fun id' w' hne hg => by
      by_cases hid_b : id' = id_b
      · subst hid_b; exact hlfb_ℓ
      · exact hrest_lfracs id' w' (by
          change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l) id' = some w'
          rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF),
              Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
          simp only [Ne.symm hne, ↓reduceIte, Ne.symm hid_b]; exact hg)
    have hb_ℓ : fracsEnv id_b ℓ = some q_bor.toShrFrac := by
      rw [hf_eq_b, hf_ub, FracMap.add_apply, hf_ctx_b_ℓ]; simp [FracMap.single, optQpAdd]
    have hl_ℓ : loanFracsEnv id_l ℓ = fl_ul ℓ := by
      rw [hfl_eq_l, FracMap.add_apply, hfl_ctx_l_ℓ, optQpAdd_none_right]
    dsimp only [FracMap.add] at hft; rw [he, ha, hle, hb_ℓ, hl_ℓ, optQpAdd_none_right] at hft
    exact hft
  ihave Hshr_pool := (combine_bor_and_pool_shrTok L S hls hcov hsum) $$ [Htok_bor Hpool]
  · iframe Htok_bor Hpool
  icases Hshr_pool with ⟨Htok_ul, Hpool'⟩
  have hv_lin : valSymBLinear v = Bool.true := by
    have h := valSymBLinear_of_stateValSymBs_nodup hsb_nd hget_l hvl_l
    simp only [valSymBLinear, decide_eq_true_eq] at h ⊢
    simpa [valAllSymBs] using h
  ihave Hunwrap : LLBC.Iris.LUpd γt M _ $$ [Htok_ul Hu_l]
  · iapply LLBC.Iris.fupd_LUpd
    iapply (OwnValLoanFrac.unwrap_loanShr_sym hsub hv_lin hv_no_shr) $$ Htok_ul Hu_l
  imod Hunwrap with ⟨%a_l, %u_in_shr, %v_in_llbc, %S_sym', ⟨%hu_l_eq, %hrel, %hrel_sym⟩, #Haddr_l, Hmut, Hv⟩
  have hrel' := hrel.to_shareRel
  subst hu_l_eq
  icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr (canEndMutBor_noLoan hvalid).1) $$ Hv with %hflv_eq
  icases OwnValLoanFrac.sizeof_eq $$ Hv with %hsz_v
  icases OwnValLoanFrac.isLLBC $$ Hv with %hisLLBC_v
  have hsz_llbc : u_in_shr.sizeof = (toLLBCTy τ).sizeof := by
    rw [hrel'.sizeof_eq, hsz_v, hsize, sizeof_toLLBCTy]
  have hdisj_rl' : ∀ σ ∈ valAllSymBs v_rl', σ ∉ valAllSymBs v := by
    have hp1 : (valAllSymBs v_rl' ++ valAllSymBs v).Perm (valAllSymBs v_rl) := by
      simpa [valAllSymBs] using valAllSymBs_update_perm hvl_l hvu_l
    have hnd_rl := (List.nodup_append.mp (hp1.nodup_iff.mpr
      (of_decide_eq_true (valSymBLinear_of_stateValSymBs_nodup hsb_nd hget_l (vh := .here) rfl)))).2.2
    intro σ h1 h2; exact hnd_rl σ h1 σ h2 rfl
  have hdisj_rb_bot : ∀ σ ∈ valAllSymBs v_rb_bot, σ ∉ valAllSymBs v := by
    have hp_bot : (valAllSymBs v_rb_bot).Perm (valAllSymBs v_rb) := by
      simpa [valAllSymBs] using valAllSymBs_update_perm hvl_b hvu_bot
    intro σ h1 h2
    exact nodup_stateValSymBs_disjoint_env hsb_nd hget_b hget_l hne_id.symm σ (hp_bot.subset h1)
      (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl_l (by simpa [valContainsSymB] using mem_valAllSymBs_iff.mp h2)))
  ihave Hvf_l''' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx_l fl_ctx_l v_rl' v_llbc_l' hv_rl S_sym' $$ [Hvf_l'']
  · iapply (OwnValLoanFrac.of_unshareSymRel hrel_sym hdisj_rl') $$ Hvf_l''
  ihave Hvf_b_bot'' : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ctx_b (loanFracsEnv id_b) v_rb_bot v_llbc_b_bot hv_rb S_sym' $$ [Hvf_b_bot']
  · iapply (OwnValLoanFrac.of_unshareSymRel hrel_sym hdisj_rb_bot) $$ Hvf_b_bot'
  icases (OwnValLoanFrac.lookup_update_acc_same (Val.lookup_of_update_self hvu_bot) hns_vb) $$ Hvf_b_bot'' with
    ⟨%u_bot_llbc, %hu_bot, %fb_bot, %fb_ctx_b₂, %fl_bot, %fl_ctx_b₂,
      ⟨%hll_bot, %hhl_bot', %hfb_eq_b₂, %hfl_eq_b₂⟩, Hbot_sub, Hclose_vf_b₂⟩
  icases (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows rfl) $$ Hbot_sub with %hfb_bot_eq
  icases (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr rfl) $$ Hbot_sub with %hfl_bot_eq
  subst hfb_bot_eq; subst hfl_bot_eq
  have hhu_bot_eq : hu_bot = hu_l := by rw [hhl_b] at hhl_bot'; cases hhl_bot'; rfl
  subst hu_bot
  ihave Hv_empty : OwnValLoanFrac (GF := GF) γt L S ρ.vars f_ul FracMap.empty v v_in_llbc hu_l S_sym' $$ [Hv]
  · rw [← hflv_eq]; iexact Hv
  ihave Hbm_vf := OwnValLoanFrac.of_borrowMut (GF := GF) (ℓ := ℓ) $$ Hv_empty
  have hvu_bot_b : v_rb_bot.update (holeToValHole h_borrow) (.borrowMut ℓ v) = some v_rb' := by
    rw [Val.update_idem hvu_bot]; exact hvu_b
  icases Hclose_vf_b₂ $$ %(.borrowMut ℓ v) %(.borrowMut (L ℓ) v_in_llbc) %hu_l %f_ul %FracMap.empty
      %v_rb' %hvu_bot_b Hbm_vf with ⟨%v_llbc_b', %hv_b', ⟨%hvl_b'_bot, %hhl_b'⟩, Hvf_b'⟩
  have hvl_b' : v_llbc_b.update (toLLBCValHole (holeToValHole h_borrow)) (.borrowMut (L ℓ) v_in_llbc) = some v_llbc_b' := by
    rw [← llbcVal_update_idem hvl_b_bot]; exact hvl_b'_bot
  have hv_b'_eq : hv_b' = hv_rb :=
    (Option.some.inj ((dataValUpdate?_self hv_rb (holeToValHole h_borrow) hhl_b).symm.trans hhl_b')).symm
  have hfb_ctx_b₂_eq : fb_ctx_b₂ = f_ctx_b := by rw [hfb_eq_b₂, FracMap.add_empty_left]
  have hfl_ctx_b₂_eq : fl_ctx_b₂ = loanFracsEnv id_b := by rw [hfl_eq_b₂, FracMap.add_empty_left]
  ihave Hvf_b'' : OwnValLoanFrac (GF := GF) γt L S ρ.vars (FracMap.add f_ul f_ctx_b) (loanFracsEnv id_b) v_rb' v_llbc_b' hv_rb S_sym' $$ [Hvf_b']
  · rw [← hv_b'_eq, ← hfb_ctx_b₂_eq, ← hfl_ctx_b₂_eq, FracMap.add_empty_left]; iexact Hvf_b'
  ihave Hpt_l₀ : ((loc_l ↦llbc[γt] v_llbc_l) : IProp GF) $$ [Hpt_l]
  · dsimp only [optPointsToLoc]; iexact Hpt_l
  ihave Hpt_b₀ : ((loc_b ↦llbc[γt] v_llbc_b) : IProp GF) $$ [Hpt_b]
  · dsimp only [optPointsToLoc]; iexact Hpt_b
  have hns_l : (toLLBCValHole (holeToValHole h_loan)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hnotInShr
  have hns_b : (toLLBCValHole (holeToValHole h_borrow)).insideSharedValue = Bool.false := by
    rw [insideSharedValue_toLLBCValHole, holeToValHole_insideSharedValue]; exact hborNotInShr
  ihave Hpts' : LLBC.Iris.LUpd γt M iprop((loc_l ↦llbc[γt] v_llbc_l') ∗ (loc_b ↦llbc[γt] v_llbc_b')) $$
      [Hpt_l₀ Hpt_b₀ Hmut]
  · iapply (LLBC.Iris.reorg_activateReserved_mut hll_l hll_b hvl_l' hvl_b' hisLLBC_v hsz_llbc hns_l hns_b) $$
      Hpt_l₀ Hpt_b₀ Hmut
  imod Hpts' with ⟨Hpt_l', Hpt_b'⟩
  have hρ_l' : v_rl'.isBot = Bool.false → ρ.vars.lookup? (identKey id_l) = some hv_rl := fun _ =>
    hρ_rl (Val.isBot_false_of_lookup_ne_bot hvl_l rfl)
  have hρ_b' : v_rb'.isBot = Bool.false → ρ.vars.lookup? (identKey id_b) = some hv_rb := fun _ =>
    hρ_rb (Val.isBot_false_of_lookup_ne_bot hvl_b rfl)
  let fracsEnv' : Ident → FracMap := fun id' =>
    if id' == id_l then f_ctx_l else if id' == id_b then FracMap.add f_ul f_ctx_b else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' =>
    if id' == id_l then fl_ctx_l else loanFracsEnv id'
  ihave Hid_l' : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap bMap fracsEnv' loanFracsEnv' id_l v_rl' $$ [Hpt_l' Hvf_l''']
  · iapply (OwnIdEntry_equiv id_l v_rl').mpr
    iexists v_llbc_l', hv_rl
    isplitl []
    · ipureintro; refine ⟨?_, ?_, hρ_l'⟩
      · rw [← hvar_l]; cases id_l <;> simp
      · intro hn; rw [← hvar_l] at hn; cases hn
    isplitl [Hpt_l']; · rw [← hvar_l]; dsimp only [optPointsToLoc]; iexact Hpt_l'
    · simp only [fracsEnv', loanFracsEnv', beq_self_eq_true, ↓reduceIte]; iexact Hvf_l'''
  ihave Hid_b' : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap bMap fracsEnv' loanFracsEnv' id_b v_rb' $$ [Hpt_b' Hvf_b'']
  · iapply (OwnIdEntry_equiv id_b v_rb').mpr
    iexists v_llbc_b', hv_rb
    isplitl []
    · ipureintro; refine ⟨?_, ?_, hρ_b'⟩
      · rw [← hvar_b]; cases id_b <;> simp
      · intro hn; rw [← hvar_b] at hn; cases hn
    isplitl [Hpt_b']; · rw [← hvar_b]; dsimp only [optPointsToLoc]; iexact Hpt_b'
    · simp only [fracsEnv', loanFracsEnv', beq_false_of_ne hne_id.symm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      iexact Hvf_b''
  have hfold_ne : ∀ ℓ', ℓ' ≠ ℓ →
      foldEnvFrac ((Ω.set id_b v_rb').set id_l v_rl').env fracsEnv' ℓ' =
      foldEnvFrac Ω.env fracsEnv ℓ' := fun ℓ' hne => by
    refine foldEnvFrac_set2_eq fracsEnv fracsEnv' hne_id.symm hget_b hget_l
      (fun id' hnb hnl => by simp [fracsEnv', hnl, hnb]) ?_
    have hs : FracMap.single ℓ q_bor.toShrFrac ℓ' = none := by simp [FracMap.single, hne]
    simp only [fracsEnv', ↓reduceIte, hne_id.symm, beq_iff_eq]
    rw [hf_eq_l, hf_eq_b, hf_ub]
    have hsb : FracMap.add (FracMap.single ℓ q_bor.toShrFrac) f_ctx_b ℓ' = f_ctx_b ℓ' := by
      dsimp only [FracMap.add]; rw [hs]; rfl
    change optQpAdd (f_ctx_l ℓ') (optQpAdd (f_ul ℓ') (f_ctx_b ℓ')) =
      optQpAdd (optQpAdd (f_ul ℓ') (f_ctx_l ℓ')) (FracMap.add (FracMap.single ℓ q_bor.toShrFrac) f_ctx_b ℓ')
    rw [hsb]
    change (FracMap.add f_ctx_l (FracMap.add f_ul f_ctx_b)) ℓ' =
      (FracMap.add (FracMap.add f_ul f_ctx_l) f_ctx_b) ℓ'
    rw [← FracMap.add_assoc, FracMap.add_comm f_ctx_l f_ul]
  have hfold_l_ne : ∀ ℓ', ℓ' ≠ ℓ →
      foldEnvFrac ((Ω.set id_b v_rb').set id_l v_rl').env loanFracsEnv' ℓ' =
      foldEnvFrac Ω.env loanFracsEnv ℓ' := fun ℓ' hne => by
    refine foldEnvFrac_set2_eq loanFracsEnv loanFracsEnv' hne_id.symm hget_b hget_l
      (fun id' _ hnl => by simp [loanFracsEnv', hnl]) ?_
    have hl_ul_ne : fl_ul ℓ' = none := by
      have h0 := congrFun hflv_eq ℓ'
      simpa [FracMap.empty, hne] using h0
    have hid_ne : fl_ctx_l ℓ' = loanFracsEnv id_l ℓ' := by
      rw [hfl_eq_l, FracMap.add_apply, hl_ul_ne]; rfl
    simp only [loanFracsEnv', beq_self_eq_true, beq_false_of_ne hne_id.symm, ↓reduceIte, Bool.false_eq_true]
    rw [FracMap.add_apply, FracMap.add_apply, hid_ne]
  have hsym_dom_step : ∀ σ, (S_sym σ).isSome = Bool.true → (S_sym' σ).isSome = Bool.true := fun σ hs => by
    cases ho : valContainsOwnedSymB σ v with
    | true => obtain ⟨_, _, _, _, h2, _⟩ := hrel_sym.1 σ ho; simp [h2]
    | false => rw [hrel_sym.2 σ ho]; exact hs
  have hval_sym : ∀ ℓ' w, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w →
      ∀ {u_pl hv_s}, ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym →
        ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym' := by
    intro ℓ' w hne hf' u_pl hv_s hm
    refine ValMatchesLLBCShr.congr_symCtx (fun σ hc => (hrel_sym.2 σ ?_).symm) hm
    rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')).mp hf' with
      ⟨id', z', hg', hzf⟩ | ⟨B, hB, z', hzm, hzf⟩
    · by_cases hid' : id' = id_l
      · subst hid'; rw [hget_l] at hg'; cases hg'
        exact valContainsOwnedSymB_false_of_findSharedLoan?_lookup
          (valSymBLinear_of_stateValSymBs_nodup hsb_nd hget_l (vh := .here) rfl) hvl_l hns_vl hne hzf hc
      · refine Bool.eq_false_iff.mpr fun ho => ?_
        have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl_l
          (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho))
        have hmz := mem_valAllSymBs_of_val_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc)
        exact nodup_stateValSymBs_disjoint_env hsb_nd hget_l hg' (Ne.symm hid') σ hmv hmz
    · refine Bool.eq_false_iff.mpr fun ho => ?_
      have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl_l
        (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho))
      have hmz := mem_valAllSymBs_of_val_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc)
      exact nodup_stateValSymBs_disjoint_env_abs hsb_nd hget_l hB hzm σ hmv hmz
  ihave Habs' : OwnAbsListNested γt M L S S_sym' ρ ctx fracsReq fracsOut Ω.abs
      (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs]
  · iapply (OwnAbsListNested.of_unshareSymRel hrel_sym) $$ Habs
  ihave Hsb' : symRawShrBagOf γt S_sym' (stateValSymBs Ω) $$ [Hsb]
  · iapply (symRawShrBagOf_of_unshareSymRel hrel_sym (stateValSymBs Ω) hsb_dom) $$ Hsb
  iapply LLBC.Iris.LUpd_intro
  iapply (activateReserved_nested_finish
    (ExtSymCtxPin.of_update₂_ar hExt hupd₁ hupd₂
      (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc =>
        hnv (EnvStateITree.containsValsSym_of_lookup hloan (by simp [Val.containsSym] at hvc; exact hvc)))
      (fun _ _ _ => rfl)
      (fun σ _ _ _ hnv => hrel_sym.2 σ (Bool.eq_false_iff.mpr fun ho =>
        hnv (EnvStateITree.containsValsSym_of_lookup hloan
          (by simp [Val.containsSym, valContainsSym_of_valContainsSymB (valContainsOwnedSymB_imp ho)])))))
    hwf' hdisj habsNoLoan hfindNe hfindSelf henvNoLoanShr henvNoBr hagree'
      hloan hbor hborNotAbs hloanNotAbs hvalid hupd₁ hlook₃ hupd₂
    hnd hsb_nd hsb_dom hproj_dom hrel_sym hls hcov hpool_res hshr_e hshr_a hqt hS
    (fun ℓ' v_shr _ hf => hval ℓ' v_shr hf) hval_sym hagree hL_ext hS_ext hdag hedges rfl hfold_ne hfold_l_ne)
  isplitl [Hid_l' Hid_b' Hrest₂]
  · dsimp only [State.set]
    iapply (bigSepM_insert2_delete2 (OwnIdEntry γt L S S_sym' ρ.vars uMap bMap fracsEnv' loanFracsEnv') hne_id)
    isplitl [Hid_l']; · iexact Hid_l'
    isplitl [Hid_b']; · iexact Hid_b'
    · iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hdel => by
        by_cases hnl : id' = id_l
        · subst hnl
          change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id') id' = some u' at hdel
          simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        · by_cases hnb : id' = id_b
          · subst hnb
            change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id') id_l) id' = some u' at hdel
            rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
            split at hdel
            · cases hdel
            · simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
          · have hdel' : Ω id' = some u' := by
              change Iris.Std.get? (Iris.Std.delete (Iris.Std.delete Ω.env id_b) id_l) id' = some u' at hdel
              rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
              split at hdel; · cases hdel
              rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
              split at hdel; · cases hdel
              exact hdel
            have hc_f : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
                OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv' loanFracsEnv' id' u' :=
              OwnIdEntry.congr_frac (by simp [fracsEnv', hnl, hnb]) (by simp [loanFracsEnv', hnl])
            refine hc_f.trans (OwnIdEntry.of_unshareSymRel hrel_sym fun σ hmu hmv => ?_)
            have hmv_l := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup (σ := σ) hvl_l
              (by simp [valContainsSymB, mem_valAllSymBs_iff.mp hmv]))
            exact nodup_stateValSymBs_disjoint_env hsb_nd hdel' hget_l hnl σ hmu hmv_l) $$ Hrest₂
  · iframe Habs' Hpool' Hsb'

theorem reorg_activateReserved_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hsub : ↑LLBC.Iris.syncN ⊆ M)
    {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hwf : NestedReorgBaseWF Ω ρ) (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true) (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
    (hclear₂ : Ω₁.update h_loan v = some Ω₂) (hnoLoan : Ω₂.FreshLoan ℓ)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hsize : v.sizeof = τ.sizeof) (hty : EqUpToRegions (stateValTy Ω v) τ) :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M
        iprop(⌜NestedReorgBaseWF Ω' ρ⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext) := by
  have hwf' := hwf.preserves_activateReserved
    hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
  obtain ⟨hdisj, hborNotInShr, habsNoLoan, hfindNe, hfindSelf, henvNoLoanShr, henvNoBr, hidNeNoBr, hagree'⟩ :=
    activateReserved_facts hwf hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂
  have hlook₃ := (reorg_activateReserved_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
    hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hupd₂).2.1
  by_cases hr_eq : h_loan.root = h_borrow.root
  · exact activateReserved_same_id_nested_sound hsub hwf hwf.uniqueLoanShr hwf'
      hdisj hborNotInShr habsNoLoan hfindNe hfindSelf henvNoLoanShr henvNoBr hidNeNoBr hagree'
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hlook₃ hupd₂ hsize hr_eq
  · exact activateReserved_diff_id_nested_sound hsub hwf hwf.uniqueLoanShr hwf'
      hdisj hborNotInShr habsNoLoan hfindNe hfindSelf henvNoLoanShr henvNoBr hidNeNoBr hagree'
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hlook₃ hupd₂ hsize hr_eq

end ActResNestedLift

end LeanDev.LLBCSharp.IrisWP
