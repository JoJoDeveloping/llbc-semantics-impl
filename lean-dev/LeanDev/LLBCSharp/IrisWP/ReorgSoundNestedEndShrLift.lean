import LeanDev.LLBCSharp.IrisWP.OwnStateNested
import LeanDev.LLBCSharp.IrisWP.OwnStateProj
import LeanDev.LLBCSharp.IrisWP.PureReorgRelFacts
import LeanDev.LLBCSharp.IrisWP.ITreeSemRules
import LeanDev.LLBCSharp.IrisWP.ReorgSoundProj
import LeanDev.LLBCSharp.IrisWP.ReorgSound
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift
import LeanDev.LLBCSharp.StateWF.NestedWF
import LeanDev.LLBCSharp.StateWF.SemanticsLoanShr

/-!
# Stage 1b Nested Lifting of `Reorg-End-SharedLoan` (`ReorgSoundNestedEndShrLift`)

Proves `NestedReorgBaseWF.preserves_endSharedLoan`, `reorg_endSharedLoan_nested_sound`
(both environment-hole and abstraction-hole cases), and `reorg_endSharedLoan_nested_wp_sound`
directly over `OwnStateNested` / `OwnStateNestedBaseFrameAt`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: Pure `endSharedLoan` Invariants & `NestedReorgBaseWF.preserves_endSharedLoan` -/

section PureEndShrLoan

private theorem lookup_loanShr_borrowMut_ignored_contra {ℓ₀ ℓ : Loan} {τ : Ty} {v : Val}
    {vh : ValHole} (hlook : (Val.borrowMut ℓ₀ (.ignored τ)).lookup vh = some (.loanShr ℓ v)) :
    False := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · cases hlook
  · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> simp [Val.lookup] at hlook
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₁, _, rfl⟩
    · cases hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₁ <;> cases hlook

private theorem State.update_preserves_borrowMut_ignored_of_loanShr {Ω Ω' : State} {h : Hole}
    {ℓ : Loan} {v : Val} (hall : Ω.AllUniqueAbs)
    (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hupd : Ω.update h v = some Ω') :
    ∀ B ∈ Ω.abs, ∀ ℓ₀ τ, Val.borrowMut ℓ₀ (.ignored τ) ∈ B.vals →
      ∃ B' ∈ Ω'.abs, B'.absId = B.absId ∧ B'.waitsOn = B.waitsOn ∧ B'.projs = B.projs ∧
        Val.borrowMut ℓ₀ (.ignored τ) ∈ B'.vals := by
  intro B hB ℓ₀ τ hmem
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    exact ⟨B, by simpa [State.set] using hB, rfl, rfl, rfl, hmem⟩
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, _, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hA := List.mem_of_find?_eq_some hfind
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    refine ⟨if B.absId == absId then { B with vals := A.vals.set idx v_r' } else B,
      List.mem_map_of_mem hB, by split <;> rfl, by split <;> rfl, by split <;> rfl, ?_⟩
    by_cases hBid : B.absId = absId
    · have hBA : B = A := abs_eq_of_nodup_absId hall hB hA (hBid.trans hAid.symm)
      subst B; simp only [hAid, beq_self_eq_true, ↓reduceIte]
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      have hj_ne : j ≠ idx := fun heq => by
        subst heq
        have h1 : A.vals[j]? = some (.borrowMut ℓ₀ (.ignored τ)) := by
          rw [getElem?_pos A.vals j hj_lt, hj_eq]
        rw [hidx] at h1; rw [Option.some.inj h1] at hvl
        exact lookup_loanShr_borrowMut_ignored_contra hvl
      exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt,
        by simp [List.getElem_set_ne (Ne.symm hj_ne), hj_eq]⟩
    · simp [beq_false_of_ne hBid, hmem]

private theorem State.update_preserves_containsLoanMut_of_loanShr {Ω Ω' : State} {h : Hole}
    {ℓ : Loan} {v : Val} (hall : Ω.AllUniqueAbs)
    (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hupd : Ω.update h v = some Ω') :
    ∀ ℓ', Ω.containsLoanMut ℓ' → Ω'.containsLoanMut ℓ' := by
  intro ℓ' hcm
  have hval_upd : ∀ {z z' : Val} {vh : ValHole},
      z.lookup vh = some (.loanShr ℓ v) → z.update vh v = some z' →
      z.containsLoanMut ℓ' = Bool.true → z'.containsLoanMut ℓ' = Bool.true := by
    intro z z' vh hvl hvu hc
    induction z generalizing vh z' with
    | pair a b iha ihb =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · cases hvl
      · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
        cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
          Option.map_eq_some_iff] at hvl hvu <;> try contradiction
        · obtain ⟨a', ha', rfl⟩ := hvu
          simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => .inl (iha hvl ha' h)) (fun h => .inr h)
        · obtain ⟨b', hb', rfl⟩ := hvu
          simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => .inl h) (fun h => .inr (ihb hvl hb' h))
    | left a _ ih | right a _ ih | borrowMut _ a ih =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · cases hvl
      · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
        cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
          Option.map_eq_some_iff] at hvl hvu <;> try contradiction
        obtain ⟨a', ha', rfl⟩ := hvu
        simpa [Val.containsLoanMut] using ih hvl ha' (by simpa [Val.containsLoanMut] using hc)
    | loanShr _ a ih =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp only [Val.lookup, Option.some.injEq] at hvl; cases hvl
        simp only [Val.update, Option.some.injEq] at hvu; subst hvu
        simpa [Val.containsLoanMut] using hc
      · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
        cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
          Option.map_eq_some_iff] at hvl hvu <;> try contradiction
        obtain ⟨a', ha', rfl⟩ := hvu
        simpa [Val.containsLoanMut] using ih hvl ha' (by simpa [Val.containsLoanMut] using hc)
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
    | sym _ _ | symB _ _ | ignored _ =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
      · cases hvl
      · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    rcases hcm with ⟨id', z, hg, hcz⟩ | ⟨B, hB, hcz⟩
    · by_cases hid' : id' = id₀
      · subst hid'; rw [hget] at hg; cases hg
        exact .inl ⟨id', v_r', State.set_self .., hval_upd hvl hvu hcz⟩
      · exact .inl ⟨id', z, by rwa [State.set_ne _ _ hid'], hcz⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hcz⟩
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hA := List.mem_of_find?_eq_some hfind
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    rcases hcm with ⟨id', z, hg, hcz⟩ | ⟨B, hB, hcz⟩
    · exact .inl ⟨id', z, hg, hcz⟩
    · refine .inr ⟨if B.absId == absId then { B with vals := A.vals.set idx v_r' } else B,
        List.mem_map_of_mem hB, ?_⟩
      by_cases hBid : B.absId = absId
      · have hBA : B = A := abs_eq_of_nodup_absId hall hB hA (hBid.trans hAid.symm)
        subst B; simp only [hAid, beq_self_eq_true, ↓reduceIte]
        simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcz ⊢
        obtain ⟨z, hz, hcz'⟩ := hcz; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
        by_cases hj : j = idx
        · subst hj
          have hzr : z = v_r := by
            have h1 : A.vals[j]? = some z := by rw [getElem?_pos A.vals j hj_lt, hj_eq]
            rw [hidx] at h1; exact (Option.some.inj h1).symm
          subst hzr
          exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp⟩,
            hval_upd hvl hvu hcz'⟩
        · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt,
            by simp [List.getElem_set_ne (Ne.symm hj), hj_eq]⟩, hcz'⟩
      · simp [beq_false_of_ne hBid, hcz]

private theorem PendingProjWF.of_update_loanShr {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : Ω.PendingProjWF) (hall : Ω.AllUniqueAbs)
    (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hupd : Ω.update h v = some Ω') :
    Ω'.PendingProjWF := by
  have hfwd : ∀ C' ∈ Ω'.abs, ∃ C ∈ Ω.abs, C.waitsOn = C'.waitsOn ∧ C.projs = C'.projs := by
    intro C' hC'
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      exact ⟨C', by simpa [State.set] using hC', rfl, rfl⟩
    | true =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
      dsimp only [State.updateAbsVals] at hC'
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      exact ⟨C, hC, by split <;> rfl, by split <;> rfl⟩
  have hlm := State.update_preserves_containsLoanMut_of_loanShr hall hlook hupd
  exact {
    loan_ty := fun C' hC' ℓ' τ R hp => by
      obtain ⟨C, hC, _, hpr⟩ := hfwd C' hC'; exact hwf.loan_ty C hC ℓ' τ R (hpr ▸ hp)
    loan_borrow := fun C' hC' ℓ' τ R hp => by
      obtain ⟨C, hC, hw, hpr⟩ := hfwd C' hC'
      obtain ⟨B, hB, hbm, hBwaits⟩ := hwf.loan_borrow C hC ℓ' τ R (hpr ▸ hp)
      obtain ⟨B', hB', hid, _, _, hbm'⟩ :=
        State.update_preserves_borrowMut_ignored_of_loanShr hall hlook hupd B hB ℓ' τ hbm
      exact ⟨B', hB', hbm', hw ▸ hid ▸ hBwaits⟩
    borrow_ty := fun C' hC' ℓ' τ R hp => by
      obtain ⟨C, hC, _, hpr⟩ := hfwd C' hC'; exact hwf.borrow_ty C hC ℓ' τ R (hpr ▸ hp)
    borrow_loan := fun C' hC' ℓ' τ R hp => by
      obtain ⟨C, hC, _, hpr⟩ := hfwd C' hC'; exact hlm ℓ' (hwf.borrow_loan C hC ℓ' τ R (hpr ▸ hp))
  }

theorem NestedReorgBaseWF.preserves_endSharedLoan {Eff : LeanDev.ITree.Effect}
    {Ω Ω' : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (hfresh : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω)
    (hnoTopBsr : h.insideAbs = Bool.true → v.hasTopBorrowShrRes = Bool.false)
    (hnotTopStatic : h.insideStaticAbs Ω = Bool.true → h.insideSharedValue = Bool.true) :
    NestedReorgBaseWF Ω' ρ := by
  let k : ContITree Eff Unit := fun _ => LeanDev.ITree.ITree.ret ()
  have hreorg : ReorgITreeM (E := Eff) .llbcSharp Ω Ω' k (applyReorgEndShrLoanITree Ω h k) :=
    .endSharedLoan hlook hnoBor hupd hfresh huniq hnoTopBsr hnotTopStatic
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.to_step_loanShr (hreorg := hreorg)
    (.endSharedLoan hlook hnoBor hupd hfresh huniq hnoTopBsr hnotTopStatic)
  refine ⟨h1, h2, h3, h4, h5, fun σ τ hc => ?_,
    hwf.projWF.preserves_endSharedLoan hwf.wf.allUniqueAbs hlook hupd,
    hreorg.preserves_waitsOnWF hwf.waitsOnWF,
    PendingProjWF.of_update_loanShr hwf.pendingProjWF hwf.wf.allUniqueAbs hlook hupd,
    hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF, ?_,
    hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with h₀ | hv
    · exact hwf.symWT σ τ h₀
    · exact hwf.symWT σ τ (stateContainsSymWithTy_of_lookup hlook (by simpa [valContainsSymWithTy] using hv))
  · refine absNoNestedRef_of_update hwf.wf.allUniqueAbs hupd hwf.absNoNestedRef (fun hia => ⟨?_, ?_⟩)
    · obtain ⟨_, idx, A, v_r, _, _, hfind, hidx, _, hvl, _, _⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      have hnr := absValNoNestedRef_of_lookup
        (hwf.absNoNestedRef A (List.mem_of_find?_eq_some hfind) v_r (List.mem_of_getElem? hidx)) hvl
      simpa [absValNoNestedRef] using hnr
    · intro u hu hok; rw [hlook] at hu; cases hu; simpa [absBorrowMutPayloadOK] using hok

private theorem valContainsLoan_iff_four (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.true ↔
      v.containsLoanShr ℓ = Bool.true ∨ v.containsBorrowShrRes ℓ = Bool.true ∨
      v.containsLoanMut ℓ = Bool.true ∨ v.containsBorrowMut ℓ = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsBorrowMut]
  | left _ _ ih | right _ _ ih =>
    simpa [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes, Val.containsLoanMut, Val.containsBorrowMut] using ih
  | borrowMut _ _ ih =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes, Val.containsLoanMut,
      Val.containsBorrowMut, Bool.or_eq_true] at ih ⊢; rw [ih]; grind
  | loanShr _ _ ih =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes, Val.containsLoanMut,
      Val.containsBorrowMut, Bool.or_eq_true] at ih ⊢; rw [ih]; grind
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes, Val.containsLoanMut,
      Val.containsBorrowMut, Bool.or_eq_true] at ih₀ ih₁ ⊢; rw [ih₀, ih₁]; grind

private theorem endShrLoan_pure_facts {Eff : LeanDev.ITree.Effect} {Ω Ω' : State} {ρ : SemEnv Eff}
    {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : NestedReorgBaseWF Ω ρ) (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hupd : Ω.update h v = some Ω') (huniq : h.UniqueAbsIn Ω) :
    v.containsLoanShr ℓ = Bool.false ∧ ¬ Ω'.containsLoanShr ℓ ∧ Ω'.findSharedLoanVal? ℓ = none ∧
      (∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ')) ∧
      (∀ ℓ', Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ') ∧
      (¬ (∃ id w, Ω' id = some w ∧ w.containsLoan ℓ = Bool.true) ∧
        ¬ (∃ B ∈ Ω'.abs, B.containsValsLoan ℓ = Bool.true)) := by
  have hle := lookup_countLoanShr_le_one (hwf.uniqueLoanShr ℓ) hlook huniq
  have hv_cnt : v.countLoanShr ℓ = 0 := by simp only [Val.countLoanShr, beq_self_eq_true, ↓reduceIte] at hle; omega
  have hv_no : v.containsLoanShr ℓ = Bool.false :=
    Bool.eq_false_iff.mpr fun hc => by have := Val.containsLoanShr_iff_countLoanShr_pos.mp hc; omega
  have hz' := (AtMostOneOf.zero_of_hole_update_pos (valHoleAdditive_countLoanShr ℓ)
    (hwf.uniqueLoanShr ℓ) hlook hupd huniq (by simp [Val.countLoanShr]) hv_cnt).2
  have hno_shr' : ¬ Ω'.containsLoanShr ℓ := isZeroOf_countLoanShr_iff.mp hz'
  have hfind' : Ω'.findSharedLoanVal? ℓ = none := by
    cases hf : Ω'.findSharedLoanVal? ℓ with
    | none => rfl
    | some w =>
      exfalso; apply hno_shr'
      rcases (State.findSharedLoanVal?_eq_some_iff (AtMostOneOf.of_zero hz')).mp hf with
        ⟨id', z', hg', hz''⟩ | ⟨B, hB, z', hz_m, hz''⟩
      · exact .inl ⟨id', z', hg', Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hz'')⟩
      · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z', hz_m,
          Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hz'')⟩⟩
  have hnot_iff : ∀ {P Q : Prop}, (¬ P ↔ ¬ Q) → (P ↔ Q) := fun h =>
    ⟨fun hp => Classical.byContradiction fun hnq => h.mpr hnq hp,
     fun hq => Classical.byContradiction fun hnp => h.mp hnp hq⟩
  have hc_ne : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ') := fun ℓ' hne => hnot_iff <| by
    rw [← isZeroOf_countLoanShr_iff, ← isZeroOf_countLoanShr_iff]
    exact IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq (by simp [Val.countLoanShr, hne])
  have hc_br : ∀ ℓ', Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ' := fun ℓ' => hnot_iff <| by
    rw [← isZeroOf_countBorrowShrRes_iff, ← isZeroOf_countBorrowShrRes_iff]
    exact IsZeroOf.iff_of_update_eq (valHoleAdditive_countBorrowShrRes ℓ') hlook hupd huniq rfl
  have hc_shr₀ : Ω.containsLoanShr ℓ :=
    (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
  have ⟨hno_lm, hno_bm⟩ := hwf.wf.noMixedLoans ℓ hc_shr₀
  have hno_lm' : ¬ Ω'.containsLoanMut ℓ := by
    have hiff := isZeroOf_iff_not_exists (cnt := Val.countLoanMut ℓ) (pred := Val.containsLoanMut ℓ) (Ω := Ω') (fun _ => Val.containsLoanMut_iff_countLoanMut_pos)
    have hiff₀ := isZeroOf_iff_not_exists (cnt := Val.countLoanMut ℓ) (pred := Val.containsLoanMut ℓ) (Ω := Ω) (fun _ => Val.containsLoanMut_iff_countLoanMut_pos)
    exact hiff.mp ((IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ).toHoleAdditive hlook hupd huniq rfl).mpr (hiff₀.mpr hno_lm))
  have hno_bm' : ¬ Ω'.containsBorrowMut ℓ :=
    isZeroOf_countBorrowMut_iff.mp ((IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ).toHoleAdditive hlook hupd huniq rfl).mpr
      (isZeroOf_countBorrowMut_iff.mpr hno_bm))
  have hno_vals' : ¬ (∃ id w, Ω' id = some w ∧ w.containsLoan ℓ = Bool.true) ∧
      ¬ (∃ B ∈ Ω'.abs, B.containsValsLoan ℓ = Bool.true) := by
    constructor
    · rintro ⟨id, w, hg, hc⟩
      rcases (valContainsLoan_iff_four w ℓ).mp hc with h1 | h2 | h3 | h4
      · exact hno_shr' (.inl ⟨id, w, hg, h1⟩)
      · exact hnoBor ((hc_br ℓ).mp (.inl ⟨id, w, hg, h2⟩))
      · exact hno_lm' (.inl ⟨id, w, hg, h3⟩)
      · exact hno_bm' (.inl ⟨id, w, hg, h4⟩)
    · rintro ⟨B, hB, hc⟩
      simp only [RegionAbs.containsValsLoan, List.any_eq_true] at hc
      obtain ⟨w, hw, hcw⟩ := hc
      rcases (valContainsLoan_iff_four w ℓ).mp hcw with h1 | h2 | h3 | h4
      · exact hno_shr' (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, h1⟩⟩)
      · exact hnoBor ((hc_br ℓ).mp (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, h2⟩⟩))
      · exact hno_lm' (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, h3⟩⟩)
      · exact hno_bm' (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, h4⟩⟩)
  exact ⟨hv_no, hno_shr', hfind', hc_ne, hc_br, hno_vals'⟩

private theorem val_containsLoanShr_of_lookup_sub {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : u.containsLoanShr ℓ = Bool.true) :
    v.containsLoanShr ℓ = Bool.true := by
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hc
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_› (by simp [Val.containsLoanShr, hc])

private theorem Val.endShrLoan_abs_props {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hty : w.ty = u.ty) (hlm : activeLoanMutTys w = activeLoanMutTys u) (hbm : activeBorrowMutTys w = activeBorrowMutTys u)
    (hbr : ∀ ℓ', w.containsTopBorrowShrRes ℓ' = u.containsTopBorrowShrRes ℓ')
    (hls : ∀ ℓ', ℓ' ≠ ℓ → w.containsLoanShr ℓ' = u.containsLoanShr ℓ') :
    v_r'.ty = v_r.ty ∧ activeLoanMutTys v_r' = activeLoanMutTys v_r ∧
      activeBorrowMutTys v_r' = activeBorrowMutTys v_r ∧
      (∀ ℓ', v_r'.containsTopBorrowShrRes ℓ' = v_r.containsTopBorrowShrRes ℓ') ∧
      (∀ ℓ', ℓ' ≠ ℓ → v_r'.containsLoanShr ℓ' = v_r.containsLoanShr ℓ') := by
  induction vh generalizing u w v_r' with
  | here => simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact ⟨hty, hlm, hbm, hbr, hls⟩
  | step vh δ ih =>
    rcases hlk : v_r.lookup vh with _ | p
    · cases δ <;> simp [Val.lookup, hlk] at hvl
    · cases δ <;> simp only [Val.lookup, Val.update, hlk] at hvl hvu <;>
        cases p <;> simp only [Option.some.injEq] at hvl hvu <;> try contradiction
      all_goals
        subst hvl
        exact ih hlk hvu (by simp [Val.ty, hty]) (by simp [activeLoanMutTys, hlm])
          (by simp [activeBorrowMutTys, hty, hbm]) (fun ℓ' => by simp [Val.containsTopBorrowShrRes, hbr ℓ'])
          (fun ℓ' hne => by simp [Val.containsLoanShr, hls ℓ' hne])

private theorem Val.lookup_step_eq' {v : Val} {vh : ValHole} {p : Val} (δ : ValStep)
    (hlk : v.lookup vh = some p) : v.lookup (.step vh δ) = p.lookup (.step .here δ) := by
  cases δ <;> simp only [Val.lookup, hlk]

private theorem Val.update_step_eq' {v : Val} {vh : ValHole} {p : Val} (δ : ValStep) (w : Val)
    (hlk : v.lookup vh = some p) : v.update (.step vh δ) w = (p.update (.step .here δ) w).bind (v.update vh) := by
  cases δ <;> cases p <;> simp only [Val.update, Val.lookup, hlk, Option.bind_some, Option.bind_none]

private def valInlineShr (ℓ : Loan) : Val → Val
  | .loanShr ℓ' x => if ℓ' == ℓ then valInlineShr ℓ x else .loanShr ℓ' (valInlineShr ℓ x)
  | .pair a b => .pair (valInlineShr ℓ a) (valInlineShr ℓ b)
  | .left a τ => .left (valInlineShr ℓ a) τ
  | .right a τ => .right (valInlineShr ℓ a) τ
  | .borrowMut ℓ' a => .borrowMut ℓ' (valInlineShr ℓ a)
  | .lit l => .lit l | .rawPtr bi off τ => .rawPtr bi off τ | .bot τ => .bot τ
  | .loanMut ℓ' τ => .loanMut ℓ' τ | .borrowShr ℓ' τ => .borrowShr ℓ' τ
  | .borrowRes ℓ' τ => .borrowRes ℓ' τ | .sym σ τ => .sym σ τ
  | .symB σ τ => .symB σ τ | .ignored τ => .ignored τ

private theorem valInlineShr_of_not_contains {ℓ : Loan} :
    ∀ {v : Val}, v.containsLoanShr ℓ = Bool.false → valInlineShr ℓ v = v
  | .loanShr ℓ' _, h => by
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h
    have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne fun he => by subst he; simp at h
    simp [valInlineShr, hne, valInlineShr_of_not_contains h.2]
  | .pair _ _, h => by
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h
    simp [valInlineShr, valInlineShr_of_not_contains h.1, valInlineShr_of_not_contains h.2]
  | .left _ _, h | .right _ _, h | .borrowMut _ _, h => by
    simp only [Val.containsLoanShr] at h; simp [valInlineShr, valInlineShr_of_not_contains h]
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
  | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => rfl

private theorem valInlineShr_findSharedLoan {ℓ ℓ' : Loan} (hne : ℓ' ≠ ℓ) :
    ∀ v : Val, (valInlineShr ℓ v).findSharedLoan? ℓ' = (v.findSharedLoan? ℓ').map (valInlineShr ℓ)
  | .loanShr ℓ'' x => by
    have ih := valInlineShr_findSharedLoan hne x
    by_cases h₁ : ℓ'' = ℓ
    · subst h₁; simp [valInlineShr, Val.findSharedLoan?, beq_false_of_ne hne.symm, ih]
    · by_cases h₂ : ℓ'' = ℓ'
      · subst h₂; simp [valInlineShr, Val.findSharedLoan?, h₁]
      · simp [valInlineShr, Val.findSharedLoan?, h₁, h₂, ih]
  | .pair a b => by
    have iha := valInlineShr_findSharedLoan hne a; have ihb := valInlineShr_findSharedLoan hne b
    simp only [valInlineShr, Val.findSharedLoan?, iha, ihb]; cases a.findSharedLoan? ℓ' <;> rfl
  | .left a _ | .right a _ | .borrowMut _ a => by
    simpa [valInlineShr, Val.findSharedLoan?] using valInlineShr_findSharedLoan hne a
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => rfl

private theorem valAllSymBs_valInlineShr (ℓ : Loan) (v : Val) :
    valAllSymBs (valInlineShr ℓ v) = valAllSymBs v := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih
  | pair _ _ iha ihb => simp [valInlineShr, valAllSymBs, iha, ihb]
  | loanShr ℓ' _ ih => by_cases h : ℓ' = ℓ <;> simp [valInlineShr, h, valAllSymBs, ih]

private theorem val_countLoanShr_zero_inline {ℓ : Loan} {w : Val} (hw : w.countLoanShr ℓ = 0) :
    valInlineShr ℓ w = w :=
  valInlineShr_of_not_contains (Bool.eq_false_iff.mpr fun hc => by have := Val.containsLoanShr_iff_countLoanShr_pos.mp hc; omega)

private theorem val_countLoanShr_le_head {ℓ : Loan} {q p : Val} (δ : ValStep)
    (hl : q.lookup (.step .here δ) = some p) : p.countLoanShr ℓ ≤ q.countLoanShr ℓ := by
  cases δ <;> cases q <;> simp only [Val.lookup, Option.some.injEq, reduceCtorEq] at hl <;>
    subst hl <;> simp only [Val.countLoanShr] <;> omega

private theorem val_countLoanShr_le_of_lookup {ℓ : Loan} :
    ∀ {vh : ValHole} {v u : Val}, v.lookup vh = some u → u.countLoanShr ℓ ≤ v.countLoanShr ℓ
  | .here, _, _, hl => by simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
  | .step vh δ, v, _, hl => by
    rcases hq : v.lookup vh with _ | q
    · cases δ <;> simp [Val.lookup, hq] at hl
    · rw [Val.lookup_step_eq' δ hq] at hl; exact Nat.le_trans (val_countLoanShr_le_head δ hl) (val_countLoanShr_le_of_lookup hq)

private theorem valInline_step_head {ℓ : Loan} {q p : Val} (δ : ValStep)
    (hl : q.lookup (.step .here δ) = some p) (hcnt : q.countLoanShr ℓ ≤ p.countLoanShr ℓ) :
    q.update (.step .here δ) (valInlineShr ℓ p) = some (valInlineShr ℓ q) := by
  cases δ <;> cases q <;> simp only [Val.lookup, Option.some.injEq, reduceCtorEq] at hl <;> subst hl <;>
    simp only [Val.countLoanShr] at hcnt <;> simp only [Val.update, Val.lookup, valInlineShr, Option.some.injEq]
  · rename_i a b; rw [val_countLoanShr_zero_inline (w := b) (by omega)]
  · rename_i a b; rw [val_countLoanShr_zero_inline (w := a) (by omega)]
  · split at hcnt
    · omega
    · rename_i hne; have : ¬ (_ == ℓ) = Bool.true := fun h => hne (by rw [beq_iff_eq] at h ⊢; exact h.symm); simp [this]

private theorem valInlineShr_eq_of_update_gen {ℓ : Loan} :
    ∀ {vh : ValHole} {v p v' : Val}, v.lookup vh = some p →
      v.update vh (valInlineShr ℓ p) = some v' → v.countLoanShr ℓ ≤ p.countLoanShr ℓ → v' = valInlineShr ℓ v
  | .here, _, _, _, hl, hu, _ => by simp only [Val.lookup, Option.some.injEq] at hl; subst hl; simpa [Val.update] using hu.symm
  | .step vh δ, v, p, v', hl, hu, hcnt => by
    rcases hq : v.lookup vh with _ | q
    · cases δ <;> simp [Val.lookup, hq] at hl
    · rw [Val.lookup_step_eq' δ hq] at hl; rw [Val.update_step_eq' δ _ hq] at hu
      have hpq := val_countLoanShr_le_head (ℓ := ℓ) δ hl; have hqv := val_countLoanShr_le_of_lookup (ℓ := ℓ) hq
      rw [valInline_step_head δ hl (by omega), Option.bind_some] at hu
      exact valInlineShr_eq_of_update_gen hq hu (by omega)

private theorem valMatches_inline {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {ℓ : Loan} :
    ∀ {v : Val} {u : LLBC.Val} {hv : DataVal},
      ValMatchesLLBCShr L S ρ v u hv S_sym → v.containsBorrowShrRes ℓ = Bool.false →
      ValMatchesLLBCShr L (S.put ℓ none) ρ (valInlineShr ℓ v) u hv S_sym
  | .loanShr ℓ' _, _, _, ⟨hS, hm⟩, hb => by
    have ih := valMatches_inline hm (by simpa [Val.containsBorrowShrRes] using hb)
    by_cases he : ℓ' = ℓ
    · subst he; simpa [valInlineShr] using ih
    · simp only [valInlineShr, beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by rw [ShrCtx.put_ne _ _ he]; exact hS, ih⟩
  | .pair _ _, _, _, ⟨u₀, u₁, h₀, h₁, hu, hhv, hm₀, hm₁⟩, hb => by
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hb
    exact ⟨u₀, u₁, h₀, h₁, hu, hhv, valMatches_inline hm₀ hb.1, valMatches_inline hm₁ hb.2⟩
  | .left _ _, _, _, ⟨u₀, τ', h₀, hu, hsz, hhv, hm⟩, hb | .right _ _, _, _, ⟨u₀, τ', h₀, hu, hsz, hhv, hm⟩, hb =>
    ⟨u₀, τ', h₀, hu, hsz, hhv, valMatches_inline hm (by simpa [Val.containsBorrowShrRes] using hb)⟩
  | .borrowMut _ _, _, _, ⟨u₀, hu, hm⟩, hb =>
    ⟨u₀, hu, valMatches_inline hm (by simpa [Val.containsBorrowShrRes] using hb)⟩
  | .borrowShr ℓ' _, _, _, ⟨u_pl, hu, hS⟩, hb | .borrowRes ℓ' _, _, _, ⟨u_pl, hu, hS⟩, hb => by
    have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [Val.containsBorrowShrRes] at hb
    exact ⟨u_pl, hu, by rw [ShrCtx.put_ne _ _ hne]; exact hS⟩
  | .lit _, _, _, h, _ | .rawPtr _ _ _, _, _, h, _ | .bot _, _, _, h, _ | .loanMut _ _, _, _, h, _
  | .sym _ _, _, _, h, _ | .symB _ _, _, _, h, _ | .ignored _, _, _, h, _ => h

private theorem evalVal_inline {Ω Ω' : State} {ρ : DataEnv} {ℓ : Loan}
    (hfind : ∀ ℓ' w, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w → Ω'.findSharedLoanVal? ℓ' = some (valInlineShr ℓ w))
    (hglob : ∀ ℓ' w, Ω.findSharedLoanVal? ℓ' = some w → w.containsBorrowShrRes ℓ = Bool.false) :
    ∀ {v : Val} {hv? : Option DataVal}, EvalValData Ω ρ v hv? → v.containsBorrowShrRes ℓ = Bool.false →
      EvalValData Ω' ρ (valInlineShr ℓ v) hv? := by
  intro v hv? hev; induction hev with
  | lit l => intro _; exact .lit l
  | rawPtr bi off τ => intro _; exact .rawPtr bi off τ
  | sym σ τ => intro _; exact .sym σ τ
  | symB σ τ => intro _; exact .symB σ τ
  | pair _ _ ih₀ ih₁ => intro hb; simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hb; exact .pair (ih₀ hb.1) (ih₁ hb.2)
  | left τ _ ih => intro hb; exact .left τ (ih (by simpa [Val.containsBorrowShrRes] using hb))
  | right τ _ ih => intro hb; exact .right τ (ih (by simpa [Val.containsBorrowShrRes] using hb))
  | borrowMut ℓ' _ ih => intro hb; exact .borrowMut ℓ' (ih (by simpa [Val.containsBorrowShrRes] using hb))
  | loanShr ℓ' _ ih =>
    intro hb; have ih' := ih (by simpa [Val.containsBorrowShrRes] using hb)
    by_cases he : ℓ' = ℓ
    · subst he; simpa [valInlineShr] using ih'
    · simp only [valInlineShr, beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; exact .loanShr ℓ' ih'
  | @borrowShr ℓ' τ w _ hf _ ih =>
    intro hb; have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [Val.containsBorrowShrRes] at hb
    exact .borrowShr τ (hfind ℓ' w hne hf) (ih (hglob ℓ' w hf))
  | @borrowRes ℓ' τ w _ hf _ ih =>
    intro hb; have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [Val.containsBorrowShrRes] at hb
    exact .borrowRes τ (hfind ℓ' w hne hf) (ih (hglob ℓ' w hf))
  | bot τ => intro _; exact .bot τ
  | loanMut ℓ' τ => intro _; exact .loanMut ℓ' τ
  | ignored τ => intro _; exact .ignored τ

private theorem countLoanShr_pos_of_contains {ℓ : Loan} {v : Val} (h : v.containsLoanShr ℓ = Bool.true) :
    1 ≤ v.countLoanShr ℓ := Val.containsLoanShr_iff_countLoanShr_pos.mp h

private theorem le_listSumCnt_of_mem {cnt : Val → Nat} :
    ∀ {vs : List Val} {z : Val}, z ∈ vs → cnt z ≤ listSumCnt cnt vs
  | [], _, h => nomatch h
  | _ :: xs, z, h => by
    have ih : z ∈ xs → cnt z ≤ listSumCnt cnt xs := fun h' => le_listSumCnt_of_mem h'
    simp only [listSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := ih h'; omega

private theorem le_absSumCnt_of_mem {cnt : Val → Nat} :
    ∀ {As : List RegionAbs} {B : RegionAbs} {z : Val}, B ∈ As → z ∈ B.vals → cnt z ≤ absSumCnt cnt As
  | [], _, _, h, _ => nomatch h
  | _ :: As, B, z, hB, hz => by
    have ih : B ∈ As → cnt z ≤ absSumCnt cnt As := fun h' => le_absSumCnt_of_mem h' hz
    simp only [absSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp hB with rfl | h'
    · have := le_listSumCnt_of_mem (cnt := cnt) hz; omega
    · have := ih h'; omega

private theorem env_other_count_zero {Ω : State} {ℓ : Loan} {id₀ id : Ident} {v_r w : Val}
    (hu : Ω.UniqueLoanShr) (hid₀ : Ω id₀ = some v_r) (hpos : 1 ≤ v_r.countLoanShr ℓ)
    (hne : id ≠ id₀) (hw : Ω id = some w) : w.countLoanShr ℓ = 0 :=
  (hu ℓ).2.1 id₀ id v_r w (Ne.symm hne) hid₀ hw hpos

private theorem abs_count_zero {Ω : State} {ℓ : Loan} {id₀ : Ident} {v_r : Val}
    (hu : Ω.UniqueLoanShr) (hid₀ : Ω id₀ = some v_r) (hpos : 1 ≤ v_r.countLoanShr ℓ)
    {B : RegionAbs} (hB : B ∈ Ω.abs) {z : Val} (hz : z ∈ B.vals) : z.countLoanShr ℓ = 0 := by
  have hcross := (hu ℓ).2.2.2
  cases hc : z.countLoanShr ℓ with
  | zero => rfl
  | succ _ => exact absurd ⟨⟨id₀, v_r, hid₀, hpos⟩, Nat.le_trans (by omega) (le_absSumCnt_of_mem (cnt := Val.countLoanShr ℓ) hB hz)⟩ hcross

private theorem findSharedLoanVal_inline_env {Ω : State} {ℓ ℓ' : Loan} {id₀ : Ident} {v_r : Val}
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.set id₀ (valInlineShr ℓ v_r)).UniqueLoanShr)
    (hid₀ : Ω id₀ = some v_r) (hpos : 1 ≤ v_r.countLoanShr ℓ) (hne : ℓ' ≠ ℓ) :
    (Ω.set id₀ (valInlineShr ℓ v_r)).findSharedLoanVal? ℓ' = (Ω.findSharedLoanVal? ℓ').map (valInlineShr ℓ) := by
  have hz_other : ∀ id w x, id ≠ id₀ → Ω id = some w → w.findSharedLoan? ℓ' = some x → valInlineShr ℓ x = x :=
    fun id w x hne' hw hx => valInlineShr_of_not_contains (Bool.eq_false_iff.mpr fun hc => by
      have := countLoanShr_pos_of_contains (containsLoanShr_of_val_findSharedLoan? hx hc)
      have := env_other_count_zero hu hid₀ hpos hne' hw; omega)
  have hz_abs : ∀ B z x, B ∈ Ω.abs → z ∈ B.vals → z.findSharedLoan? ℓ' = some x → valInlineShr ℓ x = x :=
    fun B z x hB hz hx => valInlineShr_of_not_contains (Bool.eq_false_iff.mpr fun hc => by
      have := countLoanShr_pos_of_contains (containsLoanShr_of_val_findSharedLoan? hx hc)
      have := abs_count_zero hu hid₀ hpos hB hz; omega)
  cases hfo : Ω.findSharedLoanVal? ℓ' with
  | some x =>
    rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mp hfo with ⟨id, z, hz, hzf⟩ | ⟨B, hB, z, hzm, hzf⟩
    · by_cases hid : id = id₀
      · subst hid; rw [hid₀] at hz; cases hz
        refine (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inl ⟨id, valInlineShr ℓ v_r, State.set_self .., ?_⟩)
        simp [valInlineShr_findSharedLoan hne, hzf]
      · refine (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inl ⟨id, z, by rwa [State.set_ne _ _ hid], ?_⟩)
        rw [hzf, hz_other id z x hid hz hzf]
    · exact (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨B, hB, z, hzm, by rw [hzf, hz_abs B z x hB hzm hzf]⟩)
  | none =>
    cases hfn : (Ω.set id₀ (valInlineShr ℓ v_r)).findSharedLoanVal? ℓ' with
    | none => rfl
    | some w =>
      exfalso
      rcases (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hfn with ⟨id, z, hz, hzf⟩ | ⟨B, hB, z, hzm, hzf⟩
      · by_cases hid : id = id₀
        · subst hid; rw [State.set_self] at hz; cases hz; rw [valInlineShr_findSharedLoan hne] at hzf
          cases hx : v_r.findSharedLoan? ℓ' with
          | none => rw [hx] at hzf; cases hzf
          | some x => have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id, v_r, hid₀, hx⟩); rw [hfo] at this; cases this
        · rw [State.set_ne _ _ hid] at hz; have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id, z, hz, hzf⟩); rw [hfo] at this; cases this
      · have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨B, hB, z, hzm, hzf⟩); rw [hfo] at this; cases this

private theorem listSumCnt_split_idx (cnt : Val → Nat) :
    ∀ (vs : List Val) (idx : Nat) (hlt : idx < vs.length),
      cnt vs[idx] + listSumCnt cnt (vs.set idx (.lit .unit)) = cnt (.lit .unit) + listSumCnt cnt vs
  | [], _, hlt => nomatch hlt
  | _ :: _, 0, _ => by simp [listSumCnt]; omega
  | _ :: xs, idx + 1, hlt => by
    have ih := listSumCnt_split_idx cnt xs idx (Nat.lt_of_succ_lt_succ hlt)
    simp only [List.getElem_cons_succ, List.set_cons_succ, listSumCnt, List.map_cons, List.sum_cons] at ih ⊢; omega

private theorem le_absSumCnt_of_mem_list (cnt : Val → Nat) :
    ∀ {As : List RegionAbs} {D : RegionAbs}, D ∈ As → listSumCnt cnt D.vals ≤ absSumCnt cnt As
  | [], _, h => nomatch h
  | _ :: Xs, D, h => by
    have ih : D ∈ Xs → listSumCnt cnt D.vals ≤ absSumCnt cnt Xs := fun h' => le_absSumCnt_of_mem_list cnt h'
    simp only [absSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := ih h'; omega

private theorem absSumCnt_split_mem (cnt : Val → Nat) :
    ∀ {As : List RegionAbs} {A B : RegionAbs}, (As.map RegionAbs.absId).Nodup → A ∈ As → B ∈ As → A.absId ≠ B.absId →
      listSumCnt cnt A.vals + listSumCnt cnt B.vals ≤ absSumCnt cnt As
  | [], _, _, _, hA, _, _ => nomatch hA
  | _ :: Cs, A, B, hnd, hA, hB, hne => by
    have ih : A ∈ Cs → B ∈ Cs → listSumCnt cnt A.vals + listSumCnt cnt B.vals ≤ absSumCnt cnt Cs :=
      fun hA' hB' => absSumCnt_split_mem cnt (List.nodup_cons.mp hnd).2 hA' hB' hne
    simp only [absSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp hA with rfl | hA'
    · rcases List.mem_cons.mp hB with rfl | hB'
      · exact absurd rfl hne
      · have h0 := le_absSumCnt_of_mem_list cnt hB'; simp only [absSumCnt] at h0; omega
    · rcases List.mem_cons.mp hB with rfl | hB'
      · have h0 := le_absSumCnt_of_mem_list cnt hA'; simp only [absSumCnt] at h0; omega
      · have := ih hA' hB'; omega

private theorem findSharedLoanVal_inline_abs {Ω : State} {ℓ ℓ' : Loan} {A : RegionAbs} {idx : Nat} {v_r : Val}
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hu : Ω.UniqueLoanShr)
    (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx (valInlineShr ℓ v_r))).UniqueLoanShr)
    (hA : A ∈ Ω.abs) (hlt : idx < A.vals.length) (hidx : A.vals[idx] = v_r)
    (hpos : 1 ≤ v_r.countLoanShr ℓ) (hne : ℓ' ≠ ℓ) :
    (Ω.updateAbsVals A.absId (A.vals.set idx (valInlineShr ℓ v_r))).findSharedLoanVal? ℓ' =
      (Ω.findSharedLoanVal? ℓ').map (valInlineShr ℓ) := by
  let Ω' := Ω.updateAbsVals A.absId (A.vals.set idx (valInlineShr ℓ v_r))
  have habs_pos : 1 ≤ absSumCnt (Val.countLoanShr ℓ) Ω.abs :=
    Nat.le_trans hpos (hidx ▸ le_absSumCnt_of_mem (cnt := Val.countLoanShr ℓ) hA (List.getElem_mem hlt))
  have hz_env : ∀ id w x, Ω id = some w → w.findSharedLoan? ℓ' = some x → valInlineShr ℓ x = x :=
    fun id w x hw hx => valInlineShr_of_not_contains (Bool.eq_false_iff.mpr fun hc =>
      (hu ℓ).2.2.2 ⟨⟨id, w, hw, countLoanShr_pos_of_contains (containsLoanShr_of_val_findSharedLoan? hx hc)⟩, habs_pos⟩)
  have hz_other_abs : ∀ B z x, B ∈ Ω.abs → B.absId ≠ A.absId → z ∈ B.vals → z.findSharedLoan? ℓ' = some x → valInlineShr ℓ x = x :=
    fun B z x hB hne_id hz hx => valInlineShr_of_not_contains (Bool.eq_false_iff.mpr fun hc => by
      have hpz := countLoanShr_pos_of_contains (containsLoanShr_of_val_findSharedLoan? hx hc)
      have h1 := le_listSumCnt_of_mem (cnt := Val.countLoanShr ℓ) (hidx ▸ List.getElem_mem hlt)
      have h2 := le_listSumCnt_of_mem (cnt := Val.countLoanShr ℓ) hz
      have h3 := absSumCnt_split_mem (Val.countLoanShr ℓ) hnd hA hB hne_id.symm
      have h4 := (hu ℓ).2.2.1; omega)
  have hz_other_idx : ∀ j (hj : j < A.vals.length) x, j ≠ idx → A.vals[j].findSharedLoan? ℓ' = some x → valInlineShr ℓ x = x :=
    fun j hj x hne_j hx => valInlineShr_of_not_contains (Bool.eq_false_iff.mpr fun hc => by
      have hpz := countLoanShr_pos_of_contains (containsLoanShr_of_val_findSharedLoan? hx hc)
      have hmem_set : A.vals[j] ∈ A.vals.set idx (.lit .unit) :=
        List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp [List.getElem_set_ne (Ne.symm hne_j)]⟩
      have h1 := le_listSumCnt_of_mem (cnt := Val.countLoanShr ℓ) hmem_set
      have h2 := listSumCnt_split_idx (Val.countLoanShr ℓ) A.vals idx hlt
      have h3 := le_absSumCnt_of_mem_list (Val.countLoanShr ℓ) hA
      have h4 := (hu ℓ).2.2.1; simp only [hidx, Val.countLoanShr] at h2; omega)
  cases hfo : Ω.findSharedLoanVal? ℓ' with
  | some x =>
    rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mp hfo with ⟨id, z, hz, hzf⟩ | ⟨B, hB, z, hzm, hzf⟩
    · exact (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inl ⟨id, z, hz, by rw [hzf, hz_env id z x hz hzf]⟩)
    · by_cases hBid : B.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hnd hB hA hBid; subst B
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hzm
        refine (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨{ A with vals := A.vals.set idx (valInlineShr ℓ v_r) }, ?_, ?_⟩)
        · dsimp only [Ω', State.updateAbsVals]; simpa using List.mem_map_of_mem (f := fun C => if C.absId == A.absId then { C with vals := A.vals.set idx (valInlineShr ℓ v_r) } else C) hB
        · by_cases hj_eq : j = idx
          · subst hj_eq; refine ⟨valInlineShr ℓ v_r, List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩, by simp [valInlineShr_findSharedLoan hne, ← hidx, hzf]⟩
          · refine ⟨A.vals[j], List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp [List.getElem_set_ne (Ne.symm hj_eq)]⟩, by rw [hzf, hz_other_idx j hj x hj_eq hzf]⟩
      · refine (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inr ⟨B, ?_, z, hzm, by rw [hzf, hz_other_abs B z x hB hBid hzm hzf]⟩)
        dsimp only [Ω', State.updateAbsVals]
        have hm := List.mem_map_of_mem (f := fun C => if C.absId == A.absId then { C with vals := A.vals.set idx (valInlineShr ℓ v_r) } else C) hB
        simpa [beq_false_of_ne hBid] using hm
  | none =>
    cases hfn : Ω'.findSharedLoanVal? ℓ' with
    | none => rfl
    | some w =>
      exfalso
      rcases (State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hfn with ⟨id, z, hz, hzf⟩ | ⟨B', hB', z, hzm, hzf⟩
      · have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id, z, hz, hzf⟩); rw [hfo] at this; cases this
      · dsimp only [Ω', State.updateAbsVals] at hB'; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB'
        by_cases hBid : B₀.absId = A.absId
        · have hBA := abs_eq_of_nodup_absId hnd hB₀ hA hBid; subst B₀
          simp only [beq_self_eq_true, ↓reduceIte] at hzm; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hzm
          have hj₀ : j < A.vals.length := by simpa using hj
          by_cases hj_eq : j = idx
          · subst hj_eq; simp only [List.getElem_set_self, valInlineShr_findSharedLoan hne] at hzf
            cases hx : v_r.findSharedLoan? ℓ' with
            | none => rw [hx] at hzf; cases hzf
            | some x => have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A, hB₀, v_r, hidx ▸ List.getElem_mem (l := A.vals) hj₀, hx⟩); rw [hfo] at this; cases this
          · simp only [List.getElem_set_ne (Ne.symm hj_eq)] at hzf
            have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨A, hB₀, A.vals[j], List.getElem_mem (l := A.vals) hj₀, hzf⟩); rw [hfo] at this; cases this
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hzm
          have := (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨B₀, hB₀, z, hzm, hzf⟩); rw [hfo] at this; cases this

private theorem endShrLoan_L_ext {Ω Ω' : State} {h : Hole} {ℓ ℓ' : Loan} {v : Val}
    (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hupd : Ω.update h v = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hc_ne : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ'))
    {L : Loan → LLBC.Loan} {L_ext : Loan → Option LLBC.Loan} {ℓ_pl : LLBC.Loan}
    (hL_ext : ∀ ℓ₀ ℓ_pl₀, L_ext ℓ₀ = some ℓ_pl₀ → Ω.containsLoan ℓ₀ ∧ ¬ Ω.containsLoanShr ℓ₀ ∧ ¬ Ω.containsLoanMut ℓ₀ ∧ L ℓ₀ = ℓ_pl₀)
    (hLe : L_ext ℓ' = some ℓ_pl) :
    Ω'.containsLoan ℓ' ∧ ¬ Ω'.containsLoanShr ℓ' ∧ ¬ Ω'.containsLoanMut ℓ' ∧ L ℓ' = ℓ_pl := by
  obtain ⟨hcl, hncs, hncm, heq⟩ := hL_ext ℓ' ℓ_pl hLe
  have hℓ_shr : Ω.containsLoanShr ℓ :=
    (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
  have hne : ℓ' ≠ ℓ := fun he => hncs (he ▸ hℓ_shr)
  have hncm' : ¬ Ω'.containsLoanMut ℓ' := by
    have hiff := isZeroOf_iff_not_exists (cnt := Val.countLoanMut ℓ') (pred := Val.containsLoanMut ℓ') (Ω := Ω') (fun _ => Val.containsLoanMut_iff_countLoanMut_pos)
    have hiff₀ := isZeroOf_iff_not_exists (cnt := Val.countLoanMut ℓ') (pred := Val.containsLoanMut ℓ') (Ω := Ω) (fun _ => Val.containsLoanMut_iff_countLoanMut_pos)
    exact hiff.mp ((IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ').toHoleAdditive hlook hupd huniq rfl).mpr (hiff₀.mpr hncm))
  have hcl' : Ω'.containsLoan ℓ' := by
    by_cases hv_cl : v.containsLoan ℓ' = Bool.true
    · obtain ⟨_, hlk'⟩ := State.update_lookup_self hlook v; rw [hupd] at hlk'
      exact State.containsLoan_of_lookup (Option.some.inj hlk'.1 ▸ hlk'.2) hv_cl
    · have hv_cl_f : v.containsLoan ℓ' = Bool.false := Bool.eq_false_iff.mpr hv_cl
      have hu_cl_f : (Val.loanShr ℓ v).containsLoan ℓ' = Bool.false := by simp [Val.containsLoan, hne, hv_cl_f]
      cases hia : h.insideAbs with
      | false =>
        obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
        rcases hcl with ⟨id', u', hg, hc⟩ | ⟨B, hB, hc⟩
        · by_cases hid : id' = id₀
          · subst hid; rw [hget] at hg; cases hg; exact .inl ⟨id', v_r', State.set_self .., containsLoan_of_val_lookup_update_false hvl hvu hu_cl_f hc⟩
          · exact .inl ⟨id', u', by rwa [State.set_ne _ _ hid], hc⟩
        · exact .inr ⟨B, by simpa [State.set] using hB, hc⟩
      | true =>
        obtain ⟨absId, idx, A, v_r, v_r', _, hfA, hidx, _, hvl, hvu, rfl⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
        have hA := List.mem_of_find?_eq_some hfA
        have hAid : A.absId = absId := beq_iff_eq.mp (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfA)
        rcases hcl with ⟨id', u', hg, hc⟩ | ⟨B₀, hB₀, hc⟩
        · exact .inl ⟨id', u', hg, hc⟩
        · refine .inr ⟨if B₀.absId == absId then { B₀ with vals := A.vals.set idx v_r' } else B₀, List.mem_map_of_mem hB₀, ?_⟩
          by_cases hBid : B₀.absId = absId
          · have hBA := abs_eq_of_nodup_absId hall hB₀ hA (hBid.trans hAid.symm); subst B₀
            simp only [beq_self_eq_true, ↓reduceIte, hBid, RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan, Bool.or_eq_true] at hc ⊢
            rcases hc with hc_v | hc_kp
            · rw [List.any_eq_true] at hc_v; obtain ⟨z, hz, hcz⟩ := hc_v; obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
              by_cases hj : j = idx
              · subst hj; rw [getElem?_pos A.vals j hj_lt, hj_eq] at hidx; cases hidx
                exact Or.inl (List.any_eq_true.mpr ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp⟩,
                  containsLoan_of_val_lookup_update_false hvl hvu hu_cl_f hcz⟩)
              · exact Or.inl (List.any_eq_true.mpr ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp [List.getElem_set_ne (Ne.symm hj), hj_eq]⟩, hcz⟩)
            · exact Or.inr hc_kp
          · simp [beq_false_of_ne hBid, hc]
  exact ⟨hcl', fun hc => hncs ((hc_ne ℓ' hne).mp hc), hncm', heq⟩

private theorem valAllSymBs_lookup_nodup {v_r u : Val} {vh : ValHole}
    (hnd : (valAllSymBs v_r).Nodup) (hlk : v_r.lookup vh = some u) : (valAllSymBs u).Nodup := by
  induction v_r generalizing vh u with
  | symB _ _ | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact hnd
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> cases hlk
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact hnd
    · rw [Val.lookup_prepend] at hlk; simp only [valAllSymBs, List.nodup_append] at hnd
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlk <;> first | contradiction | exact iha hnd.1 hlk | exact ihb hnd.2.1 hlk
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact hnd
    · rw [Val.lookup_prepend] at hlk; cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none] at hlk <;> first | contradiction | exact ih hnd hlk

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
  exact (List.nodup_append.mp (List.nodup_append.mp hdel₂).1).2.2 σ h₁ σ (List.mem_append.mpr (.inl h₂)) rfl

private theorem nodup_stateValSymBs_disjoint_env_abs {Ω : State} {id : Ident} {v : Val}
    {B : RegionAbs} {w : Val} (hnd : (stateValSymBs Ω).Nodup)
    (hg : Ω id = some v) (hB : B ∈ Ω.abs) (hw : w ∈ B.vals)
    (σ : SymId) (h₁ : σ ∈ valAllSymBs v) (h₂ : σ ∈ valAllSymBs w) : False := by
  classical
  dsimp only [stateValSymBs] at hnd
  have hdel := (List.Perm.append_right _ (stateEnvSymBs_delete hg)).nodup_iff.mp hnd
  exact (List.nodup_append.mp hdel).2.2 σ (List.mem_append.mpr (.inl h₁)) σ
    (List.mem_flatMap.mpr ⟨B, hB, List.mem_flatMap.mpr ⟨w, hw, h₂⟩⟩) rfl

private theorem valContainsSymB_of_val_findSharedLoan? {v w : Val} {ℓ : Loan} {σ : SymId}
    (hf : v.findSharedLoan? ℓ = some w) (hc : valContainsSymB σ w = Bool.true) :
    valContainsSymB σ v = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih (by simpa [Val.findSharedLoan?] using hf)
  | loanShr _ _ ih =>
    simp only [Val.findSharedLoan?] at hf; split at hf
    · cases hf; simpa [valContainsSymB] using hc
    · exact ih hf
  | pair a _ iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hfa : a.findSharedLoan? ℓ with
    | some _ => rw [hfa] at hf; cases hf; simp [valContainsSymB, iha hfa]
    | none => rw [hfa] at hf; simp [valContainsSymB, ihb hf]

private theorem mem_valAllSymBs_of_val_findSharedLoan? {v w : Val} {ℓ : Loan} {σ : SymId}
    (hf : v.findSharedLoan? ℓ = some w) (hm : σ ∈ valAllSymBs w) : σ ∈ valAllSymBs v :=
  mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_findSharedLoan? hf (mem_valAllSymBs_iff.mp hm))

private theorem valContainsOwnedSymB_false_of_findSharedLoan? {v w : Val} {ℓ : Loan} {σ : SymId}
    (hlin : valSymBLinear v = Bool.true) (hf : v.findSharedLoan? ℓ = some w) (hm : σ ∈ valAllSymBs w) :
    valContainsOwnedSymB σ v = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | loanShr _ _ => rfl
  | left a _ ih | right a _ ih | borrowMut _ a ih => exact ih hlin (by simpa [Val.findSharedLoan?] using hf)
  | pair a b iha ihb =>
    have hlin_a : valSymBLinear a = Bool.true := decide_eq_true (List.nodup_append.mp (of_decide_eq_true hlin)).1
    have hlin_b : valSymBLinear b = Bool.true := decide_eq_true (List.nodup_append.mp (of_decide_eq_true hlin)).2.1
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hfa : a.findSharedLoan? ℓ with
    | some _ =>
      rw [hfa] at hf; cases hf
      have hnb : valContainsOwnedSymB σ b = Bool.false := Bool.eq_false_iff.mpr fun ho =>
        valSymBLinear_pair_disjoint_sym hlin σ (mem_valAllSymBs_of_val_findSharedLoan? hfa hm) (mem_valAllSymBs_iff.mpr (valContainsOwnedSymB_imp ho))
      simp [valContainsOwnedSymB, iha hlin_a hfa, hnb]
    | none =>
      rw [hfa] at hf
      have hna : valContainsOwnedSymB σ a = Bool.false := Bool.eq_false_iff.mpr fun ho =>
        valSymBLinear_pair_disjoint hlin σ (mem_valAllSymBs_of_val_findSharedLoan? hf hm) (mem_valAllSymBs_iff.mpr (valContainsOwnedSymB_imp ho))
      simp [valContainsOwnedSymB, hna, ihb hlin_b hf]

private theorem insideSharedValue_prepend (δ : ValStep) (vh : ValHole) :
    (Hole.ValHole.prepend δ vh).insideSharedValue = (if δ = .loanShr then Bool.true else vh.insideSharedValue) := by
  induction vh with
  | here => cases δ <;> rfl
  | step _ δ' ih => cases δ' <;> simp only [Hole.ValHole.prepend, ValHole.insideSharedValue, ih] <;> split <;> rfl

private theorem valContainsOwnedSymB_false_of_findSharedLoan?_lookup
    {v_r v w : Val} {vh : ValHole} {ℓ ℓ' : Loan} {σ : SymId}
    (hlin : valSymBLinear v_r = Bool.true) (hlook : v_r.lookup vh = some (.loanShr ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false) (hne : ℓ' ≠ ℓ)
    (hf : v_r.findSharedLoan? ℓ' = some w) (hc : valContainsSymB σ w = Bool.true) :
    valContainsOwnedSymB σ v = Bool.false := by
  have hm : σ ∈ valAllSymBs w := mem_valAllSymBs_iff.mpr hc
  refine agHole_prepend_induction
    (motive := fun vh => ∀ {v_r : Val}, valSymBLinear v_r = Bool.true → v_r.lookup vh = some (.loanShr ℓ v) →
      vh.insideSharedValue = Bool.false → v_r.findSharedLoan? ℓ' = some w → valContainsOwnedSymB σ v = Bool.false)
    (fun {v_r} hlin hlook _ hf => by
      simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      have hfv : v.findSharedLoan? ℓ' = some w := by simpa [Val.findSharedLoan?, beq_false_of_ne hne.symm] using hf
      exact valContainsOwnedSymB_false_of_findSharedLoan? (by simp only [valSymBLinear, valAllSymBs] at hlin ⊢; exact hlin) hfv hm)
    (fun δ₀ vh' ih {v_r} hlin hlook hnotShr hf => by
      rw [Val.lookup_prepend] at hlook; rw [insideSharedValue_prepend] at hnotShr
      have hnotShr' : vh'.insideSharedValue = Bool.false := by split at hnotShr <;> simp_all
      cases δ₀ with
      | fst =>
        cases v_r with
        | pair a _ =>
          simp only [Val.lookup, Option.bind_some] at hlook
          have hlin_a : valSymBLinear a = Bool.true := decide_eq_true (List.nodup_append.mp (of_decide_eq_true hlin)).1
          simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
          cases hfa : a.findSharedLoan? ℓ' with
          | some _ => rw [hfa] at hf; cases hf; exact ih hlin_a hlook hnotShr' hfa
          | none =>
            rw [hfa] at hf; exact Bool.eq_false_iff.mpr fun ho =>
              valSymBLinear_pair_disjoint hlin σ (mem_valAllSymBs_of_val_findSharedLoan? hf hm)
                (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho)))
        | _ => simp [Val.lookup] at hlook
      | snd =>
        cases v_r with
        | pair a b =>
          simp only [Val.lookup, Option.bind_some] at hlook
          have hlin_b : valSymBLinear b = Bool.true := decide_eq_true (List.nodup_append.mp (of_decide_eq_true hlin)).2.1
          simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
          cases hfa : a.findSharedLoan? ℓ' with
          | some _ =>
            rw [hfa] at hf; cases hf; exact Bool.eq_false_iff.mpr fun ho =>
              valSymBLinear_pair_disjoint_sym hlin σ (mem_valAllSymBs_of_val_findSharedLoan? hfa hm)
                (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho)))
          | none => rw [hfa] at hf; exact ih hlin_b hlook hnotShr' hf
        | _ => simp [Val.lookup] at hlook
      | left =>
        cases v_r with
        | left a _ => simp only [Val.lookup, Option.bind_some] at hlook; exact ih (v_r := a) hlin hlook hnotShr' (by simpa [Val.findSharedLoan?] using hf)
        | _ => simp [Val.lookup] at hlook
      | right =>
        cases v_r with
        | right a _ => simp only [Val.lookup, Option.bind_some] at hlook; exact ih (v_r := a) hlin hlook hnotShr' (by simpa [Val.findSharedLoan?] using hf)
        | _ => simp [Val.lookup] at hlook
      | borrowMut =>
        cases v_r with
        | borrowMut _ a => simp only [Val.lookup, Option.bind_some] at hlook; exact ih (v_r := a) hlin hlook hnotShr' (by simpa [Val.findSharedLoan?] using hf)
        | _ => simp [Val.lookup] at hlook
      | loanShr => simp at hnotShr)
    vh hlin hlook hnotShr hf

private theorem stateValSymBs_update_env_diff {Ω Ω' : State} {h : Hole} {u w : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') :
    (stateValSymBs Ω' ++ valAllSymBs u).Perm (stateValSymBs Ω ++ valAllSymBs w) := by
  obtain ⟨id, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hlook hupd
  have hv_perm := valAllSymBs_update_perm hvl hvu
  dsimp only [stateValSymBs, State.set]
  have hcount : ∀ σ,
      (valAllSymBs v_r' ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs u).count σ =
      (valAllSymBs v_r ++ stateEnvSymBs (Iris.Std.delete Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) ++ valAllSymBs w).count σ := fun σ => by
    have hc := List.perm_iff_count.mp hv_perm σ; simp only [List.count_append] at hc ⊢; omega
  exact ((stateEnvSymBs_insert_delete.append_right _).append_right _).trans
    ((List.perm_iff_count.mpr hcount).trans (((stateEnvSymBs_delete hget).symm.append_right _).append_right _))

end PureEndShrLoan

/-! ## Section 2: `OwnStateNested` `congr_shrCtx_vals`, `fracs_none`, & `endSharedLoan_finish_nested` -/

section NestedEndShrInfra

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem InterpAbsNested.congr_shrCtx_vals {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hS : ∀ ℓ, A.containsValsLoan ℓ = Bool.true → S' ℓ = S ℓ)
    (hq : ∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
      InterpAbsNested γt M L S' S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn := by
  have hcl_vals_of_shr : ∀ ℓ, A.containsLoanShr ℓ = Bool.true → A.containsValsLoan ℓ = Bool.true := fun ℓ hc => by
    simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
    simp only [RegionAbs.containsValsLoan, List.any_eq_true]
    obtain ⟨v, hv, hcv⟩ := hc; exact ⟨v, hv, Val.containsLoan_of_containsLoanShr hcv⟩
  have hcl_vals_of_br : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.true → A.containsValsLoan ℓ = Bool.true := fun ℓ hc => by
    simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
    simp only [RegionAbs.containsValsLoan, List.any_eq_true]
    obtain ⟨v, hv, hcv⟩ := hc; exact ⟨v, hv, (valContainsLoan_iff_four v ℓ).mpr (.inr (.inl hcv))⟩
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩; isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in ⟨%hnodup, %hcov⟩ Hshr Hraw Hpsh Hpsi Hpend_s Hch_s HexShr_in
    have Hshr' : shrTokBag (GF := GF) γt L S' q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome => hS ℓ (hcl_vals_of_shr ℓ (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hrel $$ %hp %ls_in %⟨hnodup, hcov⟩ Hshr0 Hraw Hpsh Hpsi Hpend_s Hch_s HexShr_in with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShr_out⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        (hS ℓ (hcl_vals_of_br ℓ (A.containsBorrowShrRes_of_containsTopBorrowShrRes (by rw [← hfout]; exact hsome)))).symm
    iframe Hpso Hpend_so Hch_so HexShr_out; iapply Hshrout'; iexact Hshr_out
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnodup, %hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShr_in Hshr Hraw Hpsh Hpsi
    have Hshr' : shrTokBag (GF := GF) γt L S' q_req ls_in ⊢ shrTokBag γt L S q_req ls_in :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome => hS ℓ (hcl_vals_of_shr ℓ (hq ℓ hsome))
    ihave Hshr0 := Hshr' $$ Hshr
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen, hnodup, hcov⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShr_in Hshr0 Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, Hch_so, Hshr_out, Hpso, Hextra, HexShr_out⟩
    imodintro; iexists allOuts, ls_out; isplitl []; · ipureintro; exact hout
    have Hshrout' : shrTokBag (GF := GF) γt L S f_out ls_out ⊢ shrTokBag γt L S' f_out ls_out :=
      shrTokBag_congr_shrCtx fun ℓ _ hsome =>
        (hS ℓ (hcl_vals_of_br ℓ (A.containsBorrowShrRes_of_containsTopBorrowShrRes (by rw [← hfout]; exact hsome)))).symm
    iframe HΨ Hbm Hpout Hpend_out HresLoan Hrem Hch_so Hpso Hextra HexShr_out; iapply Hshrout'; iexact Hshr_out

private theorem OwnAbsListNested.congr_shrCtx_vals {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hS : ∀ A ∈ abs, ∀ ℓ, A.containsValsLoan ℓ = Bool.true → S' ℓ = S ℓ) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S' S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  refine BI.BigSepL.bigSepL_mono fun {k A} hget => ?_
  have hA := List.mem_of_getElem? hget
  dsimp only [OwnAbsEntryNested]
  have htr : TriplesAddrAgree (GF := GF) L S (NestedShrTriple A.vals) ⊢
      TriplesAddrAgree L S' (NestedShrTriple A.vals) :=
    TriplesAddrAgree.transfer fun ℓ_s p ℓ hT => by
      obtain ⟨z, hz, hzt⟩ := hT
      refine ⟨ℓ_s, ℓ, ⟨z, hz, hzt⟩, rfl, rfl, hS A hA ℓ_s ?_⟩
      simp only [RegionAbs.containsValsLoan, List.any_eq_true]
      exact ⟨z, hz, Val.containsLoan_of_containsLoanShr (valShrTriples_containsLoanShr hzt).1⟩
  cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hback, %hq, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
    isplitl []; · iapply htr $$ Hag
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []; · ipureintro; exact ⟨hback, hq, hdisj, hexIn⟩
    iframe Hraw Hpsh Hpmut Hres
    iapply (InterpAbsNested.congr_shrCtx_vals (hS A hA) hq); iexact Hinter
  · iintro ⟨#Hag, %v_back, %hpure⟩
    isplitl []; · iapply htr $$ Hag
    iexists v_back; ipureintro; exact hpure

private theorem bigSepL_OwnAbsEntryNested_frac_none {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap} {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)} {ℓ : Loan}
    (hnot : ∀ A ∈ abs, A.containsBorrowShrRes ℓ = Bool.false) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ∗
      ⌜foldAbsFrac abs fracsOut ℓ = none⌝ := by
  dsimp only [OwnAbsListNested]
  have hmono : ∀ {k A}, abs[k]? = some A →
      OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
          (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId) ⊢
        OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
          (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId) ∗
        ⌜fracsOut A.absId ℓ = none⌝ := fun {k A} hget => by
    refine OwnAbsEntryNested.extract_dom.trans (BI.sep_mono_right (BI.pure_mono fun ⟨_, hfout⟩ => ?_))
    have hfs := hfout ℓ
    rw [A.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false (hnot A (List.mem_of_getElem? hget))] at hfs
    cases h : fracsOut A.absId ℓ <;> simp_all
  refine (BI.BigSepL.bigSepL_mono hmono).trans (BI.BigSepL.bigSepL_sep_eqv.1.trans ?_)
  refine BI.sep_mono_right (BI.BigSepL.bigSepL_pure_intro.trans (BI.pure_mono fun hall => ?_))
  refine foldAbsFrac_eq_none_of_forall fun A hmem => ?_
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  exact hall k A (List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩)

private theorem OwnStateNested.fracs_none_of_not_containsBorrowShrRes {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF} {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ∗
      ⌜foldEnvFrac Ω.env fracsEnv ℓ = none ∧ foldAbsFrac Ω.abs fracsAbsOut ℓ = none⌝ := by
  have hno_env : ∀ id v, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) Ω.env id = some v →
      v.containsBorrowShrRes ℓ = Bool.false := fun id v hget => by
    cases h : v.containsBorrowShrRes ℓ
    · rfl
    · exact absurd (Or.inl ⟨id, v, hget, h⟩) hno
  have hno_abs : ∀ A ∈ Ω.abs, A.containsBorrowShrRes ℓ = Bool.false := fun A hA => by
    cases h : A.containsBorrowShrRes ℓ
    · rfl
    · exact absurd (Or.inr ⟨A, hA, h⟩) hno
  unfold OwnStateNested
  iintro ⟨%edges, %hp, Henv, Habs, Hpool, Hsb⟩
  icases bigSepM_OwnIdEntry_frac_none hno_env $$ Henv with ⟨Henv', %he⟩
  icases bigSepL_OwnAbsEntryNested_frac_none hno_abs $$ Habs with ⟨Habs', %ha⟩
  isplitr []
  · iexists edges; isplitl []; · ipureintro; exact hp
    · iframe Henv' Habs' Hpool Hsb
  · ipureintro; exact ⟨he, ha⟩

private theorem endSharedLoan_finish_nested {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym_old S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF} {fracsEnv loanFracsEnv loanFracsEnv' : Ident → FracMap}
    {fracsReq' fracsOut : AbsId → FracMap} {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω' : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val}
    {edges : List (HandoffEdge GF)}
    (hExt' : ExtSymCtxPin S_sym_ext S_sym Ω')
    (hwf : NestedReorgBaseWF Ω ρ) (hwf' : NestedReorgBaseWF Ω' ρ)
    (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω') (huniq : h.UniqueAbsIn Ω)
    (hno_shr' : ¬ Ω'.containsLoanShr ℓ) (hfind' : Ω'.findSharedLoanVal? ℓ = none)
    (hc_ne : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.containsLoanShr ℓ' ↔ Ω.containsLoanShr ℓ'))
    (hc_br : ∀ ℓ', Ω'.containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ')
    (hno_vals' : ¬ (∃ id w, Ω' id = some w ∧ w.containsLoan ℓ = Bool.true) ∧
      ¬ (∃ B ∈ Ω'.abs, B.containsValsLoan ℓ = Bool.true))
    (hfind_inline : ∀ ℓ', ℓ' ≠ ℓ → Ω'.findSharedLoanVal? ℓ' = (Ω.findSharedLoanVal? ℓ').map (valInlineShr ℓ))
    (hnd' : (Ω'.abs.map RegionAbs.absId).Nodup)
    (hsb_nd' : (stateValSymBs Ω').Nodup)
    (hsb_dom' : ∀ σ ∈ stateValSymBs Ω', (S_sym σ).isSome = Bool.true)
    (hproj_dom' : ∀ B ∈ Ω'.abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hedges' : HandoffEdgesWF Ω' edges)
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hpool_res : ∀ ℓ', Ω.containsLoanShr ℓ' → optFracIsPos (f_pool ℓ'))
    (hshr_e : ∀ ℓ', (∃ id' u', Ω id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) →
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ' = foldEnvFrac Ω.env loanFracsEnv ℓ')
    (hqt : ∀ ℓ' q', qTargets ℓ' = some q' → Ω.containsBorrowShrRes ℓ' ∧ ¬ Ω.containsLoanShr ℓ' ∧
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ' = some q')
    (hS : ∀ ℓ', (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ').isSome = Bool.true → (S ℓ').isSome = Bool.true)
    (hval : ∀ ℓ' v_shr, Ω.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u_pl hv_s, S ℓ' = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧ ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym_old)
    (hval_sym : ∀ ℓ' w, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w →
      ∀ {u_pl hv_s}, ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym_old → ValMatchesLLBCShr L S ρ.vars w u_pl hv_s S_sym)
    (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ.vars S)
    (hL_ext : ∀ ℓ' ℓ_pl, L_ext ℓ' = some ℓ_pl → Ω.containsLoan ℓ' ∧ ¬ Ω.containsLoanShr ℓ' ∧ ¬ Ω.containsLoanMut ℓ' ∧ L ℓ' = ℓ_pl)
    (hS_ext : ∀ ℓ' us, S_ext ℓ' = some us → (qTargets ℓ').isSome = Bool.true ∧ S ℓ' = some us)
    (hdag' : ∀ P ∈ Ω'.abs,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω'.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers)
    (he_ℓ : foldEnvFrac Ω'.env fracsEnv ℓ = none) (ho_ℓ : foldAbsFrac Ω'.abs fracsOut ℓ = none)
    (hfe_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω'.env fracsEnv ℓ' = foldEnvFrac Ω.env fracsEnv ℓ')
    (hfo_ne : ∀ ℓ', ℓ' ≠ ℓ → foldAbsFrac Ω'.abs fracsOut ℓ' = foldAbsFrac Ω.abs fracsOut ℓ')
    (hfl_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω'.env loanFracsEnv' ℓ' = foldEnvFrac Ω.env loanFracsEnv ℓ')
    (henv_shr_back : ∀ ℓ', (∃ id' u', Ω' id' = some u' ∧ u'.containsLoanShr ℓ' = Bool.true) →
      ℓ' ≠ ℓ ∧ ∃ id₀ u₀, Ω id₀ = some u₀ ∧ u₀.containsLoanShr ℓ' = Bool.true)
    (hshr_a' : ∀ ℓ' B, B ∈ Ω'.abs → B.containsLoanShr ℓ' = Bool.true →
      optQpLe (fracsReq' B.absId ℓ')
        (FracMap.add (fun ℓ₀ => if ℓ₀ == ℓ then none else f_pool ℓ₀)
          (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsOut)) ℓ')) :
    ([∗map] id' ↦ w' ∈ Ω'.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv' id' w') ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq' fracsOut Ω'.abs
        (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
      shrTokBag γt L S (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ') ls_pool ∗
      symRawShrBagOf γt S_sym (stateValSymBs Ω') ⊢
        ⌜NestedReorgBaseWF Ω' ρ⌝ ∗ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext := by
  let S' := S.put ℓ none
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  have hℓ_shr : Ω.containsLoanShr ℓ :=
    (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
  have hglob_no_br : ∀ ℓ' w, Ω.findSharedLoanVal? ℓ' = some w → w.containsBorrowShrRes ℓ = Bool.false :=
    fun ℓ' w hf => Bool.eq_false_iff.mpr fun hc => hnoBor (containsBorrowShrRes_of_findSharedLoanVal? hf hc)
  have hft_ℓ : FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsOut)) ℓ = none := by
    have hfp : f_pool' ℓ = none := by simp [f_pool']
    dsimp only [FracMap.add]; rw [hfp, he_ℓ, ho_ℓ]; rfl
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsOut)) ℓ' =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) ℓ' := fun ℓ' hne => by
    have hfp : f_pool' ℓ' = f_pool ℓ' := by simp [f_pool', hne]
    dsimp only [FracMap.add]; rw [hfp, hfe_ne ℓ' hne, hfo_ne ℓ' hne]
  have hS_env : ∀ id' w' ℓ', Ω' id' = some w' → w'.containsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' := fun id' w' ℓ' hg hc =>
    ShrCtx.put_ne S none (fun he => hno_vals'.1 ⟨id', w', hg, he ▸ hc⟩)
  have hS_abs : ∀ B ∈ Ω'.abs, ∀ ℓ', B.containsValsLoan ℓ' = Bool.true → S' ℓ' = S ℓ' := fun B hB ℓ' hc =>
    ShrCtx.put_ne S none (fun he => hno_vals'.2 ⟨B, hB, he ▸ hc⟩)
  iintro ⟨Henv', Habs', Hpool', Hsb'⟩
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iexists L, S', S_sym, uMap, fracsEnv, loanFracsEnv', fracsReq', fracsOut, f_pool', ls_pool
  isplitl []; · ipureintro; exact hExt'
  iexists edges; isplitl []
  · ipureintro
    refine ⟨⟨hnd', hsb_nd', hsb_dom', hproj_dom', hls, fun ℓ' hs => ?_, fun ℓ' hc' => ?_, fun ℓ' h => ?_, hshr_a',
      fun ℓ' q' hq => ?_, fun ℓ' hs => ?_, fun ℓ' v_shr' hf' => ?_, fun ℓ' u_pl hv_s hq hS' => ?_,
      fun ℓ' ℓ_pl hLe => endShrLoan_L_ext hwf.wf.allUniqueAbs hlook hupd huniq hc_ne hL_ext hLe,
      fun ℓ' us hSe => ?_, hdag'⟩, hedges'⟩
    · by_cases he : ℓ' = ℓ
      · subst he; simp [f_pool'] at hs
      · exact hcov ℓ' (by simpa [f_pool', he] using hs)
    · have hne : ℓ' ≠ ℓ := fun he => hno_shr' (he ▸ hc')
      simpa [f_pool', hne] using hpool_res ℓ' ((hc_ne ℓ' hne).mp hc')
    · obtain ⟨hne, h₀⟩ := henv_shr_back ℓ' h; rw [hft_ne ℓ' hne, hfl_ne ℓ' hne]; exact hshr_e ℓ' h₀
    · obtain ⟨hbr₀, hns₀, hft₀⟩ := hqt ℓ' q' hq
      have hne : ℓ' ≠ ℓ := fun he => hns₀ (he ▸ hℓ_shr)
      exact ⟨(hc_br ℓ').mpr hbr₀, fun hc' => hns₀ ((hc_ne ℓ' hne).mp hc'),
        by rw [hft_ne ℓ' hne]; exact hft₀⟩
    · have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hft_ℓ] at hs; simp at hs
      rw [hft_ne ℓ' hne] at hs; simpa [S', ShrCtx.put_ne S none hne] using hS ℓ' hs
    · have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hfind'] at hf'; cases hf'
      rw [hfind_inline ℓ' hne, Option.map_eq_some_iff] at hf'; obtain ⟨w, hfw, rfl⟩ := hf'
      obtain ⟨u_pl, hv_s, hSℓ', hns, hvm⟩ := hval ℓ' w hfw
      exact ⟨u_pl, hv_s, by dsimp only [S']; rw [ShrCtx.put_ne S none hne]; exact hSℓ', hns,
        valMatches_inline (hval_sym ℓ' w hne hfw hvm) (hglob_no_br ℓ' w hfw)⟩
    · have hne : ℓ' ≠ ℓ := fun he => by subst he; simp [S'] at hS'
      dsimp only [S'] at hS'; rw [ShrCtx.put_ne S none hne] at hS'
      obtain ⟨w, hfw, hev⟩ := hagree ℓ' u_pl hv_s hq hS'
      exact ⟨valInlineShr ℓ w, by rw [hfind_inline ℓ' hne, hfw]; rfl,
        evalVal_inline (fun ℓ₀ w₀ hne₀ hf₀ => by rw [hfind_inline ℓ₀ hne₀, hf₀]; rfl) hglob_no_br hev (hglob_no_br ℓ' w hfw)⟩
    · obtain ⟨hq_some, hS_eq⟩ := hS_ext ℓ' us hSe
      obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hq_some
      have hne : ℓ' ≠ ℓ := fun he => (hqt ℓ' q' hq').2.1 (he ▸ hℓ_shr)
      exact ⟨hq_some, by dsimp only [S']; rw [ShrCtx.put_ne S none hne]; exact hS_eq⟩
  isplitl [Henv']
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω'.env) fun {id' w'} hg => OwnIdEntry.congr_shrCtx fun ℓ' hc => hS_env id' w' ℓ' hg hc) $$ Henv'
  isplitl [Habs']
  · iapply (OwnAbsListNested.congr_shrCtx_vals fun B hB ℓ' hc => hS_abs B hB ℓ' hc) $$ Habs'
  isplitl [Hpool']
  · iapply (shrTokBag_congr_shrCtx fun ℓ' _ hs => by
      have hne : ℓ' ≠ ℓ := fun he => by subst he; simp at hs
      exact (ShrCtx.put_ne S none hne).symm) $$ Hpool'
  · iexact Hsb'

private theorem abs_map_projs_update_endShr {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs _ _ =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem ExtSymCtxPin.of_update_endShr {S_sym_ext S_sym S_sym' : SymCtx} {Ω Ω' : State}
    {h : Hole} {w : Val} (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) (hupd : Ω.update h w = some Ω')
    (hw : ∀ σ, (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → w.containsSym σ = Bool.false)
    (hS : ∀ σ sr, S_sym_ext σ = some sr →
      (∃ A ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ A.projs) →
      ¬ Ω.containsValsSym σ → S_sym' σ = S_sym σ) :
    ExtSymCtxPin S_sym_ext S_sym' Ω' := by
  intro σ sr hs
  obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ sr hs
  have hprojs := abs_map_projs_update_endShr hupd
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

end NestedEndShrInfra

/-! ## Section 3: Abstraction-Hole, Env-Hole, & Main `reorg_endSharedLoan_nested_sound` -/

section EndSharedLoanNestedSound

variable {hlc : HasLC} {GF : BundledGFunctors} [instGS : LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem list_flatMap_set_eq {α β : Type _} (f : α → List β) :
    ∀ (xs : List α) (i : Nat) {x y : α}, xs[i]? = some x → f y = f x → (xs.set i y).flatMap f = xs.flatMap f
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, 0, _, _, h, hf => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [hf]
  | _ :: tl, i + 1, _, _, h, hf => by simp [List.set_cons_succ, list_flatMap_set_eq f tl i h hf]

private theorem list_any_set_eq {α : Type _} (p : α → Bool) :
    ∀ (xs : List α) (i : Nat) {x y : α}, xs[i]? = some x → p y = p x → (xs.set i y).any p = xs.any p
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, 0, _, _, h, hp => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [hp]
  | _ :: tl, i + 1, _, _, h, hp => by simp [List.set_cons_succ, list_any_set_eq p tl i h hp]

private theorem endSharedLoan_abs_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    {Ω Ω' : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : NestedReorgBaseWF Ω ρ) (hia : h.insideAbs = Bool.true)
    (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω') (hfresh : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ) (huniq : h.UniqueAbsIn Ω)
    (hnoTopBsr : h.insideAbs = Bool.true → v.hasTopBorrowShrRes = Bool.false)
    (hnotTopStatic : h.insideStaticAbs Ω = Bool.true → h.insideSharedValue = Bool.true) :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      |={M}=> ⌜NestedReorgBaseWF Ω' ρ⌝ ∗ OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext := by
  obtain ⟨hv_no, hno_shr', hfind', hc_ne, hc_br, hno_vals'⟩ := endShrLoan_pure_facts hwf hlook hnoBor hupd huniq
  have hwf' := hwf.preserves_endSharedLoan hlook hnoBor hupd hfresh huniq hnoTopBsr hnotTopStatic
  obtain ⟨absId, idx, A, v_r, v_r', _, hfA, hidx, hlt, hvl, hvu, rfl⟩ := abs_lookup_update_of_insideAbs_true hia hlook hupd
  have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfA
  have hAid : A.absId = absId := beq_iff_eq.mp (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfA)
  subst absId
  have hidx_eq : A.vals[idx] = v_r := Option.some.inj ((getElem?_pos A.vals idx hlt).symm.trans hidx)
  have hpos : 1 ≤ v_r.countLoanShr ℓ := countLoanShr_pos_of_contains (val_containsLoanShr_of_lookup_sub hvl (by simp [Val.containsLoanShr]))
  have hv_r_cnt : v_r.countLoanShr ℓ ≤ 1 :=
    Nat.le_trans (le_listSumCnt_of_mem (cnt := Val.countLoanShr ℓ) (hidx_eq ▸ List.getElem_mem (l := A.vals) hlt))
      (Nat.le_trans (le_absSumCnt_of_mem_list (Val.countLoanShr ℓ) hA) (hwf.uniqueLoanShr ℓ).2.2.1)
  have hv_r'_eq : v_r' = valInlineShr ℓ v_r :=
    valInlineShr_eq_of_update_gen hvl (by simpa [valInlineShr, valInlineShr_of_not_contains hv_no] using hvu)
      (Nat.le_trans hv_r_cnt (by simp [Val.countLoanShr]))
  have hfind_inline : ∀ ℓ', ℓ' ≠ ℓ →
      (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).findSharedLoanVal? ℓ' = (Ω.findSharedLoanVal? ℓ').map (valInlineShr ℓ) :=
    fun ℓ' hne => by rw [hv_r'_eq]; exact findSharedLoanVal_inline_abs hwf.wf.allUniqueAbs hwf.uniqueLoanShr (hv_r'_eq ▸ hwf'.uniqueLoanShr) hA hlt hidx_eq hpos hne
  obtain ⟨_, hlm_eq, hbm_eq, hbr_eq, hls_ne⟩ :=
    Val.endShrLoan_abs_props (ℓ := ℓ) hvl hvu rfl rfl rfl
      (fun ℓ' => by simp [Val.containsTopBorrowShrRes, Val.containsTopBorrowShrRes_eq_false_of_hasTopBorrowShrRes_false (hnoTopBsr hia) ℓ'])
      (fun ℓ' hne => by simp [Val.containsLoanShr, hne])
  let A' : RegionAbs := { A with vals := A.vals.set idx v_r' }
  have hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := list_flatMap_set_eq activeLoanMutTys A.vals idx hidx hlm_eq
  have hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := list_flatMap_set_eq activeBorrowMutTys A.vals idx hidx hbm_eq
  have hbshr : ∀ ℓ', A'.containsTopBorrowShrRes ℓ' = A.containsTopBorrowShrRes ℓ' :=
    fun ℓ' => list_any_set_eq (Val.containsTopBorrowShrRes ℓ') A.vals idx hidx (hbr_eq ℓ')
  have hlshr_eq : ∀ ℓ', ℓ' ≠ ℓ → A'.containsLoanShr ℓ' = A.containsLoanShr ℓ' := fun ℓ' hne => list_any_set_eq (Val.containsLoanShr ℓ') A.vals idx hidx (hls_ne ℓ' hne)
  have hA_ls : A.containsLoanShr ℓ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r, hidx_eq ▸ List.getElem_mem (l := A.vals) hlt, val_containsLoanShr_of_lookup_sub hvl (by simp [Val.containsLoanShr])⟩
  let Goal : IProp GF := iprop(|={M}=> ⌜NestedReorgBaseWF (Ω.updateAbsVals A.absId (A.vals.set idx v_r')) ρ⌝ ∗
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx (Ω.updateAbsVals A.absId (A.vals.set idx v_r')) ρ S_sym_ext)
  change _ ⊢ Goal
  unfold OwnStateNestedBaseFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt, Hst⟩
  icases OwnStateNested.fracs_none_of_not_containsBorrowShrRes hnoBor $$ Hst with ⟨Hst, ⟨%he_ℓ, %ho_ℓ⟩⟩
  unfold OwnStateNested
  icases Hst with ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res,
      %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  have hsb_eq : stateValSymBs (Ω.updateAbsVals A.absId (A.vals.set idx v_r')) = stateValSymBs Ω := by
    dsimp only [stateValSymBs, State.updateAbsVals]; congr 1
    have hA_flat : (A.vals.set idx v_r').flatMap valAllSymBs = A.vals.flatMap valAllSymBs :=
      list_flatMap_set_eq valAllSymBs A.vals idx hidx (by rw [hv_r'_eq]; exact valAllSymBs_valInlineShr ℓ v_r)
    clear hA_ls hmut hbor hbshr hlshr_eq hfind_inline hwf' hv_no hno_shr' hfind' hc_ne hc_br hno_vals' hupd hlook hnoBor hedges
    generalize Ω.abs = abs at hnd hA
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons]; rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hA with rfl | hBs
      · simp only [beq_self_eq_true, ↓reduceIte, hA_flat]
        have htail_eq : ∀ (l : List RegionAbs), (∀ C ∈ l, C.absId ≠ A.absId) →
            (l.map fun A_1 => if A_1.absId == A.absId then
                { A_1 with vals := A.vals.set idx v_r' }
              else A_1).flatMap (fun A => A.vals.flatMap valAllSymBs) = l.flatMap fun A_1 => A_1.vals.flatMap valAllSymBs := by
          intro l hl; induction l with | nil => rfl | cons C _ ihC =>
            simp only [List.map_cons, List.flatMap_cons, beq_false_of_ne (hl C List.mem_cons_self), Bool.false_eq_true, ↓reduceIte]
            rw [ihC (fun D hD => hl D (List.mem_cons_of_mem _ hD))]
        rw [htail_eq Bs fun C hC he => hnd.1 (he ▸ List.mem_map_of_mem hC)]
      · have hne : B.absId ≠ A.absId := fun he => hnd.1 (he ▸ List.mem_map_of_mem hBs)
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; rw [ih hnd.2 hBs]
  have hsb_nd' : (stateValSymBs (Ω.updateAbsVals A.absId (A.vals.set idx v_r'))).Nodup := by rw [hsb_eq]; exact hsb_nd
  have hsb_dom' : ∀ σ ∈ stateValSymBs (Ω.updateAbsVals A.absId (A.vals.set idx v_r')), (S_sym σ).isSome = Bool.true := by rw [hsb_eq]; exact hsb_dom
  have hproj_dom' : ∀ B ∈ (Ω.updateAbsVals A.absId (A.vals.set idx v_r')).abs,
      ∀ p ∈ B.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro B hB p hp hnp; dsimp only [State.updateAbsVals] at hB; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBeq : B₀.absId == A.absId <;> simp only [hBeq, ↓reduceIte, Bool.false_eq_true] at hp <;> exact hproj_dom B₀ hB₀ p hp hnp
  have hedges' : HandoffEdgesWF (Ω.updateAbsVals A.absId (A.vals.set idx v_r')) edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hmem⟩⟩ := hedges e he
    refine ⟨⟨if P.absId == A.absId then { P with vals := A.vals.set idx v_r' } else P, List.mem_map_of_mem hP, by split <;> exact hPid⟩,
      ⟨if C.absId == A.absId then { C with vals := A.vals.set idx v_r' } else C, List.mem_map_of_mem hC, by split <;> exact hCid, by split <;> exact hmem⟩⟩
  let fracsReq' : AbsId → FracMap := fun aid => if aid == A.absId then (fun ℓ' => if ℓ' == ℓ then none else fracsReq aid ℓ') else fracsReq aid
  icases (OwnAbsListNested.focus_abs hnd hA).mp $$ Habs with ⟨HA, Habs_rem⟩
  icases shrTokBag_extract_opt γt L S ℓ hls hcov $$ Hpool with ⟨Htok, Hpool'⟩
  have hle_req : optQpLe (fracsReq A.absId ℓ) (f_pool ℓ) := by
    have h1 := hshr_a ℓ A hA hA_ls; dsimp only [FracMap.add] at h1; rw [he_ℓ, ho_ℓ] at h1; simpa [optQpAdd_none_right] using h1
  ihave Htok_req := optShrTok_of_optQpLe γt L S ℓ hle_req $$ Htok
  ihave HA' := OwnAbsEntryNested.deposit_req_to_rawHeld (A := A) (A' := A') ℓ rfl hmut hbor hbshr
    (fun ℓ' hne hc => by rw [hlshr_eq ℓ' hne]; exact hc) rfl rfl
    (NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu (ShrSkelLe.endLoanShr ℓ v)))
    (hstaticWF := fun hs _ =>
      hwf'.staticRegionsWF.staticWF_of_isStatic (List.mem_map.mpr ⟨A, hA, by simp [A']⟩) hs) $$ Htok_req HA
  have hreq_A' : fracsReq' A'.absId = fun ℓ' => if ℓ' == ℓ then none else fracsReq A.absId ℓ' := by simp [fracsReq', A']
  ihave HA'' : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq' A'.absId) (fracsOut A'.absId) A'
      (edgesExtraOuts edges A'.absId) (edgesExtraIns edges A'.absId)
      (edgesExtraShrOuts edges A'.absId) (edgesExtraShrIns edges A'.absId) $$ [HA']
  · rw [hreq_A']; iexact HA'
  ihave Habs_rem' : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq' fracsOut
      (Ω.abs.filter fun B => B.absId != A.absId) (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs_rem]
  · iapply (OwnAbsListNested.congr_fracs (fun C hC => by have hne : C.absId ≠ A.absId := bne_iff_ne.mp (List.mem_filter.mp hC).2; simp [fracsReq', hne])
      (fun _ _ => rfl)) $$ Habs_rem
  ihave Habs' := (OwnAbsListNested.updateAbsVals (vals' := A.vals.set idx v_r') hnd hA).mpr $$ [HA'' Habs_rem']
  · iframe HA'' Habs_rem'
  imodintro
  iapply (endSharedLoan_finish_nested (S_sym_old := S_sym) (S_sym := S_sym) (loanFracsEnv' := loanFracsEnv) (fracsReq' := fracsReq')
    (ExtSymCtxPin.of_update_endShr hExt hupd
      (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc => hnv (EnvStateITree.containsValsSym_of_lookup hlook (by simp [Val.containsSym, hvc])))
      (fun _ _ _ _ _ => rfl))
    hwf hwf' hlook hnoBor hupd huniq hno_shr' hfind' hc_ne hc_br hno_vals' hfind_inline
    hwf'.wf.allUniqueAbs hsb_nd' hsb_dom' hproj_dom' hedges' hls hcov hpool_res hshr_e hqt hS hval
    (fun _ _ _ _ _ _ hm => hm) hagree hL_ext hS_ext
    (fun P hP => by
      obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
      have hP_id : (if P₀.absId == A.absId then { P₀ with vals := A.vals.set idx v_r' } else P₀).absId = P₀.absId := by
        split <;> rfl
      have hP_eo : (if P₀.absId == A.absId then { P₀ with vals := A.vals.set idx v_r' } else P₀).edgeOutTys = P₀.edgeOutTys := by
        split <;> rfl
      have hP_eof : ∀ cid, (if P₀.absId == A.absId then { P₀ with vals := A.vals.set idx v_r' } else P₀).edgeOutTysFor cid =
          P₀.edgeOutTysFor cid := fun cid => by
        dsimp only [RegionAbs.edgeOutTysFor]; rw [hP_eo]
      have hP_cons : (if P₀.absId == A.absId then { P₀ with vals := A.vals.set idx v_r' } else P₀).consumers = P₀.consumers := by
        dsimp only [RegionAbs.consumers]; rw [hP_eo]
      obtain ⟨hnd_p, hiff_p, hct_p, hc_p⟩ := hdag P₀ hP₀
      refine ⟨by rwa [hP_id], fun cid => ?_, fun cid => by rw [hP_id, hP_eof]; exact hct_p cid,
        by rw [hP_id, hP_cons]; exact hc_p⟩
      rw [hP_id, hiff_p cid]
      constructor
      · rintro ⟨C₀, hC₀, rfl, hw₀⟩
        refine ⟨if C₀.absId == A.absId then { C₀ with vals := A.vals.set idx v_r' } else C₀,
          List.mem_map_of_mem hC₀, ?_, ?_⟩
        · split <;> rfl
        · split <;> exact hw₀
      · rintro ⟨C, hC, rfl, hw⟩
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        refine ⟨C₀, hC₀, ?_, ?_⟩
        · split <;> rfl
        · split at hw <;> exact hw)
    he_ℓ (by rw [State.updateAbsVals, foldAbsFrac_updateAbsVals]; exact ho_ℓ)
    (fun _ _ => rfl) (fun _ _ => by rw [State.updateAbsVals, foldAbsFrac_updateAbsVals]) (fun _ _ => rfl)
    (fun ℓ' h' => ⟨fun he => hno_shr' (he ▸ .inl h'), h'⟩)
    (fun ℓ' B hB hc => by
      have hne : ℓ' ≠ ℓ := fun he => hno_shr' (he ▸ .inr ⟨B, hB, hc⟩)
      have hreq_eq : fracsReq' B.absId ℓ' = fracsReq B.absId ℓ' := by by_cases hba : B.absId = A.absId <;> simp [fracsReq', hba, hne]
      have hfp : (if ℓ' == ℓ then none else f_pool ℓ') = f_pool ℓ' := by simp [hne]
      rw [hreq_eq]; dsimp only [FracMap.add, State.updateAbsVals]; rw [hfp, foldAbsFrac_updateAbsVals]
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hba : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hnd hB₀ hA hba; subst B₀
        simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢; exact hshr_a ℓ' A hB₀ (by rwa [← hlshr_eq ℓ' hne])
      · simp only [beq_false_of_ne hba, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hshr_a ℓ' B₀ hB₀ hc))
  rw [hsb_eq]; dsimp only [State.updateAbsVals]; iframe Henv Habs' Hpool' Hsb

private theorem shrSpineOK_of_shareKeysMatch {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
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
      simp [ShrSpineOK, shrSpineOK_of_shareKeysMatch hm₀ hnb.1 hsp.1,
        shrSpineOK_of_shareKeysMatch hm₁ hnb.2 hsp.2]
  | .sum τ₀ τ₁, hnb, hsp => by
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at hnb
    cases u_shr <;> simp [ShrSpineOK] at hsp
    · cases hm with
      | left hm₀ => exact shrSpineOK_of_shareKeysMatch hm₀ hnb.1 hsp
    · cases hm with
      | right hm₁ => exact shrSpineOK_of_shareKeysMatch hm₁ hnb.2 hsp

private theorem endSharedLoan_env_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    (hsub : ↑LLBC.Iris.syncN ⊆ M) {Ω Ω' : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : NestedReorgBaseWF Ω ρ) (hia : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω') (hfresh : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ) (huniq : h.UniqueAbsIn Ω) :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      LLBC.Iris.LUpd γt M iprop(⌜NestedReorgBaseWF Ω' ρ⌝ ∗ OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext) := by
  obtain ⟨hv_no, hno_shr', hfind', hc_ne, hc_br, hno_vals'⟩ := endShrLoan_pure_facts hwf hlook hnoBor hupd huniq
  have hwf' := hwf.preserves_endSharedLoan hlook hnoBor hupd hfresh huniq (fun h => by rw [hia] at h; cases h)
    (fun hs => by rw [Hole.insideStaticAbs_of_insideAbs_false hia] at hs; cases hs)
  obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
  have hvr_ls : v_r.containsLoanShr ℓ = Bool.true := val_containsLoanShr_of_lookup_sub hvl (by simp [Val.containsLoanShr])
  have hpos : 1 ≤ v_r.countLoanShr ℓ := countLoanShr_pos_of_contains hvr_ls
  have hv_r_cnt : v_r.countLoanShr ℓ ≤ 1 := (hwf.uniqueLoanShr ℓ).1 id₀ v_r hget
  have hv_r'_eq : v_r' = valInlineShr ℓ v_r :=
    valInlineShr_eq_of_update_gen hvl (by simpa [valInlineShr, valInlineShr_of_not_contains hv_no] using hvu)
      (Nat.le_trans hv_r_cnt (by simp [Val.countLoanShr]))
  have hfind_inline : ∀ ℓ', ℓ' ≠ ℓ → (Ω.set id₀ v_r').findSharedLoanVal? ℓ' = (Ω.findSharedLoanVal? ℓ').map (valInlineShr ℓ) :=
    fun ℓ' hne => by rw [hv_r'_eq]; exact findSharedLoanVal_inline_env hwf.uniqueLoanShr (hv_r'_eq ▸ hwf'.uniqueLoanShr) hget hpos hne
  have hvr_nb : v_r.isBot = Bool.false := by
    cases hb : v_r with
    | bot _ =>
      rw [hb] at hvl; rcases Hole.ValHole.cases_head (holeToValHole h) with hh | ⟨δ₀, _, hh⟩
      · rw [hh] at hvl; cases hvl
      · rw [hh, Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
    | _ => rfl
  let Goal : IProp GF := iprop(LLBC.Iris.LUpd γt M iprop(⌜NestedReorgBaseWF (Ω.set id₀ v_r') ρ⌝ ∗
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx (Ω.set id₀ v_r') ρ S_sym_ext))
  change _ ⊢ Goal
  unfold OwnStateNestedBaseFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hExt, Hst⟩
  icases OwnStateNested.fracs_none_of_not_containsBorrowShrRes hnoBor $$ Hst with ⟨Hst, ⟨%he_ℓ, %ho_ℓ⟩⟩
  unfold OwnStateNested
  icases Hst with ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res,
      %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  have hsb_perm : (stateValSymBs (Ω.set id₀ v_r')).Perm (stateValSymBs Ω) :=
    (List.perm_append_right_iff (valAllSymBs v)).mp (by simpa [valAllSymBs] using stateValSymBs_update_env_diff hia hlook hupd)
  have hsb_nd' : (stateValSymBs (Ω.set id₀ v_r')).Nodup := hsb_perm.nodup_iff.mpr hsb_nd
  have hlin_vr : valSymBLinear v_r = Bool.true := valSymBLinear_of_stateValSymBs_nodup hsb_nd hget (vh := .here) rfl
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases (bigSepM_OwnIdEntry_loanFrac_none (ℓ := ℓ) fun id' w' hg => by
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg; split at hg
    · cases hg
    · rename_i hne; exact Bool.eq_false_iff.mpr fun hc => by
        have := countLoanShr_pos_of_contains hc; have := env_other_count_zero hwf.uniqueLoanShr hget hpos (Ne.symm hne) hg; omega) $$ Hrest with ⟨Hrest, %hfl_del_ℓ⟩
  have hfp_eq : f_pool ℓ = loanFracsEnv id₀ ℓ := by
    have h1 := hshr_e ℓ ⟨id₀, v_r, hget, hvr_ls⟩
    have h2 : foldEnvFrac Ω.env loanFracsEnv ℓ = loanFracsEnv id₀ ℓ := by
      rw [foldEnvFrac_delete loanFracsEnv hget, FracMap.add_apply, hfl_del_ℓ, optQpAdd_none_right]
    dsimp only [FracMap.add] at h1; rw [he_ℓ, ho_ℓ] at h1; simpa [optQpAdd_none_right, h2] using h1
  icases shrTokBag_extract_opt γt L S ℓ hls hcov $$ Hpool with ⟨Htok, Hpool'⟩
  ihave Htok' : optShrTok (GF := GF) γt L S ℓ (loanFracsEnv id₀ ℓ) $$ [Htok]
  · rw [← hfp_eq]; iexact Htok
  icases (OwnIdEntry_equiv id₀ v_r).mp $$ Hid with ⟨%v_llbc, %hv_root, ⟨%hvar, %hno_loc, %hρ_root⟩, Hpt, Hv⟩
  have hρ₀ : ρ.vars.lookup? (identKey id₀) = some hv_root := hρ_root hvr_nb
  have hloc_some : ∃ loc, idRtLoc? uMap bMap id₀ = some loc := by
    cases hloc : idRtLoc? uMap bMap id₀ with
    | none => have := valHasNoBorrowMutAndLoans_of_lookup (hno_loc hloc) hvl; simp [valHasNoBorrowMutAndLoans] at this
    | some loc => exact ⟨loc, rfl⟩
  obtain ⟨loc, hloc⟩ := hloc_some
  ihave Hpt₀ : (loc ↦llbc[γt] v_llbc) $$ [Hpt]; · rw [hloc]; dsimp only [optPointsToLoc]; iexact Hpt
  let fl₀' : FracMap := fun ℓ' => if ℓ' == ℓ then none else loanFracsEnv id₀ ℓ'
  let loanFracsEnv' : Ident → FracMap := fun id' => if id' == id₀ then fl₀' else loanFracsEnv id'
  ihave Hupd_val : LLBC.Iris.LUpd γt M iprop(∃ v_llbc' S_sym',
      ⌜(∀ σ, (S_sym σ).isSome = Bool.true → (S_sym' σ).isSome = Bool.true) ∧
        (∀ σ, σ ∉ valAllSymBs v_r → S_sym' σ = S_sym σ) ∧
        (∀ ℓ' w, ℓ' ≠ ℓ → Ω.findSharedLoanVal? ℓ' = some w → ∀ σ, valContainsSymB σ w = Bool.true → S_sym' σ = S_sym σ) ∧
        (UnshareSymRel instGS.adtEnv v S_sym S_sym' ∨ S_sym' = S_sym)⌝ ∗
      (loc ↦llbc[γt] v_llbc') ∗
      OwnValLoanFrac (GF := GF) γt L S ρ.vars (fracsEnv id₀) fl₀' v_r' v_llbc' hv_root S_sym' ∗
      symRawShrBagOf γt S_sym' (stateValSymBs Ω)) $$ [Htok' Hpt₀ Hv Hsb]
  · cases hin : (holeToValHole h).insideSharedValue with
    | false =>
      ihave Hunwrap : LLBC.Iris.LUpd γt M _ $$ [Htok' Hv]
      · iapply LLBC.Iris.fupd_LUpd; iapply (OwnValLoanFrac.end_top_loanShr_at_hole_sym hsub hvl hvu hin hv_r_cnt hlin_vr) $$ Htok' Hv
      imod Hunwrap with ⟨%u_in_shr, %w_own, %v_llbc', %a_l, %S_sym', ⟨%hvl_l, %hvu_l, %hsk, %hrel⟩, #Haddr_l, Hmut, Hv'⟩
      icases OwnValLoanFrac.isLLBC $$ Hv' with %hv'_llbc
      have hw_llbc : w_own.isLLBC = Bool.true := LLBC.Val.lookup_isLLBC hv'_llbc (LLBC.Val.lookup_of_update hvu_l)
      ihave Hpt_upd : LLBC.Iris.LUpd γt M (loc ↦llbc[γt] v_llbc') $$ [Hpt₀ Hmut]
      · iapply (LLBC.Iris.reorg_endSharedLoan_mut hvl_l hvu_l hw_llbc hsk.to_shareRel.sizeof_eq.symm
          (by rw [insideSharedValue_toLLBCValHole]; exact hin)) $$ Hpt₀ Hmut
      imod Hpt_upd with Hpt'
      ihave Hsb' := (symRawShrBagOf_of_unshareSymRel hrel (stateValSymBs Ω) hsb_dom) $$ Hsb
      iapply LLBC.Iris.LUpd_intro; iexists v_llbc', S_sym'; isplitl []
      · ipureintro; refine ⟨?_, ?_, ?_, .inl hrel⟩
        · intro σ hsome; cases ho : valContainsOwnedSymB σ v with
          | true => obtain ⟨_, _, _, _, h2, _⟩ := hrel.1 σ ho; simp [h2]
          | false => rw [hrel.2 σ ho]; exact hsome
        · intro σ hnot
          have hnb : valContainsOwnedSymB σ v = Bool.false := Bool.eq_false_iff.mpr fun ho =>
            hnot (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl (by simp [valContainsSymB, valContainsOwnedSymB_imp ho])))
          exact hrel.2 σ hnb
        · intro ℓ' w hne hf' σ hc
          have hnb : valContainsOwnedSymB σ v = Bool.false := by
            rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')).mp hf' with ⟨id', z', hg', hzf⟩ | ⟨B, hB, z', hzm, hzf⟩
            · by_cases hid' : id' = id₀
              · subst hid'; rw [hget] at hg'; cases hg'; exact valContainsOwnedSymB_false_of_findSharedLoan?_lookup hlin_vr hvl hin hne hzf hc
              · refine Bool.eq_false_iff.mpr fun ho => ?_
                exact nodup_stateValSymBs_disjoint_env hsb_nd hget hg' (Ne.symm hid') σ
                  (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho)))
                  (mem_valAllSymBs_of_val_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc))
            · refine Bool.eq_false_iff.mpr fun ho => ?_
              exact nodup_stateValSymBs_disjoint_env_abs hsb_nd hget hB hzm σ
                (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hvl (by simp [valContainsSymB]; exact valContainsOwnedSymB_imp ho)))
                (mem_valAllSymBs_of_val_findSharedLoan? hzf (mem_valAllSymBs_iff.mpr hc))
          exact hrel.2 σ hnb
      iframe Hpt' Hv' Hsb'
    | true =>
      icases (OwnValLoanFrac.end_subloan_at_hole hin hvl hvu hv_r_cnt) $$ Htok' Hv with ⟨%w_llbc, %v_llbc', ⟨%hvl_l, %hvu_l, %hw_llbc, _, _⟩, Hv'⟩
      ihave Hpt_upd : LLBC.Iris.LUpd γt M (loc ↦llbc[γt] v_llbc') $$ [Hpt₀]
      · iapply (LLBC.Iris.ghost_update_inside_sharedValue hvl_l hvu_l hw_llbc rfl (by rw [insideSharedValue_toLLBCValHole]; exact hin)) $$ Hpt₀
      imod Hpt_upd with Hpt'
      iapply LLBC.Iris.LUpd_intro; iexists v_llbc', S_sym; isplitl []
      · ipureintro; exact ⟨fun _ h => h, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, .inr rfl⟩
      iframe Hpt' Hv' Hsb
  imod Hupd_val with ⟨%v_llbc', %S_sym', ⟨%hsym_dom', %hsym_other, %hsym_val, %hrel_or⟩, Hpt', Hv', Hsb'⟩
  have hExt' : ExtSymCtxPin S_sym_ext S_sym' (Ω.set id₀ v_r') :=
    ExtSymCtxPin.of_update_endShr hExt hupd
      (fun σ _ hnv => Bool.eq_false_iff.mpr fun hvc => hnv (EnvStateITree.containsValsSym_of_lookup hlook (by simp [Val.containsSym, hvc])))
      (fun σ _ _ _ hnv => by
        rcases hrel_or with hrel | rfl
        · exact hrel.2 σ (Bool.eq_false_iff.mpr fun ho =>
            hnv (EnvStateITree.containsValsSym_of_lookup hlook (by simp [Val.containsSym, valContainsSym_of_valContainsSymB (valContainsOwnedSymB_imp ho)])))
        · rfl)
  have hsb_dom' : ∀ σ ∈ stateValSymBs (Ω.set id₀ v_r'), (S_sym' σ).isSome = Bool.true := fun σ hm => hsym_dom' σ (hsb_dom σ (hsb_perm.subset hm))
  have hproj_dom' : ∀ B ∈ (Ω.set id₀ v_r').abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro B hB p hp hnp
    obtain ⟨sr, hsr, hsp⟩ := hproj_dom B (by simpa [State.set] using hB) p hp hnp
    rcases hrel_or with hrel | rfl
    · by_cases hco : valContainsOwnedSymB p.symId v = Bool.true
      · obtain ⟨v_own, u_shr, shr, hS_old, hS_new, hm⟩ := hrel.1 p.symId hco
        rw [hsr] at hS_old; cases hS_old
        exact ⟨.owned v_own shr, hS_new, fun hno => shrSpineOK_of_shareKeysMatch hm hno (hsp hno)⟩
      · have hcof : valContainsOwnedSymB p.symId v = Bool.false := Bool.eq_false_iff.mpr hco
        refine ⟨sr, ?_, hsp⟩
        rw [hrel.2 p.symId hcof]; exact hsr
    · exact ⟨sr, hsr, hsp⟩
  have hedges' : HandoffEdgesWF (Ω.set id₀ v_r') edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hmem⟩⟩ := hedges e he; exact ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hmem⟩⟩
  ihave Hsb'' : symRawShrBagOf γt S_sym' (stateValSymBs (Ω.set id₀ v_r')) $$ [Hsb']; · iapply (symRawShrBagOf_perm hsb_perm.symm) $$ Hsb'
  ihave Hid' : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap bMap fracsEnv loanFracsEnv' id₀ v_r' $$ [Hpt' Hv']
  · iapply (OwnIdEntry_equiv id₀ v_r').mpr; iexists v_llbc', hv_root; isplitl []
    · ipureintro; refine ⟨?_, ?_, fun _ => hρ₀⟩
      · cases id₀ <;> simp [hloc]
      · intro hn; rw [hloc] at hn; cases hn
    isplitl [Hpt']; · rw [hloc]; dsimp only [optPointsToLoc]; iexact Hpt'
    · simp only [loanFracsEnv', beq_self_eq_true, ↓reduceIte]; iexact Hv'
  ihave Hrest' : ([∗map] id' ↦ w' ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id₀,
      OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap bMap fracsEnv loanFracsEnv' id' w') $$ [Hrest]
  · iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hg => by
      by_cases hne : id' = id₀
      · subst hne; simp [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
      · rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hg
        have hg' : Ω id' = some w' := by
          by_cases he : id₀ = id'
          · simp [he] at hg
          · exact show Iris.Std.get? Ω.env id' = some w' by simpa [he] using hg
        have hc_f := OwnIdEntry.congr_frac (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym) (ρ := ρ.vars)
          (uMap := uMap) (bMap := bMap) (fracs := fracsEnv) (fracs' := fracsEnv) (loanFracs := loanFracsEnv) (loanFracs' := loanFracsEnv')
          (id := id') (v := w') rfl (by simp [loanFracsEnv', hne])
        refine hc_f.trans ?_
        rcases hrel_or with hrel | rfl
        · refine OwnIdEntry.of_unshareSymRel hrel fun σ hmu hmv => ?_
          have hmv_r := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup (σ := σ) hvl (by simp [valContainsSymB, mem_valAllSymBs_iff.mp hmv]))
          exact nodup_stateValSymBs_disjoint_env hsb_nd hg' hget hne σ hmu hmv_r
        · exact .rfl) $$ Hrest
  ihave Henv' := (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF) (m := Ω.env) (i := id₀) (x := v_r')).2 $$ [Hid' Hrest']
  · iframe Hid' Hrest'
  ihave Habs' : OwnAbsListNested γt M L S S_sym' ρ ctx fracsReq fracsOut Ω.abs (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs]
  · rcases hrel_or with hrel | rfl
    · iapply (OwnAbsListNested.of_unshareSymRel hrel) $$ Habs
    · iexact Habs
  have hfold_e : foldEnvFrac (Ω.set id₀ v_r').env fracsEnv = foldEnvFrac Ω.env fracsEnv := by
    have hfeq : (fun id' => if id' == id₀ then fracsEnv id₀ else fracsEnv id') = fracsEnv := funext fun id' => by by_cases he : id' = id₀ <;> simp [he]
    have h1 := foldEnvFrac_set_of_some fracsEnv (fracsEnv id₀) hget (w := v_r'); rw [hfeq] at h1; exact h1.trans (foldEnvFrac_delete fracsEnv hget).symm
  have hfl_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac (Ω.set id₀ v_r').env loanFracsEnv' ℓ' = foldEnvFrac Ω.env loanFracsEnv ℓ' := fun ℓ' hne => by
    dsimp only [State.set]; rw [foldEnvFrac_set_of_some loanFracsEnv fl₀' hget, foldEnvFrac_delete loanFracsEnv hget]; simp [fl₀', FracMap.add_apply, hne]
  iapply LLBC.Iris.LUpd_intro
  iapply (endSharedLoan_finish_nested (S_sym_old := S_sym) (S_sym := S_sym') hExt' hwf hwf' hlook hnoBor hupd huniq hno_shr' hfind' hc_ne hc_br hno_vals' hfind_inline
    (by simpa [State.set] using hnd) hsb_nd' hsb_dom' hproj_dom' hedges' hls hcov hpool_res hshr_e hqt hS hval
    (fun ℓ' w hne hf' u_pl hv_s hm => ValMatchesLLBCShr.congr_symCtx (fun σ hc => (hsym_val ℓ' w hne hf' σ hc).symm) hm)
    hagree hL_ext hS_ext (by simpa [State.set] using hdag)
    (by rw [hfold_e]; exact he_ℓ) (by simpa [State.set] using ho_ℓ)
    (fun _ _ => by rw [hfold_e]) (fun _ _ => rfl) hfl_ne
    (fun ℓ' ⟨id', u', hg, hcs⟩ => by
      have hne : ℓ' ≠ ℓ := fun he => hno_shr' (he ▸ .inl ⟨id', u', hg, hcs⟩)
      refine ⟨hne, ?_⟩
      by_cases hid' : id' = id₀
      · subst hid'; rw [State.set_self] at hg; cases hg
        rcases containsLoanShr_of_val_update hvu hcs with h0 | hv_c
        · exact ⟨id', v_r, hget, h0⟩
        · exact ⟨id', v_r, hget, val_containsLoanShr_of_lookup_sub hvl (by simp [Val.containsLoanShr, hv_c])⟩
      · rw [State.set_ne _ _ hid'] at hg; exact ⟨id', u', hg, hcs⟩)
    (fun ℓ' B hB hc => by
      have hne : ℓ' ≠ ℓ := fun he => hno_shr' (he ▸ .inr ⟨B, hB, hc⟩)
      have hfp : (if ℓ' == ℓ then none else f_pool ℓ') = f_pool ℓ' := by simp [hne]
      dsimp only [FracMap.add, State.set_abs]; rw [hfold_e, hfp]; exact hshr_a ℓ' B (by simpa [State.set] using hB) hc))
  dsimp only [State.set]; iframe Henv' Habs' Hpool' Hsb''

/-- Soundness of `Reorg-End-SharedLoan` directly over `OwnStateNestedBaseFrameAt` and
    `NestedReorgBaseWF` (handling both environment-hole and abstraction-hole cases). -/
theorem reorg_endSharedLoan_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    (hsub : ↑LLBC.Iris.syncN ⊆ M)
    {Ω Ω' : State} {ρ : SemEnv Eff} {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (hfresh : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω)
    (hnoTopBsr : h.insideAbs = Bool.true → v.hasTopBorrowShrRes = Bool.false)
    (hnotTopStatic : h.insideStaticAbs Ω = Bool.true → h.insideSharedValue = Bool.true) :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      LLBC.Iris.LUpd γt M
        iprop(⌜NestedReorgBaseWF Ω' ρ⌝ ∗ OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ S_sym_ext) := by
  cases hia : h.insideAbs with
  | false => exact endSharedLoan_env_nested_sound hsub hwf hia hlook hnoBor hupd hfresh huniq
  | true =>
    exact (endSharedLoan_abs_nested_sound hwf hia hlook hnoBor hupd hfresh huniq hnoTopBsr hnotTopStatic).trans
      LLBC.Iris.fupd_LUpd

/-- WP-wrapped soundness of `applyReorgEndShrLoanITree` over `OwnStateNestedBaseFrameAt`. -/
theorem reorg_endSharedLoan_nested_wp_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {ctx : NestedResCtx GF}
    (hsub : ↑LLBC.Iris.syncN ⊆ M)
    {Ω Ω' : State} {ρ : SemEnv Eff} {R : Type} {Φ_fail : LeanDev.ITree.Iris.FailPost GF}
    {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {Φ : R → IProp GF}
    {h : Hole} {ℓ : Loan} {v : Val}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hupd : Ω.update h v = some Ω')
    (hfresh : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω)
    (hnoTopBsr : h.insideAbs = Bool.true → v.hasTopBorrowShrRes = Bool.false)
    (hnotTopStatic : h.insideStaticAbs Ω = Bool.true → h.insideSharedValue = Bool.true) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (applyReorgEndShrLoanITree Ω h k ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜NestedReorgBaseWF Ω' ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ) := by
  dsimp only [applyReorgEndShrLoanITree]
  iintro Hst Hwp
  ihave Hres := reorg_endSharedLoan_nested_sound hsub hwf hlook hnoBor hupd hfresh huniq hnoTopBsr hnotTopStatic $$ Hst
  imod Hres with ⟨%hwf', Hst'⟩
  iapply LLBC.Iris.LUpd_intro; iexists ρ; isplitl []; · ipureintro; exact hwf'
  · iframe Hst' Hwp

end EndSharedLoanNestedSound

end LeanDev.LLBCSharp.IrisWP
