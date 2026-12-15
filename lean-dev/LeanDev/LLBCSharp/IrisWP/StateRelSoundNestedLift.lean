import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift
import LeanDev.LLBCSharp.IrisWP.StateRelSound

/-!
# Stage 1b Nested Lifting of Stage 1a Non-Reborrow `StateRelITree` Rules (`StateRelSoundNestedLift`)

Companion module lifting Stage 1a non-reborrow `StateRelITree` constructors onto `NestedReorgBaseWF`
and `OwnStateNestedBaseFrameAt` (from `ReorgSoundNestedLift.lean`), without `StateNoNestedRef`,
`noPendingProjs`, or `noWaitsOn`.

Part 1 covers:
1. `NestedReorgBaseWF` preservation helpers across the 16 non-projector / env / `updateAbsVals` rules.
2. Structural (`refl`, `trans`, `congr`), `clearAbs` frame lifting, and env / hole rules
   (`anonValue`, `botCongr`, `borrowCongr`, `moveValue`, `toSymbolic`, `freshMutLoan`,
   `reborrowMutBorrow`, `freshSharedLoan`, `freshSharedBorrow`, `absEndSharedLoan`).
3. Abstraction-local `updateAbsVals` rules (`absClearValue`, `absEndDupSharedBorrow`,
   `absDeconstructPair`, `absDeconstructSum`, `absClearSymB`, `absPerm`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: `NestedReorgBaseWF` Preservation & Pure Helpers -/

section NestedStateRelWF

theorem nested_partialWF_of_stateRel {Eff : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree Eff R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (hΩ : PartialStateWF Ω_l) :
    PartialStateWF Ω_r :=
  ⟨hrel.preserves_allUniqueAbs hΩ.allUniqueAbs,
   hrel.preserves_noMixedLoans hΩ.noMixedLoans,
   hrel.preserves_uniqueSym hΩ.uniqueSym,
   hrel.preserves_uniqueLoanMut hΩ.uniqueLoanMut,
   hrel.preserves_uniqueBorrowMut hΩ.uniqueBorrowMut,
   hrel.preserves_noStackedLoanShr hΩ.noStackedLoanShr,
   hrel.preserves_envIsEnvVal hΩ.envIsEnvVal,
   hrel.preserves_sharedLoansTyped hΩ.allUniqueAbs hΩ.sharedLoansTyped⟩

theorem nestedReorgBaseWF_of_stateRel {Eff : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree Eff R} {ρ ρ' : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hrel : StateRelITree Ω_l Ω_r k_r k_l)
    (hsym : StateSymWT Ω_r ρ') (hproj : StateProjWF Ω_r)
    (hwaits : Ω_r.WaitsOnWF) (hpending : Ω_r.PendingProjWF)
    (habs : ∀ A ∈ Ω_r.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true) :
    NestedReorgBaseWF Ω_r ρ' :=
  { wf := nested_partialWF_of_stateRel hrel hwf.wf
    uniqueLoanShr := hrel.preserves_uniqueLoanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr
    loanShrClean := hrel.preserves_loanShrClean hwf.wf.allUniqueAbs hwf.loanShrClean
    envBorrowsHaveLoan := hrel.preserves_envBorrowsHaveLoan hwf.envBorrowsHaveLoan
    sharedLoansBorrowsHaveLoan := hrel.preserves_sharedLoansBorrowsHaveLoan
      hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
    symWT := hsym
    projWF := hproj
    waitsOnWF := hwaits
    pendingProjWF := hpending
    pendingProjSlotWF := hrel.preserves_pendingProjSlotWF hwf.wf.allUniqueAbs
      hwf.waitsOnWF hwf.pendingProjWF hwf.wf.uniqueBorrowMut hwf.pendingProjSlotWF
    absNoNestedRef := habs
    staticRegionsWF := hrel.preserves_staticRegionsWF hwf.staticRegionsWF }

theorem absNoNestedRef_updateAbsVals_lift {Ω : State}
    (habs : ∀ A ∈ Ω.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (absId : AbsId) (vals' : List Val)
    (hvals' : ∀ w ∈ vals', absValNoNestedRef w = Bool.true) :
    ∀ A ∈ (Ω.updateAbsVals absId vals').abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true := by
  intro A hA w hw
  simp only [State.updateAbsVals, List.mem_map] at hA
  rcases hA with ⟨B, hB, rfl⟩
  split at hw
  · exact hvals' w hw
  · exact habs B hB w hw

private theorem StateSymWT.congr_env_nonSym_lift {Eff : LeanDev.ITree.Effect}
    {Ω : State} {ρ ρ' : SemEnv Eff}
    (hwt : StateSymWT Ω ρ)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    StateSymWT Ω ρ' := by
  intro σ τ hc
  obtain ⟨hv, hlk, hty⟩ := hwt σ τ hc
  exact ⟨hv, by simpa [SemEnv.getVar, hρ σ] using hlk, hty⟩

theorem PendingProjWF.of_set_pres {Ω : State} {id : Ident} {w : Val}
    (hwf : Ω.PendingProjWF)
    (hlm : ∀ ℓ, Ω.containsLoanMut ℓ → (Ω.set id w).containsLoanMut ℓ) :
    (Ω.set id w).PendingProjWF where
  loan_ty := fun C hC ℓ τ R hp => hwf.loan_ty C hC ℓ τ R hp
  loan_borrow := fun C hC ℓ τ R hp => hwf.loan_borrow C hC ℓ τ R hp
  borrow_ty := fun C hC ℓ τ R hp => hwf.borrow_ty C hC ℓ τ R hp
  borrow_loan := fun C hC ℓ τ R hp => hlm ℓ (hwf.borrow_loan C hC ℓ τ R hp)

private theorem lookup_borrowMut_ignored_contra_lift {ℓ : Loan} {τ : Ty} {vh : ValHole} {u : Val}
    (hlook : (Val.borrowMut ℓ (.ignored τ)).lookup vh = some u)
    (hne₁ : u ≠ .borrowMut ℓ (.ignored τ)) (hne₂ : u ≠ .ignored τ) : False := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · simp [Val.lookup] at hlook; exact hne₁ hlook.symm
  · rw [Val.lookup_prepend] at hlook
    cases δ₀ <;> simp [Val.lookup] at hlook
    rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₁, _, rfl⟩
    · simp [Val.lookup] at hlook; exact hne₂ hlook.symm
    · rw [Val.lookup_prepend] at hlook; cases δ₁ <;> cases hlook

theorem PendingProjWF.of_update_nonIgnored_lift {Ω Ω' : State} {h : Hole} {u w : Val}
    (hwf : Ω.PendingProjWF) (hall : Ω.AllUniqueAbs)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hne₁ : ∀ ℓ τ, u ≠ .borrowMut ℓ (.ignored τ)) (hne₂ : ∀ τ, u ≠ .ignored τ)
    (hlm : ∀ ℓ, Ω.containsLoanMut ℓ → Ω'.containsLoanMut ℓ) :
    Ω'.PendingProjWF := by
  have hfwd : ∀ C' ∈ Ω'.abs, ∃ C ∈ Ω.abs, C.waitsOn = C'.waitsOn ∧ C.projs = C'.projs := by
    intro C' hC'
    cases hia : h.insideAbs with
    | false =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      exact ⟨C', by simpa [State.set] using hC', rfl, rfl⟩
    | true =>
      obtain ⟨absId, idx, A, _, _, _, _, _, _, _, _, rfl⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      dsimp only [State.updateAbsVals] at hC'
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      exact ⟨C, hC, by split <;> rfl, by split <;> rfl⟩
  have hbm_pres : ∀ B ∈ Ω.abs, ∀ ℓ τ, Val.borrowMut ℓ (.ignored τ) ∈ B.vals →
      ∃ B' ∈ Ω'.abs, B'.absId = B.absId ∧ B'.waitsOn = B.waitsOn ∧ B'.projs = B.projs ∧
        Val.borrowMut ℓ (.ignored τ) ∈ B'.vals := by
    intro B hB ℓ τ hmem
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
          have hzr : v_r = .borrowMut ℓ (.ignored τ) := by
            have h1 : A.vals[j]? = some (.borrowMut ℓ (.ignored τ)) := by
              rw [getElem?_pos A.vals j hj_lt, hj_eq]
            rw [hidx] at h1; exact Option.some.inj h1
          rw [hzr] at hvl
          exact lookup_borrowMut_ignored_contra_lift hvl (hne₁ ℓ τ) (hne₂ τ)
        exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt,
          by simp [List.getElem_set_ne (Ne.symm hj_ne), hj_eq]⟩
      · simp [beq_false_of_ne hBid, hmem]
  exact {
    loan_ty := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, _, hpr⟩ := hfwd C' hC'
      exact hwf.loan_ty C hC ℓ τ R (hpr ▸ hp)
    loan_borrow := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, hw, hpr⟩ := hfwd C' hC'
      obtain ⟨B, hB, hbm, hBwaits⟩ := hwf.loan_borrow C hC ℓ τ R (hpr ▸ hp)
      obtain ⟨B', hB', hid, _, _, hbm'⟩ := hbm_pres B hB ℓ τ hbm
      exact ⟨B', hB', hbm', hw ▸ hid ▸ hBwaits⟩
    borrow_ty := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, _, hpr⟩ := hfwd C' hC'
      exact hwf.borrow_ty C hC ℓ τ R (hpr ▸ hp)
    borrow_loan := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, _, hpr⟩ := hfwd C' hC'
      exact hlm ℓ (hwf.borrow_loan C hC ℓ τ R (hpr ▸ hp))
  }

theorem PendingProjWF.of_updateAbsVals {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hwf : Ω.PendingProjWF) (hall : Ω.AllUniqueAbs)
    (hA : Ω.findAbs? A.absId = some A)
    (hign : ∀ ℓ τ, Val.borrowMut ℓ (.ignored τ) ∈ A.vals → Val.borrowMut ℓ (.ignored τ) ∈ vals')
    (hlm : ∀ ℓ, Ω.containsLoanMut ℓ → (Ω.updateAbsVals A.absId vals').containsLoanMut ℓ) :
    (Ω.updateAbsVals A.absId vals').PendingProjWF := by
  have hmemA := List.mem_of_find?_eq_some hA
  exact {
    loan_ty := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      exact hwf.loan_ty C hC ℓ τ R (by split at hp <;> exact hp)
    loan_borrow := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      have hwaits : C.waitsOn = (if C.absId == A.absId then { C with vals := vals' } else C).waitsOn := by
        split <;> rfl
      have hpr : (if C.absId == A.absId then { C with vals := vals' } else C).projs = C.projs := by
        split <;> rfl
      obtain ⟨B, hB, hbm, hBwaits⟩ := hwf.loan_borrow C hC ℓ τ R (hpr ▸ hp)
      refine ⟨if B.absId == A.absId then { B with vals := vals' } else B, List.mem_map_of_mem hB, ?_, ?_⟩
      · by_cases hBid : B.absId = A.absId
        · have hBA := abs_eq_of_nodup_absId hall hB hmemA hBid; subst B
          simp only [beq_self_eq_true, ↓reduceIte]
          exact hign ℓ τ hbm
        · simp [beq_false_of_ne hBid, hbm]
      · rw [← hwaits]; by_cases hBid : B.absId = A.absId
        · simp [hBid]; rw [← hBid]; exact hBwaits
        · simp [hBid, hBwaits]
    borrow_ty := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      exact hwf.borrow_ty C hC ℓ τ R (by split at hp <;> exact hp)
    borrow_loan := fun C' hC' ℓ τ R hp => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      exact hlm ℓ (hwf.borrow_loan C hC ℓ τ R (by split at hp <;> exact hp))
  }

private theorem val_containsLoanMut_update_of_eq {v v' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (heq : u.containsLoanMut ℓ = Bool.true → w.containsLoanMut ℓ = Bool.true) :
    v.containsLoanMut ℓ = Bool.true → v'.containsLoanMut ℓ = Bool.true := by
  intro hc
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at hvl; simp [Val.update] at hvu; subst hvl hvu; exact heq hc
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hvl; simp [Val.update] at hvu; subst hvl hvu; exact heq hc
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · obtain ⟨a', ha', rfl⟩ := hvu
        simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        exact hc.elim (fun h => .inl (iha hvl ha' h)) .inr
      · obtain ⟨b', hb', rfl⟩ := hvu
        simp only [Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        exact hc.elim .inl (fun h => .inr (ihb hvl hb' h))
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hvl; simp [Val.update] at hvu; subst hvl hvu; exact heq hc
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      obtain ⟨a', ha', rfl⟩ := hvu
      simpa [Val.containsLoanMut] using ih hvl ha' (by simpa [Val.containsLoanMut] using hc)

private theorem state_containsLoanMut_update_of_imp {Ω Ω' : State} {h : Hole} {u w : Val}
    (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (heq : ∀ ℓ, u.containsLoanMut ℓ = Bool.true → w.containsLoanMut ℓ = Bool.true) :
    ∀ ℓ, Ω.containsLoanMut ℓ → Ω'.containsLoanMut ℓ := by
  intro ℓ hc
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id₀, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    rcases hc with ⟨id', z, hg, hcz⟩ | ⟨B, hB, hcz⟩
    · by_cases hid' : id' = id₀
      · subst hid'; rw [hget] at hg; cases hg
        exact .inl ⟨id', v_r', State.set_self .., val_containsLoanMut_update_of_eq hvl hvu (heq ℓ) hcz⟩
      · exact .inl ⟨id', z, by rwa [State.set_ne _ _ hid'], hcz⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hcz⟩
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hidx, _, hvl, hvu, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hA := List.mem_of_find?_eq_some hfind
    have hAid : A.absId = absId := by simpa [State.findAbs?] using List.find?_some hfind
    rcases hc with ⟨id', z, hg, hcz⟩ | ⟨B, hB, hcz⟩
    · exact .inl ⟨id', z, hg, hcz⟩
    · refine .inr ⟨if B.absId == absId then { B with vals := A.vals.set idx v_r' } else B,
        List.mem_map_of_mem hB, ?_⟩
      by_cases hBid : B.absId = absId
      · have hBA : B = A := abs_eq_of_nodup_absId hall hB hA (hBid.trans hAid.symm)
        subst B; simp only [hAid, beq_self_eq_true, ↓reduceIte]
        simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcz ⊢
        obtain ⟨z, hz, hcz'⟩ := hcz
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hz
        by_cases hj : j = idx
        · subst hj
          have hzr : z = v_r := by
            have h1 : A.vals[j]? = some z := by rw [getElem?_pos A.vals j hj_lt, hj_eq]
            rw [hidx] at h1; exact (Option.some.inj h1).symm
          subst hzr
          exact ⟨v_r', List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt, by simp⟩,
            val_containsLoanMut_update_of_eq hvl hvu (heq ℓ) hcz'⟩
        · exact ⟨z, List.mem_iff_getElem.mpr ⟨j, by simpa using hj_lt,
            by simp [List.getElem_set_ne (Ne.symm hj), hj_eq]⟩, hcz'⟩
      · simp [beq_false_of_ne hBid, hcz]

theorem stateProjWF_of_projs_preserved_sub_lift {Ω Ω' : State} (hproj : StateProjWF Ω)
    (hprojs_map : Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)))
    (hin_nd : ∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup)
    (hout_nd : ∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup)
    (hsb_sub : ∀ σ, σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω)
    (hsymB_sub : ∀ σ τ, stateContainsSymBWithTy Ω' σ τ → stateContainsSymBWithTy Ω σ τ) :
    StateProjWF Ω' := by
  have hprojs_only : Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) hprojs_map
  have mem_projs_orig : ∀ {A' : RegionAbs}, A' ∈ Ω'.abs →
      ∃ A ∈ Ω.abs, A'.absId = A.absId ∧ A'.projs = A.projs := by
    intro A' hA'
    have hmem : (A'.absId, A'.projs) ∈ Ω.abs.map (fun A => (A.absId, A.projs)) := by
      rw [← hprojs_map]; exact List.mem_map_of_mem hA'
    obtain ⟨A, hA, hpeq⟩ := List.mem_map.mp hmem
    have hpair := Prod.mk.inj hpeq
    exact ⟨A, hA, hpair.1.symm, hpair.2.symm⟩
  have hsb_type_sub : ∀ σ τ, StateSymBType Ω' σ τ → StateSymBType Ω σ τ :=
    hsymB_sub
  have hflat_regions_eq : ∀ σ,
      (Ω'.abs.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
      (Ω.abs.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
    intro σ
    have hrewrite : ∀ (As : List RegionAbs),
        (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
        ((As.map RegionAbs.projs).flatMap fun ps => (ps.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
      intro As; induction As with
      | nil => rfl
      | cons B Bs ih => simp only [List.flatMap_cons, List.map_cons, ih]
    rw [hrewrite Ω'.abs, hrewrite Ω.abs, hprojs_only]
  refine ⟨hin_nd, hout_nd, ?_, ?_, ?_, ?_, ?_⟩
  · intro A' hA' σ τ R hpb hm
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.noProjBorrowsInValSymBs A hA σ τ R (hpeq ▸ hpb) (hsb_sub σ hm)
  · intro A' hA' σ τ hst τ' R hpl
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.projLoansEqUpToRegions A hA σ τ (hsb_type_sub σ τ hst) τ' R (hpeq ▸ hpl)
  · intro A' hA' σ τ hst τ' R hpl
    obtain ⟨A, hA, _, hpeq⟩ := mem_projs_orig hA'
    exact hproj.projLoansRefRegionMatch A hA σ τ (hsb_type_sub σ τ hst) τ' R (hpeq ▸ hpl)
  · intro σ τ hst
    exact hproj.noRefInRef σ τ (hsb_type_sub σ τ hst)
  · intro σ; rw [hflat_regions_eq σ]; exact hproj.projLoanRegionsNodup σ

theorem StateProjWF.preserves_absClearSymB_lift {Ω : State} {A : RegionAbs}
    {σ : SymId} {τ : Ty} {pre suf : List Val}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.symB σ τ] ++ suf) :
    StateProjWF (Ω.updateAbsVals A.absId (pre ++ suf)) := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hsub : ∀ u ∈ pre ++ suf, u ∈ A.vals := fun u hu => by
    rw [hvals]
    rcases List.mem_append.mp hu with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  have hprojs_map : (Ω.updateAbsVals A.absId (pre ++ suf)).abs.map (fun B => (B.absId, B.projs)) =
      Ω.abs.map (fun B => (B.absId, B.projs)) := by
    dsimp only [State.updateAbsVals]; rw [List.map_map]
    exact List.map_congr_left fun B _ => by by_cases h : B.absId = A.absId <;> simp [h]
  have hmem_cases : ∀ {B' : RegionAbs}, B' ∈ (Ω.updateAbsVals A.absId (pre ++ suf)).abs →
      B' = { A with vals := pre ++ suf } ∨ B' ∈ Ω.abs := by
    intro B' hB'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases hBid : B.absId = A.absId
    · have hBA := abs_eq_of_nodup_absId hall hB hmemA hBid; subst hBA; simp
    · simp [hBid, hB]
  refine stateProjWF_of_projs_preserved_sub_lift hproj hprojs_map ?_ ?_ ?_ ?_
  · intro B' hB'
    rcases hmem_cases hB' with rfl | hB
    · have hnd := hproj.inSlotNodup A hmemA
      simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData] at hnd ⊢
      simpa [hvals, Val.activeLoansMutData] using hnd
    · exact hproj.inSlotNodup B' hB
  · intro B' hB'
    rcases hmem_cases hB' with rfl | hB
    · have hnd := hproj.outSlotNodup A hmemA
      simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData] at hnd ⊢
      simpa [hvals, Val.activeBorrowsMutData] using hnd
    · exact hproj.outSlotNodup B' hB
  · intro σ' hm
    rw [mem_stateValSymBs_iff] at hm ⊢
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩
    · exact .inl ⟨id, v, hg, hc⟩
    · rcases hmem_cases hB' with rfl | hB
      · exact .inr ⟨A, hmemA, v, hsub v hv, hc⟩
      · exact .inr ⟨B', hB, v, hv, hc⟩
  · rintro σ' τ' (⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩)
    · exact .inl ⟨id, v, hg, hc⟩
    · rcases hmem_cases hB' with rfl | hB
      · exact .inr ⟨A, hmemA, v, hsub v hv, hc⟩
      · exact .inr ⟨B', hB, v, hv, hc⟩

theorem stateContainsSymWithTy_of_updateAbsVals_lift {Ω : State} {A : RegionAbs} {vals' : List Val}
    {σ : SymId} {τ : Ty} (hc : stateContainsSymWithTy (Ω.updateAbsVals A.absId vals') σ τ) :
    stateContainsSymWithTy Ω σ τ ∨ ∃ w ∈ vals', valContainsSymWithTy w σ τ = Bool.true := by
  rcases hc with ⟨id, v, hid, hv⟩ | ⟨B, hB, w, hw, hws⟩
  · exact .inl (.inl ⟨id, v, hid, hv⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    split at hw
    · exact .inr ⟨w, hw, hws⟩
    · exact .inl (.inr ⟨B₀, hB₀, w, hw, hws⟩)

theorem NestedReorgBaseWF.preserves_clearAbs {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hempty : A.vals = [] ∧ A.projs = [])
    (hwaits : A.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω_l.abs, A.absId ∉ C.waitsOn)
    (huniq : Ω_l.UniqueAbsAt A.absId) :
    NestedReorgBaseWF (Ω_l.removeAbs A.absId) ρ := by
  refine nestedReorgBaseWF_of_stateRel hwf
    (.clearAbs (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hempty hwaits hnoWaiter huniq)
    (fun σ τ hc => ?_)
    (StateProjWF.preserves_clearAbs hwf.wf.allUniqueAbs hwf.projWF hA hempty)
    (StateRelITree.clearAbs_preserves_waitsOnWF hnoWaiter hwf.waitsOnWF)
    (StateRelITree.clearAbs_preserves_pendingProjWF hA hempty hnoWaiter huniq hwf.pendingProjWF)
    (fun B hB w hw => hwf.absNoNestedRef B (List.mem_filter.mp hB).1 w hw)
  rcases hc with ⟨id, v, hid, hv⟩ | ⟨B, hB, w, hw, hws⟩
  · exact hwf.symWT σ τ (.inl ⟨id, v, hid, hv⟩)
  · simp only [State.removeAbs, List.mem_filter] at hB
    exact hwf.symWT σ τ (.inr ⟨B, hB.1, w, hw, hws⟩)

theorem NestedReorgBaseWF.preserves_absClearValue {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hno : v.hasNoLoansOrBorrows = Bool.true) (hvals : A.vals = pre ++ [v] ++ suf)
    (huniq : Ω_l.UniqueAbsAt A.absId) :
    NestedReorgBaseWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hsub : ∀ u ∈ pre ++ suf, u ∈ A.vals := fun u hu => by
    rw [hvals]
    rcases List.mem_append.mp hu with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  have hrel : StateRelITree (E := Eff) Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf))
      (fun _ => LeanDev.ITree.ITree.ret ()) (fun _ => LeanDev.ITree.ITree.ret ()) :=
    .absClearValue hA hno hvals huniq
  refine nestedReorgBaseWF_of_stateRel hwf hrel (fun σ τ hc => ?_)
    (StateProjWF.preserves_absClearValue hwf.wf.allUniqueAbs hwf.projWF hA hno hvals)
    (hwf.waitsOnWF.updateAbsVals _ _)
    (PendingProjWF.of_updateAbsVals hwf.pendingProjWF hwf.wf.allUniqueAbs hA
      (fun ℓ τ hbm => by
        rw [hvals] at hbm
        rcases List.mem_append.mp hbm with hm | hm
        · rcases List.mem_append.mp hm with hp | hp
          · exact List.mem_append_left _ hp
          · simp only [List.mem_singleton] at hp; subst hp; simp [Val.hasNoLoansOrBorrows] at hno
        · exact List.mem_append_right _ hm)
      (fun ℓ hc => by
        have hlm' := hrel.preserves_uniqueLoanMut hwf.wf.uniqueLoanMut
        rcases hc with ⟨id, z, hg, hcz⟩ | ⟨B, hB, hcz⟩
        · exact .inl ⟨id, z, hg, hcz⟩
        · refine .inr ⟨if B.absId == A.absId then { B with vals := pre ++ suf } else B,
            List.mem_map_of_mem hB, ?_⟩
          by_cases hBid : B.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB hmemA hBid; subst B
            simp only [beq_self_eq_true, ↓reduceIte]
            simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcz ⊢
            obtain ⟨z, hz, hcz'⟩ := hcz
            rw [hvals] at hz
            rcases List.mem_append.mp hz with hm | hm
            · rcases List.mem_append.mp hm with hp | hp
              · exact ⟨z, List.mem_append_left _ hp, hcz'⟩
              · simp only [List.mem_singleton] at hp; subst hp
                have hno_lm : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.containsLoanMut ℓ = Bool.false := by
                  intro u; induction u <;> simp [Val.hasNoLoansOrBorrows, Val.containsLoanMut] <;> grind
                rw [hno_lm _ hno] at hcz'; cases hcz'
            · exact ⟨z, List.mem_append_right _ hm, hcz'⟩
          · simp [beq_false_of_ne hBid, hcz]))
    (absNoNestedRef_updateAbsVals_lift hwf.absNoNestedRef A.absId (pre ++ suf)
      fun w hw => hwf.absNoNestedRef A hmemA w (hsub w hw))
  rcases stateContainsSymWithTy_of_updateAbsVals_lift hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ τ hold
  · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, hsub w hw, hws⟩)

theorem NestedReorgBaseWF.preserves_absEndDupSharedBorrow {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
    (huniq : Ω_l.UniqueAbsAt A.absId) :
    NestedReorgBaseWF (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  refine nestedReorgBaseWF_of_stateRel hwf
    (.absEndDupSharedBorrow (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hvals hloan huniq)
    (fun σ τ hc => ?_)
    (StateProjWF.preserves_absEndDupSharedBorrow hwf.wf.allUniqueAbs hwf.projWF hA hvals)
    (hwf.waitsOnWF.updateAbsVals _ _)
    (PendingProjWF.of_updateAbsVals hwf.pendingProjWF hwf.wf.allUniqueAbs hA
      (fun ℓ' τ' hbm => by
        rw [hvals] at hbm
        rcases List.mem_append.mp hbm with hm | hs
        · rcases List.mem_append.mp hm with hp | hb
          · exact List.mem_append_left _ (List.mem_append_left _ hp)
          · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hb
            rcases hb with hb | hb <;> cases hb
        · exact List.mem_append_right _ hs)
      (fun ℓ' hc => by
        rcases hc with ⟨id, z, hg, hcz⟩ | ⟨B, hB, hcz⟩
        · exact .inl ⟨id, z, hg, hcz⟩
        · refine .inr ⟨if B.absId == A.absId then { B with vals := pre ++ [.borrowShr ℓ τ₁] ++ suf } else B,
            List.mem_map_of_mem hB, ?_⟩
          by_cases hBid : B.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB hmemA hBid; subst B
            simp only [beq_self_eq_true, ↓reduceIte]
            simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcz ⊢
            obtain ⟨z, hz, hcz'⟩ := hcz
            rw [hvals] at hz
            rcases List.mem_append.mp hz with hm | hs
            · rcases List.mem_append.mp hm with hp | hb
              · exact ⟨z, List.mem_append_left _ (List.mem_append_left _ hp), hcz'⟩
              · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hb
                rcases hb with rfl | rfl <;> simp [Val.containsLoanMut] at hcz'
            · exact ⟨z, List.mem_append_right _ hs, hcz'⟩
          · simp [beq_false_of_ne hBid, hcz]))
    (absNoNestedRef_updateAbsVals_lift hwf.absNoNestedRef _ _ fun w hw => by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with (hp | rfl) | hs
      · exact hwf.absNoNestedRef A hmemA w (by rw [hvals]; simp [hp])
      · rfl
      · exact hwf.absNoNestedRef A hmemA w (by rw [hvals]; simp [hs]))
  rcases stateContainsSymWithTy_of_updateAbsVals_lift hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ τ hold
  · simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (hp | rfl) | hs
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, by rw [hvals]; simp [hp], hws⟩)
    · simp [valContainsSymWithTy] at hws
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, by rw [hvals]; simp [hs], hws⟩)

theorem NestedReorgBaseWF.preserves_absDeconstructPair {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hno₀ : v₀.hasNoBorrows = Bool.true) (hno₁ : v₁.hasNoBorrows = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId) :
    NestedReorgBaseWF (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  refine nestedReorgBaseWF_of_stateRel hwf
    (.absDeconstructPair (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hvals hno₀ hno₁ huniq)
    (fun σ τ hc => ?_)
    (StateProjWF.preserves_absDeconstructPair hwf.wf.allUniqueAbs hwf.projWF hA hvals)
    (hwf.waitsOnWF.updateAbsVals _ _)
    (PendingProjWF.of_updateAbsVals hwf.pendingProjWF hwf.wf.allUniqueAbs hA
      (fun ℓ τ hbm => by
        rw [hvals] at hbm
        rcases List.mem_append.mp hbm with hm | hs
        · rcases List.mem_append.mp hm with hp | hb
          · exact List.mem_append_left _ (List.mem_append_left _ hp)
          · simp only [List.mem_singleton] at hb; cases hb
        · exact List.mem_append_right _ hs)
      (fun ℓ hc => by
        rcases hc with ⟨id, z, hg, hcz⟩ | ⟨B, hB, hcz⟩
        · exact .inl ⟨id, z, hg, hcz⟩
        · refine .inr ⟨if B.absId == A.absId then { B with vals := pre ++ [v₀, v₁] ++ suf } else B,
            List.mem_map_of_mem hB, ?_⟩
          by_cases hBid : B.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB hmemA hBid; subst B
            simp only [beq_self_eq_true, ↓reduceIte]
            simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcz ⊢
            obtain ⟨z, hz, hcz'⟩ := hcz
            rw [hvals] at hz
            simp only [List.mem_append, List.mem_singleton] at hz
            rcases hz with (hp | rfl) | hs
            · exact ⟨z, List.mem_append_left _ (List.mem_append_left _ hp), hcz'⟩
            · simp only [Val.containsLoanMut, Bool.or_eq_true] at hcz'
              rcases hcz' with h0 | h1
              · exact ⟨v₀, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self), h0⟩
              · exact ⟨v₁, List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)), h1⟩
            · exact ⟨z, List.mem_append_right _ hs, hcz'⟩
          · simp [beq_false_of_ne hBid, hcz]))
    (absNoNestedRef_updateAbsVals_lift hwf.absNoNestedRef _ _ fun w hw => by
      have hpair := hwf.absNoNestedRef A hmemA (.pair v₀ v₁) (by rw [hvals]; simp)
      simp only [absValNoNestedRef, Bool.and_eq_true] at hpair
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
      rcases hw with (hp | rfl | rfl) | hs
      · exact hwf.absNoNestedRef A hmemA w (by rw [hvals]; simp [hp])
      · exact hpair.1
      · exact hpair.2
      · exact hwf.absNoNestedRef A hmemA w (by rw [hvals]; simp [hs]))
  rcases stateContainsSymWithTy_of_updateAbsVals_lift hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ τ hold
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
    rcases hw with (hp | rfl | rfl) | hs
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, by rw [hvals]; simp [hp], hws⟩)
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, .pair w v₁, by rw [hvals]; simp, by simp [valContainsSymWithTy, hws]⟩)
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, .pair v₀ w, by rw [hvals]; simp, by simp [valContainsSymWithTy, hws]⟩)
    · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, by rw [hvals]; simp [hs], hws⟩)

theorem NestedReorgBaseWF.preserves_absDeconstructSum {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hw_eq : w = .left v τ ∨ w = .right v τ) (hvals : A.vals = pre ++ [w] ++ suf)
    (hno : v.hasNoBorrows = Bool.true) (huniq : Ω_l.UniqueAbsAt A.absId) :
    NestedReorgBaseWF (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  refine nestedReorgBaseWF_of_stateRel hwf
    (.absDeconstructSum (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hw_eq hvals hno huniq)
    (fun σ τ' hc => ?_)
    (StateProjWF.preserves_absDeconstructSum hwf.wf.allUniqueAbs hwf.projWF hA hw_eq hvals)
    (hwf.waitsOnWF.updateAbsVals _ _)
    (PendingProjWF.of_updateAbsVals hwf.pendingProjWF hwf.wf.allUniqueAbs hA
      (fun ℓ τ' hbm => by
        rw [hvals] at hbm
        rcases List.mem_append.mp hbm with hm | hs
        · rcases List.mem_append.mp hm with hp | hb
          · exact List.mem_append_left _ (List.mem_append_left _ hp)
          · simp only [List.mem_singleton] at hb; rcases hw_eq with rfl | rfl <;> cases hb
        · exact List.mem_append_right _ hs)
      (fun ℓ hc => by
        rcases hc with ⟨id, z, hg, hcz⟩ | ⟨B, hB, hcz⟩
        · exact .inl ⟨id, z, hg, hcz⟩
        · refine .inr ⟨if B.absId == A.absId then { B with vals := pre ++ [v] ++ suf } else B,
            List.mem_map_of_mem hB, ?_⟩
          by_cases hBid : B.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB hmemA hBid; subst B
            simp only [beq_self_eq_true, ↓reduceIte]
            simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcz ⊢
            obtain ⟨z, hz, hcz'⟩ := hcz
            rw [hvals] at hz
            simp only [List.mem_append, List.mem_singleton] at hz
            rcases hz with (hp | rfl) | hs
            · exact ⟨z, List.mem_append_left _ (List.mem_append_left _ hp), hcz'⟩
            · refine ⟨v, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self), ?_⟩
              rcases hw_eq with rfl | rfl <;> simpa [Val.containsLoanMut] using hcz'
            · exact ⟨z, List.mem_append_right _ hs, hcz'⟩
          · simp [beq_false_of_ne hBid, hcz]))
    (absNoNestedRef_updateAbsVals_lift hwf.absNoNestedRef _ _ fun u hu => by
      have hw_nn := hwf.absNoNestedRef A hmemA w (by rw [hvals]; simp)
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with (hp | rfl) | hs
      · exact hwf.absNoNestedRef A hmemA u (by rw [hvals]; simp [hp])
      · rcases hw_eq with rfl | rfl <;> simpa [absValNoNestedRef] using hw_nn
      · exact hwf.absNoNestedRef A hmemA u (by rw [hvals]; simp [hs]))
  rcases stateContainsSymWithTy_of_updateAbsVals_lift hc with hold | ⟨u, hu, hus⟩
  · exact hwf.symWT σ τ' hold
  · simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with (hp | rfl) | hs
    · exact hwf.symWT σ τ' (.inr ⟨A, hmemA, u, by rw [hvals]; simp [hp], hus⟩)
    · exact hwf.symWT σ τ' (.inr ⟨A, hmemA, w, by rw [hvals]; simp, by
        rcases hw_eq with rfl | rfl <;> simpa [valContainsSymWithTy] using hus⟩)
    · exact hwf.symWT σ τ' (.inr ⟨A, hmemA, u, by rw [hvals]; simp [hs], hus⟩)

theorem NestedReorgBaseWF.preserves_absClearSymB {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {σ : SymId} {τ : Ty} {pre suf : List Val} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.symB σ τ] ++ suf) (huniq : Ω_l.UniqueAbsAt A.absId) :
    NestedReorgBaseWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hsub : ∀ u ∈ pre ++ suf, u ∈ A.vals := fun u hu => by
    rw [hvals]
    rcases List.mem_append.mp hu with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  refine nestedReorgBaseWF_of_stateRel hwf
    (.absClearSymB (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hvals huniq)
    (fun σ' τ' hc => ?_)
    (StateProjWF.preserves_absClearSymB_lift hwf.wf.allUniqueAbs hwf.projWF hA hvals)
    (hwf.waitsOnWF.updateAbsVals _ _)
    (PendingProjWF.of_updateAbsVals hwf.pendingProjWF hwf.wf.allUniqueAbs hA
      (fun ℓ τ' hbm => by
        rw [hvals] at hbm
        rcases List.mem_append.mp hbm with hm | hm
        · rcases List.mem_append.mp hm with hp | hp
          · exact List.mem_append_left _ hp
          · simp only [List.mem_singleton] at hp; cases hp
        · exact List.mem_append_right _ hm)
      (fun ℓ hc => by
        rcases hc with ⟨id, z, hg, hcz⟩ | ⟨B, hB, hcz⟩
        · exact .inl ⟨id, z, hg, hcz⟩
        · refine .inr ⟨if B.absId == A.absId then { B with vals := pre ++ suf } else B,
            List.mem_map_of_mem hB, ?_⟩
          by_cases hBid : B.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB hmemA hBid; subst B
            simp only [beq_self_eq_true, ↓reduceIte]
            simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcz ⊢
            obtain ⟨z, hz, hcz'⟩ := hcz
            rw [hvals] at hz
            rcases List.mem_append.mp hz with hm | hm
            · rcases List.mem_append.mp hm with hp | hp
              · exact ⟨z, List.mem_append_left _ hp, hcz'⟩
              · simp only [List.mem_singleton] at hp; subst hp; simp [Val.containsLoanMut] at hcz'
            · exact ⟨z, List.mem_append_right _ hm, hcz'⟩
          · simp [beq_false_of_ne hBid, hcz]))
    (absNoNestedRef_updateAbsVals_lift hwf.absNoNestedRef A.absId (pre ++ suf)
      fun w hw => hwf.absNoNestedRef A hmemA w (hsub w hw))
  rcases stateContainsSymWithTy_of_updateAbsVals_lift hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ' τ' hold
  · exact hwf.symWT σ' τ' (.inr ⟨A, hmemA, w, hsub w hw, hws⟩)

theorem NestedReorgBaseWF.preserves_absPerm {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {vals' : List Val} {ρ ρ' : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hperm : A.vals.Perm vals') (huniq : Ω_l.UniqueAbsAt A.absId)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    NestedReorgBaseWF (Ω_l.updateAbsVals A.absId vals') ρ' := by
  have hmemA := List.mem_of_find?_eq_some hA
  refine nestedReorgBaseWF_of_stateRel hwf
    (.absPerm (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hperm huniq)
    (StateSymWT.congr_env_nonSym_lift (fun σ τ hc => ?_) hρ)
    (StateProjWF.preserves_absPerm hwf.wf.allUniqueAbs hwf.projWF hA hperm)
    (hwf.waitsOnWF.updateAbsVals _ _)
    (PendingProjWF.of_updateAbsVals hwf.pendingProjWF hwf.wf.allUniqueAbs hA
      (fun ℓ τ hbm => hperm.mem_iff.mp hbm)
      (fun ℓ hc => by
        rcases hc with ⟨id, z, hg, hcz⟩ | ⟨B, hB, hcz⟩
        · exact .inl ⟨id, z, hg, hcz⟩
        · refine .inr ⟨if B.absId == A.absId then { B with vals := vals' } else B,
            List.mem_map_of_mem hB, ?_⟩
          by_cases hBid : B.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB hmemA hBid; subst B
            simp only [beq_self_eq_true, ↓reduceIte]
            simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcz ⊢
            obtain ⟨z, hz, hcz'⟩ := hcz
            exact ⟨z, hperm.mem_iff.mp hz, hcz'⟩
          · simp [beq_false_of_ne hBid, hcz]))
    (absNoNestedRef_updateAbsVals_lift hwf.absNoNestedRef _ _
      fun w hw => hwf.absNoNestedRef A hmemA w (hperm.mem_iff.mpr hw))
  rcases stateContainsSymWithTy_of_updateAbsVals_lift hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ τ hold
  · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, hperm.mem_iff.mpr hw, hws⟩)

theorem PendingProjWF.of_abs_eq {Ω Ω' : State}
    (hwf : Ω.PendingProjWF) (habs : Ω'.abs = Ω.abs)
    (hlm : ∀ ℓ, Ω.containsLoanMut ℓ → Ω'.containsLoanMut ℓ) :
    Ω'.PendingProjWF where
  loan_ty := fun C hC ℓ τ R hp => hwf.loan_ty C (habs ▸ hC) ℓ τ R hp
  loan_borrow := fun C hC ℓ τ R hp => by
    obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow C (habs ▸ hC) ℓ τ R hp
    exact ⟨B, habs ▸ hB, hbm, hBw⟩
  borrow_ty := fun C hC ℓ τ R hp => hwf.borrow_ty C (habs ▸ hC) ℓ τ R hp
  borrow_loan := fun C hC ℓ τ R hp => hlm ℓ (hwf.borrow_loan C (habs ▸ hC) ℓ τ R hp)

theorem NestedReorgBaseWF.preserves_anonValue {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {u : Unnamed} {v : Val}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ ρ' : SemEnv Eff} (hwf : NestedReorgBaseWF Ω_l ρ) (hfresh : Ω_l (.unnamed u) = none)
    (hclear : v.isAnonClearable = Bool.true) (htr : TranslateValITree (E := Eff) Ω_l v f_v)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    NestedReorgBaseWF (Ω_l.set (.unnamed u) v) ρ' := by
  have hsym_v : ∀ σ τ, valContainsSymWithTy v σ τ = Bool.false := by
    have haux : ∀ w : Val, w.isAnonClearable = Bool.true → ∀ σ τ, valContainsSymWithTy w σ τ = Bool.false := by
      intro w hw; induction w with
      | lit _ | rawPtr _ _ _ | bot _ => simp [valContainsSymWithTy]
      | pair v₀ v₁ ih₀ ih₁ =>
        simp only [Val.isAnonClearable, Bool.and_eq_true] at hw
        intro σ τ; simp [valContainsSymWithTy, ih₀ hw.1, ih₁ hw.2]
      | left _ _ ih | right _ _ ih => exact ih hw
      | _ => simp [Val.isAnonClearable] at hw
    exact haux v hclear
  refine nestedReorgBaseWF_of_stateRel hwf
    (.anonValue (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hfresh hclear htr)
    (StateSymWT.congr_env_nonSym_lift (fun σ τ hc => ?_) hρ)
    (StateProjWF.preserves_anonValue hwf.projWF hfresh hclear)
    (hwf.waitsOnWF.set _ _)
    (PendingProjWF.of_set_pres hwf.pendingProjWF fun ℓ hc => by
      rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, hcB⟩
      · exact .inl ⟨id, w, by rwa [State.set_ne _ _ (by rintro rfl; rw [hfresh] at hg; cases hg)], hcw⟩
      · exact .inr ⟨B, hB, hcB⟩)
    (by simpa [State.set] using hwf.absNoNestedRef)
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · simp only [State.set_apply] at hid
    split at hid
    · cases hid; simp [hsym_v σ τ] at hw
    · exact hwf.symWT σ τ (.inl ⟨id, w, hid, hw⟩)
  · exact hwf.symWT σ τ (.inr ⟨A, hA, w, hw, hws⟩)

theorem NestedReorgBaseWF.preserves_botCongr {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω_r : State} {h : Hole} {τ₁ τ₂ : Ty} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hlook : Ω_l.lookup h = some (.bot τ₁))
    (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
    (heq : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l)
    (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false) :
    NestedReorgBaseWF Ω_r ρ := by
  refine nestedReorgBaseWF_of_stateRel hwf
    (.botCongr (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hupd heq huniq hnotInBor)
    (fun σ τ hc => ?_)
    (StateProjWF.preserves_botCongr hwf.wf.allUniqueAbs hwf.projWF hlook hupd heq)
    (hwf.waitsOnWF.of_update hupd)
    (PendingProjWF.of_update_nonIgnored_lift hwf.pendingProjWF hwf.wf.allUniqueAbs hlook hupd
      (fun _ _ => by simp) (fun _ => by simp)
      (state_containsLoanMut_update_of_imp hwf.wf.allUniqueAbs hlook hupd (fun _ hc => by simp [Val.containsLoanMut] at hc)))
    (absNoNestedRef_of_update hwf.wf.allUniqueAbs hupd hwf.absNoNestedRef
      fun _ => ⟨rfl, fun u hu hpi => by rw [hlook] at hu; cases hu; cases hpi⟩)
  rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hbot
  · exact hwf.symWT σ τ hold
  · simp [valContainsSymWithTy] at hbot

theorem NestedReorgBaseWF.preserves_borrowCongr {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
      (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
    (hlook : Ω_l.lookup h = some v₁) (hupd : Ω_l.update h v₂ = some Ω_r)
    (heq : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l)
    (hnotInBor : h.insideAbs = Bool.true → valHoleHasBorrowMut (holeToValHole h) = Bool.false) :
    NestedReorgBaseWF Ω_r ρ := by
  refine nestedReorgBaseWF_of_stateRel hwf
    (.borrowCongr (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hv hlook hupd heq huniq hnotInBor)
    (fun σ τ hc => ?_)
    (StateProjWF.preserves_borrowCongr hwf.wf.allUniqueAbs hwf.projWF hv hlook hupd heq)
    (hwf.waitsOnWF.of_update hupd)
    (PendingProjWF.of_update_nonIgnored_lift hwf.pendingProjWF hwf.wf.allUniqueAbs hlook hupd
      (fun _ _ => by rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
      (fun _ => by rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
      (state_containsLoanMut_update_of_imp hwf.wf.allUniqueAbs hlook hupd (fun _ hc => by
        rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [Val.containsLoanMut] at hc)))
    (absNoNestedRef_of_update hwf.wf.allUniqueAbs hupd hwf.absNoNestedRef fun _ =>
      ⟨by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl,
       fun u hu hpi => by
         rw [hlook] at hu; cases hu
         rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases hpi⟩)
  rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hbor
  · exact hwf.symWT σ τ hold
  · rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [valContainsSymWithTy] at hbor

private theorem val_containsLoanMut_update_drop {a a' u w : Val} {vh : ValHole} {ℓ' : Loan}
    (ha_l : a.lookup vh = some u) (ha_u : a.update vh w = some a')
    (hca : a.containsLoanMut ℓ' = Bool.true) (hcu : u.containsLoanMut ℓ' = Bool.false) :
    a'.containsLoanMut ℓ' = Bool.true := by
  induction a generalizing vh a' with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · simp [Val.lookup] at ha_l; subst ha_l; rw [hca] at hcu; cases hcu
    · rw [Val.lookup_prepend] at ha_l; cases δ₀ <;> cases ha_l
  | pair x y ihx ihy =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at ha_l; subst ha_l; rw [hca] at hcu; cases hcu
    · rw [Val.lookup_prepend] at ha_l; rw [Val.update_prepend] at ha_u
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at ha_l ha_u <;> try contradiction
      · obtain ⟨x', hx', rfl⟩ := ha_u
        simp only [Val.containsLoanMut, Bool.or_eq_true] at hca ⊢
        exact hca.elim (fun h => .inl (ihx ha_l hx' h)) .inr
      · obtain ⟨y', hy', rfl⟩ := ha_u
        simp only [Val.containsLoanMut, Bool.or_eq_true] at hca ⊢
        exact hca.elim .inl (fun h => .inr (ihy ha_l hy' h))
  | left x _ ih | right x _ ih | borrowMut _ x ih | loanShr _ x ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at ha_l; subst ha_l; rw [hca] at hcu; cases hcu
    · rw [Val.lookup_prepend] at ha_l; rw [Val.update_prepend] at ha_u
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none,
        Option.map_eq_some_iff] at ha_l ha_u <;> try contradiction
      obtain ⟨x', hx', rfl⟩ := ha_u
      simpa [Val.containsLoanMut] using ih ha_l hx' (by simpa [Val.containsLoanMut] using hca)

theorem NestedReorgBaseWF.preserves_moveValue {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ ρ' : SemEnv Eff} (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω_l.update h (.bot τ) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (hnotBot : v.isBot = Bool.false) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    NestedReorgBaseWF (Ω₁.set (.unnamed u) v) ρ' := by
  obtain ⟨id₀, v_r, v_r', _, hget₀, hvl, hvu, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hpend : ((Ω_l.set id₀ v_r').set (.unnamed u) v).PendingProjWF := by
    refine PendingProjWF.of_abs_eq hwf.pendingProjWF (by simp [State.set]) fun ℓ' hc => ?_
    rcases hc with ⟨id', z, hg', hcz⟩ | ⟨B, hB, hcB⟩
    · by_cases hid' : id' = id₀
      · subst hid'; rw [hget₀] at hg'; cases hg'
        by_cases hvc : v.containsLoanMut ℓ' = Bool.true
        · exact .inl ⟨.unnamed u, v, State.set_self .., hvc⟩
        · have hne_u : id' ≠ .unnamed u := by
            rintro rfl; rw [State.set_self] at hfresh; cases hfresh
          exact .inl ⟨id', v_r', by rw [State.set_ne _ _ hne_u, State.set_self],
            val_containsLoanMut_update_drop hvl hvu hcz (Bool.eq_false_iff.mpr hvc)⟩
      · have hne_u : id' ≠ .unnamed u := by
          rintro rfl
          have h1 : (Ω_l.set id₀ v_r') (.unnamed u) = Ω_l (.unnamed u) := State.set_ne _ _ hid'
          rw [hfresh] at h1; rw [← h1] at hg'; cases hg'
        exact .inl ⟨id', z, by rw [State.set_ne _ _ hne_u, State.set_ne _ _ hid']; exact hg', hcz⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hcB⟩
  refine nestedReorgBaseWF_of_stateRel hwf
    (.moveValue (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hnoOuterLoan hnotInBor hnotInAbs
      hupd hfresh he hsize hnotBot hty)
    (StateSymWT.congr_env_nonSym_lift (fun σ τ' hc => ?_) hρ)
    (StateProjWF.preserves_moveValue hwf.wf.allUniqueAbs hwf.projWF hlook hnotInAbs hupd hfresh)
    ((hwf.waitsOnWF.of_update hupd).set _ _) hpend
    (by simpa [State.set] using hwf.absNoNestedRef)
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · simp only [State.set_apply] at hid; split at hid
    · cases hid; exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hlook hw)
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd
          (.inl ⟨id, w, by simpa [State.set_apply] using hid, hw⟩) with hold | hbot
      · exact hwf.symWT σ τ' hold
      · simp [valContainsSymWithTy] at hbot
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inr ⟨A, hA, w, hw, hws⟩) with hold | hbot
    · exact hwf.symWT σ τ' hold
    · simp [valContainsSymWithTy] at hbot

theorem NestedReorgBaseWF.preserves_toSymbolic {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ₀ : SymId} {τ : Ty}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ : SemEnv Eff} {hv : DataVal} (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ₀) (hupd : Ω_l.update h (.sym σ₀ τ) = some Ω_r)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ) (huniq : h.UniqueAbsIn Ω_l)
    (hval_ty : DataValHasTy hv (eraseTyData τ)) :
    NestedReorgBaseWF Ω_r (ρ.setVar (.sym σ₀) hv) := by
  have hv_no_ign : (∀ ℓ τ', v ≠ .borrowMut ℓ (.ignored τ')) ∧ (∀ τ', v ≠ .ignored τ') := by
    constructor
    · intro ℓ τ' heq; subst heq; simp [Val.isPlainVal] at hplain
    · intro τ' heq; subst heq; simp [Val.isPlainVal] at hplain
  have hv_no_lm : ∀ ℓ, v.containsLoanMut ℓ = Bool.false := by
    have haux : ∀ w : Val, w.isPlainVal = Bool.true → ∀ ℓ, w.containsLoanMut ℓ = Bool.false := by
      intro w hw ℓ; induction w with
      | lit _ | rawPtr _ _ _ | sym _ _ => rfl
      | left _ _ ih | right _ _ ih => exact ih hw
      | pair _ _ ih₀ ih₁ =>
        simp only [Val.isPlainVal, Bool.and_eq_true] at hw
        simp [Val.containsLoanMut, ih₀ hw.1, ih₁ hw.2]
      | _ => simp [Val.isPlainVal] at hw
    exact haux v hplain
  refine nestedReorgBaseWF_of_stateRel hwf
    (.toSymbolic (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hplain hfresh hupd he hsize hty huniq)
    (fun σ' τ' hc => ?_)
    (StateProjWF.preserves_toSymbolic hwf.wf.allUniqueAbs hwf.projWF hlook hplain hfresh hupd hty)
    (hwf.waitsOnWF.of_update hupd)
    (PendingProjWF.of_update_nonIgnored_lift hwf.pendingProjWF hwf.wf.allUniqueAbs hlook hupd
      hv_no_ign.1 hv_no_ign.2
      (state_containsLoanMut_update_of_imp hwf.wf.allUniqueAbs hlook hupd fun ℓ hc => by
        rw [hv_no_lm ℓ] at hc; cases hc))
    (absNoNestedRef_of_update hwf.wf.allUniqueAbs hupd hwf.absNoNestedRef
      fun _ => ⟨rfl, fun _ _ _ => rfl⟩)
  rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hsym
  · have hcs : Ω_l.containsSym σ' := by
      rcases hold with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
      · exact .inl ⟨id, w, hid, containsSym_of_valContainsSymWithTy hw⟩
      · exact .inr ⟨A, hA, (Bool.or_eq_true _ _).mpr
          (.inl (List.any_eq_true.mpr ⟨w, hw, containsSym_of_valContainsSymWithTy hws⟩))⟩
    have hne : σ' ≠ σ₀ := fun heq => by subst heq; exact hfresh hcs
    have hkne : VarKey.sym σ' ≠ VarKey.sym σ₀ := fun heq => hne (VarKey.sym.inj heq)
    simp only [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hkne, ↓reduceIte]
    exact hwf.symWT σ' τ' hold
  · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hsym
    rcases hsym with ⟨rfl, rfl⟩
    exact ⟨hv, by simp [SemEnv.getVar, SemEnv.setVar], hval_ty⟩

theorem NestedReorgBaseWF.preserves_freshMutLoan {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ ρ' : SemEnv Eff} (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (hnotInShr : h.insideSharedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ) (hhasAddr : h.hasLLBCAddr = Bool.true)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    NestedReorgBaseWF (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ' := by
  obtain ⟨id₀, v_r, v_r', _, hget₀, hvl, hvu, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hpend : ((Ω_l.set id₀ v_r').set (.unnamed u) (.borrowMut ℓ v)).PendingProjWF := by
    refine PendingProjWF.of_abs_eq hwf.pendingProjWF (by simp [State.set]) fun ℓ' hc => ?_
    rcases hc with ⟨id', z, hg', hcz⟩ | ⟨B, hB, hcB⟩
    · by_cases hid' : id' = id₀
      · subst hid'; rw [hget₀] at hg'; cases hg'
        by_cases hvc : v.containsLoanMut ℓ' = Bool.true
        · exact .inl ⟨.unnamed u, .borrowMut ℓ v, State.set_self .., by simp [Val.containsLoanMut, hvc]⟩
        · have hne_u : id' ≠ .unnamed u := by
            rintro rfl; rw [State.set_self] at hfreshAnon; cases hfreshAnon
          exact .inl ⟨id', v_r', by rw [State.set_ne _ _ hne_u, State.set_self],
            val_containsLoanMut_update_drop hvl hvu hcz (Bool.eq_false_iff.mpr hvc)⟩
      · have hne_u : id' ≠ .unnamed u := by
          rintro rfl
          have h1 : (Ω_l.set id₀ v_r') (.unnamed u) = Ω_l (.unnamed u) := State.set_ne _ _ hid'
          rw [hfreshAnon] at h1; rw [← h1] at hg'; cases hg'
        exact .inl ⟨id', z, by rw [State.set_ne _ _ hne_u, State.set_ne _ _ hid']; exact hg', hcz⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hcB⟩
  refine nestedReorgBaseWF_of_stateRel hwf
    (.freshMutLoan (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hfreshLoan hupd hfreshAnon he hsize
      hnotInShr hnotInAbs hty hhasAddr)
    (StateSymWT.congr_env_nonSym_lift (fun σ τ' hc => ?_) hρ)
    (StateProjWF.preserves_freshMutLoan hwf.wf.allUniqueAbs hwf.projWF hlook hnotInAbs hupd hfreshAnon)
    ((hwf.waitsOnWF.of_update hupd).set _ _) hpend
    (by simpa [State.set] using hwf.absNoNestedRef)
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · simp only [State.set_apply] at hid; split at hid
    · cases hid; exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hlook hw)
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd
          (.inl ⟨id, w, by simpa [State.set_apply] using hid, hw⟩) with hold | hlm
      · exact hwf.symWT σ τ' hold
      · simp [valContainsSymWithTy] at hlm
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inr ⟨A, hA, w, hw, hws⟩) with hold | hlm
    · exact hwf.symWT σ τ' hold
    · simp [valContainsSymWithTy] at hlm

theorem NestedReorgBaseWF.preserves_freshSharedLoan {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w) (huniq : h.UniqueAbsIn Ω_l)
    (hnotStepShr : ∀ h', h ≠ .step h' .loanShr) (hcan : v.canTakeImmBor = Bool.true)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hhasAddr : h.hasLLBCAddr = Bool.true) :
    NestedReorgBaseWF Ω_r ρ := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  refine nestedReorgBaseWF_of_stateRel hwf
    (.freshSharedLoan (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hfreshLoan hupd hnotLoanShr huniq
      hnotStepShr hcan hnotInShr hnotInAbs hhasAddr)
    (fun σ τ hc => ?_)
    (StateProjWF.preserves_freshSharedLoan hwf.wf.allUniqueAbs hwf.projWF hlook hupd)
    (hwf.waitsOnWF.of_update hupd)
    (PendingProjWF.of_abs_eq hwf.pendingProjWF (by simp [State.set])
      (state_containsLoanMut_update_of_imp hwf.wf.allUniqueAbs hlook hupd fun ℓ' hc => by
        simpa [Val.containsLoanMut] using hc))
    (by simpa [State.set] using hwf.absNoNestedRef)
  rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hls
  · exact hwf.symWT σ τ hold
  · exact hwf.symWT σ τ (stateContainsSymWithTy_of_lookup hlook hls)

theorem NestedReorgBaseWF.preserves_reborrowMutBorrow {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ ρ' : SemEnv Eff} (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hnotInShr : h.insideSharedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    NestedReorgBaseWF (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) ρ' := by
  obtain ⟨id₀, v_r, v_r', _, hget₀, hvl, hvu, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hnotInAbs hlook hupd
  have hlm₁ : ∀ ℓ', Ω_l.containsLoanMut ℓ' → (Ω_l.set id₀ v_r').containsLoanMut ℓ' :=
    state_containsLoanMut_update_of_imp hwf.wf.allUniqueAbs hlook hupd fun ℓ' hc => by
      simpa [Val.containsLoanMut] using hc
  have hpend : ((Ω_l.set id₀ v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).PendingProjWF := by
    refine PendingProjWF.of_abs_eq hwf.pendingProjWF (by simp [State.set]) fun ℓ' hc => ?_
    rcases hlm₁ ℓ' hc with ⟨id', z, hg', hcz⟩ | ⟨B, hB, hcB⟩
    · have hne_u : id' ≠ .unnamed u := by
        rintro rfl; rw [hfreshAnon] at hg'; cases hg'
      exact .inl ⟨id', z, by rw [State.set_ne _ _ hne_u]; exact hg', hcz⟩
    · exact .inr ⟨B, by simpa [State.set] using hB, hcB⟩
  refine nestedReorgBaseWF_of_stateRel hwf
    (.reborrowMutBorrow (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hfreshLoan hupd hfreshAnon he
      hsize huniq hty hnotInShr hnotInAbs)
    (StateSymWT.congr_env_nonSym_lift (fun σ τ' hc => ?_) hρ)
    (StateProjWF.preserves_reborrowMutBorrow hwf.wf.allUniqueAbs hwf.projWF hlook hnotInAbs hupd hfreshAnon)
    ((hwf.waitsOnWF.of_update hupd).set _ _) hpend
    (by simpa [State.set] using hwf.absNoNestedRef)
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · simp only [State.set_apply] at hid; split at hid
    · cases hid; simp [valContainsSymWithTy] at hw
    · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd
          (.inl ⟨id, w, by simpa [State.set_apply] using hid, hw⟩) with hold | hbm
      · exact hwf.symWT σ τ' hold
      · exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hlook hbm)
  · rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd (.inr ⟨A, hA, w, hw, hws⟩) with hold | hbm
    · exact hwf.symWT σ τ' hold
    · exact hwf.symWT σ τ' (stateContainsSymWithTy_of_lookup hlook hbm)

theorem NestedReorgBaseWF.preserves_freshSharedBorrow {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ ρ' : SemEnv Eff} (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v)) (hfresh : Ω_l (.unnamed u) = none)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v) (hty : EqUpToRegions v.ty τ)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    NestedReorgBaseWF (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) ρ' := by
  refine nestedReorgBaseWF_of_stateRel hwf
    (.freshSharedBorrow (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hlook hfresh he hty)
    (StateSymWT.congr_env_nonSym_lift (fun σ τ' hc => ?_) hρ)
    (StateProjWF.preserves_freshSharedBorrow hwf.projWF hfresh)
    (hwf.waitsOnWF.set _ _)
    (PendingProjWF.of_set_pres hwf.pendingProjWF fun ℓ' hc => by
      rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, hcB⟩
      · exact .inl ⟨id, w, by rwa [State.set_ne _ _ (by rintro rfl; rw [hfresh] at hg; cases hg)], hcw⟩
      · exact .inr ⟨B, hB, hcB⟩)
    (by simpa [State.set] using hwf.absNoNestedRef)
  rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
  · simp only [State.set_apply] at hid; split at hid
    · cases hid; simp [valContainsSymWithTy] at hw
    · exact hwf.symWT σ τ' (.inl ⟨id, w, hid, hw⟩)
  · exact hwf.symWT σ τ' (.inr ⟨A, hA, w, hw, hws⟩)

private theorem val_isShrDropVal_proj_props {v : Val} (h : v.isShrDropVal = Bool.true) :
    v.activeLoansMutData = [] ∧ v.activeBorrowsMutData = [] ∧
      valAllSymBs v = [] ∧ (∀ σ τ, valContainsSymBWithTy v σ τ = Bool.false) := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ | borrowShr _ _ =>
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isShrDropVal, Bool.and_eq_true] at h
    obtain ⟨hm₀, hb₀, hs₀, ht₀⟩ := ih₀ h.1
    obtain ⟨hm₁, hb₁, hs₁, ht₁⟩ := ih₁ h.2
    exact ⟨by simp [Val.activeLoansMutData, hm₀, hm₁],
      by simp [Val.activeBorrowsMutData, hb₀, hb₁],
      by simp [valAllSymBs, hs₀, hs₁],
      fun σ τ => by simp [valContainsSymBWithTy, ht₀ σ τ, ht₁ σ τ]⟩
  | left _ _ ih | right _ _ ih =>
    obtain ⟨hm, hb, hs, ht⟩ := ih h
    exact ⟨hm, hb, hs, fun σ τ => ht σ τ⟩
  | loanShr _ _ | loanMut _ _ | borrowMut _ _ | borrowRes _ _ | symB _ _ =>
    simp [Val.isShrDropVal] at h

theorem NestedReorgBaseWF.preserves_absEndSharedLoanDrop {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {v : Val} {pre suf : List Val} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.loanShr ℓ v] ++ suf)
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ) (hdrop : v.isShrDropVal = Bool.true)
    (hfreshLoan : (Ω_l.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hborHasLoan : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → Ω_l.containsLoanShr ℓ') :
    NestedReorgBaseWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hsub : ∀ u ∈ pre ++ suf, u ∈ A.vals := fun u hu => by
    rw [hvals]
    rcases List.mem_append.mp hu with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  obtain ⟨hdrop_lm, hdrop_bm, hdrop_sb, hdrop_sbt⟩ := val_isShrDropVal_proj_props hdrop
  have hproj' : StateProjWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) := by
    refine hwf.projWF.preserves_updateAbsVals hwf.wf.allUniqueAbs hA ?_ ?_ ?_ ?_
    · have hnd := hwf.projWF.inSlotNodup A hmemA
      simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData] at hnd ⊢
      simpa [hvals, Val.activeLoansMutData, hdrop_lm] using hnd
    · have hnd := hwf.projWF.outSlotNodup A hmemA
      simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData] at hnd ⊢
      simpa [hvals, Val.activeBorrowsMutData, hdrop_bm] using hnd
    · intro σ hm
      simp only [List.mem_flatMap] at hm ⊢
      obtain ⟨w, hw, hσ⟩ := hm
      exact ⟨w, hsub w hw, hσ⟩
    · intro σ τ
      constructor
      · rintro ⟨w, hw, hcw⟩
        exact ⟨w, hsub w hw, hcw⟩
      · rintro ⟨w, hw, hcw⟩
        rw [hvals] at hw
        rcases List.mem_append.mp hw with hm | hs
        · rcases List.mem_append.mp hm with hp | hp
          · exact ⟨w, List.mem_append_left _ hp, hcw⟩
          · simp only [List.mem_singleton] at hp; subst hp
            simp [valContainsSymBWithTy, hdrop_sbt] at hcw
        · exact ⟨w, List.mem_append_right _ hs, hcw⟩
  refine nestedReorgBaseWF_of_stateRel hwf
    (.absEndSharedLoanDrop (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ())
      hA hvals hnoBor hdrop hfreshLoan huniq hborHasLoan)
    (fun σ τ hc => ?_)
    hproj'
    (hwf.waitsOnWF.updateAbsVals _ _)
    (PendingProjWF.of_updateAbsVals hwf.pendingProjWF hwf.wf.allUniqueAbs hA
      (fun ℓ' τ hbm => by
        rw [hvals] at hbm
        rcases List.mem_append.mp hbm with hm | hs
        · rcases List.mem_append.mp hm with hp | hp
          · exact List.mem_append_left _ hp
          · simp at hp
        · exact List.mem_append_right _ hs)
      (fun ℓ' hc => by
        rcases hc with ⟨id, z, hg, hcz⟩ | ⟨B, hB, hcz⟩
        · exact .inl ⟨id, z, hg, hcz⟩
        · refine .inr ⟨if B.absId == A.absId then { B with vals := pre ++ suf } else B,
            List.mem_map_of_mem hB, ?_⟩
          by_cases hBid : B.absId = A.absId
          · have hBA := abs_eq_of_nodup_absId hwf.wf.allUniqueAbs hB hmemA hBid; subst B
            simp only [beq_self_eq_true, ↓reduceIte]
            simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcz ⊢
            obtain ⟨z, hz, hcz'⟩ := hcz
            rw [hvals] at hz
            rcases List.mem_append.mp hz with hm | hs
            · rcases List.mem_append.mp hm with hp | hp
              · exact ⟨z, List.mem_append_left _ hp, hcz'⟩
              · simp only [List.mem_singleton] at hp; subst hp
                simp [Val.containsLoanMut, Val.isShrDropVal_containsLoanMut_false hdrop] at hcz'
            · exact ⟨z, List.mem_append_right _ hs, hcz'⟩
          · simp [beq_false_of_ne hBid, hcz]))
    (absNoNestedRef_updateAbsVals_lift hwf.absNoNestedRef A.absId (pre ++ suf)
      fun w hw => hwf.absNoNestedRef A hmemA w (hsub w hw))
  rcases stateContainsSymWithTy_of_updateAbsVals_lift hc with hold | ⟨w, hw, hws⟩
  · exact hwf.symWT σ τ hold
  · exact hwf.symWT σ τ (.inr ⟨A, hmemA, w, hsub w hw, hws⟩)

theorem NestedReorgBaseWF.preserves_absEndSharedLoan {Eff : LeanDev.ITree.Effect}
    {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hinAbs : h.insideAbs = Bool.true)
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ) (hupd : Ω_l.update h v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ) (huniq : h.UniqueAbsIn Ω_l)
    (hnoTopBsr : v.hasTopBorrowShrRes = Bool.false)
    (hnotTopStatic : h.insideStaticAbs Ω_l = Bool.true → h.insideSharedValue = Bool.true) :
    NestedReorgBaseWF Ω_r ρ := by
  refine nestedReorgBaseWF_of_stateRel hwf
    (.absEndSharedLoan (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ())
      hinAbs hlook hnoBor hupd hfreshLoan huniq hnoTopBsr hnotTopStatic)
    (fun σ τ hc => ?_)
    (StateProjWF.preserves_endSharedLoan hwf.wf.allUniqueAbs hwf.projWF hlook hupd)
    (hwf.waitsOnWF.of_update hupd)
    (PendingProjWF.of_update_nonIgnored_lift hwf.pendingProjWF hwf.wf.allUniqueAbs hlook hupd
      (fun _ _ => by simp) (fun _ => by simp)
      (state_containsLoanMut_update_of_imp hwf.wf.allUniqueAbs hlook hupd fun ℓ' hc => by
        simpa [Val.containsLoanMut] using hc))
    (absNoNestedRef_of_update hwf.wf.allUniqueAbs hupd hwf.absNoNestedRef fun hia => ⟨by
      obtain ⟨_, idx, A, v_r, _, _, hfind, hidx, _, hvl, _, _⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      have hnr := absValNoNestedRef_of_lookup
        (hwf.absNoNestedRef A (List.mem_of_find?_eq_some hfind) v_r (List.mem_of_getElem? hidx)) hvl
      simpa [absValNoNestedRef] using hnr,
      fun u hu hok => by rw [hlook] at hu; cases hu; simpa [absBorrowMutPayloadOK] using hok⟩)
  rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc with hold | hv
  · exact hwf.symWT σ τ hold
  · exact hwf.symWT σ τ (stateContainsSymWithTy_of_lookup hlook (by simpa [valContainsSymWithTy] using hv))

end NestedStateRelWF

/-! ## Section 2: `OwnStateNested` Building Blocks, Structural Rules, & `updateAbsVals` Lifting -/

section NestedOwnStateHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem updateAbsVals_dag_lift {GF : BundledGFunctors}
    {Ω : State} {ctx : NestedResCtx GF} {aid : AbsId} {vals' : List Val}
    (hdag : ∀ P ∈ Ω.abs,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers) :
    ∀ P ∈ (Ω.updateAbsVals aid vals').abs,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔
        ∃ C ∈ (Ω.updateAbsVals aid vals').abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers := by
  intro P hP
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
  have hP_id : (if P₀.absId == aid then { P₀ with vals := vals' } else P₀).absId = P₀.absId := by
    split <;> rfl
  have hP_eo : (if P₀.absId == aid then { P₀ with vals := vals' } else P₀).edgeOutTys = P₀.edgeOutTys := by
    split <;> rfl
  have hP_eof : ∀ cid, (if P₀.absId == aid then { P₀ with vals := vals' } else P₀).edgeOutTysFor cid =
      P₀.edgeOutTysFor cid := fun cid => by
    dsimp only [RegionAbs.edgeOutTysFor]; rw [hP_eo]
  have hP_cons : (if P₀.absId == aid then { P₀ with vals := vals' } else P₀).consumers = P₀.consumers := by
    dsimp only [RegionAbs.consumers]; rw [hP_eo]
  obtain ⟨hnd_p, hiff_p, hct_p, hc_p⟩ := hdag P₀ hP₀
  refine ⟨by rwa [hP_id], fun cid => ?_, fun cid => by rw [hP_id, hP_eof]; exact hct_p cid,
    by rw [hP_id, hP_cons]; exact hc_p⟩
  rw [hP_id, hiff_p cid]
  constructor
  · rintro ⟨C₀, hC₀, rfl, hw₀⟩
    refine ⟨if C₀.absId == aid then { C₀ with vals := vals' } else C₀, List.mem_map_of_mem hC₀, ?_, ?_⟩
    · split <;> rfl
    · split <;> exact hw₀
  · rintro ⟨C, hC, rfl, hw⟩
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    refine ⟨C₀, hC₀, ?_, ?_⟩
    · split <;> rfl
    · split at hw <;> exact hw

theorem OwnStateNested_extract_pure_lift {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜(Ω.abs.map RegionAbs.absId).Nodup ∧
        (stateValSymBs Ω).Nodup ∧
        (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
        (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
          ∃ sr, S_sym p.symId = some sr ∧
            (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
        ls_pool.Nodup ∧
        (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
        (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
        (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
          FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
            foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
        (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
          optQpLe (fracsAbsReq A.absId ℓ)
            (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ)) ∧
        (∀ ℓ q, qTargets ℓ = some q →
          Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧
          FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q) ∧
        (∀ ℓ, (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
          (S ℓ).isSome = Bool.true) ∧
        (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
          ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
            ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
        ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
        (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
          Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
        (∀ ℓ us, S_ext ℓ = some us → (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us) ∧
        (∀ P ∈ Ω.abs,
          (ctx.consumers P.absId).Nodup ∧
          (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
          (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
          ctx.consumers P.absId = P.consumers)⌝ ∗
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨%hp, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  isplitl []; · ipureintro; exact hp
  iexists edges
  isplitl []; · ipureintro; exact ⟨hp, hedges⟩
  iframe Henv Habs Hpool Hsb

private theorem valContainsSym_of_valContainsSymB_lift {σ : SymId} :
    ∀ (v : Val), valContainsSymB σ v = Bool.true → v.containsSym σ = Bool.true := by
  intro v; induction v with
  | symB σ' _ => intro h; simpa [valContainsSymB, Val.containsSym] using h
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h; simp only [valContainsSymB, Bool.or_eq_true] at h
    simp only [Val.containsSym, Bool.or_eq_true]
    exact h.elim (fun h0 => .inl (ih₀ h0)) (fun h1 => .inr (ih₁ h1))
  | left v' _ ih | right v' _ ih | borrowMut _ v' ih | loanShr _ v' ih => exact ih
  | _ => intro h; simp [valContainsSymB] at h

theorem OwnStateNested_congr_symCtx_lift {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff}
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → S_sym' σ = S_sym σ) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym' uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_nd, ?_, ?_, hls, hcov, hpool_res, hshr_e, hshr_a, hqt, hS, ?_, hagree, hL_ext, hS_ext⟩, hedges⟩
    · intro σ hm; rw [hsym σ fun hf => hf (mem_stateValSymBs_imp_containsSym hm)]; exact hsb_dom σ hm
    · intro A hA p hp hnp
      rw [hsym p.symId fun hf => hf (.inr ⟨A, hA, (Bool.or_eq_true _ _).mpr
        (.inr (List.any_eq_true.mpr ⟨p, hp, by
          cases p <;> simp_all [AbsProj.containsSym, AbsProj.isPending, AbsProj.isPendingProjLoans,
            AbsProj.isPendingProjBorrows, AbsProj.symId]⟩))⟩)]
      exact hproj_dom A hA p hp hnp
    · intro ℓ v_shr hf
      obtain ⟨u_pl, hv_s, hSℓ, hno, hvm⟩ := hval ℓ v_shr hf
      exact ⟨u_pl, hv_s, hSℓ, hno, hvm.congr_symCtx fun σ hcs =>
        (hsym σ (not_freshSym_of_findSharedLoanVal? hf (valContainsSym_of_valContainsSymB_lift v_shr hcs))).symm⟩
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_symCtx fun σ hcs => (hsym σ fun hf => hf (.inl ⟨id, v, hget, hcs⟩)).symm) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsListNested.congr_symCtx fun A hA σ hcs =>
      hsym σ fun hf => hf (.inr ⟨A, hA, (Bool.or_eq_true _ _).mpr (.inr hcs)⟩)) $$ Habs
  isplitl [Hpool]; · iexact Hpool
  · iapply (symRawShrBagOf_congr_symCtx fun σ hm =>
      hsym σ fun hf => hf (mem_stateValSymBs_imp_containsSym hm)) $$ Hsb

private theorem OwnAbsListNested_frac_none {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    {ℓ : Loan} (hno : ∀ A ∈ abs, A.containsBorrowShrRes ℓ = Bool.false) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf ∗
        ⌜foldAbsFrac abs fracsOut ℓ = none⌝ := by
  induction abs with
  | nil =>
    dsimp only [OwnAbsListNested, foldAbsFrac]; iintro H; isplitl [H]; · iexact H
    · ipureintro; rfl
  | cons A rest ih =>
    dsimp only [OwnAbsListNested]
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨HA, Hrest⟩
    icases OwnAbsEntryNested.extract_dom $$ HA with ⟨HA, ⟨_, %hf⟩⟩
    have hnone_A : fracsOut A.absId ℓ = none := by
      cases h : fracsOut A.absId ℓ with
      | none => rfl
      | some q =>
        have h1 : (fracsOut A.absId ℓ).isSome = Bool.true := by rw [h]; rfl
        rw [hf ℓ, RegionAbs.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false
          (hno A List.mem_cons_self)] at h1
        cases h1
    ihave Hrest0 : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut rest
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ∗ ⌜foldAbsFrac rest fracsOut ℓ = none⌝ $$ [Hrest]
    · iapply (ih fun B hB => hno B (List.mem_cons_of_mem _ hB))
      dsimp only [OwnAbsListNested]; iexact Hrest
    icases Hrest0 with ⟨Hrest0, %hfold⟩
    isplitr []
    · dsimp only [OwnAbsListNested]; iapply BI.BigSepL.bigSepL_cons.mpr; isplitl [HA]; · iexact HA
      · iexact Hrest0
    · ipureintro; dsimp only [foldAbsFrac] at hfold ⊢
      simp [FracMap.add, hnone_A, hfold, optQpAdd]

theorem OwnStateNested_fracs_none_lift {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ∗
      ⌜foldEnvFrac Ω.env fracsEnv ℓ = none ∧ foldAbsFrac Ω.abs fracsAbsOut ℓ = none⌝ := by
  have hno_env : ∀ id v, Iris.Std.PartialMap.get? (M := StateF) Ω.env id = some v →
      v.containsBorrowShrRes ℓ = Bool.false := fun id v hget => by
    cases h : v.containsBorrowShrRes ℓ with
    | false => rfl
    | true => exact absurd (Or.inl ⟨id, v, hget, h⟩) hno
  have hno_abs : ∀ A ∈ Ω.abs, A.containsBorrowShrRes ℓ = Bool.false := fun A hA => by
    cases h : A.containsBorrowShrRes ℓ with
    | false => rfl
    | true => exact absurd (Or.inr ⟨A, hA, h⟩) hno
  dsimp only [OwnStateNested]
  iintro ⟨%edges, %hp, Henv, Habs, Hpool, Hsb⟩
  icases bigSepM_OwnIdEntry_frac_none hno_env $$ Henv with ⟨Henv', %he⟩
  icases (OwnAbsListNested_frac_none (fracsReq := fracsAbsReq) (fracsOut := fracsAbsOut) hno_abs) $$ Habs with
    ⟨Habs', %ha⟩
  isplitr []
  · iexists edges; isplitl []; · ipureintro; exact hp
    iframe Henv' Habs' Hpool Hsb
  · ipureintro; exact ⟨he, ha⟩

theorem OwnStateNested_loanFracs_none_lift {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {ℓ : Loan}
    (hno : ¬ ∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ∗
      ⌜foldEnvFrac Ω.env loanFracsEnv ℓ = none⌝ := by
  have hno_env : ∀ id v, Iris.Std.PartialMap.get? (M := StateF) Ω.env id = some v →
      v.containsLoanShr ℓ = Bool.false := fun id v hget => by
    cases h : v.containsLoanShr ℓ with
    | false => rfl
    | true => exact absurd ⟨id, v, hget, h⟩ hno
  dsimp only [OwnStateNested]
  iintro ⟨%edges, %hp, Henv, Habs, Hpool, Hsb⟩
  icases bigSepM_OwnIdEntry_loanFrac_none hno_env $$ Henv with ⟨Henv', %he⟩
  isplitr []
  · iexists edges; isplitl []; · ipureintro; exact hp
    iframe Henv' Habs Hpool Hsb
  · ipureintro; exact he

theorem OwnStateNested_insert_id_sym_lift {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap uMap' : Unnamed → Option LLBC.Unnamed} {bMap bMap' : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_pool' qTargets : FracMap} {ls_pool ls_pool' : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {id : Ident} {w : Val} {f_w fl_w : FracMap}
    (hnone : Ω id = none)
    (hsb_nd' : (stateValSymBs (Ω.set id w)).Nodup)
    (hsb_some' : ∀ σ ∈ stateValSymBs (Ω.set id w), (S_sym' σ).isSome = Bool.true)
    (hproj_some' : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧
        (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hsym_env' : ∀ id' u', Ω id' = some u' → ∀ σ, u'.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hsym_abs' : ∀ A ∈ Ω.abs, ∀ σ, A.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hu_eq : ∀ u', id ≠ .unnamed u' → Ω (.unnamed u') ≠ none → uMap' u' = uMap u')
    (hb_eq : ∀ x', id ≠ .var x' → Ω (.var x') ≠ none → bMap' x' = bMap x')
    (hls' : ls_pool'.Nodup)
    (hcov' : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool')
    (hpool_res' : ∀ ℓ, (Ω.set id w).containsLoanShr ℓ → optFracIsPos (f_pool' ℓ))
    (hshr_e' : ∀ ℓ, (∃ id' u', (Ω.set id w) id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
      foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then fl_w else loanFracsEnv id') ℓ)
    (hshr_a' : ∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
          (fun id' => if id' == id then f_w else fracsEnv id'))
          (foldAbsFrac Ω.abs fracsAbsOut)) ℓ))
    (hqt' : ∀ ℓ q, qTargets ℓ = some q →
      (Ω.set id w).containsBorrowShrRes ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q)
    (hS' : ∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
      (S ℓ).isSome = Bool.true)
    (hval' : ∀ ℓ v_shr, (Ω.set id w).findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym')
    (hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set id w) ρ.vars S)
    (hL_ext_w : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (shrTokBag γt L S f_pool ls_pool -∗ |={M}=> shrTokBag γt L S f_pool' ls_pool') -∗
      symRawShrBagOf γt S_sym' (valAllSymBs w) -∗
      OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id') id w -∗
      |={M}=> OwnStateNested γt M L S S_sym' uMap' bMap' ctx
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id')
        fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨⟨%hnd, _, _, _, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩ Hpool_fupd Hsb_w Hw
  have hedges' : HandoffEdgesWF (Ω.set id w) edges := fun e he => hedges e he
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.set id w).containsLoan ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
      ¬ (Ω.set id w).containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
    obtain ⟨hw_nshr, hw_nmut⟩ := hL_ext_w ℓ ℓ_pl hLe
    refine ⟨?_, ?_, ?_, heqL⟩
    · rcases hcl with ⟨id', u', hg, hc⟩ | hA
      · have hne : id' ≠ id := fun heq => by subst heq; rw [hnone] at hg; cases hg
        exact .inl ⟨id', u', by rw [State.set_apply]; simp [hne, hg], hc⟩
      · exact .inr hA
    · rintro (⟨id', u', hg, hcs⟩ | hA)
      · rw [State.set_apply] at hg; split at hg
        · cases hg; rw [hw_nshr] at hcs; cases hcs
        · exact hnshr (.inl ⟨id', u', hg, hcs⟩)
      · exact hnshr (.inr hA)
    · rintro (⟨id', u', hg, hcm⟩ | hA)
      · rw [State.set_apply] at hg; split at hg
        · cases hg; rw [hw_nmut] at hcm; cases hcm
        · exact hnmut (.inl ⟨id', u', hg, hcm⟩)
      · exact hnmut (.inr hA)
  ihave Hp' := Hpool_fupd $$ Hpool
  imod Hp' with Hpool'
  imodintro
  iexists edges
  isplitl []
  · ipureintro
    exact ⟨⟨hnd, hsb_nd', hsb_some', hproj_some', hls', hcov', hpool_res', hshr_e', hshr_a', hqt',
      hS', hval', hagree', hL_ext', hS_ext, hdag⟩, hedges'⟩
  dsimp only [State.set]
  isplitl [Hw Henv]
  · iapply (BI.BigSepM.bigSepM_insert (M := StateF) hnone).2
    isplitl [Hw]; · iexact Hw
    · have hmono : ∀ {id' u'},
          Iris.Std.PartialMap.get? (M := StateF) Ω.env id' = some u' →
          OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' := by
        intro id' u' hget'
        have hne : id ≠ id' := fun heq => by
          subst heq
          have hn : Iris.Std.PartialMap.get? (M := StateF) Ω.env id = none := hnone
          rw [hn] at hget'; cases hget'
        have hbne : (id' == id) = Bool.false := beq_false_of_ne (fun h => hne h.symm)
        have h1 := OwnIdEntry.congr_uMap (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
          (ρ := ρ.vars) (bMap := bMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
          (id := id') (v := u') (uMap' := uMap')
          fun u heq => by subst heq; exact hu_eq u hne (fun hn => by
            have hn' : Iris.Std.PartialMap.get? (M := StateF) Ω.env (.unnamed u) = none := hn
            rw [hn'] at hget'; cases hget')
        have h2 := OwnIdEntry.congr_bMap (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
          (ρ := ρ.vars) (uMap := uMap') (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
          (id := id') (v := u') (bMap' := bMap')
          fun x heq => by subst heq; exact hb_eq x hne (fun hn => by
            have hn' : Iris.Std.PartialMap.get? (M := StateF) Ω.env (.var x) = none := hn
            rw [hn'] at hget'; cases hget')
        have h3 := OwnIdEntry.congr_frac (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
          (ρ := ρ.vars) (uMap := uMap') (bMap := bMap') (id := id') (v := u')
          (fracs := fracsEnv) (fracs' := fun id' => if id' == id then f_w else fracsEnv id')
          (loanFracs := loanFracsEnv) (loanFracs' := fun id' => if id' == id then fl_w else loanFracsEnv id')
          (by change (if (id' == id) = true then f_w else fracsEnv id') = _; rw [hbne]; rfl)
          (by change (if (id' == id) = true then fl_w else loanFracsEnv id') = _; rw [hbne]; rfl)
        have h4 := OwnIdEntry.congr_symCtx (GF := GF) (γt := γt) (L := L) (S := S)
          (ρ := ρ.vars) (uMap := uMap') (bMap := bMap')
          (fracsEnv := fun id' => if id' == id then f_w else fracsEnv id')
          (loanFracsEnv := fun id' => if id' == id then fl_w else loanFracsEnv id')
          (id := id') (v := u') (S_sym' := S_sym')
          fun σ hcs => (hsym_env' id' u' hget' σ hcs).symm
        exact ((h1.trans h2).trans h3).trans h4
      iapply (BI.BigSepM.bigSepM_mono hmono) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsListNested.congr_symCtx fun A hA σ hcs =>
      hsym_abs' A hA σ ((Bool.or_eq_true _ _).mpr (.inr hcs))) $$ Habs
  isplitl [Hpool']; · iexact Hpool'
  · have hsb_perm : (stateValSymBs { Ω with
        env := Iris.Std.PartialMap.insert (M := StateF) Ω.env id w }).Perm
        (valAllSymBs w ++ stateValSymBs Ω) := by
      dsimp only [stateValSymBs]
      rw [← List.append_assoc]
      exact List.Perm.append_right _ (stateEnvSymBs_insert hnone)
    iapply ((symRawShrBagOf_append _ _).2.trans (symRawShrBagOf_perm hsb_perm.symm).1)
    isplitl [Hsb_w]; · iexact Hsb_w
    · iapply (symRawShrBagOf_congr_symCtx fun σ hmem => by
        rcases mem_stateValSymBs_imp_containsSym hmem with ⟨id', u', hg', hcs'⟩ | ⟨A, hA, hcs'⟩
        · exact hsym_env' id' u' hg' σ hcs'
        · exact hsym_abs' A hA σ hcs') $$ Hsb

  -- `insert_id_lift` helper `Hsb_w`:
  -- fixed below

theorem OwnStateNested_insert_id_lift {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap uMap' : Unnamed → Option LLBC.Unnamed} {bMap bMap' : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_pool' qTargets : FracMap} {ls_pool ls_pool' : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {id : Ident} {w : Val} {f_w fl_w : FracMap}
    (hnone : Ω id = none)
    (hval_sym : valAllSymBs w = [] := by rfl)
    (hu_eq : ∀ u', id ≠ .unnamed u' → Ω (.unnamed u') ≠ none → uMap' u' = uMap u')
    (hb_eq : ∀ x', id ≠ .var x' → Ω (.var x') ≠ none → bMap' x' = bMap x')
    (hls' : ls_pool'.Nodup)
    (hcov' : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool')
    (hpool_res' : ∀ ℓ, (Ω.set id w).containsLoanShr ℓ → optFracIsPos (f_pool' ℓ))
    (hshr_e' : ∀ ℓ, (∃ id' u', (Ω.set id w) id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
      foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then fl_w else loanFracsEnv id') ℓ)
    (hshr_a' : ∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
          (fun id' => if id' == id then f_w else fracsEnv id'))
          (foldAbsFrac Ω.abs fracsAbsOut)) ℓ))
    (hqt' : ∀ ℓ q, qTargets ℓ = some q →
      (Ω.set id w).containsBorrowShrRes ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q)
    (hS' : ∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
      (S ℓ).isSome = Bool.true)
    (hval' : ∀ ℓ v_shr, (Ω.set id w).findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym)
    (hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set id w) ρ.vars S)
    (hL_ext_w : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (shrTokBag γt L S f_pool ls_pool -∗ |={M}=> shrTokBag γt L S f_pool' ls_pool') -∗
      OwnIdEntry γt L S S_sym ρ.vars uMap' bMap'
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id') id w -∗
      |={M}=> OwnStateNested γt M L S S_sym uMap' bMap' ctx
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id')
        fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ := by
  iintro Hst Hpool_fupd Hw
  icases OwnStateNested_extract_pure_lift $$ Hst with ⟨⟨_, %hsb_nd, %hsb_some, %hproj_some, _⟩, Hst⟩
  have hperm : (stateValSymBs (Ω.set id w)).Perm (stateValSymBs Ω) := by
    dsimp only [State.set, stateValSymBs]
    have h1 := stateEnvSymBs_insert (v := w) hnone
    rw [hval_sym, List.nil_append] at h1
    exact List.Perm.append_right _ h1
  ihave Hsb_w : symRawShrBagOf (GF := GF) γt S_sym (valAllSymBs w) $$ []
  · rw [hval_sym]; simp [symRawShrBagOf]; ipureintro; trivial
  iapply (OwnStateNested_insert_id_sym_lift hnone (hperm.nodup_iff.mpr hsb_nd)
    (fun σ hm => hsb_some σ (hperm.subset hm)) hproj_some (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    hu_eq hb_eq hls' hcov' hpool_res' hshr_e' hshr_a' hqt' hS' hval' hagree' hL_ext_w) $$
    Hst Hpool_fupd Hsb_w Hw

theorem OwnStateNested_focus_id_update_sym_acc_lift {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {id : Ident} {v : Val}
    (hget : Ω id = some v) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v ∗
        symRawShrBagOf γt S_sym (valAllSymBs v) ∗
        (∀ (w : Val) (S_sym' : SymCtx) (f_w fl_w : FracMap)
           (uMap' : Unnamed → Option LLBC.Unnamed) (bMap' : Var → Option PL.BlockId)
           (f_pool' : FracMap) (ls_pool' : List Loan),
          ⌜(stateValSymBs (Ω.set id w)).Nodup ∧
           (∀ σ ∈ stateValSymBs (Ω.set id w), (S_sym' σ).isSome = Bool.true) ∧
           (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
             ∃ sr, S_sym' p.symId = some sr ∧
               (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
           (∀ id' u', id' ≠ id → Ω id' = some u' → ∀ σ, u'.containsSym σ = Bool.true → S_sym' σ = S_sym σ) ∧
           (∀ A ∈ Ω.abs, ∀ σ, A.containsSym σ = Bool.true → S_sym' σ = S_sym σ) ∧
           (∀ u', id ≠ .unnamed u' → Ω (.unnamed u') ≠ none → uMap' u' = uMap u') ∧
           (∀ x', id ≠ .var x' → Ω (.var x') ≠ none → bMap' x' = bMap x') ∧
           ls_pool'.Nodup ∧
           (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool') ∧
           (∀ ℓ, (Ω.set id w).containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
           (∀ ℓ, (∃ id' u', (Ω.set id w) id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) →
             FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
               (fun id' => if id' == id then f_w else fracsEnv id'))
               (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
             foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then fl_w else loanFracsEnv id') ℓ) ∧
           (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
             optQpLe (fracsAbsReq A.absId ℓ)
               (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
                 (fun id' => if id' == id then f_w else fracsEnv id'))
                 (foldAbsFrac Ω.abs fracsAbsOut)) ℓ)) ∧
           (∀ ℓ q, qTargets ℓ = some q →
             (Ω.set id w).containsBorrowShrRes ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
             FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
               (fun id' => if id' == id then f_w else fracsEnv id'))
               (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q) ∧
           (∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
               (fun id' => if id' == id then f_w else fracsEnv id'))
               (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
             (S ℓ).isSome = Bool.true) ∧
           (∀ ℓ v_shr, (Ω.set id w).findSharedLoanVal? ℓ = some v_shr →
             ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
               ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym') ∧
           ShrCtxLocalEvalAgree qTargets (Ω.set id w) ρ.vars S ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
             (Ω.set id w).containsLoan ℓ ∧ w.containsLoanShr ℓ = Bool.false ∧
               w.containsLoanMut ℓ = Bool.false)⌝ -∗
          (shrTokBag γt L S f_pool ls_pool -∗ |={M}=> shrTokBag γt L S f_pool' ls_pool') -∗
          symRawShrBagOf γt S_sym' (valAllSymBs w) -∗
          OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id') id w -∗
          |={M}=> OwnStateNested γt M L S S_sym' uMap' bMap' ctx
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id')
            fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ)) := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨⟨%hnd, _, _, _, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  have hsb_split' : (stateValSymBs Ω).Perm
      (valAllSymBs v ++ (stateEnvSymBs (Iris.Std.PartialMap.delete (M := StateF) Ω.env id) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs))) := by
    dsimp only [stateValSymBs]; rw [← List.append_assoc]
    exact List.Perm.append_right _ (stateEnvSymBs_delete hget)
  icases (symRawShrBagOf_perm hsb_split' |>.trans (symRawShrBagOf_append _ _)).mp $$ Hsb with
    ⟨Hsb_v, Hsb_rem⟩
  isplitl [Hid]; · iexact Hid
  isplitl [Hsb_v]; · iexact Hsb_v
  iintro %w %S_sym' %f_w %fl_w %uMap' %bMap' %f_pool' %ls_pool' %hp Hpool_fupd Hsb_w Hw
  rcases hp with ⟨hsb_nd', hsb_some', hproj_some', hsym_env', hsym_abs', hu_eq, hb_eq, hls', hcov',
    hpool_res', hshr_e', hshr_a', hqt', hS', hval', hagree', hL_ext_w⟩
  have hedges' : HandoffEdgesWF (Ω.set id w) edges := fun e he => hedges e he
  ihave Hp' := Hpool_fupd $$ Hpool
  imod Hp' with Hpool'
  imodintro
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_nd', hsb_some', hproj_some', hls', hcov', hpool_res', hshr_e', hshr_a', hqt',
      hS', hval', hagree', fun ℓ ℓ_pl hLe => ?_, hS_ext, hdag⟩, hedges'⟩
    obtain ⟨_, hnls, hnlm, hLℓ⟩ := hL_ext ℓ ℓ_pl hLe
    obtain ⟨hcl', hwnls, hwnlm⟩ := hL_ext_w ℓ ℓ_pl hLe
    refine ⟨hcl', fun hc => ?_, fun hc => ?_, hLℓ⟩
    · rcases hc with ⟨id', u', hg', hcs⟩ | ⟨B, hB, hcB⟩
      · by_cases hid' : id' = id
        · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [hwnls] at hcs; cases hcs
        · rw [State.set_ne _ _ hid'] at hg'; exact hnls (.inl ⟨id', u', hg', hcs⟩)
      · exact hnls (.inr ⟨B, hB, hcB⟩)
    · rcases hc with ⟨id', u', hg', hcm⟩ | ⟨B, hB, hcB⟩
      · by_cases hid' : id' = id
        · subst hid'; rw [State.set_self] at hg'; cases hg'; rw [hwnlm] at hcm; cases hcm
        · rw [State.set_ne _ _ hid'] at hg'; exact hnlm (.inl ⟨id', u', hg', hcm⟩)
      · exact hnlm (.inr ⟨B, hB, hcB⟩)
  dsimp only [State.set]
  isplitl [Hw Hrest]
  · iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
    isplitl [Hw]; · iexact Hw
    · have hmono : ∀ {id' u'},
          Iris.Std.PartialMap.get? (M := StateF)
            (Iris.Std.PartialMap.delete (M := StateF) Ω.env id) id' = some u' →
          OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' := by
        intro id' u' hdel
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne
          have hne' : id ≠ id' := hne
          have hget' : Ω id' = some u' := hdel
          have h1 := OwnIdEntry.congr_uMap (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
            (ρ := ρ.vars) (bMap := bMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
            (id := id') (v := u') (uMap' := uMap')
            fun u heq => by subst heq; exact hu_eq u hne' (by simp [hget'])
          have h2 := OwnIdEntry.congr_bMap (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
            (ρ := ρ.vars) (uMap := uMap') (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
            (id := id') (v := u') (bMap' := bMap')
            fun x heq => by subst heq; exact hb_eq x hne' (by simp [hget'])
          have hbne : (id' == id) = Bool.false := beq_false_of_ne (fun h => hne h.symm)
          have h3 := OwnIdEntry.congr_frac (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
            (ρ := ρ.vars) (uMap := uMap') (bMap := bMap') (id := id') (v := u')
            (fracs := fracsEnv) (fracs' := fun id' => if id' == id then f_w else fracsEnv id')
            (loanFracs := loanFracsEnv) (loanFracs' := fun id' => if id' == id then fl_w else loanFracsEnv id')
            (by change (if (id' == id) = true then f_w else fracsEnv id') = _; rw [hbne]; rfl)
            (by change (if (id' == id) = true then fl_w else loanFracsEnv id') = _; rw [hbne]; rfl)
          have h4 := OwnIdEntry.congr_symCtx (GF := GF) (γt := γt) (L := L) (S := S)
            (ρ := ρ.vars) (uMap := uMap') (bMap := bMap')
            (fracsEnv := fun id' => if id' == id then f_w else fracsEnv id')
            (loanFracsEnv := fun id' => if id' == id then fl_w else loanFracsEnv id')
            (id := id') (v := u') (S_sym' := S_sym')
            fun σ hcs => (hsym_env' id' u' (fun h => hne h.symm) hget' σ hcs).symm
          exact ((h1.trans h2).trans h3).trans h4
      iapply (BI.BigSepM.bigSepM_mono hmono) $$ Hrest
  isplitl [Habs]
  · iapply (OwnAbsListNested.congr_symCtx fun A hA σ hcs =>
      hsym_abs' A hA σ ((Bool.or_eq_true _ _).mpr (.inr hcs))) $$ Habs
  isplitl [Hpool']; · iexact Hpool'
  · have hsb_perm' : (stateValSymBs { Ω with
        env := Iris.Std.PartialMap.insert (M := StateF) Ω.env id w }).Perm
        (valAllSymBs w ++ (stateEnvSymBs (Iris.Std.PartialMap.delete (M := StateF) Ω.env id) ++
          Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs))) := by
      dsimp only [stateValSymBs]
      rw [← List.append_assoc]
      exact List.Perm.append_right _ stateEnvSymBs_insert_delete
    iapply ((symRawShrBagOf_append _ _).2.trans (symRawShrBagOf_perm hsb_perm'.symm).1)
    isplitl [Hsb_w]; · iexact Hsb_w
    · iapply (symRawShrBagOf_congr_symCtx fun σ hmem => by
        rw [List.mem_append] at hmem
        rcases hmem with hm_env | hm_abs
        · rw [mem_stateEnvSymBs_iff] at hm_env
          rcases hm_env with ⟨id', u', hdel, hcs'⟩
          rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel
          split at hdel
          · cases hdel
          · rename_i hne
            exact hsym_env' id' u' (fun h => hne h.symm) hdel σ
              (valContainsSym_of_valContainsSymB_lift u' hcs')
        · rw [List.mem_flatMap] at hm_abs
          rcases hm_abs with ⟨A, hA, hw'⟩
          rw [List.mem_flatMap] at hw'
          rcases hw' with ⟨u', hu', hcs'⟩
          exact hsym_abs' A hA σ ((Bool.or_eq_true _ _).mpr
            (.inl (List.any_eq_true.mpr ⟨u', hu',
              valContainsSym_of_valContainsSymB_lift u' (mem_valAllSymBs_iff.mp hcs')⟩)))) $$ Hsb_rem

end NestedOwnStateHelpers

/-! ## Section 3: Structural, `clearAbs`, & `updateAbsVals` Lifting onto `OwnStateNestedBaseFrameAt` -/

section NestedStructuralAndAbsVals

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem stateRel_refl_nested_sound {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω : State} {ρ : SemEnv Eff} {k : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF} {S_sym_ext : SymCtx}
    (hwf : NestedReorgBaseWF Ω ρ) :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ) Φ -∗
      LUpd γt M iprop(∃ ρ', ⌜NestedReorgBaseWF Ω ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ) := by
  unfold LUpd
  iintro Hfr Hwp Hth; imodintro; isplitl [Hth]; · iexact Hth
  iexists ρ; isplitl []; · ipureintro; exact hwf
  · iframe Hfr Hwp

theorem stateRel_trans_nested_sound {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω₀ Ω₁ Ω₂ : State} {ρ : SemEnv Eff} {k₀ k₁ k₂ : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF} {S_sym_ext : SymCtx}
    (hwf : NestedReorgBaseWF Ω₀ ρ)
    (ih₀₁ : ∀ ρ₀, NestedReorgBaseWF Ω₀ ρ₀ →
      OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω₀ ρ₀ S_sym_ext -∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k₀ ρ₀) Φ -∗
        LUpd γt M iprop(∃ ρ₁, ⌜NestedReorgBaseWF Ω₁ ρ₁⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω₁ ρ₁ S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k₁ ρ₁) Φ))
    (ih₁₂ : ∀ ρ₁, NestedReorgBaseWF Ω₁ ρ₁ →
      OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω₁ ρ₁ S_sym_ext -∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k₁ ρ₁) Φ -∗
        LUpd γt M iprop(∃ ρ₂, ⌜NestedReorgBaseWF Ω₂ ρ₂⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω₂ ρ₂ S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k₂ ρ₂) Φ)) :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k₀ ρ) Φ -∗
      LUpd γt M iprop(∃ ρ₂, ⌜NestedReorgBaseWF Ω₂ ρ₂⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω₂ ρ₂ S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k₂ ρ₂) Φ) := by
  unfold LUpd
  iintro Hfr Hwp Hth
  have h1 := ih₀₁ ρ hwf
  unfold LUpd at h1
  imod h1 $$ Hfr Hwp Hth with ⟨Hth, %ρ₁, %hwf₁, Hfr₁, Hwp₁⟩
  have h2 := ih₁₂ ρ₁ hwf₁
  unfold LUpd at h2
  iapply h2 $$ Hfr₁ Hwp₁ Hth

theorem stateRel_congr_nested_sound {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {k_r k_l k_l' : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF} {S_sym_ext : SymCtx}
    (heq : ∀ ρ', k_l' ρ' = k_l ρ')
    (ih : OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_l ρ) Φ -∗
      LUpd γt M iprop(∃ ρ', ⌜NestedReorgBaseWF Ω_r ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ)) :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_l' ρ) Φ -∗
      LUpd γt M iprop(∃ ρ', ⌜NestedReorgBaseWF Ω_r ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ) := by
  rw [heq ρ]; exact ih

theorem stateRel_clearAbs_nested_frame_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hA : Ω_l.findAbs? A.absId = some A) (hempty : A.vals = [] ∧ A.projs = [])
    (hwaits : A.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω_l.abs, A.absId ∉ C.waitsOn)
    (huniq : Ω_l.UniqueAbsAt A.absId) {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF (Ω_l.removeAbs A.absId) ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx (Ω_l.removeAbs A.absId) ρ S_sym_ext := by
  have hmem := List.mem_of_find?_eq_some hA
  have hwf' := hwf.preserves_clearAbs hA hempty hwaits hnoWaiter huniq
  have hA_no_br : ∀ ℓ, A.containsBorrowShrRes ℓ = Bool.false := fun ℓ => by
    simp [RegionAbs.containsBorrowShrRes, hempty.1]
  have hA_no_ls : ∀ ℓ, A.containsLoanShr ℓ = Bool.false := fun ℓ => by
    simp [RegionAbs.containsLoanShr, hempty.1]
  iintro Hframe
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov,
        %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  have hall : Ω_l.AllUniqueAbs := hnd
  have hedges' : HandoffEdgesWF (Ω_l.removeAbs A.absId) edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hPw⟩⟩ := hedges e he
    have hPne : P.absId ≠ A.absId := fun heq => hnoWaiter C hC (heq ▸ hPid ▸ hPw)
    have hCne : C.absId ≠ A.absId := fun heq => by
      have hCA := eq_of_find?_of_countP_le_one hA huniq hC (beq_iff_eq.mpr heq)
      subst hCA; rw [hwaits] at hPw; cases hPw
    exact ⟨⟨P, List.mem_filter.mpr ⟨hP, bne_iff_ne.mpr hPne⟩, hPid⟩,
      ⟨C, List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr hCne⟩, hCid, hPw⟩⟩
  have hfind_rem : ∀ ℓ, (Ω_l.removeAbs A.absId).findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ :=
    fun ℓ => findSharedLoanVal?_clearAbs hall hwf.uniqueLoanShr hA hempty ℓ
  icases (OwnAbsListNested.focus_abs hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  icases OwnAbsEntryNested.extract_dom $$ HA with ⟨_, ⟨%hq_dom, %hf_dom⟩⟩
  have hqreq_none : ∀ ℓ, fracsReq A.absId ℓ = none := fun ℓ => by
    cases h : fracsReq A.absId ℓ with
    | none => rfl
    | some _ =>
      have h1 : (fracsReq A.absId ℓ).isSome = Bool.true := by rw [h]; rfl
      have h2 := hq_dom ℓ h1; rw [hA_no_ls ℓ] at h2; cases h2
  have hfout_none : ∀ ℓ, fracsOut A.absId ℓ = none := fun ℓ => by
    cases h : fracsOut A.absId ℓ with
    | none => rfl
    | some _ =>
      have h1 : (fracsOut A.absId ℓ).isSome = Bool.true := by rw [h]; rfl
      rw [hf_dom ℓ, RegionAbs.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false
        (hA_no_br ℓ)] at h1
      cases h1
  have hft_eq : ∀ ℓ,
      FracMap.add f_pool (FracMap.add (foldEnvFrac (Ω_l.removeAbs A.absId).env fracsEnv)
        (foldAbsFrac (Ω_l.removeAbs A.absId).abs fracsOut)) ℓ =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) ℓ := fun ℓ => by
    rw [foldAbsFrac_removeAbs fracsOut hmem hnd]
    dsimp only [FracMap.add]; rw [hfout_none ℓ]; rfl
  have hsb_perm : (stateValSymBs (Ω_l.removeAbs A.absId)).Perm (stateValSymBs Ω_l) := by
    dsimp only [State.removeAbs, stateValSymBs]
    have hrem := absValSymBs_removeAbs hmem hnd
    have hnil : A.vals.flatMap valAllSymBs = [] := by simp [hempty.1]
    rw [hnil, List.nil_append] at hrem
    exact List.Perm.append_left _ hrem.symm
  have hclshr_eq : ∀ ℓ, (Ω_l.removeAbs A.absId).containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := fun ℓ => by
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rcases hc with hE | ⟨B, hB, hc⟩
      · exact .inl hE
      · exact .inr ⟨B, (List.mem_filter.mp hB).1, hc⟩
    · rcases hc with hE | ⟨B, hB, hc⟩
      · exact .inl hE
      · refine .inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => ?_⟩, hc⟩
        have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq)
        subst hBA; rw [hA_no_ls ℓ] at hc; cases hc
  have hcbor_eq : ∀ ℓ, (Ω_l.removeAbs A.absId).containsBorrowShrRes ℓ ↔ Ω_l.containsBorrowShrRes ℓ := fun ℓ => by
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rcases hc with hE | ⟨B, hB, hc⟩
      · exact .inl hE
      · exact .inr ⟨B, (List.mem_filter.mp hB).1, hc⟩
    · rcases hc with hE | ⟨B, hB, hc⟩
      · exact .inl hE
      · refine .inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => ?_⟩, hc⟩
        have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq)
        subst hBA; rw [hA_no_br ℓ] at hc; cases hc
  have hA_no_loan : ∀ ℓ, A.containsLoan ℓ = Bool.false := fun ℓ => by
    simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan, hempty.1, hempty.2]
  dsimp only [OwnStateNestedBaseFrameAt]
  isplitl []; · ipureintro; exact hwf'
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []
  · ipureintro
    intro σ sr hs
    obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hSs⟩ := hExt σ sr hs
    have hBne : B.absId ≠ A.absId := fun heq => by
      have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq)
      subst hBA; rw [hempty.2] at hp; cases hp
    refine ⟨⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBne⟩, τ, R, hp⟩,
      fun C hC p hpc hpl => hnopl C (List.mem_filter.mp hC).1 p hpc hpl, fun hc => hnv ?_, hSs⟩
    rcases hc with hE | ⟨C, hC, hc⟩
    · exact .inl hE
    · exact .inr ⟨C, (List.mem_filter.mp hC).1, hc⟩
  have hnd' : ((Ω_l.removeAbs A.absId).abs.map RegionAbs.absId).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hnd
  have hproj' : ∀ B ∈ (Ω_l.removeAbs A.absId).abs, ∀ p ∈ B.projs,
      p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧
          (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) :=
    fun B hB p hp hnp => hproj_some B (List.mem_filter.mp hB).1 p hp hnp
  dsimp only [OwnStateNested]
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd', hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ hm => hsb_some σ (hsb_perm.subset hm), hproj', hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
      fun ℓ hex => by rw [hft_eq]; exact hshr_e ℓ hex,
      fun ℓ B hB hc => by rw [hft_eq]; exact hshr_a ℓ B (List.mem_filter.mp hB).1 hc,
      fun ℓ q hq => by
        obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
        exact ⟨(hcbor_eq ℓ).mpr hbor, fun hc => hnoc ((hclshr_eq ℓ).mp hc), by rw [hft_eq]; exact hft⟩,
      fun ℓ hs => by rw [hft_eq] at hs; exact hS ℓ hs,
      fun ℓ v_shr hf => hval ℓ v_shr ((hfind_rem ℓ).symm.trans hf),
      hagree.congr_state (fun ℓ _ _ => hfind_rem ℓ) (fun ℓ _ => hfind_rem ℓ),
      fun ℓ ℓ_pl hLe => by
        obtain ⟨hcl, hnshr, hnmut, hLℓ⟩ := hL_ext ℓ ℓ_pl hLe
        refine ⟨?_, fun hc => hnshr ((hclshr_eq ℓ).mp hc), fun hc => hnmut ?_, hLℓ⟩
        · rcases hcl with hE | ⟨B, hB, hc⟩
          · exact .inl hE
          · refine .inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => ?_⟩, hc⟩
            have hBA := eq_of_find?_of_countP_le_one hA huniq hB (beq_iff_eq.mpr heq)
            subst hBA; rw [hA_no_loan ℓ] at hc; cases hc
        · rcases hc with hE | ⟨B, hB, hc⟩
          · exact .inl hE
          · exact .inr ⟨B, (List.mem_filter.mp hB).1, hc⟩,
      hS_ext,
      fun P hP => by
        have hP' := (List.mem_filter.mp hP).1
        obtain ⟨hnd_p, hiff_p, hct_p, hc_p⟩ := hdag P hP'
        refine ⟨hnd_p, fun cid => ?_, hct_p, hc_p⟩
        rw [hiff_p cid]
        constructor
        · rintro ⟨C, hC, rfl, hPw⟩
          have hCne : C.absId ≠ A.absId := fun heq => by
            have hCA := eq_of_find?_of_countP_le_one hA huniq hC (beq_iff_eq.mpr heq)
            subst hCA; rw [hwaits] at hPw; cases hPw
          exact ⟨C, List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr hCne⟩, rfl, hPw⟩
        · rintro ⟨C, hC, rfl, hPw⟩
          exact ⟨C, (List.mem_filter.mp hC).1, rfl, hPw⟩⟩, hedges'⟩
  dsimp only [State.removeAbs] at hsb_perm ⊢
  iframe Henv Habs_rem Hpool
  · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb

/-! ### `updateAbsVals` Workhorse & `absClearValue` / `absEndDupSharedBorrow` / `absDeconstruct*` / `absClearSymB` -/

private def FindSharedLoanCompatLift (ρ : DataEnv) (Ω_l Ω_r : State) : Prop :=
  (∀ ℓ_out v_out ℓ_in, Ω_l.findSharedLoanVal? ℓ_out = some v_out →
    v_out.containsLoanShr ℓ_in = Bool.true →
    ∃ v_out', Ω_r.findSharedLoanVal? ℓ_out = some v_out' ∧ v_out'.containsLoanShr ℓ_in = Bool.true) ∧
  (∀ ℓ_out v_out' ℓ_in, Ω_r.findSharedLoanVal? ℓ_out = some v_out' →
    v_out'.containsLoanShr ℓ_in = Bool.true →
    ∃ v_out, Ω_l.findSharedLoanVal? ℓ_out = some v_out ∧ v_out.containsLoanShr ℓ_in = Bool.true) ∧
  (∀ ℓ v_shr', Ω_r.findSharedLoanVal? ℓ = some v_shr' →
    ∃ v_shr, Ω_l.findSharedLoanVal? ℓ = some v_shr ∧
      ∀ {L S S_sym u_pl hv_s}, ValMatchesLLBCShr L S ρ v_shr u_pl hv_s S_sym → ValMatchesLLBCShr L S ρ v_shr' u_pl hv_s S_sym)

private theorem FindSharedLoanCompatLift.of_eq {ρ : DataEnv} {Ω_l Ω_r : State}
    (h : ∀ ℓ, Ω_r.findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ) :
    FindSharedLoanCompatLift ρ Ω_l Ω_r :=
  ⟨fun ℓ_out v_out _ hf hcs => ⟨v_out, (h ℓ_out).trans hf, hcs⟩,
   fun ℓ_out v_out' _ hf hcs => ⟨v_out', (h ℓ_out).symm.trans hf, hcs⟩,
   fun ℓ v_shr' hf => ⟨v_shr', (h ℓ).symm.trans hf, id⟩⟩

private theorem findSome?_updateAbsVals_eq_lift {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hmem : A ∈ Ω.abs)
    (hfind : ∀ ℓ, vals'.findSome? (Val.findSharedLoan? ℓ) = A.vals.findSome? (Val.findSharedLoan? ℓ)) :
    ∀ ℓ, (Ω.updateAbsVals A.absId vals').findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  intro ℓ
  have hlist :
      ((Ω.abs.map fun B => if B.absId == A.absId then { B with vals := vals' } else B).findSome?
        fun B => B.vals.findSome? (Val.findSharedLoan? ℓ)) =
      (Ω.abs.findSome? fun B => B.vals.findSome? (Val.findSharedLoan? ℓ)) := by
    generalize Ω.abs = abs at hnd hmem
    induction abs with
    | nil => cases hmem
    | cons B Bs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.findSome?_cons] at hnd hmem ⊢
      rcases hmem with rfl | hBs
      · have htail : ∀ (Cs : List RegionAbs),
            (∀ X ∈ Cs, X.absId ≠ A.absId) →
            ((Cs.map fun C => if C.absId == A.absId then { C with vals := vals' } else C).findSome?
              fun C => C.vals.findSome? (Val.findSharedLoan? ℓ)) =
            (Cs.findSome? fun C => C.vals.findSome? (Val.findSharedLoan? ℓ)) := by
          intro Cs hCs
          induction Cs with
          | nil => rfl
          | cons C Cs ihC =>
            have hne : C.absId ≠ A.absId := hCs C List.mem_cons_self
            simp only [List.map_cons, List.findSome?_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
            cases C.vals.findSome? (Val.findSharedLoan? ℓ) with
            | some _ => rfl
            | none => exact ihC fun X hX => hCs X (List.mem_cons_of_mem _ hX)
        have hBs_ne : ∀ X ∈ Bs, X.absId ≠ A.absId := fun X hX he => hnd.1 (he ▸ List.mem_map_of_mem hX)
        simp only [beq_self_eq_true, ↓reduceIte, hfind ℓ, htail Bs hBs_ne]
      · have hne : B.absId ≠ A.absId := fun he => hnd.1 (he.symm ▸ List.mem_map_of_mem hBs)
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        cases B.vals.findSome? (Val.findSharedLoan? ℓ) with
        | some _ => rfl
        | none => exact ih hnd.2 hBs
  dsimp only [State.findSharedLoanVal?, State.updateAbsVals]
  rw [hlist]

private theorem findSome?_append_middle_none_lift {α β : Type} (f : α → Option β) (xs ys : List α) {z : α}
    (hz : f z = none) : (xs ++ [z] ++ ys).findSome? f = (xs ++ ys).findSome? f := by
  induction xs with
  | nil => simp [hz]
  | cons x xs ih =>
    simp only [List.cons_append, List.findSome?]
    cases f x with | none => exact ih | some _ => rfl

private theorem findSome?_append_middle_two_lift {α β : Type} (f : α → Option β) (xs ys : List α) {a b : α}
    (hb : f b = none) : (xs ++ [a, b] ++ ys).findSome? f = (xs ++ [a] ++ ys).findSome? f := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.findSome?]
    cases f a with | none => simp [hb] | some _ => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.findSome?]
    cases f x with | none => exact ih | some _ => rfl

private theorem findSome?_append_middle_congr_lift {α β : Type} (f : α → Option β) (xs ys : List α) {a b : α}
    (hab : f a = f b) : (xs ++ [a] ++ ys).findSome? f = (xs ++ [b] ++ ys).findSome? f := by
  induction xs with
  | nil => simp only [List.nil_append, List.singleton_append, List.findSome?, hab]
  | cons x xs ih =>
    simp only [List.cons_append, List.findSome?]
    cases f x with | none => exact ih | some _ => rfl

private theorem val_props_of_hasNoBorrows_lift {v : Val} (h : v.hasNoBorrows = Bool.true) :
    activeBorrowMutTys v = [] ∧ (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧ valAllSymBs v = [] := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [activeBorrowMutTys, Val.containsBorrowShrRes, valAllSymBs]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoBorrows, Bool.and_eq_true] at h
    obtain ⟨a₀, b₀, c₀⟩ := ih₀ h.1; obtain ⟨a₁, b₁, c₁⟩ := ih₁ h.2
    exact ⟨by simp [activeBorrowMutTys, a₀, a₁], fun ℓ => by simp [Val.containsBorrowShrRes, b₀, b₁],
      by simp [valAllSymBs, c₀, c₁]⟩
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    obtain ⟨a, b, c⟩ := ih h
    exact ⟨a, fun ℓ => by simpa [Val.containsBorrowShrRes] using b ℓ, c⟩
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ => simp [Val.hasNoBorrows] at h

private theorem val_props_of_hasNoLoansOrBorrows_lift {v : Val} (h : v.hasNoLoansOrBorrows = Bool.true) :
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧
      (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧ (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
      (∀ ℓ, v.containsLoan ℓ = Bool.false) ∧ (∀ ℓ, v.findSharedLoan? ℓ = none) ∧ valAllSymBs v = [] := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ =>
    simp [activeLoanMutTys, activeBorrowMutTys, Val.containsBorrowShrRes, Val.containsLoanShr,
      Val.containsLoan, Val.findSharedLoan?, valAllSymBs]
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    obtain ⟨a₀, b₀, c₀, d₀, e₀, f₀, g₀⟩ := ih₀ h.1; obtain ⟨a₁, b₁, c₁, d₁, e₁, f₁, g₁⟩ := ih₁ h.2
    exact ⟨by simp [activeLoanMutTys, a₀, a₁], by simp [activeBorrowMutTys, b₀, b₁],
      fun ℓ => by simp [Val.containsBorrowShrRes, c₀, c₁],
      fun ℓ => by simp [Val.containsLoanShr, d₀, d₁],
      fun ℓ => by simp [Val.containsLoan, e₀, e₁],
      fun ℓ => by simp [Val.findSharedLoan?, f₀, f₁],
      by simp [valAllSymBs, g₀, g₁]⟩
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ =>
    simp [Val.hasNoLoansOrBorrows] at h

theorem stateRel_updateAbsVals_agree_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hwf' : NestedReorgBaseWF (Ω_l.updateAbsVals A.absId vals') ρ)
    (hmut : regionAbsLoanMutTys { A with vals := vals' } = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys { A with vals := vals' } = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hbshrTop : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsLoanShr ℓ = A.containsLoanShr ℓ)
    (hlmut : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsLoanMut ℓ = A.containsLoanMut ℓ)
    (hloan_eq : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsLoan ℓ = A.containsLoan ℓ)
    (hcompat : FindSharedLoanCompatLift ρ.vars Ω_l (Ω_l.updateAbsVals A.absId vals'))
    (hagree_step : ∀ {S}, ShrCtxLocalEvalAgree qTargets Ω_l ρ.vars S →
      ShrCtxLocalEvalAgree qTargets (Ω_l.updateAbsVals A.absId vals') ρ.vars S)
    (htrip : ∀ ℓs p ℓ, NestedShrTriple vals' ℓs p ℓ → NestedShrTriple A.vals ℓs p ℓ)
    (hperm : (vals'.flatMap valAllSymBs).Perm (A.vals.flatMap valAllSymBs))
    (hvals_nosym : ∀ σ, (∃ B ∈ Ω_l.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω_l.containsValsSym σ → ¬ (Ω_l.updateAbsVals A.absId vals').containsValsSym σ)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF (Ω_l.updateAbsVals A.absId vals') ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.updateAbsVals A.absId vals') ρ S_sym_ext := by
  have hmem := List.mem_of_find?_eq_some hA
  let A' : RegionAbs := { A with vals := vals' }
  iintro Hframe
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov,
        %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  ihave Hst : OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool L_ext S_ext Ω_l ρ $$ [Henv Habs Hpool Hsb]
  · dsimp only [OwnStateNested]; iexists edges; isplitl []
    · ipureintro; exact ⟨⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hpool_res, hshr_e, hshr_a,
        hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩, hedges⟩
    iframe Henv Habs Hpool Hsb
  icases (OwnStateNested.updateAbsVals hmem) $$ Hst with ⟨%edges', _, HA, Hpool', Hclose⟩
  icases OwnAbsEntryNested.extract_dom $$ HA with ⟨HA, ⟨%hq_req, %hf_out⟩⟩
  have hfold_out : foldAbsFrac (Ω_l.updateAbsVals A.absId vals').abs fracsOut =
      foldAbsFrac Ω_l.abs fracsOut :=
    foldAbsFrac_updateAbsVals fracsOut A.absId vals'
  have hout_id : (fun a => if a == A.absId then fracsOut A.absId else fracsOut a) = fracsOut :=
    funext fun a => by by_cases h : a = A.absId <;> simp [h]
  have hclshr_eq : ∀ ℓ, (Ω_l.updateAbsVals A.absId vals').containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := fun ℓ => by
    refine ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ?_, fun h => h.imp id fun ⟨B₀, hB₀, hc⟩ => ?_⟩
    · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmem hBid; rw [hBA] at hc
        simp only [beq_self_eq_true, ↓reduceIte] at hc
        exact ⟨A, hmem, (hlshr ℓ) ▸ hc⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc; exact ⟨B₀, hB₀, hc⟩
    · by_cases hBid : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmem hBid; subst B₀
        exact ⟨A', List.mem_map.mpr ⟨A, hmem, by simp [A']⟩, (hlshr ℓ).symm ▸ hc⟩
      · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
  have hcbor_eq : ∀ ℓ, (Ω_l.updateAbsVals A.absId vals').containsBorrowShrRes ℓ ↔ Ω_l.containsBorrowShrRes ℓ := fun ℓ => by
    refine ⟨fun h => h.imp id fun ⟨B, hB, hc⟩ => ?_, fun h => h.imp id fun ⟨B₀, hB₀, hc⟩ => ?_⟩
    · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      by_cases hBid : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmem hBid; rw [hBA] at hc
        simp only [beq_self_eq_true, ↓reduceIte] at hc
        exact ⟨A, hmem, (hbshr ℓ) ▸ hc⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc; exact ⟨B₀, hB₀, hc⟩
    · by_cases hBid : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmem hBid; subst B₀
        exact ⟨A', List.mem_map.mpr ⟨A, hmem, by simp [A']⟩, (hbshr ℓ).symm ▸ hc⟩
      · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
  ihave HA' : OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId)
      A' (edgesExtraOuts edges' A.absId) (edgesExtraIns edges' A.absId)
      (edgesExtraShrOuts edges' A.absId) (edgesExtraShrIns edges' A.absId) $$ [HA]
  · iapply (OwnAbsEntryNested.congr_abs (A := A) (A' := A') rfl hmut hbor hbshrTop
      (fun ℓ hs => by rw [hlshr ℓ]; exact hq_req ℓ hs) rfl rfl htrip rfl rfl
      (fun hs _ => hwf'.staticRegionsWF.staticWF_of_isStatic
        (List.mem_map.mpr ⟨A, hmem, by simp [A']⟩) hs)) $$ HA
  dsimp only [OwnStateNestedBaseFrameAt]
  isplitl []; · ipureintro; exact hwf'
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv,
    (fun a => if a == A.absId then fracsReq A.absId else fracsReq a),
    (fun a => if a == A.absId then fracsOut A.absId else fracsOut a),
    f_pool, ls_pool
  isplitl []
  · ipureintro
    intro σ sr hs
    obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hSs⟩ := hExt σ sr hs
    refine ⟨⟨_, List.mem_map_of_mem hB, τ, R, ?_⟩, ?_, hvals_nosym σ ⟨B, hB, τ, R, hp⟩ hnv, hSs⟩
    · simp only [State.updateAbsVals] at *; split <;> exact hp
    · intro C hC p hpc hpl
      simp only [State.updateAbsVals, List.mem_map] at hC
      rcases hC with ⟨C₀, hC₀, rfl⟩
      split at hpc <;> exact hnopl C₀ hC₀ p hpc hpl
  iapply Hclose $$ %vals' %(fracsReq A.absId) %(fracsOut A.absId) %f_pool %ls_pool [] HA' Hpool'
  ipureintro
  simp only [hout_id, hfold_out]
  refine ⟨hperm, hls, hcov,
    fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
    hshr_e,
    fun ℓ B hB hc => ?_,
    fun ℓ q hq => ⟨(hcbor_eq ℓ).mpr (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hclshr_eq ℓ).mp hc), (hqt ℓ q hq).2.2⟩,
    hS,
    fun ℓ v_shr' hf' => ?_,
    hagree_step hagree,
    fun ℓ ℓ_pl hLe => ?_⟩
  · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
    by_cases hBid : B₀.absId = A.absId
    · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmem hBid; subst B₀
      simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢
      exact hshr_a ℓ A hmem ((hlshr ℓ) ▸ hc)
    · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      exact hshr_a ℓ B₀ hB₀ hc
  · obtain ⟨v_shr, hf, hmv⟩ := hcompat.2.2 ℓ v_shr' hf'
    obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval ℓ v_shr hf
    exact ⟨u_pl, hv_s, hSℓ, hns_u, hmv hm⟩
  · obtain ⟨hcl, hnshr, hnmut, _⟩ := hL_ext ℓ ℓ_pl hLe
    refine ⟨?_, ?_, ?_⟩
    · rcases hcl with hE | ⟨B₀, hB₀, hc⟩
      · exact .inl hE
      · by_cases hBid : B₀.absId = A.absId
        · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmem hBid; subst B₀
          exact .inr ⟨A', List.mem_map.mpr ⟨A, hmem, by simp [A']⟩, (hloan_eq ℓ).symm ▸ hc⟩
        · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
    · rw [hlshr ℓ]; exact Bool.eq_false_iff.mpr fun h => hnshr (.inr ⟨A, hmem, h⟩)
    · rw [hlmut ℓ]; exact Bool.eq_false_iff.mpr fun h => hnmut (.inr ⟨A, hmem, h⟩)

theorem stateRel_updateAbsVals_congr_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hwf' : NestedReorgBaseWF (Ω_l.updateAbsVals A.absId vals') ρ)
    (hmut : regionAbsLoanMutTys { A with vals := vals' } = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys { A with vals := vals' } = regionAbsBorrowMutTys A)
    (hbshr : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ)
    (hbshrTop : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsLoanShr ℓ = A.containsLoanShr ℓ)
    (hlmut : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsLoanMut ℓ = A.containsLoanMut ℓ)
    (hloan_eq : ∀ ℓ, ({ A with vals := vals' } : RegionAbs).containsLoan ℓ = A.containsLoan ℓ)
    (hfind : ∀ ℓ, vals'.findSome? (Val.findSharedLoan? ℓ) = A.vals.findSome? (Val.findSharedLoan? ℓ))
    (htrip : ∀ ℓs p ℓ, NestedShrTriple vals' ℓs p ℓ → NestedShrTriple A.vals ℓs p ℓ)
    (hperm : (vals'.flatMap valAllSymBs).Perm (A.vals.flatMap valAllSymBs))
    (hvals_nosym : ∀ σ, (∃ B ∈ Ω_l.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω_l.containsValsSym σ → ¬ (Ω_l.updateAbsVals A.absId vals').containsValsSym σ)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF (Ω_l.updateAbsVals A.absId vals') ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.updateAbsVals A.absId vals') ρ S_sym_ext := by
  have hmap : (Ω_l.updateAbsVals A.absId vals').abs.map RegionAbs.absId =
      Ω_l.abs.map RegionAbs.absId := by
    simp only [State.updateAbsVals, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp_def]; split <;> rfl
  have hnd : (Ω_l.abs.map RegionAbs.absId).Nodup := hmap ▸ hwf'.wf.allUniqueAbs
  have hfind_st := findSome?_updateAbsVals_eq_lift hnd (List.mem_of_find?_eq_some hA) hfind
  exact stateRel_updateAbsVals_agree_nested_sound hA hwf' hmut hbor hbshr hbshrTop hlshr hlmut hloan_eq
    (FindSharedLoanCompatLift.of_eq hfind_st)
    (fun hagree => hagree.congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ))
    htrip hperm hvals_nosym

private theorem NestedShrTriple.middle_lift {pre suf mid mid' : List Val}
    (h : ∀ z ∈ mid', ∃ w ∈ mid, ∀ {ℓs p ℓ'}, NestedShrTriple [z] ℓs p ℓ' → NestedShrTriple [w] ℓs p ℓ') :
    ∀ ℓs p ℓ', NestedShrTriple (pre ++ mid' ++ suf) ℓs p ℓ' → NestedShrTriple (pre ++ mid ++ suf) ℓs p ℓ' := by
  intro ℓs p ℓ' ⟨z, hz, hT⟩
  simp only [List.mem_append] at hz
  rcases hz with (hp | hm) | hs
  · exact ⟨z, List.mem_append_left _ (List.mem_append_left _ hp), hT⟩
  · obtain ⟨w, hw, hwT⟩ := h z hm
    obtain ⟨u, hmem_u, hT'⟩ := hwT ⟨z, List.mem_singleton.mpr rfl, hT⟩
    rw [List.mem_singleton] at hmem_u
    exact ⟨w, List.mem_append_left _ (List.mem_append_right _ hw), hmem_u ▸ hT'⟩
  · exact ⟨z, List.mem_append_right _ hs, hT⟩

private theorem list_perm_flatMap_lift {α β : Type} (f : α → List β) {xs ys : List α}
    (hp : xs.Perm ys) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction hp with
  | nil => exact .nil
  | cons _ _ ih => exact ih.append_left _
  | swap x y _ =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem stateRel_absClearValue_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {v : Val} {pre suf : List Val}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hno : v.hasNoLoansOrBorrows = Bool.true) (hvals : A.vals = pre ++ [v] ++ suf)
    (huniq : Ω_l.UniqueAbsAt A.absId) {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ S_sym_ext := by
  obtain ⟨hlm, hbm, hbr, hls, hl, hfl, hsb⟩ := val_props_of_hasNoLoansOrBorrows_lift hno
  refine stateRel_updateAbsVals_congr_nested_sound hA (hwf.preserves_absClearValue hA hno hvals huniq)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [regionAbsLoanMutTys, hvals, hlm]
  · simp [regionAbsBorrowMutTys, hvals, hbm]
  · intro ℓ; simp [RegionAbs.containsBorrowShrRes, hvals, hbr ℓ]
  · intro ℓ; simp [RegionAbs.containsTopBorrowShrRes, hvals,
      Val.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false (hbr ℓ)]
  · intro ℓ; simp [RegionAbs.containsLoanShr, hvals, hls ℓ]
  · intro ℓ
    have hcm : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.containsLoanMut ℓ = Bool.false := by
      intro u hu
      induction u with
      | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ => rfl
      | left _ _ ih | right _ _ ih => exact ih hu
      | pair _ _ ih₀ ih₁ =>
        simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hu
        simp [Val.containsLoanMut, ih₀ hu.1, ih₁ hu.2]
      | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ =>
        simp [Val.hasNoLoansOrBorrows] at hu
    simp [RegionAbs.containsLoanMut, hvals, hcm v hno]
  · intro ℓ
    simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan, hvals,
      List.any_append, List.any_cons, List.any_nil, Bool.or_false, hl ℓ]
  · intro ℓ; rw [hvals]; exact (findSome?_append_middle_none_lift _ pre suf (hfl ℓ)).symm
  · rw [hvals]
    exact NestedShrTriple.of_mem fun z hz => by
      rcases List.mem_append.mp hz with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
  · rw [hvals]; simp [hsb]
  · intro σ _ hnv hc
    rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨x, hx, hcx⟩ | hΩ
    · apply hnv; refine .inr ⟨A, List.mem_of_find?_eq_some hA, ?_⟩
      simp only [RegionAbs.containsValsSym, List.any_eq_true]
      refine ⟨x, ?_, hcx⟩
      rw [hvals]; rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    · exact hnv hΩ

theorem stateRel_absEndDupSharedBorrow_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
    (huniq : Ω_l.UniqueAbsAt A.absId) {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) ρ S_sym_ext := by
  refine stateRel_updateAbsVals_congr_nested_sound hA
    (hwf.preserves_absEndDupSharedBorrow hA hvals hloan huniq) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [regionAbsLoanMutTys, hvals, activeLoanMutTys]
  · simp [regionAbsBorrowMutTys, hvals, activeBorrowMutTys]
  · intro ℓ'; simp [RegionAbs.containsBorrowShrRes, hvals, Val.containsBorrowShrRes]
  · intro ℓ'; simp [RegionAbs.containsTopBorrowShrRes, hvals, Val.containsTopBorrowShrRes]
  · intro ℓ'; simp [RegionAbs.containsLoanShr, hvals, Val.containsLoanShr]
  · intro ℓ'; simp [RegionAbs.containsLoanMut, hvals, Val.containsLoanMut]
  · intro ℓ'
    simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan, hvals,
      List.any_append, List.any_cons, List.any_nil, Bool.or_false, Val.containsLoan, Bool.or_assoc]
    simp only [← Bool.or_assoc, Bool.or_self]
  · intro ℓ'; rw [hvals]; exact (findSome?_append_middle_two_lift _ pre suf rfl).symm
  · rw [hvals]
    exact NestedShrTriple.middle_lift (pre := pre) (suf := suf)
      (mid := [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂]) (mid' := [.borrowShr ℓ τ₁])
      fun z hz => ⟨z, by simp only [List.mem_singleton] at hz; subst hz; simp, fun h => h⟩
  · rw [hvals]; simp [valAllSymBs]
  · intro σ _ hnv hc
    rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨x, hx, hcx⟩ | hΩ
    · apply hnv; refine .inr ⟨A, List.mem_of_find?_eq_some hA, ?_⟩
      simp only [RegionAbs.containsValsSym, List.any_eq_true]
      refine ⟨x, ?_, hcx⟩
      rw [hvals]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hx ⊢
      rcases hx with (h | rfl) | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl rfl))
      · exact .inr h
    · exact hnv hΩ

theorem stateRel_absDeconstructPair_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hno₀ : v₀.hasNoBorrows = Bool.true) (hno₁ : v₁.hasNoBorrows = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId) {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) ρ S_sym_ext := by
  obtain ⟨hbm₀, hbr₀, _⟩ := val_props_of_hasNoBorrows_lift hno₀
  obtain ⟨hbm₁, hbr₁, _⟩ := val_props_of_hasNoBorrows_lift hno₁
  refine stateRel_updateAbsVals_congr_nested_sound hA
    (hwf.preserves_absDeconstructPair hA hvals hno₀ hno₁ huniq) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [regionAbsLoanMutTys, hvals, activeLoanMutTys]
  · simp [regionAbsBorrowMutTys, hvals, activeBorrowMutTys, hbm₀, hbm₁]
  · intro ℓ; simp [RegionAbs.containsBorrowShrRes, hvals, Val.containsBorrowShrRes, hbr₀ ℓ, hbr₁ ℓ]
  · intro ℓ; simp [RegionAbs.containsTopBorrowShrRes, hvals, Val.containsTopBorrowShrRes,
      Val.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false (hbr₀ ℓ),
      Val.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false (hbr₁ ℓ)]
  · intro ℓ; simp [RegionAbs.containsLoanShr, hvals, Val.containsLoanShr, Bool.or_assoc]
  · intro ℓ; simp [RegionAbs.containsLoanMut, hvals, Val.containsLoanMut, Bool.or_assoc]
  · intro ℓ
    simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan, hvals,
      List.any_append, List.any_cons, List.any_nil, Bool.or_false, Val.containsLoan, Bool.or_assoc]
  · intro ℓ; rw [hvals]; clear hvals
    induction pre with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.findSome?, Val.findSharedLoan?]
      cases v₀.findSharedLoan? ℓ with
      | some _ => rfl
      | none => cases v₁.findSharedLoan? ℓ <;> rfl
    | cons x xs ih =>
      simp only [List.cons_append, List.findSome?] at ih ⊢
      cases x.findSharedLoan? ℓ with
      | none => exact ih
      | some _ => rfl
  · rw [hvals]
    exact NestedShrTriple.middle_lift (pre := pre) (suf := suf)
      (mid := [.pair v₀ v₁]) (mid' := [v₀, v₁]) fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨.pair z v₁, List.mem_singleton.mpr rfl, fun ⟨w, hw, h⟩ => by
          rw [List.mem_singleton] at hw; subst hw; exact ⟨_, List.mem_singleton.mpr rfl, .inl h⟩⟩
      · rw [List.mem_singleton] at hz; subst hz
        exact ⟨.pair v₀ z, List.mem_singleton.mpr rfl, fun ⟨w, hw, h⟩ => by
          rw [List.mem_singleton] at hw; subst hw; exact ⟨_, List.mem_singleton.mpr rfl, .inr h⟩⟩
  · rw [hvals]; simp [valAllSymBs]
  · intro σ _ hnv hc
    rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨x, hx, hcx⟩ | hΩ
    · apply hnv; refine .inr ⟨A, List.mem_of_find?_eq_some hA, ?_⟩
      simp only [RegionAbs.containsValsSym, List.any_eq_true]
      rw [hvals]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hx ⊢
      rcases hx with (h | rfl | rfl) | h
      · exact ⟨x, .inl (.inl h), hcx⟩
      · exact ⟨x.pair v₁, .inl (.inr rfl), by simp [Val.containsSym, hcx]⟩
      · exact ⟨v₀.pair x, .inl (.inr rfl), by simp [Val.containsSym, hcx]⟩
      · exact ⟨x, .inr h, hcx⟩
    · exact hnv hΩ

theorem stateRel_absDeconstructSum_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hw_eq : w = .left v τ ∨ w = .right v τ) (hvals : A.vals = pre ++ [w] ++ suf)
    (hno : v.hasNoBorrows = Bool.true) (huniq : Ω_l.UniqueAbsAt A.absId) {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) ρ S_sym_ext := by
  obtain ⟨hbm, hbr, _⟩ := val_props_of_hasNoBorrows_lift hno
  refine stateRel_updateAbsVals_congr_nested_sound hA
    (hwf.preserves_absDeconstructSum hA hw_eq hvals hno huniq) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rcases hw_eq with rfl | rfl <;> simp [regionAbsLoanMutTys, hvals, activeLoanMutTys]
  · rcases hw_eq with rfl | rfl <;> simp [regionAbsBorrowMutTys, hvals, activeBorrowMutTys, hbm]
  · intro ℓ; rcases hw_eq with rfl | rfl <;>
      simp [RegionAbs.containsBorrowShrRes, hvals, Val.containsBorrowShrRes, hbr ℓ]
  · intro ℓ; rcases hw_eq with rfl | rfl <;>
      simp [RegionAbs.containsTopBorrowShrRes, hvals, Val.containsTopBorrowShrRes,
        Val.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false (hbr ℓ)]
  · intro ℓ; rcases hw_eq with rfl | rfl <;> simp [RegionAbs.containsLoanShr, hvals, Val.containsLoanShr]
  · intro ℓ; rcases hw_eq with rfl | rfl <;> simp [RegionAbs.containsLoanMut, hvals, Val.containsLoanMut]
  · intro ℓ; rcases hw_eq with rfl | rfl <;>
      simp [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan, hvals, Val.containsLoan]
  · intro ℓ; rw [hvals]
    exact findSome?_append_middle_congr_lift _ pre suf (by rcases hw_eq with rfl | rfl <;> rfl)
  · rw [hvals]
    exact NestedShrTriple.middle_lift (pre := pre) (suf := suf)
      (mid := [w]) (mid' := [v]) fun z hz => by
      rw [List.mem_singleton] at hz; subst hz
      exact ⟨w, List.mem_singleton.mpr rfl, fun ⟨u, hu, h⟩ => by
        rw [List.mem_singleton] at hu; subst hu
        refine ⟨w, List.mem_singleton.mpr rfl, ?_⟩
        rcases hw_eq with rfl | rfl <;> exact h⟩
  · rw [hvals]; rcases hw_eq with rfl | rfl <;> simp [valAllSymBs]
  · intro σ _ hnv hc
    rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨x, hx, hcx⟩ | hΩ
    · apply hnv; refine .inr ⟨A, List.mem_of_find?_eq_some hA, ?_⟩
      simp only [RegionAbs.containsValsSym, List.any_eq_true]
      rw [hvals]
      simp only [List.mem_append, List.mem_singleton] at hx ⊢
      rcases hx with (h | rfl) | h
      · exact ⟨x, .inl (.inl h), hcx⟩
      · exact ⟨w, .inl (.inr rfl), by rcases hw_eq with rfl | rfl <;> exact hcx⟩
      · exact ⟨x, .inr h, hcx⟩
    · exact hnv hΩ

theorem stateRel_absClearSymB_nested_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {σ : SymId} {τ : Ty} {pre suf : List Val}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.symB σ τ] ++ suf)
    (huniq : Ω_l.UniqueAbsAt A.absId) {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.updateAbsVals A.absId (pre ++ suf)) ρ S_sym_ext := by
  have hmemA := List.mem_of_find?_eq_some hA
  let A' : RegionAbs := { A with vals := pre ++ suf }
  have hwf' := hwf.preserves_absClearSymB hA hvals huniq
  have hsub : ∀ u ∈ pre ++ suf, u ∈ A.vals := fun u hu => by
    rw [hvals]
    rcases List.mem_append.mp hu with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  have hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := by
    simp [A', regionAbsLoanMutTys, hvals, activeLoanMutTys]
  have hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := by
    simp [A', regionAbsBorrowMutTys, hvals, activeBorrowMutTys]
  have hbshr : ∀ ℓ, A'.containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ := fun ℓ => by
    simp [A', RegionAbs.containsBorrowShrRes, hvals, Val.containsBorrowShrRes]
  have hbshrTop : ∀ ℓ, A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ := fun ℓ => by
    simp [A', RegionAbs.containsTopBorrowShrRes, hvals, Val.containsTopBorrowShrRes]
  have hlshr : ∀ ℓ, A'.containsLoanShr ℓ = A.containsLoanShr ℓ := fun ℓ => by
    simp [A', RegionAbs.containsLoanShr, hvals, Val.containsLoanShr]
  have hlmut : ∀ ℓ, A'.containsLoanMut ℓ = A.containsLoanMut ℓ := fun ℓ => by
    simp [A', RegionAbs.containsLoanMut, hvals, Val.containsLoanMut]
  have hloan_eq : ∀ ℓ, A'.containsLoan ℓ = A.containsLoan ℓ := fun ℓ => by
    simp [A', RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan, hvals, Val.containsLoan]
  have htrip : ∀ ℓs p ℓ, NestedShrTriple (pre ++ suf) ℓs p ℓ → NestedShrTriple A.vals ℓs p ℓ :=
    fun _ _ _ ⟨z, hz, hT⟩ => ⟨z, hsub z hz, hT⟩
  iintro Hframe
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov,
        %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  have hall_A : ∀ B₀ ∈ Ω_l.abs, B₀.absId = A.absId → B₀ = A := fun B₀ hB₀ hBid =>
    abs_eq_of_nodup_absId hnd hB₀ hmemA hBid
  have hnd' : ((Ω_l.updateAbsVals A.absId (pre ++ suf)).abs.map RegionAbs.absId).Nodup := by
    have hmap : (Ω_l.updateAbsVals A.absId (pre ++ suf)).abs.map RegionAbs.absId =
        Ω_l.abs.map RegionAbs.absId := by
      dsimp only [State.updateAbsVals]; rw [List.map_map]
      exact List.map_congr_left fun B _ => by by_cases h : B.absId = A.absId <;> simp [h]
    exact hmap ▸ hnd
  have hsb_perm : (stateValSymBs Ω_l).Perm (σ :: stateValSymBs (Ω_l.updateAbsVals A.absId (pre ++ suf))) := by
    have hval_perm : (A.vals.flatMap valAllSymBs).Perm (σ :: (pre ++ suf).flatMap valAllSymBs) := by
      rw [hvals, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, valAllSymBs, List.flatMap_append, List.append_assoc, List.singleton_append]
      exact List.perm_middle
    have h1 := absValSymBs_updateAbsVals (pre ++ suf) hmemA hnd
    have h2 := absValSymBs_removeAbs hmemA hnd
    have h3 : (Ω_l.abs.flatMap (fun B => B.vals.flatMap valAllSymBs)).Perm
        (σ :: ((Ω_l.updateAbsVals A.absId (pre ++ suf)).abs.flatMap (fun B => B.vals.flatMap valAllSymBs))) := by
      refine h2.trans ((hval_perm.append_right _).trans ?_)
      simp only [List.cons_append]
      exact .cons σ (h1.symm)
    simpa only [stateValSymBs, State.updateAbsVals] using
      (h3.append_left (stateEnvSymBs Ω_l.env)).trans List.perm_middle
  have hfind_st : ∀ ℓ, (Ω_l.updateAbsVals A.absId (pre ++ suf)).findSharedLoanVal? ℓ =
      Ω_l.findSharedLoanVal? ℓ := by
    refine findSome?_updateAbsVals_eq_lift hnd hmemA fun ℓ => ?_
    rw [hvals]; exact (findSome?_append_middle_none_lift _ pre suf rfl).symm
  have hclshr_eq : ∀ ℓ, (Ω_l.updateAbsVals A.absId (pre ++ suf)).containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := by
    intro ℓ; constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_A B₀ hB₀ hBid; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hc
        exact .inr ⟨B₀, hmemA, hlshr ℓ ▸ hc⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc
        exact .inr ⟨B₀, hB₀, hc⟩
    · exact .inl h
    · by_cases hBid : B.absId = A.absId
      · have hBA := hall_A B hB hBid; subst hBA
        exact .inr ⟨A', List.mem_map.mpr ⟨B, hmemA, by simp [A']⟩, (hlshr ℓ).symm ▸ hc⟩
      · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, hc⟩
  have hcbor_eq : ∀ ℓ, (Ω_l.updateAbsVals A.absId (pre ++ suf)).containsBorrowShrRes ℓ ↔
      Ω_l.containsBorrowShrRes ℓ := by
    intro ℓ; constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_A B₀ hB₀ hBid; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hc
        exact .inr ⟨B₀, hmemA, hbshr ℓ ▸ hc⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc
        exact .inr ⟨B₀, hB₀, hc⟩
    · exact .inl h
    · by_cases hBid : B.absId = A.absId
      · have hBA := hall_A B hB hBid; subst hBA
        exact .inr ⟨A', List.mem_map.mpr ⟨B, hmemA, by simp [A']⟩, (hbshr ℓ).symm ▸ hc⟩
      · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, hc⟩
  have hfold_out : foldAbsFrac (Ω_l.updateAbsVals A.absId (pre ++ suf)).abs fracsOut =
      foldAbsFrac Ω_l.abs fracsOut :=
    foldAbsFrac_updateAbsVals fracsOut A.absId (pre ++ suf)
  have hedges' : HandoffEdgesWF (Ω_l.updateAbsVals A.absId (pre ++ suf)) edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    refine ⟨⟨if P.absId == A.absId then { P with vals := pre ++ suf } else P, List.mem_map_of_mem hP,
        by split <;> exact hPid⟩,
      ⟨if C.absId == A.absId then { C with vals := pre ++ suf } else C, List.mem_map_of_mem hC,
        by split <;> exact hCid, by split <;> exact hCw⟩⟩
  dsimp only [OwnStateNestedBaseFrameAt]
  isplitl []; · ipureintro; exact hwf'
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []
  · ipureintro
    intro σ' sr hs'
    obtain ⟨⟨B, hB, τ', R, hp⟩, hnopl, hnv, hSs⟩ := hExt σ' sr hs'
    refine ⟨⟨_, List.mem_map_of_mem hB, τ', R, ?_⟩, ?_, ?_, hSs⟩
    · simp only [State.updateAbsVals] at *; split <;> exact hp
    · intro C hC p hpc hpl
      simp only [State.updateAbsVals, List.mem_map] at hC
      rcases hC with ⟨C₀, hC₀, rfl⟩
      split at hpc <;> exact hnopl C₀ hC₀ p hpc hpl
    · intro hc
      rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨x, hx, hcx⟩ | hΩ
      · exact hnv (.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨x, hsub x hx, hcx⟩⟩)
      · exact hnv hΩ
  dsimp only [OwnStateNested]
  iexists edges
  isplitl []
  · ipureintro
    have henv_eq : (Ω_l.updateAbsVals A.absId (pre ++ suf)).env = Ω_l.env := rfl
    simp only [hfold_out, henv_eq]
    have hdag' := updateAbsVals_dag_lift (aid := A.absId) (vals' := pre ++ suf) hdag
    refine ⟨⟨hnd', ?_, ?_, ?_, hls, hcov, fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
        hshr_e, ?_, ?_, hS, ?_,
        hagree.congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ), ?_, hS_ext,
        hdag'⟩, hedges'⟩
    · have hnd_cons := hsb_perm.nodup_iff.mp hsb_nd
      exact (List.nodup_cons.mp hnd_cons).2
    · intro σ' hm
      exact hsb_some σ' (hsb_perm.symm.subset (List.mem_cons_of_mem σ hm))
    · intro B hB p hp hnp
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBid : B₀.absId = A.absId
      · simp only [beq_iff_eq.mpr hBid, ↓reduceIte] at hp; exact hproj_some B₀ hB₀ p hp hnp
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hp; exact hproj_some B₀ hB₀ p hp hnp
    · intro ℓ B hB hc
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_A B₀ hB₀ hBid; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢
        exact hshr_a ℓ B₀ hmemA (hlshr ℓ ▸ hc)
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        exact hshr_a ℓ B₀ hB₀ hc
    · intro ℓ q hq
      obtain ⟨hbor_q, hnoc, hft⟩ := hqt ℓ q hq
      exact ⟨(hcbor_eq ℓ).mpr hbor_q, fun hc => hnoc ((hclshr_eq ℓ).mp hc), hft⟩
    · intro ℓ v_shr hf'
      exact hval ℓ v_shr ((hfind_st ℓ).symm.trans hf')
    · intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, fun hc => hnshr ((hclshr_eq ℓ).mp hc), ?_, heqL⟩
      · rcases hcl with hE | ⟨B₀, hB₀, hc⟩
        · exact .inl hE
        · by_cases hBid : B₀.absId = A.absId
          · have hBA := hall_A B₀ hB₀ hBid; subst hBA
            exact .inr ⟨A', List.mem_map.mpr ⟨B₀, hmemA, by simp [A']⟩, (hloan_eq ℓ).symm ▸ hc⟩
          · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
      · rintro (hE | ⟨B, hB, hc⟩)
        · exact hnmut (.inl hE)
        · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBid : B₀.absId = A.absId
          · have hBA := hall_A B₀ hB₀ hBid; subst hBA
            simp only [beq_self_eq_true, ↓reduceIte] at hc
            exact hnmut (.inr ⟨B₀, hmemA, hlmut ℓ ▸ hc⟩)
          · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc
            exact hnmut (.inr ⟨B₀, hB₀, hc⟩)
  · isplitl [Henv]
    · dsimp only [State.updateAbsVals]; iexact Henv
    isplitl [Habs]
    · icases (OwnAbsListNested.focus_abs hnd hmemA).mp $$ Habs with ⟨HA, Hrest⟩
      icases OwnAbsEntryNested.extract_dom $$ HA with ⟨HA, ⟨%hq_req, _⟩⟩
      dsimp only [State.updateAbsVals]
      iapply (OwnAbsListNested.updateAbsVals (vals' := pre ++ suf) hnd hmemA).mpr
      isplitl [HA]
      · iapply (OwnAbsEntryNested.congr_abs (A := A) (A' := A') rfl hmut hbor hbshrTop
          (fun ℓ hs => by rw [hlshr ℓ]; exact hq_req ℓ hs) rfl rfl htrip rfl rfl
          (fun hs _ => hwf'.staticRegionsWF.staticWF_of_isStatic
            (List.mem_map.mpr ⟨A, hmemA, by simp [A']⟩) hs)) $$ HA
      · iexact Hrest
    isplitl [Hpool]
    · iexact Hpool
    · ihave Hsb' := (symRawShrBagOf_perm hsb_perm).mp $$ Hsb
      dsimp only [symRawShrBagOf]
      icases Hsb' with ⟨_, Hsb''⟩
      iexact Hsb''

/-! ### `absPerm` Helpers and Lifting onto `OwnStateNested` -/

private theorem nodup_of_count_le_one_lift {α : Type} [DecidableEq α] {xs : List α}
    (hc : ∀ x, xs.count x ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons]; refine ⟨fun hm => ?_, ih fun x => ?_⟩
    · have h1 : xs.count a ≥ 1 := List.count_pos_iff.mpr hm
      have h2 := hc a; simp at h2; omega
    · have h2 := hc x; simp only [List.count_cons] at h2; split at h2 <;> omega

private theorem list_le_sum_lift {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · simp
    · have := ih hy; simp; omega

private theorem nodup_loansMut_of_mem_lift {Ω : State} (hwf : PartialStateWF Ω) {A : RegionAbs}
    (hA : A ∈ Ω.abs) : (regionAbsLoanMutTys A).map Prod.fst |>.Nodup := by
  have hcv : ∀ v : Val, ∀ ℓ, ((activeLoanMutTys v).map Prod.fst).count ℓ = v.countLoanMut ℓ := by
    intro v ℓ; induction v with
    | loanMut ℓ' _ =>
      by_cases hll : ℓ' = ℓ <;> simp [activeLoanMutTys, Val.countLoanMut, hll]
      · intro h; exact hll h.symm
    | pair _ _ ih₀ ih₁ => simp only [activeLoanMutTys, List.map_append, List.count_append, Val.countLoanMut, ih₀, ih₁]
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [activeLoanMutTys, Val.countLoanMut]
  refine nodup_of_count_le_one_lift fun ℓ => ?_
  have hcnt : ((regionAbsLoanMutTys A).map Prod.fst).count ℓ ≤ A.countLoanMut ℓ := by
    have hmem_c : ∀ vs : List Val, ((vs.flatMap activeLoanMutTys).map Prod.fst).count ℓ =
        (vs.map (fun v => v.countLoanMut ℓ)).sum := fun vs => by
      induction vs with
      | nil => simp
      | cons v vs ih => simp [List.map_append, List.count_append, hcv, ih]
    exact Nat.le_of_eq (hmem_c A.vals)
  have hsum : A.countLoanMut ℓ ≤ Ω.absCountLoanMut ℓ :=
    list_le_sum_lift (List.mem_map_of_mem hA)
  exact Nat.le_trans hcnt (Nat.le_trans hsum (hwf.uniqueLoanMut ℓ).2.2.1)

private theorem nodup_borrowsMut_of_mem_lift {Ω : State} (hwf : PartialStateWF Ω) {A : RegionAbs}
    (hA : A ∈ Ω.abs) : (regionAbsBorrowMutTys A).map Prod.fst |>.Nodup := by
  have hcv : ∀ v : Val, ∀ ℓ, ((activeBorrowMutTys v).map Prod.fst).count ℓ ≤ v.countBorrowMut ℓ := by
    intro v ℓ; induction v with
    | borrowMut ℓ' z _ =>
      simp only [activeBorrowMutTys, Val.countBorrowMut, List.map_cons, List.map_nil, List.count_cons,
        List.count_nil, Nat.zero_add]
      split <;> simp_all <;> omega
    | pair _ _ ih₀ ih₁ =>
      simp only [activeBorrowMutTys, List.map_append, List.count_append, Val.countBorrowMut]; omega
    | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [activeBorrowMutTys, Val.countBorrowMut]
  refine nodup_of_count_le_one_lift fun ℓ => ?_
  have hcnt : ((regionAbsBorrowMutTys A).map Prod.fst).count ℓ ≤ A.countBorrowMut ℓ := by
    have hmem_c : ∀ vs : List Val, ((vs.flatMap activeBorrowMutTys).map Prod.fst).count ℓ ≤
        (vs.map (fun v => v.countBorrowMut ℓ)).sum := fun vs => by
      induction vs with
      | nil => simp
      | cons v vs ih =>
        simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_cons, List.sum_cons]
        have := hcv v ℓ; omega
    exact hmem_c A.vals
  have hsum : A.countBorrowMut ℓ ≤ Ω.absCountBorrowMut ℓ :=
    list_le_sum_lift (List.mem_map_of_mem hA)
  exact Nat.le_trans hcnt (Nat.le_trans hsum (hwf.uniqueBorrowMut ℓ).2.2.1)

private def toTypedSlotLift (p : Loan × Ty) : Loan × DataTy := (p.1, eraseTyData p.2)

private theorem loansMutData_eq_map_lift (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map toTypedSlotLift := by
  dsimp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  rw [List.map_flatMap]; congr 1; funext v
  induction v <;> simp [Val.activeLoansMutData, activeLoanMutTys, toTypedSlotLift, *]

private theorem borrowsMutData_eq_map_lift (A : RegionAbs) :
    A.borrowsMutData = (regionAbsBorrowMutTys A).map toTypedSlotLift := by
  dsimp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  rw [List.map_flatMap]; congr 1; funext v
  induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, toTypedSlotLift, *]

private theorem lookupSlotDataVal_loans_proj_eq_lift
    {l₁ l₂ : List (Loan × Ty)} {p : List (SlotKey × DataTy)} {hvs : List DataVal}
    (hnd_p : p.Nodup) (hp_sp : ∀ x ∈ p, ∃ σ t, x.1 = .symProj σ t)
    (hlen : hvs.length = l₂.length + p.length) :
    (l₁.map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ p).map
        (lookupSlotDataVal ((l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ p).zip hvs)) =
      l₁.map (fun q => lookupLoanDataVal ((l₂.map toTypedSlotLift).zip (hvs.take l₂.length)) (toTypedSlotLift q)) ++
        hvs.drop l₂.length := by
  have hzip_split :
      (l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ p).zip hvs =
        (l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2))).zip (hvs.take l₂.length) ++
        p.zip (hvs.drop l₂.length) := by
    have hlen_l : (l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2))).length = (hvs.take l₂.length).length := by
      simp [hlen]
    have hz := List.zip_append (r₁ := p) (r₂ := hvs.drop l₂.length) hlen_l
    rw [List.take_append_drop] at hz
    exact hz
  have hzip_loan :
      (l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2))).zip (hvs.take l₂.length) =
        ((l₂.map toTypedSlotLift).zip (hvs.take l₂.length)).map
          (fun e => ((SlotKey.loan e.1.1, e.1.2), e.2)) := by
    clear hlen hzip_split
    generalize hvs.take l₂.length = vs
    induction l₂ generalizing vs with
    | nil => simp
    | cons _ _ ih => cases vs with | nil => simp | cons _ _ => simp only [List.map_cons, List.zip_cons_cons, toTypedSlotLift]; rw [ih]
  have hlookup_loan : ∀ (tbl_l : List ((Loan × DataTy) × DataVal))
      (tbl_p : List ((SlotKey × DataTy) × DataVal)),
      (∀ q ∈ tbl_p, ∃ σ t, q.1.1 = .symProj σ t) →
      ∀ (q : Loan × Ty),
        lookupSlotDataVal (tbl_l.map (fun e => ((SlotKey.loan e.1.1, e.1.2), e.2)) ++ tbl_p)
          (SlotKey.loan q.1, eraseTyData q.2) = lookupLoanDataVal tbl_l (toTypedSlotLift q) := by
    intro tbl_l tbl_p hsp q
    induction tbl_l with
    | nil =>
      simp only [List.map_nil, List.nil_append, lookupSlotDataVal, lookupLoanDataVal]
      have hnone : tbl_p.findSome? (fun (x : (SlotKey × DataTy) × DataVal) =>
          if (x.1 == (SlotKey.loan q.1, eraseTyData q.2)) = Bool.true then some x.2 else none) = none := by
        induction tbl_p with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.findSome?_cons]
          obtain ⟨_, _, hxsp⟩ := hsp x List.mem_cons_self
          have hne : (x.1 == (SlotKey.loan q.1, eraseTyData q.2)) = Bool.false :=
            beq_false_of_ne (fun he => by have := congrArg Prod.fst he; rw [hxsp] at this; cases this)
          rw [hne]; exact ihx fun y hy => hsp y (List.mem_cons_of_mem _ hy)
      rw [hnone]; rfl
    | cons e es ihe =>
      simp only [List.map_cons, List.cons_append, lookupSlotDataVal, lookupLoanDataVal, List.findSome?_cons]
      by_cases heq : e.1 = toTypedSlotLift q
      · simp [heq, toTypedSlotLift]
      · have hf1 : (((SlotKey.loan e.1.1, e.1.2) == (SlotKey.loan q.1, eraseTyData q.2)) = Bool.false) :=
          beq_false_of_ne (fun h => by
            rcases e with ⟨⟨e1, e2⟩, edv⟩
            injection h with h1 h2; cases SlotKey.loan.inj h1
            exact heq (Prod.ext rfl h2))
        have hf2 : (e.1 == toTypedSlotLift q) = Bool.false := beq_false_of_ne heq
        simpa [hf1, hf2, lookupSlotDataVal, lookupLoanDataVal] using ihe
  have hp_sp_tbl : ∀ q ∈ p.zip (hvs.drop l₂.length), ∃ σ t, q.1.1 = .symProj σ t :=
    fun q hq => hp_sp q.1 (List.of_mem_zip hq).1
  have hmap_loans :
      (l₁.map (fun q => (SlotKey.loan q.1, eraseTyData q.2))).map
        (lookupSlotDataVal ((l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ p).zip hvs)) =
        l₁.map (fun q => lookupLoanDataVal ((l₂.map toTypedSlotLift).zip (hvs.take l₂.length)) (toTypedSlotLift q)) := by
    rw [hzip_split, hzip_loan, List.map_map]
    exact List.map_congr_left fun q _ => hlookup_loan _ _ hp_sp_tbl q
  have hlookup_proj : ∀ (tbl_l : List ((SlotKey × DataTy) × DataVal))
      (tbl_p : List ((SlotKey × DataTy) × DataVal)),
      (∀ q ∈ tbl_l, ∃ ℓ, q.1.1 = .loan ℓ) →
      ∀ x : SlotKey × DataTy, (∃ σ t, x.1 = .symProj σ t) →
        lookupSlotDataVal (tbl_l ++ tbl_p) x = lookupSlotDataVal tbl_p x := by
    intro tbl_l tbl_p hl x ⟨_, _, hxsp⟩
    induction tbl_l with
    | nil => rfl
    | cons e es ihe =>
      simp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons]
      obtain ⟨ℓ, hel⟩ := hl e List.mem_cons_self
      have hne : (e.1 == x) = Bool.false :=
        beq_false_of_ne (fun he => by have := congrArg Prod.fst he; rw [hel, hxsp] at this; cases this)
      rw [hne]; exact ihe fun y hy => hl y (List.mem_cons_of_mem _ hy)
  have hl_tbl : ∀ q ∈ (l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2))).zip (hvs.take l₂.length),
      ∃ ℓ, q.1.1 = .loan ℓ := by
    intro q hq
    obtain ⟨q₀, _, hq0⟩ := List.mem_map.mp (List.of_mem_zip hq).1
    exact ⟨q₀.1, by simp [← hq0]⟩
  have hdrop_len : (hvs.drop l₂.length).length = p.length := by simp [hlen]
  have hmap_proj_id : ∀ (ps : List (SlotKey × DataTy)) (vs : List DataVal),
      ps.Nodup → vs.length = ps.length →
      ps.map (lookupSlotDataVal (ps.zip vs)) = vs := by
    intro ps vs hnd hvl
    induction ps generalizing vs with
    | nil => cases vs with | nil => rfl | cons _ _ => cases hvl
    | cons x xs ih =>
      cases vs with
      | nil => cases hvl
      | cons v vs' =>
        rw [List.nodup_cons] at hnd
        have hhd : lookupSlotDataVal ((x :: xs).zip (v :: vs')) x = v := by simp [lookupSlotDataVal]
        have htl : xs.map (lookupSlotDataVal ((x :: xs).zip (v :: vs'))) = xs.map (lookupSlotDataVal (xs.zip vs')) :=
          List.map_congr_left fun y hy => by
            have hne : x ≠ y := fun he => hnd.1 (he ▸ hy)
            simp [lookupSlotDataVal, hne]
        rw [List.map_cons, hhd, htl, ih vs' hnd.2 (Nat.succ.inj hvl)]
  have hmap_proj : p.map (lookupSlotDataVal
      ((l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ p).zip hvs)) = hvs.drop l₂.length := by
    rw [hzip_split]
    calc p.map (lookupSlotDataVal ((l₂.map (fun q => (SlotKey.loan q.1, eraseTyData q.2))).zip (hvs.take l₂.length) ++
          p.zip (hvs.drop l₂.length)))
        = p.map (lookupSlotDataVal (p.zip (hvs.drop l₂.length))) :=
          List.map_congr_left fun x hx => hlookup_proj _ _ hl_tbl x (hp_sp x hx)
      _ = hvs.drop l₂.length := hmap_proj_id p (hvs.drop l₂.length) hnd_p hdrop_len
  rw [List.map_append, hmap_loans, hmap_proj]

private theorem lookupLoanDataVal_cons_ne_lift
    {a q : Loan × Ty} {v : DataVal} {rest : List (Loan × Ty)} {vs : List DataVal}
    (hne : a.1 ≠ q.1) :
    lookupLoanDataVal ((a :: rest).map toTypedSlotLift |>.zip (v :: vs)) (toTypedSlotLift q) =
      lookupLoanDataVal (rest.map toTypedSlotLift |>.zip vs) (toTypedSlotLift q) := by
  simp only [List.map_cons, List.zip_cons_cons, lookupLoanDataVal, List.findSome?_cons, toTypedSlotLift]
  have hbeq : ((a.1, eraseTyData a.2) == (q.1, eraseTyData q.2)) = Bool.false :=
    beq_false_of_ne fun h => by injection h with h1 _; exact hne h1
  simp [hbeq]

private theorem lookupLoanDataVal_perm_eq_lift {s₁ s₂ : List (Loan × Ty)} {vs₁ vs₂ : List DataVal}
    (hnd₁ : (s₁.map Prod.fst).Nodup) (hzip : (s₁.zip vs₁).Perm (s₂.zip vs₂))
    (hl₁ : vs₁.length = s₁.length) (hl₂ : vs₂.length = s₂.length) :
    vs₂ = s₂.map (fun p => lookupLoanDataVal ((s₁.map toTypedSlotLift).zip vs₁) (toTypedSlotLift p)) := by
  have hget : ∀ (s : List (Loan × Ty)) (vs : List DataVal) (hnd : (s.map Prod.fst).Nodup)
      (hl : vs.length = s.length) (ℓ : Loan) (τ : Ty) (hv : DataVal),
      ((ℓ, τ), hv) ∈ s.zip vs →
      lookupLoanDataVal ((s.map toTypedSlotLift).zip vs) (toTypedSlotLift (ℓ, τ)) = hv := by
    intro s vs hnd hl ℓ τ hv hm
    induction s generalizing vs with
    | nil => cases hm
    | cons a s' ih =>
      cases vs with
      | nil => cases hl
      | cons v vs' =>
        rw [List.map_cons, List.nodup_cons] at hnd
        rw [List.zip_cons_cons, List.mem_cons] at hm
        rcases hm with heq | hm
        · injection heq with ha hve; subst a hv
          simp [lookupLoanDataVal, toTypedSlotLift]
        · have hne : a.1 ≠ ℓ := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(ℓ, τ), (List.of_mem_zip hm).1, rfl⟩)
          rw [lookupLoanDataVal_cons_ne_lift hne]
          exact ih vs' hnd.2 (Nat.succ.inj hl) hm
  refine List.ext_getElem (by simp [hl₂]) fun i hi hmap_len => ?_
  have hi₂ : i < s₂.length := by simpa using hmap_len
  simp only [List.getElem_map]
  have hm₂ : (s₂[i], vs₂[i]) ∈ s₂.zip vs₂ := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hl₂, hi₂], by simp⟩
  have hm₁ := hzip.mem_iff.mpr hm₂
  exact (hget s₁ vs₁ hnd₁ hl₁ _ _ _ hm₁).symm

private theorem list_zip_map_lookupLoanDataVal_perm_lift
    {s₁ s₂ : List (Loan × Ty)} {vs₁ : List DataVal}
    (hp : s₁.Perm s₂) (hnd₁ : (s₁.map Prod.fst).Nodup) (hl₁ : vs₁.length = s₁.length) :
    (s₁.zip vs₁).Perm
      (s₂.zip (s₂.map (fun p => lookupLoanDataVal ((s₁.map toTypedSlotLift).zip vs₁) (toTypedSlotLift p)))) := by
  have huniq : ∀ {s : List (Loan × Ty)} {vs : List DataVal},
      (s.map Prod.fst).Nodup → vs.length = s.length →
      ∀ (x : Loan × Ty) (v : DataVal), (x, v) ∈ s.zip vs →
      lookupLoanDataVal ((s.map toTypedSlotLift).zip vs) (toTypedSlotLift x) = v := by
    intro s vs hnd hl x v hm
    induction s generalizing vs with
    | nil => cases hm
    | cons a s' ih =>
      cases vs with
      | nil => cases hl
      | cons hd tl =>
        rw [List.map_cons, List.nodup_cons] at hnd
        rw [List.zip_cons_cons, List.mem_cons] at hm
        rcases hm with heq | hm
        · injection heq with ha hv; subst a hd; simp [lookupLoanDataVal, toTypedSlotLift]
        · have hne : a.1 ≠ x.1 := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨x, (List.of_mem_zip hm).1, rfl⟩)
          rw [lookupLoanDataVal_cons_ne_lift hne]
          exact ih hnd.2 (Nat.succ.inj hl) hm
  let f : (Loan × Ty) → DataVal := fun p => lookupLoanDataVal ((s₁.map toTypedSlotLift).zip vs₁) (toTypedSlotLift p)
  have hpair : s₁.zip vs₁ = s₁.map (fun p => (p, f p)) := by
    refine List.ext_getElem (by simp [hl₁]) fun i hi _ => ?_
    have hi' : i < s₁.length := by simpa [hl₁] using hi
    have hm : (s₁[i], vs₁[i]) ∈ s₁.zip vs₁ := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simp [hl₁, hi'], by simp⟩
    simp only [List.getElem_zip, List.getElem_map]
    exact Prod.ext rfl (huniq hnd₁ hl₁ s₁[i] vs₁[i] hm).symm
  have hpair2 : s₂.zip (s₂.map f) = s₂.map (fun p => (p, f p)) := by
    refine List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hpair, hpair2]
  exact hp.map _

private def mutBorrowAtomLift (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan)
    (ctx : NestedResCtx GF) (p : Loan × Ty) (hv : DataVal) : IProp GF :=
  if isNestedMutSlot p.2 then
    iprop(∃ (v_new : LLBC.Val) (shr_new : ShrList),
      (L p.1 ↦mut[γt] v_new) ∗ symRawShrTokBag γt shr_new ∗ ctx.resBor p.1 v_new shr_new ∗
      ⌜SymTyMatchesOwn p.2 v_new hv ∧ SymShrTokMatch shr_new (symShrLeaves p.2 v_new hv)⌝)
  else
    iprop(∃ (v_out_llbc : LLBC.Val),
      (L p.1 ↦mut[γt] v_out_llbc) ∗ ⌜OwnPlainValTy p.2 v_out_llbc hv⌝)

private theorem absMutBorrowOutputsNested_eq_bigSepL_lift {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal},
      hvs.length = slots.length →
      absMutBorrowOutputsNested (GF := GF) γt L ctx slots hvs ⊣⊢
        iprop([∗list] p ∈ slots.zip hvs, mutBorrowAtomLift γt L ctx p.1 p.2)
  | [], [], _ => by simp [absMutBorrowOutputsNested]
  | (ℓ, τ) :: rest, hv :: hvs, hlen => by
    dsimp only [absMutBorrowOutputsNested, mutBorrowAtomLift]
    have htl := absMutBorrowOutputsNested_eq_bigSepL_lift (γt := γt) (L := L)
      (ctx := ctx) (slots := rest) (hvs := hvs) (by simpa using hlen)
    rw [List.zip_cons_cons]
    refine .trans ?_ BI.BigSepL.bigSepL_cons.symm
    by_cases hn : isNestedMutSlot τ = Bool.true <;> simp [hn] <;>
      exact BI.sep_congr_right htl

private theorem absPendingProjInputs_eq_emp_lift {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, p.isPendingProjLoans = Bool.false) →
      absPendingProjInputs (GF := GF) γt ctx ps [] = iprop(emp)
  | [], _ => rfl
  | .pendingProjLoans _ _ _ :: _, h => by
    have := h _ List.mem_cons_self
    simp [AbsProj.isPendingProjLoans] at this
  | .projLoans _ _ _ :: ps, h | .projBorrows _ _ _ :: ps, h
  | .pendingProjBorrows _ _ _ :: ps, h =>
    absPendingProjInputs_eq_emp_lift (ps := ps) (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem absPendingProjOutputs_eq_emp_lift {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, p.isPendingProjBorrows = Bool.false) →
      absPendingProjOutputs (GF := GF) γt M ctx inTable ps [] = iprop(emp)
  | [], _ => rfl
  | .pendingProjBorrows _ _ _ :: _, h => by
    have := h _ List.mem_cons_self
    simp [AbsProj.isPendingProjBorrows] at this
  | .projLoans _ _ _ :: ps, h | .projBorrows _ _ _ :: ps, h
  | .pendingProjLoans _ _ _ :: ps, h =>
    absPendingProjOutputs_eq_emp_lift (ps := ps) (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem absMutLoanInputsNested_perm_lift {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {ctx : NestedResCtx GF} {slots slots' : List (Loan × Ty)}
    (hp : slots.Perm slots') :
    ∀ {hvs : List DataVal} {ns : List (LLBC.Val × ShrList)},
      hvs.length = slots.length →
      absMutLoanInputsNested (GF := GF) γt L slots hvs ns ⊢
        ∃ (hvs' : List DataVal) (ns' : List (LLBC.Val × ShrList)),
          ⌜hvs'.length = slots'.length ∧ (slots.zip hvs).Perm (slots'.zip hvs')⌝ ∗
          absMutLoanInputsNested γt L slots' hvs' ns' ∗
          (absNestedLoanResiduals ctx slots' hvs' ns' -∗
            absNestedLoanResiduals ctx slots hvs ns) := by
  induction hp with
  | nil =>
    intro hvs ns hlen
    cases hvs with
    | cons _ _ => cases hlen
    | nil =>
      cases ns with
      | cons _ _ =>
        dsimp only [absMutLoanInputsNested]
        iintro Hbot; icases Hbot with %hf; exact False.elim hf
      | nil =>
        iintro _
        iexists [], []
        isplitl []; · ipureintro; exact ⟨rfl, .nil⟩
        isplitl []; · (dsimp only [absMutLoanInputsNested]; ipureintro; trivial)
        · iintro _; dsimp only [absNestedLoanResiduals]; ipureintro; trivial
  | @cons x s s' _ ih =>
    intro hvs ns hlen
    rcases x with ⟨ℓ, τ⟩
    cases hvs with
    | nil => cases hlen
    | cons hv hvs_t =>
      by_cases hn : isNestedMutSlot τ = Bool.true
      · cases ns with
        | nil =>
          simp only [absMutLoanInputsNested, hn, ↓reduceIte]
          iintro Hbot; icases Hbot with %hf; exact False.elim hf
        | cons p ns_t =>
          rcases p with ⟨v_gb, shr_gb⟩
          simp only [absMutLoanInputsNested, hn, ↓reduceIte]
          iintro ⟨Hp, Hrest⟩
          icases (ih (by simpa using hlen)) $$ Hrest with ⟨%hvs', %ns', ⟨%hl', %hpz⟩, Htl, Hw⟩
          iexists hv :: hvs', (v_gb, shr_gb) :: ns'
          isplitl []; · ipureintro; exact ⟨by simp [hl'], (hpz.cons _)⟩
          isplitl [Hp Htl]; · simp only [absMutLoanInputsNested, hn, ↓reduceIte]; iframe Hp Htl
          · iintro Hres
            irevert Hres; simp only [absNestedLoanResiduals, hn, ↓reduceIte]; iintro ⟨Hr0, Hrt⟩
            isplitl [Hr0]; · iexact Hr0
            · iapply Hw $$ Hrt
      · simp only [absMutLoanInputsNested, hn, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨Hp, Hrest⟩
        icases (ih (by simpa using hlen)) $$ Hrest with ⟨%hvs', %ns', ⟨%hl', %hpz⟩, Htl, Hw⟩
        iexists hv :: hvs', ns'
        isplitl []; · ipureintro; exact ⟨by simp [hl'], (hpz.cons _)⟩
        isplitl [Hp Htl]; · simp only [absMutLoanInputsNested, hn, Bool.false_eq_true, ↓reduceIte]; iframe Hp Htl
        · iintro Hres
          irevert Hres; simp only [absNestedLoanResiduals, hn, Bool.false_eq_true, ↓reduceIte]; iintro Hres
          iapply Hw $$ Hres
  | @swap x y s =>
    intro hvs ns hlen
    rcases x with ⟨ℓx, τx⟩; rcases y with ⟨ℓy, τy⟩
    rcases hvs with _ | ⟨hvy, _ | ⟨hvx, hvs_t⟩⟩ <;> simp only [List.length_cons] at hlen
    · cases hlen
    · cases hlen
    · by_cases hny : isNestedMutSlot τy = Bool.true <;> by_cases hnx : isNestedMutSlot τx = Bool.true
      · rcases ns with _ | ⟨⟨vy, sy⟩, _ | ⟨⟨vx, sx⟩, ns_t⟩⟩
        · simp only [absMutLoanInputsNested, hny, ↓reduceIte]
          iintro Hbot; icases Hbot with %hf; exact False.elim hf
        · simp only [absMutLoanInputsNested, hny, hnx, ↓reduceIte]
          iintro ⟨_, Hbot⟩; icases Hbot with %hf; exact False.elim hf
        · simp only [absMutLoanInputsNested, hny, hnx, ↓reduceIte]
          iintro ⟨Hy, Hx, Htl⟩
          iexists hvx :: hvy :: hvs_t, (vx, sx) :: (vy, sy) :: ns_t
          isplitl []; · ipureintro; exact ⟨by simpa using hlen, .swap _ _ _⟩
          isplitl [Hy Hx Htl]; · simp only [absMutLoanInputsNested, hnx, hny, ↓reduceIte]; iframe Hx Hy Htl
          · iintro Hres
            irevert Hres; simp only [absNestedLoanResiduals, hny, hnx, ↓reduceIte]; iintro ⟨Rx, Ry, Rtl⟩; iframe Ry Rx Rtl
      · rcases ns with _ | ⟨⟨vy, sy⟩, ns_t⟩
        · simp only [absMutLoanInputsNested, hny, ↓reduceIte]
          iintro Hbot; icases Hbot with %hf; exact False.elim hf
        · simp only [absMutLoanInputsNested, hny, hnx, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨Hy, Hx, Htl⟩
          iexists hvx :: hvy :: hvs_t, (vy, sy) :: ns_t
          isplitl []; · ipureintro; exact ⟨by simpa using hlen, .swap _ _ _⟩
          isplitl [Hy Hx Htl]; · simp only [absMutLoanInputsNested, hnx, hny, Bool.false_eq_true, ↓reduceIte]; iframe Hx Hy Htl
          · iintro Hres
            irevert Hres; simp only [absNestedLoanResiduals, hny, hnx, Bool.false_eq_true, ↓reduceIte]; iintro Hres; iexact Hres
      · rcases ns with _ | ⟨⟨vx, sx⟩, ns_t⟩
        · simp only [absMutLoanInputsNested, hny, hnx, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨_, Hbot⟩; icases Hbot with %hf; exact False.elim hf
        · simp only [absMutLoanInputsNested, hny, hnx, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨Hy, Hx, Htl⟩
          iexists hvx :: hvy :: hvs_t, (vx, sx) :: ns_t
          isplitl []; · ipureintro; exact ⟨by simpa using hlen, .swap _ _ _⟩
          isplitl [Hy Hx Htl]; · simp only [absMutLoanInputsNested, hnx, hny, Bool.false_eq_true, ↓reduceIte]; iframe Hx Hy Htl
          · iintro Hres
            irevert Hres; simp only [absNestedLoanResiduals, hny, hnx, Bool.false_eq_true, ↓reduceIte]; iintro Hres; iexact Hres
      · simp only [absMutLoanInputsNested, hny, hnx, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨Hy, Hx, Htl⟩
        iexists hvx :: hvy :: hvs_t, ns
        isplitl []; · ipureintro; exact ⟨by simpa using hlen, .swap _ _ _⟩
        isplitl [Hy Hx Htl]; · simp only [absMutLoanInputsNested, hnx, hny, Bool.false_eq_true, ↓reduceIte]; iframe Hx Hy Htl
        · iintro Hres
          irevert Hres; simp only [absNestedLoanResiduals, hny, hnx, Bool.false_eq_true, ↓reduceIte]; iintro Hres; iexact Hres
  | @trans s₁ s₂ s₃ _ _ ih₁ ih₂ =>
    intro hvs ns hlen
    iintro H1
    icases (ih₁ hlen) $$ H1 with ⟨%hvs₂, %ns₂, ⟨%hl₂, %hp₁₂⟩, H2, Hw₁₂⟩
    icases (ih₂ hl₂) $$ H2 with ⟨%hvs₃, %ns₃, ⟨%hl₃, %hp₂₃⟩, H3, Hw₂₃⟩
    iexists hvs₃, ns₃
    isplitl []; · ipureintro; exact ⟨hl₃, hp₁₂.trans hp₂₃⟩
    isplitl [H3]; · iexact H3
    · iintro Hr3; iapply Hw₁₂; iapply Hw₂₃ $$ Hr3

private theorem list_zip_take_right_lift {α β : Type _} :
    ∀ (l₁ : List α) (l₂ : List β) (n : Nat), l₁.length ≤ n → l₁.zip (l₂.take n) = l₁.zip l₂
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => by simp
  | a :: l₁, b :: l₂, n + 1, hn => by
    simp only [List.take_succ_cons, List.zip_cons_cons]
    exact congrArg _ (list_zip_take_right_lift l₁ l₂ n (Nat.le_of_succ_le_succ hn))

private theorem lookupSlotDataVal_inSlotData_perm_childOut
    (t₀ t₁ : List ((SlotKey × DataTy) × DataVal))
    (ht₀ : ∀ x ∈ t₀, ∀ pid cid i, x.1.1 ≠ .childOut pid cid i)
    (ht₁ : ∀ x ∈ t₁, ∀ pid cid i, x.1.1 ≠ .childOut pid cid i)
    (a suf : List ((SlotKey × DataTy) × DataVal)) (pid cid i : AbsId) (t : DataTy) :
    lookupSlotDataVal (a ++ t₀ ++ suf) (.childOut pid cid i, t) =
      lookupSlotDataVal (a ++ t₁ ++ suf) (.childOut pid cid i, t) := by
  have hnone : ∀ (xs : List ((SlotKey × DataTy) × DataVal)),
      (∀ x ∈ xs, ∀ pid' cid' i', x.1.1 ≠ .childOut pid' cid' i') →
      xs.findSome? (fun (q, dv) => if q == (SlotKey.childOut pid cid i, t) then some dv else none) = none := by
    intro xs hxs
    rw [List.findSome?_eq_none_iff]
    intro ⟨q, dv⟩ hmem
    by_cases hq : q = (.childOut pid cid i, t)
    · exfalso; exact (hxs (q, dv) hmem pid cid i) (congrArg Prod.fst hq)
    · simp [hq]
  simp only [lookupSlotDataVal, List.append_assoc, List.findSome?_append]
  cases a.findSome? (fun (q, dv) => if q == (SlotKey.childOut pid cid i, t) then some dv else none) with
  | some dv => rfl
  | none =>
    simp only [hnone t₀ ht₀, hnone t₁ ht₁]

private theorem absPendingProjOutputs_congr_table_lift {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} (hctx : UniversalNestedCtxWF ctx)
    {t₀ t₁ : List ((SlotKey × DataTy) × DataVal)}
    (hlk : ∀ pid cid i dty, lookupSlotDataVal t₀ (.childOut pid cid i, dty) = lookupSlotDataVal t₁ (.childOut pid cid i, dty)) :
    ∀ ps hvs, absPendingProjOutputs (GF := GF) γt M ctx t₀ ps hvs =
      absPendingProjOutputs (GF := GF) γt M ctx t₁ ps hvs
  | [], hvs => by cases hvs <;> rfl
  | .pendingProjBorrows ℓ τ R :: ps, hvs => by
    dsimp only [absPendingProjOutputs]
    cases hgb : giveBackDataTy? R τ with
    | none =>
      simp only [absPendingProjOutputs_congr_table_lift hctx hlk ps hvs]
    | some _ =>
      cases hvs with
      | nil => rfl
      | cons hv_ret hvs' =>
        have hin : lookupPendingLoanInVal ctx t₀ ℓ τ = lookupPendingLoanInVal ctx t₁ ℓ τ := by
          dsimp only [lookupPendingLoanInVal]
          cases hk : ctx.loanChildSlot? ℓ with
          | none => rfl
          | some k =>
            obtain ⟨pid, cid, i, rfl⟩ := hctx.loanChildSlot_isChildOut ℓ k hk
            exact hlk pid cid i _
        dsimp only
        rw [hin, absPendingProjOutputs_congr_table_lift hctx hlk ps hvs']
  | .projLoans _ _ _ :: ps, hvs
  | .projBorrows _ _ _ :: ps, hvs
  | .pendingProjLoans _ _ _ :: ps, hvs => by
    dsimp only [absPendingProjOutputs]
    exact absPendingProjOutputs_congr_table_lift hctx hlk ps hvs

private theorem ownAbsEntryNested_absPerm_lift {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} (hctx : UniversalNestedCtxWF ctx)
    {q_req f_out : FracMap} {A : RegionAbs} {vals' : List Val}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hperm : A.vals.Perm vals')
    (hnd_lm_A : ((regionAbsLoanMutTys A).map Prod.fst).Nodup)
    (hnd_bm_A : ((regionAbsBorrowMutTys A).map Prod.fst).Nodup)
    (hnd_pl_A : A.projLoansData.Nodup)
    (hnd_pb_A : A.projBorrowsData.Nodup)
    {v_back : BackClosure Eff} (hvb_look : ρ.getBack A.absId = some v_back) :
    let A' : RegionAbs := { A with vals := vals' }
    let v_back' : BackClosure Eff := fun inVals' =>
      let inTable' := A'.inSlotData.zip inVals'
      let argsForA := A.inSlotData.map (lookupSlotDataVal inTable') ++ inVals'.drop A'.inSlotData.length
      LeanDev.ITree.ITree.bind (v_back argsForA) fun outVals =>
        let outTable := A.outSlotData.zip outVals
        LeanDev.ITree.ITree.ret (A'.outSlotData.map (lookupSlotDataVal outTable) ++ outVals.drop A.outSlotData.length)
    let ρ' := ρ.setBack A.absId v_back'
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req f_out A' extraOuts extraIn extraShrOuts extraShrIn := by
  intro A' v_back' ρ'
  have hnumLoansMut_eq : ∀ B : RegionAbs, B.numLoansMutI = B.numLoansMut := fun B => by
    rw [← RegionAbs.loansMutData_length, loansMutData_eq_map_lift, List.length_map, regionAbsLoanMutTys_length]
  have hnumBorrowsMut_eq : ∀ B : RegionAbs, B.numBorrowsMutI = B.numBorrowsMut := fun B => by
    rw [← RegionAbs.borrowsMutData_length, borrowsMutData_eq_map_lift, List.length_map, regionAbsBorrowMutTys_length]
  have hperm_lm : (regionAbsLoanMutTys A).Perm (regionAbsLoanMutTys A') := list_perm_flatMap_lift _ hperm
  have hperm_bm : (regionAbsBorrowMutTys A').Perm (regionAbsBorrowMutTys A) := list_perm_flatMap_lift _ hperm.symm
  have hnd_lm_A' : ((regionAbsLoanMutTys A').map Prod.fst).Nodup :=
    (hperm_lm.map Prod.fst).nodup_iff.mp hnd_lm_A
  have hnd_bm_A' : ((regionAbsBorrowMutTys A').map Prod.fst).Nodup :=
    (hperm_bm.symm.map Prod.fst).nodup_iff.mp hnd_bm_A
  have hmut_len : A'.numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A', ← regionAbsLoanMutTys_length A]; exact hperm_lm.symm.length_eq
  have hbor_len : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', ← regionAbsBorrowMutTys_length A]; exact hperm_bm.length_eq
  have hin_len : A'.numInSlots = A.numInSlots := by
    simp [RegionAbs.numInSlots_eq, hmut_len, A']
  have hout_len : A'.numOutSlots = A.numOutSlots := by
    simp [RegionAbs.numOutSlots_eq, hbor_len, A']
  have hin_sd_len : A'.inSlotData.length = A.inSlotData.length := by
    rw [RegionAbs.inSlotData_length, RegionAbs.inSlotData_length, hnumLoansMut_eq, hnumLoansMut_eq, hmut_len]; rfl
  have hout_sd_len : A'.outSlotData.length = A.outSlotData.length := by
    rw [RegionAbs.outSlotData_length, RegionAbs.outSlotData_length, hnumBorrowsMut_eq, hnumBorrowsMut_eq, hbor_len]; rfl
  have hpl_sp : ∀ x ∈ A.projLoansData, ∃ σ t, x.1 = .symProj σ t := by
    intro x hx; simp only [RegionAbs.projLoansData, List.mem_filterMap] at hx
    obtain ⟨p, _, hp⟩ := hx; cases p <;> simp [AbsProj.projLoansSlotData?] at hp
    obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  have hpb_sp : ∀ x ∈ A.projBorrowsData, ∃ σ t, x.1 = .symProj σ t := by
    intro x hx; simp only [RegionAbs.projBorrowsData, List.mem_filterMap] at hx
    obtain ⟨p, _, hp⟩ := hx; cases p <;> simp [AbsProj.projBorrowsSlotData?] at hp
    obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  have hmap_in_loan : ∀ B : RegionAbs,
      B.inSlotData = (regionAbsLoanMutTys B).map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ B.projLoansData := by
    intro B; rw [RegionAbs.inSlotData, loansMutData_eq_map_lift B, List.map_map]; rfl
  have hmap_out_bor : ∀ B : RegionAbs,
      B.outSlotData = (regionAbsBorrowMutTys B).map (fun q => (SlotKey.loan q.1, eraseTyData q.2)) ++ B.projBorrowsData := by
    intro B; rw [RegionAbs.outSlotData, borrowsMutData_eq_map_lift B, List.map_map]; rfl
  have hisStatic : A'.isStatic = A.isStatic := rfl
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  rw [hisStatic]
  cases hsA : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rotate_left
  · iintro ⟨#HagA, %v_back₀, %hvb, %hq, %hf, %hwfA, %heo, %hei, %heso, %hesi⟩
    isplitl []; · iapply (TriplesAddrAgree.mono (NestedShrTriple.perm hperm)) $$ HagA
    iexists v_back'
    ipureintro
    obtain ⟨hpA, hwA, heA, hnA, hvA⟩ := (RegionAbs.staticWF_iff A).mp hwfA
    refine ⟨by simp [A', ρ'], hq, hf,
      (RegionAbs.staticWF_iff A').mpr ⟨hpA, hwA, heA, hnA, fun v hv => hvA v (hperm.mem_iff.mpr hv)⟩,
      heo, hei, heso, hesi⟩
  iintro ⟨#HagA, %v_back₀, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hvb, %hq_req, %hdisj, %hex⟩, Hraw, Hpsh, Hpmh, Hres, %hf_out, Hboth⟩
  have hvb_eq : v_back₀ = v_back := Option.some.inj (hvb.symm.trans hvb_look)
  subst hvb_eq
  isplitl []; · iapply (TriplesAddrAgree.mono (NestedShrTriple.perm hperm)) $$ HagA
  iexists v_back', rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []
  · ipureintro; refine ⟨by simp [A', ρ'], fun ℓ hs => ?_, hdisj, hex⟩
    simpa [A', RegionAbs.containsLoanShr, hperm.mem_iff] using hq_req ℓ hs
  iframe Hraw Hpsh Hpmh Hres
  isplitl []
  · ipureintro; intro ℓ
    have hany : vals'.any (Val.containsTopBorrowShrRes ℓ) = A.vals.any (Val.containsTopBorrowShrRes ℓ) :=
      Bool.eq_iff_iff.mpr (by simp [List.any_eq_true, hperm.mem_iff])
    simpa [A', RegionAbs.containsTopBorrowShrRes, hany] using hf_out ℓ
  · isplit
    · iapply BI.and_elim_l $$ Hboth
    icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd_ls, %hcov_in⟩
      Hwp Hmut Hpmut Hpend_in Hch_in HchShr_in Hpm HresLoan HexIn HexShrIn Hshr Hraw' Hpsh' Hpsi
    have hall_in_eq_len : (A'.allInSlotData ctx.edgeChildTys).length = (A.allInSlotData ctx.edgeChildTys).length := by
      simp only [RegionAbs.allInSlotData, List.length_append, hin_sd_len]
      rfl
    have hA'_in_le : A'.inSlotData.length ≤ allIns.length := by
      rw [hlen]; simp [RegionAbs.allInSlotData, List.length_append]
    have hmut_le_in : A'.numLoansMut ≤ A'.inSlotData.length := by
      rw [RegionAbs.inSlotData_length, hnumLoansMut_eq]; exact Nat.le_add_right _ _
    let inDir := allIns.take A'.inSlotData.length
    let inTail := allIns.drop A'.inSlotData.length
    have hlen_dir : inDir.length = A'.inSlotData.length := List.length_take_of_le hA'_in_le
    have hlen_dir_sum : inDir.length = (regionAbsLoanMutTys A').length + A.projLoansData.length := by
      rw [hlen_dir, RegionAbs.inSlotData_length, hnumLoansMut_eq, regionAbsLoanMutTys_length]; rfl
    have htake_dir_mut : inDir.take A'.numLoansMut = allIns.take A'.numLoansMut := by
      dsimp only [inDir]; rw [List.take_take, Nat.min_eq_left hmut_le_in]
    have hlen_l : (allIns.take A'.numLoansMut).length = (regionAbsLoanMutTys A').length := by
      rw [List.length_take_of_le (Nat.le_trans hmut_le_in hA'_in_le), regionAbsLoanMutTys_length]
    let inHVs_old := (regionAbsLoanMutTys A).map
      (fun p => lookupLoanDataVal (((regionAbsLoanMutTys A').map toTypedSlotLift).zip (allIns.take A'.numLoansMut)) (toTypedSlotLift p))
    have hzip_dir : A'.inSlotData.zip allIns = A'.inSlotData.zip inDir :=
      (list_zip_take_right_lift A'.inSlotData allIns A'.inSlotData.length (Nat.le_refl _)).symm
    have hargs_dir_eq : A.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip allIns)) =
        inHVs_old ++ inDir.drop A'.numLoansMut := by
      rw [hzip_dir, hmap_in_loan A, hmap_in_loan A']
      simpa [RegionAbs.projLoansData, A', regionAbsLoanMutTys_length, inHVs_old, htake_dir_mut] using
        lookupSlotDataVal_loans_proj_eq_lift (l₁ := regionAbsLoanMutTys A) (l₂ := regionAbsLoanMutTys A')
          (p := A.projLoansData) (hvs := inDir) hnd_pl_A hpl_sp hlen_dir_sum
    have hlen_old_mut : inHVs_old.length = A.numLoansMut := by
      simp [inHVs_old, regionAbsLoanMutTys_length]
    have hlen_dir_drop : (inDir.drop A'.numLoansMut).length = A.projLoansData.length := by
      rw [List.length_drop, hlen_dir_sum, regionAbsLoanMutTys_length]; omega
    have hlen_old_dir : (inHVs_old ++ inDir.drop A'.numLoansMut).length = A.inSlotData.length := by
      rw [List.length_append, hlen_old_mut, hlen_dir_drop, RegionAbs.inSlotData_length, hnumLoansMut_eq]
    let allIns_old := (inHVs_old ++ inDir.drop A'.numLoansMut) ++ inTail
    have hlen_old : allIns_old.length = (A.allInSlotData ctx.edgeChildTys).length := by
      have hall_in_split : allIns.length = A'.inSlotData.length + inTail.length := by
        dsimp only [inTail]; rw [List.length_drop]; omega
      rw [hlen] at hall_in_split
      have hsub_len : (A.allInSlotData ctx.edgeChildTys).length = A.inSlotData.length + inTail.length := by
        rw [← hall_in_eq_len, hall_in_split, hin_sd_len]
      dsimp only [allIns_old]
      rw [List.length_append, hlen_old_dir, hsub_len]
    have hdrop_in_eq : inDir.drop A'.numLoansMut ++ inTail = allIns.drop A'.numLoansMut := by
      have hsplit : allIns = inDir ++ inTail := (List.take_append_drop _ _).symm
      calc inDir.drop A'.numLoansMut ++ inTail
          = (inDir ++ inTail).drop A'.numLoansMut :=
            (List.drop_append_of_le_length (by rw [hlen_dir]; exact hmut_le_in)).symm
        _ = allIns.drop A'.numLoansMut := by rw [← hsplit]
    have hdrop_nout_old : allIns_old.drop A.numInSlots = inTail := by
      dsimp only [allIns_old]
      have hlen_A_in : (inHVs_old ++ inDir.drop A'.numLoansMut).length = A.numInSlots := by
        rw [hlen_old_dir, RegionAbs.inSlotData_length, RegionAbs.numInSlots_eq, hnumLoansMut_eq]
        rfl
      rw [← hlen_A_in]; exact List.drop_left
    have hdrop_nout_new : allIns.drop A'.numInSlots = inTail := by
      have hlen_A'_in : A'.numInSlots = A'.inSlotData.length := by
        rw [RegionAbs.inSlotData_length, RegionAbs.numInSlots_eq, hnumLoansMut_eq]
        rfl
      rw [hlen_A'_in]
    have hargs_eq : A.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip allIns)) ++ allIns.drop A'.inSlotData.length =
        allIns_old := by
      rw [hargs_dir_eq]
    have hlen_take_in' : (allIns.take A'.numLoansMut).length = A'.numLoansMut := by
      rw [List.length_take_of_le (Nat.le_trans hmut_le_in hA'_in_le)]
    let Ψ_mid : List DataVal → IProp GF := fun outVals =>
      LeanDev.ITree.Iris.wpMWithFail (E := Eff) M Φ_panic
        (LeanDev.ITree.ITree.ret (E := LeanDev.ITree.BaseE ⊕ₑ Eff)
          (A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outVals)) ++
            outVals.drop A.outSlotData.length)) Ψ
    irevert Hwp
    dsimp only [v_back', LeanDev.ITree.Iris.wpMWithFail]
    rw [hargs_eq, LeanDev.ITree.Iris.wpWithFail_bind_eq]
    iintro Hwp_old
    icases (absMutLoanInputsNested_perm_lift (ctx := ctx) hperm_lm.symm hlen_l) $$ Hmut with
      ⟨%hvs_old, %ns_old, ⟨%hlen_hvs_old, %hzip_perm⟩, Hmut_old, Hres_back⟩
    have hhvs_old_eq : hvs_old = inHVs_old :=
      lookupLoanDataVal_perm_eq_lift hnd_lm_A' hzip_perm hlen_l hlen_hvs_old
    subst hvs_old
    have htake_old : allIns_old.take A.numLoansMut = inHVs_old := by
      dsimp only [allIns_old]; rw [List.append_assoc, ← hlen_old_mut]; exact List.take_left
    have hdrop_old : allIns_old.drop A.numLoansMut = allIns.drop A'.numLoansMut := by
      dsimp only [allIns_old]; rw [List.append_assoc, ← hlen_old_mut, List.drop_left, hdrop_in_eq]
    ihave Hmut' : absMutLoanInputsNested γt L (regionAbsLoanMutTys A)
        (allIns_old.take A.numLoansMut) ns_old $$ [Hmut_old]
    · rw [htake_old]; iexact Hmut_old
    ihave Hpmut' : absProjMutInputs γt S_sym A.projs
        ((allIns_old.drop A.numLoansMut).take A.projLoansData.length) $$ [Hpmut]
    · rw [hdrop_old, hmut_len]; dsimp only [A', RegionAbs.projLoansData]; iexact Hpmut
    ihave Hpend_in' : absPendingProjInputs (GF := GF) γt ctx A.projs
        ((allIns_old.drop A.numInSlots).take A.pendingProjLoansData.length) $$ [Hpend_in]
    · rw [hdrop_nout_old, ← hdrop_nout_new]; dsimp only [A', RegionAbs.pendingProjLoansData]; iexact Hpend_in
    ihave Hch_in' : absChildOutInputs (GF := GF) ctx A.absId A.waitsOn
        (allIns_old.drop (A.numInSlots + A.pendingProjLoansData.length)) $$ [Hch_in]
    · have hd1 : allIns_old.drop (A.numInSlots + A.pendingProjLoansData.length) =
          (allIns_old.drop A.numInSlots).drop A.pendingProjLoansData.length := by
        rw [List.drop_drop, Nat.add_comm]
      have hd2 : allIns.drop (A'.numInSlots + A'.pendingProjLoansData.length) =
          (allIns.drop A'.numInSlots).drop A'.pendingProjLoansData.length := by
        rw [List.drop_drop, Nat.add_comm]
      irevert Hch_in
      rw [hd1, hd2, hdrop_nout_old, ← hdrop_nout_new]
      dsimp only [A', RegionAbs.pendingProjLoansData]
      iintro H; iexact H
    have htable_lk : ∀ pid cid i dty,
        lookupSlotDataVal (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) (.childOut pid cid i, dty) =
          lookupSlotDataVal (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns_old) (.childOut pid cid i, dty) := by
      intro pid cid i dty
      have hzipA : (A.allInSlotData ctx.edgeChildTys).zip allIns_old =
          A.inSlotData.zip (inHVs_old ++ inDir.drop A'.numLoansMut) ++
          (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).zip inTail := by
        dsimp only [RegionAbs.allInSlotData, allIns_old]
        rw [List.append_assoc, List.zip_append hlen_old_dir.symm]
      have hzipA' : (A'.allInSlotData ctx.edgeChildTys).zip allIns =
          A'.inSlotData.zip inDir ++
          (A'.pendingProjLoansData ++ A'.childOutSlotData ctx.edgeChildTys).zip inTail := by
        have hall_eq : allIns = inDir ++ inTail := (List.take_append_drop _ _).symm
        dsimp only [RegionAbs.allInSlotData]
        rw [List.append_assoc]
        calc ((A'.inSlotData ++ (A'.pendingProjLoansData ++ A'.childOutSlotData ctx.edgeChildTys)).zip allIns)
            = ((A'.inSlotData ++ (A'.pendingProjLoansData ++ A'.childOutSlotData ctx.edgeChildTys)).zip (inDir ++ inTail)) := by
              rw [← hall_eq]
          _ = A'.inSlotData.zip inDir ++ (A'.pendingProjLoansData ++ A'.childOutSlotData ctx.edgeChildTys).zip inTail :=
              List.zip_append hlen_dir.symm
      rw [hzipA, hzipA']
      have hno_ch : ∀ B : RegionAbs, ∀ ts : List DataVal, ∀ y ∈ B.inSlotData.zip ts,
          ∀ pid' cid' i', y.1.1 ≠ .childOut pid' cid' i' := by
        intro B ts y hy pid' cid' i' heq
        have hy1 : y.1 ∈ B.inSlotData := (List.of_mem_zip hy).1
        rw [hmap_in_loan B, List.mem_append] at hy1
        rcases hy1 with hm | hp
        · obtain ⟨_, _, hlm⟩ := List.mem_map.mp hm; rw [← hlm] at heq; cases heq
        · obtain ⟨p', _, hp'⟩ := by
            simp only [RegionAbs.projLoansData, List.mem_filterMap] at hp
            exact hp
          cases p' <;> simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hp'
          · obtain ⟨_, _, hp''⟩ := hp'; exact absurd (heq ▸ congrArg Prod.fst hp''.symm) (by simp)
          all_goals contradiction
      have hsub_eq : A'.pendingProjLoansData ++ A'.childOutSlotData ctx.edgeChildTys =
          A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys := rfl
      rw [hsub_eq] at hzipA'
      rw [← List.append_assoc appliedTable, ← List.append_assoc appliedTable]
      exact lookupSlotDataVal_inSlotData_perm_childOut (A'.inSlotData.zip inDir)
        (A.inSlotData.zip (inHVs_old ++ inDir.drop A'.numLoansMut))
        (hno_ch A' inDir) (hno_ch A _) appliedTable
        ((A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).zip inTail) pid cid i dty
    ihave HexIn' : extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns_old) $$ [HexIn]
    · have hex_eq : extraInsEval (GF := GF) ctx A.absId extraIn (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) =
          extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns_old) := by
        refine extraInsEval_congr_table ctx A.absId fun p _ => ?_
        dsimp only [extractChildVals]; refine List.map_congr_left fun x hx => ?_
        obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hx
        exact htable_lk p.1 A.absId i _
      rw [← hex_eq]; iexact HexIn
    imod Hfun $$ %allIns_old %ns_old %Φ_panic %Ψ_mid %ls_in %⟨hlen_old, hnd_ls, hcov_in⟩
      Hwp_old Hmut' Hpmut' Hpend_in' Hch_in' HchShr_in Hpm HresLoan HexIn' HexShrIn Hshr Hraw' Hpsh' Hpsi with
      ⟨%allOuts, %ls_out, ⟨%hlen_out, %hls_out, %hcov_out⟩, HΨ_mid, Hout, Hpout, Hpend_out,
        HresLoan', Hrem, HremShr, Hshr_out, Hpso, Hextra, HextraShr⟩
    have hA_out_le : A.outSlotData.length ≤ allOuts.length := by
      rw [hlen_out, RegionAbs.allOutSlotData]
      exact Nat.le_trans (Nat.le_add_right _ A.pendingProjBorrowsData.length)
        (Nat.le_trans (Nat.le_of_eq (List.length_append).symm) (Nat.le_add_right _ _))
    have hbor_le_out : A.numBorrowsMut ≤ A.outSlotData.length := by
      rw [RegionAbs.outSlotData_length, hnumBorrowsMut_eq]; exact Nat.le_add_right _ _
    let outDir := allOuts.take A.outSlotData.length
    let outTail := allOuts.drop A.outSlotData.length
    have hlen_outDir : outDir.length = A.outSlotData.length := List.length_take_of_le hA_out_le
    have hlen_out_b : outDir.length = (regionAbsBorrowMutTys A).length + A.projBorrowsData.length := by
      rw [hlen_outDir, RegionAbs.outSlotData_length, hnumBorrowsMut_eq, regionAbsBorrowMutTys_length]
    have htake_outDir_bor : outDir.take A.numBorrowsMut = allOuts.take A.numBorrowsMut := by
      dsimp only [outDir]; rw [List.take_take, Nat.min_eq_left hbor_le_out]
    have hlen_b : (allOuts.take A.numBorrowsMut).length = (regionAbsBorrowMutTys A).length := by
      rw [List.length_take_of_le (Nat.le_trans hbor_le_out hA_out_le), regionAbsBorrowMutTys_length]
    irevert HΨ_mid
    dsimp only [Ψ_mid, LeanDev.ITree.Iris.wpMWithFail]
    rw [LeanDev.ITree.Iris.wpWithFail_ret]
    iintro HΨ_mid
    imod HΨ_mid with HΨ
    let outVals_bor' := (regionAbsBorrowMutTys A').map
      (fun p => lookupLoanDataVal (((regionAbsBorrowMutTys A).map toTypedSlotLift).zip (allOuts.take A.numBorrowsMut)) (toTypedSlotLift p))
    have hzip_outDir : A.outSlotData.zip allOuts = A.outSlotData.zip outDir :=
      (list_zip_take_right_lift A.outSlotData allOuts A.outSlotData.length (Nat.le_refl _)).symm
    have hret_dir_eq : A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip allOuts)) =
        outVals_bor' ++ outDir.drop A.numBorrowsMut := by
      rw [hzip_outDir, hmap_out_bor A', hmap_out_bor A]
      simpa [RegionAbs.projBorrowsData, A', regionAbsBorrowMutTys_length, outVals_bor', htake_outDir_bor] using
        lookupSlotDataVal_loans_proj_eq_lift (l₁ := regionAbsBorrowMutTys A') (l₂ := regionAbsBorrowMutTys A)
          (p := A.projBorrowsData) (hvs := outDir) hnd_pb_A hpb_sp hlen_out_b
    have hlen_bor' : outVals_bor'.length = A'.numBorrowsMut := by
      simp [outVals_bor', regionAbsBorrowMutTys_length]
    have hlen_outDir_drop : (outDir.drop A.numBorrowsMut).length = A.projBorrowsData.length := by
      rw [List.length_drop, hlen_out_b, regionAbsBorrowMutTys_length]; omega
    have hlen_ret_dir : (outVals_bor' ++ outDir.drop A.numBorrowsMut).length = A'.outSlotData.length := by
      rw [List.length_append, hlen_bor', hlen_outDir_drop, RegionAbs.outSlotData_length, hnumBorrowsMut_eq]; rfl
    let allOuts' := A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip allOuts)) ++ allOuts.drop A.outSlotData.length
    have hret_eq_split : allOuts' = (outVals_bor' ++ outDir.drop A.numBorrowsMut) ++ outTail := by
      dsimp only [allOuts']; rw [hret_dir_eq]
    have hall_out_split : allOuts = outDir ++ outTail := (List.take_append_drop _ _).symm
    have hall_out_len_eq : A'.allOutSlotData.length = A.allOutSlotData.length := by
      simp only [RegionAbs.allOutSlotData, List.length_append, hout_sd_len]
      rfl
    have hret_len_all' : allOuts'.length = A'.allOutSlotData.length + (ctx.childTys A'.absId).length := by
      have ho : allOuts.length = A.outSlotData.length + outTail.length := by
        dsimp only [outTail]; rw [List.length_drop]; omega
      rw [hlen_out] at ho
      rw [hret_eq_split, List.length_append, hlen_ret_dir, hout_sd_len, hall_out_len_eq]
      exact ho.symm
    have htake_all_old : allOuts.take A.allOutSlotData.length =
        outDir ++ outTail.take A.pendingProjBorrowsData.length := by
      rw [RegionAbs.allOutSlotData, List.length_append]
      calc allOuts.take (A.outSlotData.length + A.pendingProjBorrowsData.length)
          = (outDir ++ outTail).take (outDir.length + A.pendingProjBorrowsData.length) := by
            rw [← hlen_outDir, ← hall_out_split]
        _ = outDir ++ outTail.take A.pendingProjBorrowsData.length := by
            rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have htake_all_new : allOuts'.take A'.allOutSlotData.length =
        (outVals_bor' ++ outDir.drop A.numBorrowsMut) ++ outTail.take A.pendingProjBorrowsData.length := by
      rw [hall_out_len_eq, RegionAbs.allOutSlotData, List.length_append]
      calc allOuts'.take (A.outSlotData.length + A.pendingProjBorrowsData.length)
          = ((outVals_bor' ++ outDir.drop A.numBorrowsMut) ++ outTail).take
              ((outVals_bor' ++ outDir.drop A.numBorrowsMut).length + A.pendingProjBorrowsData.length) := by
            rw [hret_eq_split, hlen_ret_dir, hout_sd_len]
        _ = (outVals_bor' ++ outDir.drop A.numBorrowsMut) ++ outTail.take A.pendingProjBorrowsData.length := by
            rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hdrop_all_old : allOuts.drop A.allOutSlotData.length = outTail.drop A.pendingProjBorrowsData.length := by
      rw [RegionAbs.allOutSlotData, List.length_append]
      calc allOuts.drop (A.outSlotData.length + A.pendingProjBorrowsData.length)
          = (outDir ++ outTail).drop (outDir.length + A.pendingProjBorrowsData.length) := by
            rw [← hlen_outDir, ← hall_out_split]
        _ = outTail.drop A.pendingProjBorrowsData.length := by
            rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.nil_append]
    have hdrop_all_new : allOuts'.drop A'.allOutSlotData.length = outTail.drop A.pendingProjBorrowsData.length := by
      rw [hall_out_len_eq, RegionAbs.allOutSlotData, List.length_append]
      calc allOuts'.drop (A.outSlotData.length + A.pendingProjBorrowsData.length)
          = ((outVals_bor' ++ outDir.drop A.numBorrowsMut) ++ outTail).drop
              ((outVals_bor' ++ outDir.drop A.numBorrowsMut).length + A.pendingProjBorrowsData.length) := by
            rw [hret_eq_split, hlen_ret_dir, hout_sd_len]
        _ = outTail.drop A.pendingProjBorrowsData.length := by
            rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.nil_append]
    have hnum_out_eq_A : A.numOutSlots = A.outSlotData.length := by
      rw [RegionAbs.outSlotData_length, RegionAbs.numOutSlots_eq, hnumBorrowsMut_eq]; rfl
    have hnum_out_eq_A' : A'.numOutSlots = A'.outSlotData.length := by
      rw [RegionAbs.outSlotData_length, RegionAbs.numOutSlots_eq, hnumBorrowsMut_eq]; rfl
    have htake_b_old : (allOuts.take A.allOutSlotData.length).take A.numBorrowsMut = allOuts.take A.numBorrowsMut := by
      rw [htake_all_old, List.take_append_of_le_length (by rw [hlen_outDir]; exact hbor_le_out), htake_outDir_bor]
    have htake_b_new : (allOuts'.take A'.allOutSlotData.length).take A'.numBorrowsMut = outVals_bor' := by
      rw [htake_all_new, List.take_append_of_le_length (by rw [hlen_ret_dir, hout_sd_len, hbor_len]; exact hbor_le_out)]
      rw [← hlen_bor']; exact List.take_left
    have hdrop_b_old : (allOuts.take A.allOutSlotData.length).drop A.numBorrowsMut =
        outDir.drop A.numBorrowsMut ++ outTail.take A.pendingProjBorrowsData.length := by
      rw [htake_all_old, List.drop_append_of_le_length (by rw [hlen_outDir]; exact hbor_le_out)]
    have hdrop_b_new : (allOuts'.take A'.allOutSlotData.length).drop A'.numBorrowsMut =
        outDir.drop A.numBorrowsMut ++ outTail.take A.pendingProjBorrowsData.length := by
      rw [htake_all_new, List.drop_append_of_le_length (by rw [hlen_ret_dir, hout_sd_len, hbor_len]; exact hbor_le_out)]
      rw [← hlen_bor', List.drop_left]
    have hdrop_nout_old_o : (allOuts.take A.allOutSlotData.length).drop A.numOutSlots =
        outTail.take A.pendingProjBorrowsData.length := by
      rw [htake_all_old, hnum_out_eq_A, ← hlen_outDir]; exact List.drop_left
    have hdrop_nout_new_o : (allOuts'.take A'.allOutSlotData.length).drop A'.numOutSlots =
        outTail.take A.pendingProjBorrowsData.length := by
      rw [htake_all_new, hnum_out_eq_A', ← hlen_ret_dir]; exact List.drop_left
    have hdrop_nout_bor_old : ((allOuts.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut =
        outDir.drop A.numBorrowsMut := by
      rw [htake_all_old, hnum_out_eq_A, ← hlen_outDir, List.take_left]
    have hdrop_nout_bor_new : ((allOuts'.take A'.allOutSlotData.length).take A'.numOutSlots).drop A'.numBorrowsMut =
        outDir.drop A.numBorrowsMut := by
      rw [htake_all_new, hnum_out_eq_A', ← hlen_ret_dir, List.take_left, ← hlen_bor', List.drop_left]
    imodintro; iexists allOuts', ls_out
    isplitl []; · ipureintro; exact ⟨hret_len_all', hls_out, hcov_out⟩
    iframe HΨ HremShr Hshr_out Hpso HextraShr
    isplitl [Hout]
    · rw [htake_b_new]; irevert Hout; rw [htake_b_old]; dsimp only [A']
      have h1 := (absMutBorrowOutputsNested_eq_bigSepL_lift (γt := γt) (L := L)
        (ctx := ctx) hlen_b).mp
      have h2 := (BI.BigSepL.bigSepL_perm (PROP := IProp GF)
        (Φ := fun p => mutBorrowAtomLift γt L ctx p.1 p.2)
        (list_zip_map_lookupLoanDataVal_perm_lift hperm_bm.symm hnd_bm_A hlen_b)).mp
      have h3 := (absMutBorrowOutputsNested_eq_bigSepL_lift (γt := γt) (L := L)
        (ctx := ctx) (slots := regionAbsBorrowMutTys A') (hvs := outVals_bor')
        (by simp [hlen_bor', regionAbsBorrowMutTys_length])).mpr
      iintro Hout
      iapply h3; iapply h2; iapply h1; iexact Hout
    isplitl [Hpout]
    · rw [hdrop_nout_bor_new]; irevert Hpout; rw [hdrop_nout_bor_old]
      dsimp only [A']; iintro H; iexact H
    isplitl [Hpend_out]
    · rw [hdrop_nout_new_o, absPendingProjOutputs_congr_table_lift hctx htable_lk]
      irevert Hpend_out; rw [hdrop_nout_old_o]
      dsimp only [A']; iintro H; iexact H
    isplitl [HresLoan' Hres_back]
    · iapply Hres_back
      irevert HresLoan'; rw [htake_old]; iintro H; iexact H
    isplitl [Hrem]
    · rw [hdrop_all_new]; irevert Hrem; rw [hdrop_all_old]; dsimp only [A']; iintro H; iexact H
    · rw [hdrop_all_new]; irevert Hextra; rw [hdrop_all_old]; iintro H; iexact H

theorem stateRel_absPerm_nested_sound {γt : LLBC.ThreadId} {R : Type} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    (hctx : UniversalNestedCtxWF ctx)
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {vals' : List Val}
    {k_r : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hperm : A.vals.Perm vals') (huniq : Ω_l.UniqueAbsAt A.absId)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (synthesizeAbsPermITree A vals' k_r ρ) Φ ={M}=∗
      ∃ ρ', ⌜NestedReorgBaseWF (Ω_l.updateAbsVals A.absId vals') ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.updateAbsVals A.absId vals') ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ := by
  let A' : RegionAbs := { A with vals := vals' }
  have hmemA := List.mem_of_find?_eq_some hA
  have hnd_lm_A : ((regionAbsLoanMutTys A).map Prod.fst).Nodup := nodup_loansMut_of_mem_lift hwf.wf hmemA
  have hnd_bm_A : ((regionAbsBorrowMutTys A).map Prod.fst).Nodup := nodup_borrowsMut_of_mem_lift hwf.wf hmemA
  have hnd_pl_A : A.projLoansData.Nodup := by
    have hin := hwf.projWF.inSlotNodup A hmemA
    rw [RegionAbs.inSlotData] at hin
    exact (List.nodup_append.mp hin).2.1
  have hnd_pb_A : A.projBorrowsData.Nodup := by
    have hout := hwf.projWF.outSlotNodup A hmemA
    rw [RegionAbs.outSlotData] at hout
    exact (List.nodup_append.mp hout).2.1
  iintro Hframe Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
      %f_pool, %ls_pool, %edges, %hExt, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov,
        %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  icases (OwnAbsListNested.focus_abs hnd hmemA).mp $$ Habs with ⟨HA, Hrest⟩
  have hvb_ex : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId)
        A (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
        (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId)
        A (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
        (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) ∗
      ⌜∃ v_back, ρ.getBack A.absId = some v_back⌝ := by
    refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
    dsimp only [OwnAbsEntryNested]
    cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · iintro ⟨_, %vb, %rh, %atbl, %psh, %pmh, %resh, ⟨%hvb, _⟩, _⟩
      ipureintro; exact ⟨vb, hvb⟩
    · iintro ⟨_, %vb, %hvb, _⟩
      ipureintro; exact ⟨vb, hvb⟩
  icases hvb_ex $$ HA with ⟨HA, %⟨v_back, hvb_look⟩⟩
  let v_back' : BackClosure Eff := fun inVals' =>
    let inTable' := A'.inSlotData.zip inVals'
    let argsForA := A.inSlotData.map (lookupSlotDataVal inTable') ++ inVals'.drop A'.inSlotData.length
    LeanDev.ITree.ITree.bind (v_back argsForA) fun outVals =>
      let outTable := A.outSlotData.zip outVals
      LeanDev.ITree.ITree.ret (A'.outSlotData.map (lookupSlotDataVal outTable) ++ outVals.drop A.outSlotData.length)
  let ρ' := ρ.setBack A.absId v_back'
  have hρ_sym : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun _ => rfl
  have hwf' := hwf.preserves_absPerm hA hperm huniq hρ_sym
  have hall_A : ∀ B ∈ Ω_l.abs, B.absId = A.absId → B = A := fun B hB hBid =>
    abs_eq_of_nodup_absId hnd hB hmemA hBid
  have hfind_st : ∀ ℓ, (Ω_l.updateAbsVals A.absId vals').findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ := by
    intro ℓ; apply Option.ext; intro w
    simp only [State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ),
      State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)]
    constructor
    · rintro (h | ⟨B, hB, z, hz, hfz⟩)
      · exact .inl h
      · simp only [State.updateAbsVals, List.mem_map] at hB
        rcases hB with ⟨B₀, hB₀, rfl⟩; by_cases hBid : B₀.absId = A.absId
        · have rfl_B := hall_A B₀ hB₀ hBid; subst rfl_B
          simp only [beq_self_eq_true, ↓reduceIte] at hz
          exact .inr ⟨B₀, hB₀, z, hperm.mem_iff.mpr hz, hfz⟩
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hz
          exact .inr ⟨B₀, hB₀, z, hz, hfz⟩
    · rintro (h | ⟨B, hB, z, hz, hfz⟩)
      · exact .inl h
      · by_cases hBid : B.absId = A.absId
        · have rfl_B := hall_A B hB hBid; subst rfl_B
          refine .inr ⟨A', List.mem_map.mpr ⟨B, hB, by simp [A']⟩, z, hperm.mem_iff.mp hz, hfz⟩
        · refine .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, z, hz, hfz⟩
  have hsb_perm : (stateValSymBs (Ω_l.updateAbsVals A.absId vals')).Perm (stateValSymBs Ω_l) := by
    dsimp only [State.updateAbsVals, stateValSymBs]
    have h1 := absValSymBs_updateAbsVals vals' hmemA hnd
    have h2 := absValSymBs_removeAbs hmemA hnd
    have hp_v : (vals'.flatMap valAllSymBs).Perm (A.vals.flatMap valAllSymBs) :=
      list_perm_flatMap_lift valAllSymBs hperm.symm
    exact List.Perm.append_left _ ((h1.trans (List.Perm.append_right _ hp_v)).trans h2.symm)
  have hfold_out : foldAbsFrac (Ω_l.updateAbsVals A.absId vals').abs fracsOut = foldAbsFrac Ω_l.abs fracsOut :=
    foldAbsFrac_updateAbsVals fracsOut A.absId vals'
  have hclshr_eq : ∀ ℓ, (Ω_l.updateAbsVals A.absId vals').containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := fun ℓ hc =>
    hc.imp id fun ⟨B, hB, hs⟩ => by
      rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩; by_cases hBid : B₀.absId = A.absId
      · have rfl_B := hall_A B₀ hB₀ hBid; subst rfl_B
        exact ⟨B₀, hB₀, by simpa [RegionAbs.containsLoanShr, hperm.mem_iff] using hs⟩
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hs; exact ⟨B₀, hB₀, hs⟩
  have hcbor_imp : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → (Ω_l.updateAbsVals A.absId vals').containsBorrowShrRes ℓ :=
    fun ℓ hc => hc.imp id fun ⟨B₀, hB₀, hs⟩ => by
      by_cases hBid : B₀.absId = A.absId
      · have rfl_B := hall_A B₀ hB₀ hBid; subst rfl_B
        exact ⟨A', List.mem_map.mpr ⟨B₀, hB₀, by simp [A']⟩, by
          simpa [A', RegionAbs.containsBorrowShrRes, hperm.mem_iff] using hs⟩
      · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hs⟩
  have hedges' : HandoffEdgesWF (Ω_l.updateAbsVals A.absId vals') edges := fun e he => by
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    refine ⟨⟨if P.absId == A.absId then { P with vals := vals' } else P, List.mem_map_of_mem hP,
        by split <;> exact hPid⟩,
      ⟨if C.absId == A.absId then { C with vals := vals' } else C, List.mem_map_of_mem hC,
        by split <;> exact hCid, by split <;> exact hCw⟩⟩
  irevert Hwp
  rw [synthesizeAbsPermITree_eq A vals' k_r ρ hvb_look]
  iintro Hwp
  imodintro; iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  isplitr [Hwp]
  · dsimp only [OwnStateNestedBaseFrameAt]
    iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []
    · ipureintro
      intro σ sr hs
      obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hSs⟩ := hExt σ sr hs
      refine ⟨⟨_, List.mem_map_of_mem hB, τ, R, ?_⟩, ?_, ?_, hSs⟩
      · simp only [State.updateAbsVals] at *; split <;> exact hp
      · intro C hC p hpc hpl
        simp only [State.updateAbsVals, List.mem_map] at hC
        rcases hC with ⟨C₀, hC₀, rfl⟩
        split at hpc <;> exact hnopl C₀ hC₀ p hpc hpl
      · intro hc
        rcases EnvStateITree.containsValsSym_updateAbsVals hc with ⟨v, hv, hcv⟩ | hΩ
        · exact hnv (.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨v, hperm.mem_iff.mpr hv, hcv⟩⟩)
        · exact hnv hΩ
    dsimp only [OwnStateNested]
    iexists edges
    isplitl []
    · ipureintro
      have henv_eq : (Ω_l.updateAbsVals A.absId vals').env = Ω_l.env := rfl
      simp only [hfold_out, henv_eq]
      have hdag' := updateAbsVals_dag_lift (aid := A.absId) (vals' := vals') hdag
      refine ⟨⟨?_, hsb_perm.nodup_iff.mpr hsb_nd,
          fun σ' hm => hsb_some σ' (hsb_perm.subset hm),
          fun B hB p hp hnp => by
            rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
            by_cases hBid : B₀.absId = A.absId
            · simp only [beq_iff_eq.mpr hBid, ↓reduceIte] at hp; exact hproj_some B₀ hB₀ p hp hnp
            · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hp; exact hproj_some B₀ hB₀ p hp hnp,
          hls, hcov,
          fun ℓ hc => hpool_res ℓ (hclshr_eq ℓ hc),
          hshr_e, ?_, ?_, hS, ?_,
          (hagree.congr_env (fun σ _ => (hρ_sym σ).symm)).congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ),
          ?_, hS_ext, hdag'⟩, hedges'⟩
      · have hmeq : ((Ω_l.updateAbsVals A.absId vals').abs.map RegionAbs.absId) = Ω_l.abs.map RegionAbs.absId := by
          dsimp only [State.updateAbsVals]; rw [List.map_map]; refine List.map_congr_left fun B _ => ?_
          dsimp only [Function.comp_def]; cases h : B.absId == A.absId <;> simp
        rw [hmeq]; exact hnd
      · intro ℓ B hB hc
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩; by_cases hBid : B₀.absId = A.absId
        · have hmeq := hall_A B₀ hB₀ hBid; subst hmeq
          simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢
          exact hshr_a ℓ B₀ hB₀ (by simpa [RegionAbs.containsLoanShr, hperm.mem_iff] using hc)
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hshr_a ℓ B₀ hB₀ hc
      · intro ℓ q hq; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
        exact ⟨hcbor_imp ℓ hbor, fun hc => hnoc (hclshr_eq ℓ hc), hft⟩
      · intro ℓ v_shr hf'
        obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval ℓ v_shr ((hfind_st ℓ).symm.trans hf')
        exact ⟨u_pl, hv_s, hSℓ, hns_u, hm.congr_env fun σ _ => (hρ_sym σ).symm⟩
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
        refine ⟨?_, fun hc => hnshr (hclshr_eq ℓ hc), ?_, heqL⟩
        · rcases hcl with hE | ⟨B₀, hB₀, hc⟩
          · exact .inl hE
          · by_cases hBid : B₀.absId = A.absId
            · have rfl_B := hall_A B₀ hB₀ hBid; subst rfl_B
              exact .inr ⟨A', List.mem_map.mpr ⟨B₀, hB₀, by simp [A']⟩, by
                simpa [A', RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
                  hperm.mem_iff] using hc⟩
            · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
        · rintro (hE | ⟨B, hB, hc⟩)
          · exact hnmut (.inl hE)
          · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩; by_cases hBid : B₀.absId = A.absId
            · have rfl_B := hall_A B₀ hB₀ hBid; subst rfl_B
              exact hnmut (.inr ⟨B₀, hB₀, by simpa [RegionAbs.containsLoanMut, hperm.mem_iff] using hc⟩)
            · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc
              exact hnmut (.inr ⟨B₀, hB₀, hc⟩)
    · isplitl [Henv]
      · dsimp only [State.updateAbsVals]
        iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} _ => ?_) $$ Henv
        exact OwnIdEntry.congr_env (fun _ => rfl) fun σ _ => (hρ_sym σ).symm
      · isplitl [HA Hrest]
        · dsimp only [State.updateAbsVals]
          iapply (OwnAbsListNested.updateAbsVals (vals' := vals') hnd hmemA).mpr
          isplitl [HA]
          · iapply (ownAbsEntryNested_absPerm_lift hctx hperm hnd_lm_A hnd_bm_A hnd_pl_A hnd_pb_A hvb_look)
            iexact HA
          · iapply (OwnAbsListNested.congr_env fun B hB => ?_) $$ Hrest
            simp only [List.mem_filter, bne_iff_ne] at hB
            simp [ρ', SemEnv.getBack, SemEnv.setBack, hB.2]
        · isplitl [Hpool]; · iexact Hpool
          · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb
  · iexact Hwp

end NestedStructuralAndAbsVals
end LeanDev.LLBCSharp.IrisWP
